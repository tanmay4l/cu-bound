import CuBound.Flow
import Std.Data.HashMap

/-!
# Control relevance

Which registers and stack slots can still influence a decision the run makes: a branch, the arguments a callee
decides on, a syscall's arguments, the value the function returns, or an address the run loads from or stores to. A value that cannot is irrelevant to the cost,
and the abstract execution forgets it, so that states which differ only in such values become one state.

This is a backward analysis over each function's control-flow graph, like liveness. It only decides what the
execution may forget, and forgetting a value (making it unknown) is always sound, so this analysis never affects the
soundness of a bound, only its precision and the size of the search. Stack slots are tracked by their offset from
`r10`, as the instructions address them; a function that changes `r10` keeps all its slots.
-/

namespace CuBound

open Svm

/-- Relevant registers (a bit per register) and relevant `r10`-relative stack slots. -/
structure Rel where
  regs : Nat := 0
  slots : List Int := []
  /-- Every slot is relevant: a callee may read this frame through a pointer it is given. -/
  allSlots : Bool := false
  /-- Slots in `[c, c + callWindow)` are relevant for each `c` here: a callee or syscall is given a pointer to `c`. -/
  windows : List Int := []
  /-- Live registers (a bit per register): read later before being written. A dead register's value is never used,
      as a pointer or otherwise, so forgetting it is always sound. -/
  live : Nat := 0
  deriving BEq, Inhabited

/-- How far past a frame pointer it is given a callee is shown the caller's slots (`Exec.calleeEntry`). -/
def callWindow : Int := 1024

namespace Rel

def hasReg (r : Rel) (i : Nat) : Bool := (r.regs >>> i) % 2 == 1
def addReg (r : Rel) (i : Nat) : Rel := { r with regs := r.regs ||| (1 <<< i) }
def delReg (r : Rel) (i : Nat) : Rel := if r.hasReg i then { r with regs := r.regs ^^^ (1 <<< i) } else r
def addSlot (r : Rel) (o : Int) : Rel := if r.slots.contains o then r else { r with slots := o :: r.slots }
def delSlot (r : Rel) (o : Int) : Rel := { r with slots := r.slots.erase o }
def union (a b : Rel) : Rel :=
  { regs := a.regs ||| b.regs, slots := (a.slots ++ b.slots).eraseDups, allSlots := a.allSlots || b.allSlots,
    windows := (a.windows ++ b.windows).eraseDups, live := a.live ||| b.live }

def isLive (r : Rel) (i : Nat) : Bool := (r.live >>> i) % 2 == 1

def hasSlot (r : Rel) (o : Int) : Bool :=
  r.allSlots || r.slots.contains o || r.windows.any fun c => c ≤ o && o < c + callWindow

/-- Every register. -/
def all : Rel := { regs := 0x7ff, slots := [], live := 0x7ff }

end Rel

/-- Registers live before the instruction at `pc`, from those live after it (a bitmask): standard liveness. -/
def Code.liveBefore (c : Code) (pc : Nat) (out : Nat) : Nat :=
  let bit (i : Nat) : Nat := 1 <<< i
  let kill (m : Nat) (i : Nat) : Nat := m &&& (0x7ff ^^^ bit i)
  let use (m : Nat) (o : Operand) : Nat := match o with | .reg x => m ||| bit x.val | .imm _ => m
  match c.instr? pc with
  | none => out
  | some i =>
    match i with
    | .alu _ .mov d src => use (kill out d.val) src
    | .alu _ _ d src => use (out ||| bit d.val) src
    | .neg _ d | .endian _ d _ | .hor64 d _ => out ||| bit d.val
    | .pqr _ _ d src => use (out ||| bit d.val) src
    | .lddw d _ => kill out d.val
    | .load _ d src _ => kill out d.val ||| bit src.val
    | .store _ d _ src => use (out ||| bit d.val) src
    | .jmp _ _ d src _ => use (out ||| bit d.val) src
    -- A call reads its arguments and defines r0-r5.
    | .call _ _ => ([0, 1, 2, 3, 4, 5].foldl kill out) ||| 0x3e
    | .callx .. => 0x7ff
    | .exit => bit 0
    | .ja _ => out

/-- Relevance before the instruction at `pc`, given relevance after it (`out`) and the relevant argument registers
    of the function it calls (if a call). -/
def Code.relBefore (c : Code) (pc : Nat) (out : Rel) (calleeArgs : Nat → Rel) (frameArgs : Option (List Int)) :
    Rel :=
  let use (r : Rel) (o : Operand) : Rel := match o with | .reg x => r.addReg x.val | .imm _ => r
  match c.instr? pc with
  | none => out
  | some i =>
    match i with
    | .alu _ .mov d src => if out.hasReg d.val then use (out.delReg d.val) src else out
    | .alu _ _ d src => if out.hasReg d.val then use out src else out
    | .neg _ d | .endian _ d _ | .hor64 d _ => out.addReg d.val |> fun r => if out.hasReg d.val then r else out
    | .pqr _ _ d src => if out.hasReg d.val then use out src else out
    | .lddw d _ => out.delReg d.val
    -- A load or store address is always relevant: what memory it touches decides which tracked values survive.
    | .load _ d src off =>
      let r := (out.delReg d.val).addReg src.val
      if out.hasReg d.val && src.val == 10 then r.addSlot (sx16 off).toInt64.toInt else r
    | .store _ d off src =>
      let r := out.addReg d.val
      if d.val == 10 then
        let o := (sx16 off).toInt64.toInt
        if out.hasSlot o then use (r.delSlot o) src else r
      -- Through a computed pointer: the memory may be read back by this function or another, so keep the value.
      else use r src
    | .jmp _ _ d src _ => use (out.addReg d.val) src
    | .call _ _ =>
      -- A callee (or syscall) is shown the slots past the frame pointers it is given: those are relevant before the
      -- call. When an argument may be a frame pointer at an offset not known, every slot is.
      let after := [0, 1, 2, 3, 4, 5].foldl Rel.delReg out
      let after := match frameArgs with
        | some cs => { after with windows := (cs ++ after.windows).eraseDups }
        | none => { after with allSlots := true }
      match c.flow pc with
      | .call target _ => after.union (calleeArgs target)
      | _ => [1, 2, 3, 4, 5].foldl Rel.addReg after
    | .callx .. => Rel.all
    | .exit => ({} : Rel).addReg 0
    | .ja _ => out

/-- What a register holds, as far as frame pointers go: `r10` plus a known offset, maybe a frame pointer at an offset
    not known (`none`), or no frame pointer. -/
inductive FrameVal where
  | off (c : Int)
  | maybe
  | no
  deriving BEq, Inhabited

def FrameVal.join : FrameVal → FrameVal → FrameVal
  | a, b => if a == b then a else match a, b with
    | .no, .no => .no
    | _, _ => .maybe

/-- At each call of the function `fn` (instructions `pcs`), the offsets of the frame pointers among `r1`-`r5`, or
    `none` when one may be a frame pointer at an offset not known. A forward pass tracking `r10` plus constants, through
    registers and through the function's own stack slots. A pointer loaded from elsewhere or returned by a call is
    taken as no frame pointer: this only decides what to forget before a call, so a miss costs precision (the callee
    is shown less), never soundness. -/
partial def Code.frameArgs (c : Code) (returns : Std.HashSet Nat) (fn : Nat) (pcs : Array Nat) :
    Std.HashMap Nat (Option (List Int)) := Id.run do
  let entry : Array FrameVal := #[.no, .no, .no, .no, .no, .no, .no, .no, .no, .no, .off 0]
  let run (slotMap : Std.HashMap Int FrameVal) : Std.HashMap Nat (Array FrameVal) × Std.HashMap Int FrameVal :=
    Id.run do
    let mut st : Std.HashMap Nat (Array FrameVal) := ({} : Std.HashMap Nat (Array FrameVal)).insert fn entry
    let mut slots := slotMap
    let mut work : List Nat := [fn]
    while true do
      match work with
      | [] => break
      | pc :: rest =>
        work := rest
        let s := st.getD pc entry
        let get (r : Nat) : FrameVal := s.getD r .no
        let isPtr (v : FrameVal) : Bool := v != .no
        let out : Array FrameVal :=
          match c.instr? pc with
          | none => s
          | some i => match i with
            | .alu .w64 .mov d (.reg x) => s.set! d.val (get x.val)
            | .alu .w64 .add d (.imm k) => s.set! d.val (match get d.val with
                | .off o => .off (o + (sx32 k).toInt64.toInt) | .maybe => .maybe | .no => .no)
            | .alu .w64 .sub d (.imm k) =>
              s.set! d.val (if c.version.swapSubRegImmOperands then .no
                else match get d.val with | .off o => .off (o - (sx32 k).toInt64.toInt) | v => v)
            | .alu .w64 .add d (.reg x) =>
              s.set! d.val (if isPtr (get d.val) || isPtr (get x.val) then .maybe else .no)
            | .alu _ _ d _ => s.set! d.val .no
            | .neg _ d | .endian _ d _ | .hor64 d _ | .pqr _ _ d _ | .lddw d _ => s.set! d.val .no
            | .load .q d src off =>
              s.set! d.val (match get src.val with
                | .off o => slots.getD (o + (sx16 off).toInt64.toInt) .no
                | _ => .no)
            | .load _ d _ _ => s.set! d.val .no
            | .call _ _ => ((s.set! 0 .no).set! 1 .no |>.set! 2 .no |>.set! 3 .no |>.set! 4 .no |>.set! 5 .no)
            | _ => s
        -- A frame pointer saved in one of the function's own slots.
        if let some (.store .q d off (.reg x)) := c.instr? pc then
          if let .off o := get d.val then
            let at_ := o + (sx16 off).toInt64.toInt
            let v := get x.val
            let old := slots.getD at_ .no
            if v != .no && old.join v != old then slots := slots.insert at_ (old.join v)
        for nxt in c.succsWith returns pc do
          match st.get? nxt with
          | none => st := st.insert nxt out; work := nxt :: work
          | some old =>
            let j := (List.range 11).toArray.map fun r => (old.getD r .no).join (out.getD r .no)
            if j != old then st := st.insert nxt j; work := nxt :: work
    return (st, slots)
  -- Slots learnt in one pass feed the next, until they settle.
  let mut slotMap : Std.HashMap Int FrameVal := {}
  let mut st : Std.HashMap Nat (Array FrameVal) := {}
  for _ in [0:4] do
    let (st', slots') := run slotMap
    st := st'
    if slots'.size == slotMap.size && slots'.toList.all (fun (k, v) => slotMap.get? k == some v) then break
    slotMap := slots'
  let mut res : Std.HashMap Nat (Option (List Int)) := {}
  for pc in pcs do
    if let some (.call _ _) := c.instr? pc then
      let s := st.getD pc entry
      let vs := [1, 2, 3, 4, 5].map fun r => s.getD r .no
      let r : Option (List Int) :=
        if vs.any (· == .maybe) then none
        else some (vs.filterMap fun v => match v with | .off o => some o | _ => none)
      res := res.insert pc r
  return res

/-- Relevance before every instruction of the function at `fn`, to a fixed point, and whether the function changes
    `r10` (then its slots are all kept). -/
partial def Code.relevance (c : Code) (returns : Std.HashSet Nat) (fn : Nat) (calleeArgs : Nat → Rel) :
    Std.HashMap Nat Rel × Bool := Id.run do
  -- The function's instructions and their successors.
  let mut pcs : Array Nat := #[]
  let mut seen : Std.HashSet Nat := {}
  let mut work : List Nat := [fn]
  while true do
    match work with
    | [] => break
    | pc :: rest =>
      work := rest
      if seen.contains pc then continue
      seen := seen.insert pc
      pcs := pcs.push pc
      work := c.succsWith returns pc ++ work
  let modifiesR10 := pcs.any fun pc => match c.instr? pc with
    | some (.alu _ _ d _) => d.val == 10
    | _ => false
  let frameArgs := c.frameArgs returns fn pcs
  let mut before : Std.HashMap Nat Rel := {}
  let mut changed := true
  while changed do
    changed := false
    for pc in pcs.reverse do
      let out := (c.succsWith returns pc).foldl (fun r s => r.union (before.getD s {})) {}
      let fa := if modifiesR10 then none else frameArgs.getD pc none
      let r := { c.relBefore pc out calleeArgs fa with live := c.liveBefore pc out.live }
      if before.get? pc != some r then
        before := before.insert pc r
        changed := true
  return (before, modifiesR10)

/-- The argument registers relevant at a function's entry. -/
def Rel.args (r : Rel) : Rel := { regs := r.regs &&& 0x3e }

/-- Relevance tables for every function. Callees' relevant arguments feed their callers; starting from "every
    argument relevant" and refining for a few rounds stays sound at every step (it only decides what to forget). -/
def Code.allRelevance (c : Code) : Std.HashMap Nat (Std.HashMap Nat Rel × Bool) := Id.run do
  let fns := c.functions
  let returns := c.returning
  let mut entryArgs : Std.HashMap Nat Rel := {}
  let mut tables : Std.HashMap Nat (Std.HashMap Nat Rel × Bool) := {}
  for _ in [0:4] do
    for f in fns do
      tables := tables.insert f (c.relevance returns f fun g => entryArgs.getD g { regs := 0x3e })
    for f in fns do
      entryArgs := entryArgs.insert f (((tables.getD f ({}, false)).1.getD f {}).args)
  return tables

end CuBound
