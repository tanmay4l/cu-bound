import CuBound.Flow
import Std.Data.HashMap

/-!
# Control relevance

Which registers and stack slots can still influence a decision the run makes: a branch, the arguments a callee
decides on, a syscall's arguments, or the value the function returns. A value that cannot is irrelevant to the cost,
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
  deriving BEq, Inhabited

namespace Rel

def hasReg (r : Rel) (i : Nat) : Bool := (r.regs >>> i) % 2 == 1
def addReg (r : Rel) (i : Nat) : Rel := { r with regs := r.regs ||| (1 <<< i) }
def delReg (r : Rel) (i : Nat) : Rel := if r.hasReg i then { r with regs := r.regs ^^^ (1 <<< i) } else r
def addSlot (r : Rel) (o : Int) : Rel := if r.slots.contains o then r else { r with slots := o :: r.slots }
def delSlot (r : Rel) (o : Int) : Rel := { r with slots := r.slots.erase o }
def union (a b : Rel) : Rel :=
  { regs := a.regs ||| b.regs, slots := (a.slots ++ b.slots).eraseDups, allSlots := a.allSlots || b.allSlots }

def hasSlot (r : Rel) (o : Int) : Bool := r.allSlots || r.slots.contains o

/-- Every register. -/
def all : Rel := { regs := 0x7ff, slots := [] }

end Rel

/-- Relevance before the instruction at `pc`, given relevance after it (`out`) and the relevant argument registers
    of the function it calls (if a call). -/
def Code.relBefore (c : Code) (pc : Nat) (out : Rel) (calleeArgs : Nat → Rel) : Rel :=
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
    | .load _ d src off =>
      if out.hasReg d.val then
        let r := (out.delReg d.val).addReg src.val
        if src.val == 10 then r.addSlot (sx16 off).toInt64.toInt else r
      else out
    | .store _ d off src =>
      if d.val == 10 then
        let o := (sx16 off).toInt64.toInt
        if out.hasSlot o then use (out.delSlot o) src else out
      else out
    | .jmp _ _ d src _ => use (out.addReg d.val) src
    | .call _ _ =>
      -- A callee may read this frame through a pointer argument: every slot is relevant before a call.
      let after := { [0, 1, 2, 3, 4, 5].foldl Rel.delReg out with allSlots := true }
      match c.flow pc with
      | .call target _ => after.union (calleeArgs target)
      | _ => [1, 2, 3, 4, 5].foldl Rel.addReg after
    | .callx .. => Rel.all
    | .exit => ({} : Rel).addReg 0
    | .ja _ => out

/-- Relevance before every instruction of the function at `fn`, to a fixed point, and whether the function changes
    `r10` (then its slots are all kept). -/
partial def Code.relevance (c : Code) (fn : Nat) (calleeArgs : Nat → Rel) : Std.HashMap Nat Rel × Bool := Id.run do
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
      work := (c.flow pc).succs ++ work
  let modifiesR10 := pcs.any fun pc => match c.instr? pc with
    | some (.alu _ _ d _) => d.val == 10
    | _ => false
  let mut before : Std.HashMap Nat Rel := {}
  let mut changed := true
  while changed do
    changed := false
    for pc in pcs.reverse do
      let out := (c.flow pc).succs.foldl (fun r s => r.union (before.getD s {})) {}
      let r := c.relBefore pc out calleeArgs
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
  let mut entryArgs : Std.HashMap Nat Rel := {}
  let mut tables : Std.HashMap Nat (Std.HashMap Nat Rel × Bool) := {}
  for _ in [0:4] do
    for f in fns do
      tables := tables.insert f (c.relevance f fun g => entryArgs.getD g { regs := 0x3e })
    for f in fns do
      entryArgs := entryArgs.insert f (((tables.getD f ({}, false)).1.getD f {}).args)
  return tables

end CuBound
