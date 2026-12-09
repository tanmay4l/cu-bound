import CuBound.Flow
import CuBound.Relevance
import Svm.Spec.Runtime.Context
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Abstract execution

Loop counters and loop limits in compiled programs are usually known: constants, arguments a caller computed from
constants, or values a check has bounded (`n ≤ 72`). So the analysis runs each function on an abstract state where a
register holds a known value, a range, an address in the function's own stack frame, a pointer an argument register
brought in, or an unknown value. A branch is explored on both sides only when its condition is not decided, and each
side continues with the range the condition implies. Known values are computed with the model's `aluEval` and
`Cond.eval`, so they are exactly what the VM computes.

Nodes are (program counter, abstract state). Every executed instruction costs one compute unit, a call adds its
callee's worst case for the callee's entry state, and the worst case of a function is the longest path from its entry
to an `exit`. A loop with a known counter or a bounded limit is a path of at most its trip count. A loop whose state
repeats, or which runs past `iterationCap` on one path, is reported rather than guessed.

Soundness of the abstract state: unknown is always a sound description. A function's 8-byte stack slots are tracked
while its frame's address has not escaped. A callee's writes through the pointers it was given are part of its
summary (which argument, which offsets), so the caller forgets exactly those slots; a pointer a callee stores, or mixes
into unknown arithmetic, or hands to an unmodelled syscall, escapes, and the caller then forgets its whole frame.
-/

namespace CuBound

open Svm

/-- The largest 64-bit value. -/
def maxU64 : UInt64 := UInt64.ofNat (2 ^ 64 - 1)

/-- An abstract register value. -/
inductive Val where
  /-- Exactly this value. -/
  | known (v : UInt64)
  /-- A value in `[lo, hi]` (unsigned, `lo < hi`, not the whole range). -/
  | range (lo hi : UInt64)
  /-- The function's frame pointer (`r10` at entry) plus `off`. -/
  | frame (off : Int)
  /-- The pointer argument register `i` held at entry, plus `off`. -/
  | arg (i : Nat) (off : Int)
  /-- Anything. -/
  | unknown
  deriving BEq, Hashable, Repr, Inhabited

namespace Val

/-- The unsigned range a non-pointer value lies in. -/
def bounds : Val → Option (UInt64 × UInt64)
  | .known v => some (v, v)
  | .range lo hi => some (lo, hi)
  | .unknown => some (0, maxU64)
  | _ => none

/-- The value for a range: known when it is one point, unknown when it is everything. -/
def ofBounds (lo hi : UInt64) : Val :=
  if lo == hi then .known lo else if lo == 0 && hi == maxU64 then .unknown else .range lo hi

def isPtr : Val → Bool
  | .frame _ | .arg _ _ => true
  | _ => false

end Val

/-- The abstract machine: registers, known 8-byte frame slots (sorted by offset from the entry frame pointer), and
    whether the frame's address has escaped. -/
structure AState where
  regs : Array Val
  slots : List (Int × Val)
  escaped : Bool
  /-- Known 8-byte values in the caller's memory behind argument pointers: (argument register, offset). Copied from the
      caller's tracked slots at the call; kept up to date by this function's own writes. -/
  argMem : List ((Nat × Int) × Val) := []
  /-- Known equalities between registers from comparisons taken: (a, b, a = b?) with a < b, dropped when either is
      written. Compilers often test the same pair twice; this decides the second test. -/
  facts : List (Nat × Nat × Bool) := []
  deriving BEq, Hashable, Repr, Inhabited

namespace AState

def reg (s : AState) (r : Nat) : Val := s.regs.getD r .unknown

def setReg (s : AState) (r : Nat) (v : Val) : AState :=
  { s with regs := s.regs.set! r v, facts := s.facts.filter fun (a, b, _) => a != r && b != r }

/-- What is known about `a = b`, from an earlier comparison. -/
def fact? (s : AState) (a b : Nat) : Option Bool :=
  let (x, y) := if a < b then (a, b) else (b, a)
  (s.facts.find? fun (p, q, _) => p == x && q == y).map (·.2.2)

/-- Record whether `a = b`. -/
def addFact (s : AState) (a b : Nat) (eq : Bool) : AState :=
  if a == b then s else
  let (x, y) := if a < b then (a, b) else (b, a)
  { s with facts := (x, y, eq) :: s.facts.filter fun (p, q, _) => !(p == x && q == y) }

/-- Forget the frame's slots and mark it escaped. -/
def escape (s : AState) : AState := { s with slots := [], escaped := true }

/-- Track `v` in the 8-byte slot at `off`, keeping slots sorted (one state, one representation). -/
def putSlot (s : AState) (off : Int) (v : Val) : AState :=
  let (lo, hi) := s.slots.partition (·.1 < off)
  { s with slots := lo ++ (off, v) :: hi }

/-- Forget what is known behind argument pointer `i` in `[off, off + n)`. -/
def clobberArg (s : AState) (i : Nat) (off : Int) (n : Nat) : AState :=
  { s with argMem := s.argMem.filter fun ((j, o), _) => j != i || o + 8 ≤ off || off + n ≤ o }

/-- Forget everything known behind argument pointer `i` (it escaped: other code may write there). -/
def forgetArg (s : AState) (i : Nat) : AState := { s with argMem := s.argMem.filter fun ((j, _), _) => j != i }

/-- Record `v` at `(i, off)` behind an argument pointer, keeping entries sorted. -/
def putArg (s : AState) (i : Nat) (off : Int) (v : Val) : AState :=
  let s := s.clobberArg i off 8
  let (lo, hi) := s.argMem.partition fun ((j, o), _) => j < i || (j == i && o < off)
  { s with argMem := lo ++ ((i, off), v) :: hi }

/-- Forget the slots overlapping `[off, off + n)`. -/
def clobber (s : AState) (off : Int) (n : Nat) : AState :=
  { s with slots := s.slots.filter fun (o, _) => o + 8 ≤ off ∨ off + n ≤ o }

end AState

/-- What a run does beyond its cost: syscalls it reaches, writes through argument pointers (argument, offset, size),
    and argument pointers that escape. Joined over paths by union. -/
structure Effects where
  syscalls : List String := []
  writes : List (Nat × Int × Nat) := []
  escapes : List Nat := []
  deriving BEq, Inhabited

def Effects.join (a b : Effects) : Effects :=
  { syscalls := (a.syscalls ++ b.syscalls).eraseDups, writes := (a.writes ++ b.writes).eraseDups,
    escapes := (a.escapes ++ b.escapes).eraseDups }

/-- The value of an operand: a register, or a sign-extended immediate. -/
def operand (s : AState) : Operand → Val
  | .reg r => s.reg r.val
  | .imm i => .known (sx32 i)

/-- Unsigned range arithmetic for the operations whose result range is simple, when nothing wraps; else unknown. -/
def rangeAlu (op : AluOp) (a b : UInt64 × UInt64) : Val :=
  let max64 : Nat := 2 ^ 64 - 1
  let (la, ha, lb, hb) := (a.1.toNat, a.2.toNat, b.1.toNat, b.2.toNat)
  let mk (lo hi : Nat) : Val := if hi ≤ max64 then Val.ofBounds (UInt64.ofNat lo) (UInt64.ofNat hi) else .unknown
  -- Adding a constant at or above 2^63 is subtracting its two's complement (`x + (2^64 - d) = x - d` mod 2^64): exact
  -- when nothing goes below zero. Likewise subtracting one is adding.
  let neg (x : Nat) : Nat := 2 ^ 64 - x
  match op with
  | .add =>
    if lb == hb && lb ≥ 2 ^ 63 then (if la ≥ neg lb then mk (la - neg lb) (ha - neg lb) else .unknown)
    else if la == ha && la ≥ 2 ^ 63 then (if lb ≥ neg la then mk (lb - neg la) (hb - neg la) else .unknown)
    else mk (la + lb) (ha + hb)
  | .sub =>
    if lb == hb && lb ≥ 2 ^ 63 then mk (la + neg lb) (ha + neg lb)
    else if la ≥ hb then mk (la - hb) (ha - lb) else .unknown
  | .mul => mk (la * lb) (ha * hb)
  | .lsh => if lb == hb && lb < 64 then mk (la <<< lb) (ha <<< lb) else .unknown
  | .rsh => if lb == hb && lb < 64 then mk (la >>> lb) (ha >>> lb) else .unknown
  | .and => if lb == hb then mk 0 (min ha hb) else .unknown
  | .mod => if lb == hb && lb > 0 then (if ha < lb then mk la ha else mk 0 (lb - 1)) else .unknown
  | _ => .unknown

/-- The result of an abstract ALU operation: the value (`none`: the VM faults for these known operands), and the
    pointer that becomes untrackable, if any. -/
def alu (v : SbpfVersion) (w : Width) (op : AluOp) (isImm : Bool) (d s : Val) : Option Val × Option Val :=
  let swapped := op == .sub && isImm && v.swapSubRegImmOperands
  match w, op, d, s with
  | _, _, .known a, .known b =>
    match aluEval v w op isImm a b with
    | .ok x => (some (.known x), none)
    | .error _ => (none, none)
  | .w64, .mov, _, x => (some x, none)
  | .w64, .add, .frame o, .known b => (some (.frame (o + b.toInt64.toInt)), none)
  | .w64, .add, .arg i o, .known b => (some (.arg i (o + b.toInt64.toInt)), none)
  | .w64, .sub, .frame o, .known b =>
    if swapped then (some .unknown, some d) else (some (.frame (o - b.toInt64.toInt)), none)
  | .w64, .sub, .arg i o, .known b =>
    if swapped then (some .unknown, some d) else (some (.arg i (o - b.toInt64.toInt)), none)
  | _, _, p, _ =>
    if p.isPtr then (some .unknown, some p) else
    if s.isPtr then (some .unknown, some s) else
    match w, d.bounds, s.bounds with
    | .w64, some a, some b => (some (if swapped then .unknown else rangeAlu op a b), none)
    | _, _, _ => (some .unknown, none)

/-- Refine the destination of a comparison on each side: `some (taken, fallthrough)`, a side `none` when it cannot
    happen, or `none` when no refinement applies. Signed and 32-bit comparisons are refined only when both ranges lie
    where they agree with the unsigned 64-bit order. -/
def refine (w : Width) (c : Cond) (d s : Val) : Option (Option Val × Option Val) := do
  let (ld, hd) ← d.bounds
  let (ls, hs) ← s.bounds
  let fits (lim : UInt64) := hd ≤ lim && hs ≤ lim
  let (signedLim, unsignedLim) : UInt64 × UInt64 :=
    match w with
    | .w64 => (0x7fffffffffffffff, maxU64)
    | .w32 => (0x7fffffff, 0xffffffff)
  let c ← match c with
    | .eq | .ne | .gt | .ge | .lt | .le => if fits unsignedLim then some c else none
    | .sgt => if fits signedLim then some .gt else none
    | .sge => if fits signedLim then some .ge else none
    | .slt => if fits signedLim then some .lt else none
    | .sle => if fits signedLim then some .le else none
    | .set => none
  let side (lo hi : UInt64) : Option Val := if lo ≤ hi then some (Val.ofBounds lo hi) else none
  match c with
  | .ge => some (side (max ld ls) hd, if hs == 0 then none else side ld (min hd (hs - 1)))
  | .gt => some (if ls == maxU64 then none else side (max ld (ls + 1)) hd, side ld (min hd hs))
  | .lt => some (if hs == 0 then none else side ld (min hd (hs - 1)), side (max ld ls) hd)
  | .le => some (side ld (min hd hs), if ls == maxU64 then none else side (max ld (ls + 1)) hd)
  | .eq | .ne =>
    if ls != hs then none else
    let eqSide := if ld ≤ ls && ls ≤ hd then some (Val.known ls) else none
    let neSide := if ld == ls && hd == ls then none
      else if ld == ls then side (ld + 1) hd else if hd == ls then side ld (hd - 1) else some d
    some (if c == .eq then (eqSide, neSide) else (neSide, eqSide))
  | _ => none

/-- What a modelled syscall writes: (pointer register, size in bytes as a constant or as the upper bound of a
    register). `none`: not modelled, so pointers handed to it escape. -/
def syscallWrites : String → Option (List (Nat × (Nat ⊕ Nat)))
  | "sol_memcpy_" | "sol_memmove_" | "sol_memset_" => some [(1, .inr 3)]
  | "sol_memcmp_" => some [(4, .inl 4)]
  | "sol_sha256" | "sol_keccak256" => some [(3, .inl 32)]
  | "sol_sha512" => some [(3, .inl 64)]
  | "sol_get_clock_sysvar" => some [(1, .inl 40)]
  | "sol_get_rent_sysvar" => some [(1, .inl 24)]
  | "sol_log_" | "sol_log_64_" | "sol_log_compute_units_" | "sol_log_pubkey" | "sol_log_data"
  | "sol_invoke_signed_c" | "sol_invoke_signed_rust" | "sol_set_return_data" | "abort" | "sol_panic_" => some []
  | _ => none

/-- What happens after one instruction, abstractly. -/
inductive Step where
  /-- Continue at each of these (program counter, state), with this instruction's effects. -/
  | next (succs : List (Nat × AState)) (eff : Effects)
  /-- An internal call: callee, caller state at the call, continuation. -/
  | call (callee : Nat) (at_ : AState) (ret : Nat)
  /-- A syscall, named, from state `at_`, continuing at `ret`. -/
  | syscall (name : String) (at_ : AState) (ret : Nat)
  /-- The function returns `r0`. -/
  | exit (r0 : Val)
  /-- The run faults here and ends. -/
  | fault
  /-- An indirect call: not analysable. -/
  | indirect

/-- A store of `value` through `ptr + off`: the new state and its effects. -/
def storeEffect (s : AState) (ptr : Val) (off : Int) (sz : MemSz) (value : Val) : AState × Effects :=
  -- Storing a pointer anywhere but our own tracked slots lets it escape.
  let leak (s : AState) (e : Effects) : AState × Effects :=
    match value with
    | .frame _ => (s.escape, e)
    | .arg i _ => (s.forgetArg i, { e with escapes := (i :: e.escapes).eraseDups })
    | _ => (s, e)
  match ptr with
  | .frame o =>
    let at_ := o + off
    let s1 := s.clobber at_ sz.bytes
    if s1.escaped then leak s1 {}
    else if sz == .q then (s1.putSlot at_ value, {})
    else leak s1 {}
  | .arg i o =>
    let at_ := o + off
    let s1 := if sz == .q then s.putArg i at_ value else s.clobberArg i at_ sz.bytes
    leak s1 { writes := [(i, at_, sz.bytes)] }
  | .known _ | .range _ _ => leak s {}
  | .unknown => leak (if s.escaped then s.escape else s) {}

/-- One abstract step at `pc`. -/
def Code.step (c : Code) (pc : Nat) (s : AState) : Step :=
  match c.instr? pc with
  | none => .fault
  | some i =>
    match i with
    | .alu w op d src =>
      match alu c.version w op src.isImm (s.reg d.val) (operand s src) with
      | (none, _) => .fault
      | (some v, lost) =>
        let (s', eff) : AState × Effects := match lost with
          | some (.frame _) => (s.escape, {})
          | some (.arg j _) => (s.forgetArg j, { escapes := [j] })
          | _ => (s, {})
        .next [(pc + 1, s'.setReg d.val v)] eff
    | .neg w d =>
      match s.reg d.val with
      | .known a => .next [(pc + 1, s.setReg d.val (.known (negEval w a)))] {}
      | .frame _ => .next [(pc + 1, s.escape.setReg d.val .unknown)] {}
      | .arg j _ => .next [(pc + 1, s.setReg d.val .unknown)] { escapes := [j] }
      | _ => .next [(pc + 1, s.setReg d.val .unknown)] {}
    | .pqr w op d src =>
      match s.reg d.val, operand s src with
      | .known a, .known b =>
        let bz := match src with | .imm i => zx32 i | .reg _ => b
        match pqrEval w op a b bz with
        | .ok x => .next [(pc + 1, s.setReg d.val (.known x))] {}
        | .error _ => .fault
      | _, _ => .next [(pc + 1, s.setReg d.val .unknown)] {}
    | .hor64 d imm =>
      let v := match s.reg d.val with | .known a => .known (a ||| (zx32 imm <<< 32)) | _ => .unknown
      .next [(pc + 1, s.setReg d.val v)] {}
    | .lddw d lo =>
      match c.text[pc + 1]? with
      | none => .fault
      | some w2 => .next [(pc + 2, s.setReg d.val (.known (zx32 lo ||| (zx32 (RawInstr.ofWord w2).imm <<< 32))))] {}
    | .endian big d bits =>
      match s.reg d.val with
      | .known a =>
        match endianEval big bits a with
        | .ok x => .next [(pc + 1, s.setReg d.val (.known x))] {}
        | .error _ => .fault
      | _ => .next [(pc + 1, s.setReg d.val .unknown)] {}
    | .load sz d src off =>
      let v : Val :=
        match s.reg src.val, sz with
        | .frame o, .q => if s.escaped then .unknown else (s.slots.lookup (o + (sx16 off).toInt64.toInt)).getD .unknown
        | .arg i o, .q => (s.argMem.lookup (i, o + (sx16 off).toInt64.toInt)).getD .unknown
        -- The one input assumption: the input region starts with the instruction's account count, which the
        -- runtime keeps at most `maxInstrAccounts` (`Svm/Spec/Runtime/Serialize.lean`).
        | .known a, .q => if a + sx16 off == inputRegionStart then Val.ofBounds 0 (UInt64.ofNat c.maxAccounts) else .unknown
        | _, _ => .unknown
      .next [(pc + 1, s.setReg d.val v)] {}
    | .store sz d off src =>
      let (s', eff) := storeEffect s (s.reg d.val) (sx16 off).toInt64.toInt sz (operand s src)
      .next [(pc + 1, s')] eff
    | .ja off => .next [(jumpTarget pc off, s)] {}
    | .jmp w cnd d src off =>
      let taken := jumpTarget pc off
      match s.reg d.val, operand s src with
      | .known a, .known b =>
        let t := match w with
          | .w64 => cnd.eval a b
          | .w32 => cnd.eval32 a.toUInt32 b.toUInt32
        .next [(if t then taken else pc + 1, s)] {}
      | dv, sv =>
        -- Equality between two registers already decided by an earlier comparison.
        let decided : Option Bool := match w, cnd, src with
          | .w64, .eq, .reg r => s.fact? d.val r.val
          | .w64, .ne, .reg r => (s.fact? d.val r.val).map (!·)
          | _, _, _ => none
        match decided with
        | some t => .next [(if t then taken else pc + 1, s)] {}
        | none =>
        let note (st : AState) (eq : Bool) : AState := match w, cnd, src with
          | .w64, .eq, .reg r => st.addFact d.val r.val eq
          | .w64, .ne, .reg r => st.addFact d.val r.val (!eq)
          | _, _, _ => st
        match refine w cnd dv sv with
        | some (t, f) =>
          let opts : List (Nat × AState) :=
            (match t with | some v => [(taken, note (s.setReg d.val v) true)] | none => []) ++
            (match f with | some v => [(pc + 1, note (s.setReg d.val v) false)] | none => [])
          .next opts {}
        | none => .next [(taken, note s true), (pc + 1, note s false)] {}
    | .call _ _ =>
      match c.flow pc with
      | .call target ret => .call target s ret
      | .syscall key ret => .syscall ((syscallName? key).getD s!"syscall {key}") s ret
      | _ => .fault
    | .callx .. => .indirect
    | .exit => .exit (s.reg 0)

/-- How far past a pointer argument a callee is shown the caller's known values. -/
def argWindow : Int := 256

/-- A callee's entry state: argument registers `r1`-`r5` as passed, pointers among them as `arg i 0`, its own frame
    pointer, and unknown elsewhere. -/
def calleeEntry (s : AState) : AState :=
  let arg (i : Nat) : Val := if (s.reg i).isPtr then .arg i 0 else s.reg i
  -- What the caller knows behind each pointer argument, within `argWindow` bytes of it (never pointers into the
  -- caller's frame: the callee sees those as unknown).
  let known : List ((Nat × Int) × Val) := [1, 2, 3, 4, 5].flatMap fun j =>
    match s.reg j with
    | .frame fo =>
      if s.escaped then [] else
      s.slots.filterMap fun (o, v) =>
        if fo ≤ o && o < fo + argWindow && !v.isPtr then some ((j, o - fo), v) else none
    | .arg i ao =>
      s.argMem.filterMap fun ((k, o), v) =>
        if k == i && ao ≤ o && o < ao + argWindow && !v.isPtr then some ((j, o - ao), v) else none
    | _ => []
  { regs := #[.unknown, arg 1, arg 2, arg 3, arg 4, arg 5, .unknown, .unknown, .unknown, .unknown, .frame 0],
    slots := [], escaped := false, argMem := known }

/-- Apply writes and escapes through the pointers in the caller's argument registers: the caller's new state, and
    the part that is the caller's own effect (writes through its own argument pointers). -/
def applyWrites (s : AState) (writes : List (Nat × Int × Nat)) (escapes : List Nat) : AState × Effects := Id.run do
  let mut st := s
  let mut eff : Effects := {}
  for (j, o, n) in writes do
    match s.reg j with
    | .frame fo => st := st.clobber (fo + o) n
    | .arg i ao =>
      st := st.clobberArg i (ao + o) n
      eff := eff.join { writes := [(i, ao + o, n)] }
    | _ => pure ()
  for j in escapes do
    match s.reg j with
    | .frame _ => st := st.escape
    | .arg i _ =>
      st := st.forgetArg i
      eff := eff.join { escapes := [i] }
    | _ => pure ()
  return (st, eff)

/-- A function's worst case from one entry state. -/
structure Summary where
  cu : Nat
  r0 : Val
  eff : Effects
  deriving Inhabited

/-- Why a worst case is not known. -/
inductive Failure where
  | loop (pc : Nat)
  | recursion (fn : Nat)
  | indirect (pc : Nat)
  | budget
  deriving Repr, Inhabited

/-- Analysis state: summaries by (function, entry state), functions being analysed, nodes visited. -/
structure Memo where
  summaries : Std.HashMap (Nat × AState) Summary := {}
  active : Std.HashSet (Nat × AState) := {}
  nodes : Nat := 0
  /-- Nodes visited per function, and distinct entry states summarised per function (for reporting). -/
  perFn : Std.HashMap Nat (Nat × Nat) := {}
  /-- The worst path of the entry function, as program counters (when asked for). -/
  trace : Array Nat := #[]
  wantTrace : Bool := false
  /-- Control relevance per function: per pc, and whether all slots are kept. -/
  rels : Std.HashMap Nat (Std.HashMap Nat Rel × Bool) := {}

/-- The most nodes the analysis visits before giving up. -/
def nodeBudget : Nat := 20_000_000

/-- The most times one program counter may appear on the current path of one function. -/
def iterationCap : Nat := 65_536

def joinVal (a b : Val) : Val := if a == b then a else .unknown

/-- A node's result: worst remaining cost, returned value (joined), effects (joined). -/
abbrev Res := Nat × Val × Effects

def Res.join (a b : Res) : Res := (max a.1 b.1, joinVal a.2.1 b.2.1, a.2.2.join b.2.2)

abbrev M := ExceptT Failure (StateM Memo)

/-- The sizes a syscall writes, resolved against the registers at the call: bounded writes, and the pointer
    registers whose size has no usable bound (they escape). -/
def syscallResolve (st : AState) (ws : List (Nat × (Nat ⊕ Nat))) : List (Nat × Int × Nat) × List Nat :=
  ws.foldl (fun (acc : List (Nat × Int × Nat) × List Nat) (r, size) =>
    match size with
    | .inl n => ((r, 0, n) :: acc.1, acc.2)
    | .inr k =>
      match (st.reg k).bounds with
      | some (_, hi) => if hi.toNat ≤ 1 <<< 32 then ((r, 0, hi.toNat) :: acc.1, acc.2) else (acc.1, r :: acc.2)
      | none => (acc.1, r :: acc.2)) ([], [])

/-- Forget what cannot influence a decision from `pc` on (`Relevance`): non-pointer registers that are not relevant
    become unknown, and stack slots that are not relevant and hold no pointer are dropped. Pointers are kept: a store
    through a forgotten pointer could not be tracked. -/
def forget (rels : Std.HashMap Nat (Std.HashMap Nat Rel × Bool)) (fn pc : Nat) (s : AState) : AState :=
  match rels.get? fn with
  | none => s
  | some (table, allSlots) =>
    let r := table.getD pc Rel.all
    let regs := (List.range 11).toArray.map fun i =>
      let v := s.reg i
      if i == 10 || v.isPtr || r.hasReg i then v else .unknown
    let slots := if allSlots then s.slots else s.slots.filter fun (o, v) => v.isPtr || r.hasSlot o
    { s with regs, slots }

/-- Widening: ranges become unknown (known values, pointers and the frame are kept). Applied where states pile up, so
    values that vary without bound (a read position advanced by data) stop multiplying states. Sound: unknown contains
    every range. -/
def widen (s : AState) : AState :=
  let w (v : Val) : Val := match v with | .range _ _ => .unknown | v => v
  { s with regs := s.regs.map w, slots := s.slots.map (fun (o, v) => (o, w v)),
           argMem := s.argMem.map fun (k, v) => (k, w v) }

/-- States one program counter may take, in one function summary, before its new states are widened. -/
def widenAfter : Nat := 4096

/-- Entry states one function may be summarised from before new entry states are widened. -/
def widenEntriesAfter : Nat := 256

def bumpNodes (p : Nat × Nat) : Nat × Nat := (p.1 + 1, p.2)
def bumpEntries (p : Nat × Nat) : Nat × Nat := (p.1, p.2 + 1)

/-- The worst case of the function at `fn` from `entry`: longest path over (pc, state) nodes, depth first with an
    explicit stack and a table of finished nodes. -/
partial def Code.summarise (c : Code) (fn : Nat) (entry : AState) : M Summary := do
  let rels := (← get).rels
  let entry := forget rels fn fn entry
  let entry := if ((← get).perFn.getD fn (0, 0)).2 ≥ widenEntriesAfter then widen entry else entry
  if let some sm := (← get).summaries.get? (fn, entry) then return sm
  if (← get).active.contains (fn, entry) then throw (.recursion fn)
  modify fun m => { m with active := m.active.insert (fn, entry) }
  modify fun m => { m with perFn := m.perFn.insert fn (bumpEntries (m.perFn.getD fn (0, 0))) }
  -- Expand a node: its own cost, its successors, its own effects, and its result if it ends a path.
  let expand : Nat × AState → M (Nat × List (Nat × AState) × Effects × Option Res) := fun (pc, s) => do
    modify fun m => { m with nodes := m.nodes + 1 }
    modify fun m => { m with perFn := m.perFn.insert fn (bumpNodes (m.perFn.getD fn (0, 0))) }
    if (← get).nodes > nodeBudget then throw .budget
    match c.step pc s with
    | .next succs eff => pure (1, succs.map (fun (p, st) => (p, forget rels fn p st)), eff, none)
    | .call callee st ret =>
      let sm ← c.summarise callee (calleeEntry st)
      let (after, eff) := applyWrites st sm.eff.writes sm.eff.escapes
      let after := [1, 2, 3, 4, 5].foldl (fun a r => a.setReg r .unknown) after
      let r0 := if sm.r0.isPtr then .unknown else sm.r0
      pure (1 + sm.cu, [(ret, forget rels fn ret (after.setReg 0 r0))], eff.join { syscalls := sm.eff.syscalls }, none)
    | .syscall name st ret =>
      let (after, eff) :=
        match syscallWrites name with
        | some ws => let (w, e) := syscallResolve st ws; applyWrites st w e
        | none => applyWrites st [] ([1, 2, 3, 4, 5].filter fun r => (st.reg r).isPtr)
      let after := [0, 1, 2, 3, 4, 5].foldl (fun a r => a.setReg r .unknown) after
      pure (1, [(ret, forget rels fn ret after)], eff.join { syscalls := [name] }, none)
    | .exit r0 => pure (1, [], {}, some (0, r0, {}))
    | .fault => pure (1, [], {}, some (0, .unknown, {}))
    | .indirect => throw (.indirect pc)
  let mut done : Std.HashMap (Nat × AState) Res := {}
  -- The successor each finished node's worst case goes through (for the trace).
  let mut via : Std.HashMap (Nat × AState) (Nat × AState) := {}
  let mut onStack : Std.HashSet (Nat × AState) := {}
  let mut pcCount : Std.HashMap Nat Nat := {}
  let mut pcStates : Std.HashMap Nat Nat := {}
  -- Frames: node, own cost, own effects, successors left, best result over finished successors.
  let mut stack : Array ((Nat × AState) × Nat × Effects × List (Nat × AState) × Option Res) := #[]
  let mut root : Option Res := none
  let start := (fn, entry)
  let (own, succs, eff, ends) ← expand start
  stack := stack.push (start, own, eff, succs, ends)
  onStack := onStack.insert start
  pcCount := pcCount.insert fn 1
  while h : stack.size > 0 do
    let (node, own, eff, succs, best) := stack[stack.size - 1]
    match succs with
    | [] =>
      stack := stack.pop
      onStack := onStack.erase node
      pcCount := pcCount.insert node.1 (pcCount.getD node.1 1 - 1)
      let (rest, r0, e) := best.getD (0, .unknown, {})
      let result : Res := (own + rest, r0, eff.join e)
      done := done.insert node result
      if stack.size > 0 then
        let (pn, po, pe, ps, pb) := stack[stack.size - 1]!
        if pb.all (fun b => result.1 > b.1) then via := via.insert pn node
        stack := stack.set! (stack.size - 1) (pn, po, pe, ps, some (match pb with | none => result | some b => b.join result))
      else root := some result
    | nxt :: rest =>
      stack := stack.set! (stack.size - 1) (node, own, eff, rest, best)
      if let some r := done.get? nxt then
        if best.all (fun b => r.1 > b.1) then via := via.insert node nxt
        stack := stack.set! (stack.size - 1) (node, own, eff, rest, some (match best with | none => r | some b => b.join r))
      else if onStack.contains nxt then
        throw (.loop nxt.1)
      else if pcStates.getD nxt.1 0 ≥ widenAfter && widen nxt.2 != nxt.2 then
        -- Too many states here: continue from the widened state instead (it may already be finished).
        let wide := (nxt.1, widen nxt.2)
        stack := stack.set! (stack.size - 1) (node, own, eff, wide :: rest, best)
      else
        let k := pcCount.getD nxt.1 0
        if k ≥ iterationCap then throw (.loop nxt.1)
        pcStates := pcStates.insert nxt.1 (pcStates.getD nxt.1 0 + 1)
        let (o, ss, e, ends) ← expand nxt
        stack := stack.push (nxt, o, e, ss, ends)
        onStack := onStack.insert nxt
        pcCount := pcCount.insert nxt.1 (k + 1)
  if (← get).wantTrace && (← get).trace.isEmpty then
    let mut path : Array Nat := #[]
    let mut cur := some start
    while path.size < 100_000 do
      match cur with
      | none => break
      | some n => path := path.push n.1; cur := via.get? n
    modify fun m => { m with trace := path }
  let (cu, r0, eff) := root.getD (0, .unknown, {})
  let sm : Summary := { cu, r0, eff }
  modify fun m => { m with summaries := m.summaries.insert (fn, entry) sm, active := m.active.erase (fn, entry) }
  return sm

/-- The program's entry state, as the VM sets it up (`Program.initState`): `r1` the start of the input region, `r2`
    a parameter, `r10` the stack, every other register zero. -/
def programEntry : AState :=
  { regs := #[.known 0, .known inputRegionStart, .unknown, .known 0, .known 0, .known 0, .known 0, .known 0, .known 0,
              .known 0, .frame 0],
    slots := [], escaped := false }

/-- The worst case of a whole program run from its entry point, the nodes explored, and per function the nodes
    visited and entry states summarised. -/
def Code.bound (c : Code) (trace := false) : Except Failure Summary × Nat × List (Nat × Nat × Nat) × Array Nat :=
  let (r, m) := (c.summarise c.entry programEntry).run.run { rels := c.allRelevance, wantTrace := trace }
  (r, m.nodes, m.perFn.toList.map (fun (f, n, k) => (f, n, k)), m.trace)

end CuBound
