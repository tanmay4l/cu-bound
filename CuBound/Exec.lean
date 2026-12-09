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

Soundness of the abstract state: unknown is always a sound description. Memory is tracked per region: the function's
own frame, and each caller region it can reach (named once, however many pointers lead there, so no region has two
copies). A pointer is a region plus an offset, or a region at an offset not known (array indexing); a store at an
unknown offset forgets the region's contents. Address arithmetic is assumed to stay in the region it starts in. A
callee's summary says what it writes in each region it was given (where, definite values, pointers stored), so the
caller forgets or learns exactly that. A pointer stored where it is not tracked, mixed into other arithmetic, or handed
to an unmodelled syscall makes its region escape: nothing is learnt there again, and any store through an unknown
pointer, here or in a callee, may have written it.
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
  /-- One of `lo, lo + k, lo + 2k, ..., hi` (`k ≥ 2`, `lo < hi`, `hi - lo` a multiple of `k`): an offset or count
      stepped by an element size. -/
  | steps (lo hi k : UInt64)
  /-- The function's frame pointer (`r10` at entry) plus `off`. -/
  | frame (off : Int)
  /-- The pointer argument register `i` held at entry, plus `off`. -/
  | arg (i : Nat) (off : Int)
  /-- A pointer somewhere in a memory region, at an offset not known: the frame (`none`) or argument region `i`
      (`some i`). Address arithmetic is assumed to stay in the region it starts in. -/
  | within (r : Option Nat)
  /-- Anything. -/
  | unknown
  deriving BEq, Hashable, Repr, Inhabited

namespace Val

/-- The unsigned range a non-pointer value lies in. -/
def bounds : Val → Option (UInt64 × UInt64)
  | .known v => some (v, v)
  | .range lo hi => some (lo, hi)
  | .steps lo hi _ => some (lo, hi)
  | .unknown => some (0, maxU64)
  | _ => none

/-- The value for a range: known when it is one point, unknown when it is everything. -/
def ofBounds (lo hi : UInt64) : Val :=
  if lo == hi then .known lo else if lo == 0 && hi == maxU64 then .unknown else .range lo hi

/-- A non-pointer value as `(lo, hi, k)`: every value it may hold is `lo + i·k` up to `hi` (`k = 0`: just `lo`). -/
def lattice : Val → Option (Nat × Nat × Nat)
  | .known v => some (v.toNat, v.toNat, 0)
  | .range lo hi => some (lo.toNat, hi.toNat, 1)
  | .steps lo hi k => some (lo.toNat, hi.toNat, k.toNat)
  | .unknown => some (0, 2 ^ 64 - 1, 1)
  | _ => none

/-- The value for `lo, lo + k, ...` up to `hi` (`hi` rounded down onto the lattice); unknown past 64 bits. -/
def ofLattice (lo hi k : Nat) : Val :=
  if hi ≥ 2 ^ 64 || lo > hi then .unknown
  else if k ≤ 1 then ofBounds (UInt64.ofNat lo) (UInt64.ofNat hi)
  else
    let hi' := lo + (hi - lo) / k * k
    if hi' == lo then .known (UInt64.ofNat lo) else .steps (UInt64.ofNat lo) (UInt64.ofNat hi') (UInt64.ofNat k)

/-- The part of a value's lattice within `[lo, hi]`, or `none` when it is empty. -/
def clamp (v : Val) (lo hi : Nat) : Option Val := do
  let (b, top, k) ← v.lattice
  let lo := max lo b
  let hi := min hi top
  if lo > hi then none else
  if k == 0 then (if lo ≤ b && b ≤ hi then some v else none) else
  let up := b + (lo - b + k - 1) / k * k
  let down := b + (hi - b) / k * k
  if up > down then none else some (ofLattice up down k)

def isPtr : Val → Bool
  | .frame _ | .arg _ _ | .within _ => true
  | _ => false

/-- A pointer's memory region (the frame: `none`; argument region `i`: `some i`) and its offset there, if known. -/
def region : Val → Option (Option Nat × Option Int)
  | .frame o => some (none, some o)
  | .arg i o => some (some i, some o)
  | .within r => some (r, none)
  | _ => none

/-- A pointer somewhere in the same region as `v` (anything else is unchanged). -/
def blur (v : Val) : Val :=
  match v.region with
  | some (r, _) => .within r
  | none => v

/-- A pointer moved by `d` bytes (anything else is unchanged). -/
def shift (v : Val) (d : Int) : Val :=
  match v with
  | .frame o => .frame (o + d)
  | .arg i o => .arg i (o + d)
  | v => v

/-- A pointer moved by an amount not known: somewhere in its region. -/
def shiftAny (v : Val) : Val := v.blur

end Val

/-- A location holding a value: a register, or an 8-byte stack slot (offset from the entry frame pointer). -/
inductive Loc where
  | reg (n : Nat)
  | slot (o : Int)
  deriving BEq, Hashable, Repr, Inhabited

/-- An order on locations, to keep equality classes in one canonical form. -/
def Loc.lt : Loc → Loc → Bool
  | .reg a, .reg b => a < b
  | .reg _, .slot _ => true
  | .slot _, .reg _ => false
  | .slot a, .slot b => a < b

/-- A 64-bit operation by a constant that a derived register went through (`AState.derived`). -/
inductive DOp where
  | add | sub | mul | div | lsh | rsh
  deriving BEq, Hashable, Repr, Inhabited

def DOp.of? : AluOp → Option DOp
  | .add => some .add | .sub => some .sub | .mul => some .mul | .div => some .div | .lsh => some .lsh
  | .rsh => some .rsh | _ => none

def DOp.alu : DOp → AluOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .lsh => .lsh | .rsh => .rsh

/-- The longest chain of operations kept in a derivation (a counter changed in a loop would grow it forever). -/
def derivedMax : Nat := 3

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
  /-- Copies: classes of locations known to hold the same value now (each class at least two, sorted). A check that
      narrows one location narrows its whole class. A write to a location takes it out of its class. -/
  eqs : List (List Loc) := []
  /-- The frame may hold untracked pointers into itself (a callee stored one there). Then a store through an unknown
      pointer may write the frame, so it forgets the frame's slots. -/
  selfPtrs : Bool := false
  /-- Argument regions whose address escaped (it is stored where it is not tracked): code may write them through
      pointers not known, so nothing is learnt there any more. The frame's counterpart is `escaped`. -/
  lost : List Nat := []
  /-- Derivations: register `d` holds `x` (another register) put through 64-bit operations by constants, in order
      (`mov d, x; sub d, 48; div d, 48`). Dropped when either register is written. A check that narrows `x` narrows
      `d` too (`AState.rederive`). -/
  derived : List (Nat × Nat × List (DOp × Bool × UInt64)) := []
  deriving BEq, Hashable, Repr, Inhabited

namespace AState

def reg (s : AState) (r : Nat) : Val := s.regs.getD r .unknown

/-- Take `l` out of its class (it is being overwritten). -/
def dropLoc (s : AState) (l : Loc) : AState :=
  { s with eqs := (s.eqs.map (·.erase l)).filter (·.length ≥ 2) }

/-- The locations known to hold the same value as `l` (itself included). -/
def classOf (s : AState) (l : Loc) : List Loc := (s.eqs.find? (·.contains l)).getD [l]

/-- Record that `dst` now holds the same value as `src` (`dst` already taken out of its class). -/
def link (s : AState) (dst src : Loc) : AState :=
  if dst == src then s else
  let sortL (xs : List Loc) : List Loc := xs.mergeSort fun a b => Loc.lt a b || a == b
  let (withSrc, others) := s.eqs.partition (·.contains src)
  let cls := sortL (dst :: (withSrc.headD [src]))
  let all := (cls :: others).mergeSort fun a b => Loc.lt a.head! b.head! || a.head! == b.head!
  { s with eqs := all }

def setReg (s : AState) (r : Nat) (v : Val) : AState :=
  let s := s.dropLoc (.reg r)
  { s with regs := s.regs.set! r v, facts := s.facts.filter (fun (a, b, _) => a != r && b != r),
           derived := s.derived.filter fun (d, x, _) => d != r && x != r }

/-- Record that `d` holds `x` put through `ops` (both registers already written as they are now). -/
def derive (s : AState) (d x : Nat) (ops : List (DOp × Bool × UInt64)) : AState :=
  if d == x || ops.length > derivedMax then s else
  { s with derived := ((d, x, ops) :: s.derived.filter (·.1 != d)).mergeSort fun a b => a.1 ≤ b.1 }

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
def escape (s : AState) : AState :=
  { s with slots := [], escaped := true,
           eqs := (s.eqs.map (·.filter fun | .reg _ => true | .slot _ => false)).filter (·.length ≥ 2) }

/-- Track `v` in the 8-byte slot at `off`, keeping slots sorted (one state, one representation). -/
def putSlot (s : AState) (off : Int) (v : Val) : AState :=
  -- An unknown value is no knowledge: no entry (one state, one representation).
  if v == .unknown then { s with slots := s.slots.filter (·.1 != off) } else
  let (lo, hi) := (s.slots.filter (·.1 != off)).partition (·.1 < off)
  { s with slots := lo ++ (off, v) :: hi }

/-- Forget what is known behind argument pointer `i` in `[off, off + n)`. -/
def clobberArg (s : AState) (i : Nat) (off : Int) (n : Nat) : AState :=
  { s with argMem := s.argMem.filter fun ((j, o), _) => j != i || o + 8 ≤ off || off + n ≤ o }

/-- Forget everything known behind argument pointer `i` (it escaped: other code may write there). -/
def forgetArg (s : AState) (i : Nat) : AState := { s with argMem := s.argMem.filter fun ((j, _), _) => j != i }

/-- Argument region `i` escaped: forget it, for good. -/
def loseArg (s : AState) (i : Nat) : AState :=
  let s := s.forgetArg i
  if s.lost.contains i then s else { s with lost := (i :: s.lost).mergeSort (· ≤ ·) }

/-- Record `v` at `(i, off)` behind an argument pointer, keeping entries sorted. -/
def putArg (s : AState) (i : Nat) (off : Int) (v : Val) : AState :=
  let s := s.clobberArg i off 8
  -- An unknown value is no knowledge: no entry (one state, one representation). Nothing is learnt in a lost region.
  if v == .unknown || s.lost.contains i then s else
  let (lo, hi) := s.argMem.partition fun ((j, o), _) => j < i || (j == i && o < off)
  { s with argMem := lo ++ ((i, off), v) :: hi }

/-- Forget the slots overlapping `[off, off + n)`. -/
def clobber (s : AState) (off : Int) (n : Nat) : AState :=
  let keep (o : Int) : Bool := o + 8 ≤ off ∨ off + n ≤ o
  { s with slots := s.slots.filter (fun (o, _) => keep o),
           eqs := (s.eqs.map (·.filter fun | .slot o => keep o | .reg _ => true)).filter (·.length ≥ 2) }

/-- Forget every slot (a write at an offset not known), without giving up tracking the frame. -/
def clobberAll (s : AState) : AState :=
  { s with slots := [], eqs := (s.eqs.map (·.filter fun | .reg _ => true | .slot _ => false)).filter (·.length ≥ 2) }

/-- The pointers stored in a region's known memory. -/
def storedPtrs (s : AState) : Option Nat → List Val
  | none => if s.escaped then [] else (s.slots.map (·.2)).filter (·.isPtr)
  | some i => (s.argMem.filterMap fun ((j, _), v) => if j == i && v.isPtr then some v else none)

/-- Narrow the value of `l` and of every location holding the same value (a check on one copy holds for all). -/
def narrow (s : AState) (l : Loc) (v : Val) : AState :=
  (s.classOf l).foldl (fun st loc =>
    match loc with
    | .reg r => { st with regs := st.regs.set! r v }
    | .slot o => if st.slots.any (·.1 == o) then { st with slots := st.slots.map fun (p, w) => if p == o then (p, v) else (p, w) }
                 else if st.escaped then st else st.putSlot o v) s

end AState

/-- What a run does beyond its cost: syscalls it reaches, writes through argument pointers (argument, offset, size),
    and argument pointers that escape. Joined over paths by union. -/
structure Effects where
  syscalls : List String := []
  writes : List (Nat × Int × Nat) := []
  escapes : List Nat := []
  /-- Pointers into argument regions stored behind argument pointers, on some path: (target argument, offset,
      the pointer stored). -/
  ptrStores : List (Nat × Int × Val) := []
  /-- 8-byte values written behind argument pointers on every path, last write kept: ((argument, offset), value). -/
  mustVals : List ((Nat × Int) × Val) := []
  /-- Argument regions written at offsets not known: everything known there is gone. -/
  clobbers : List Nat := []
  /-- Where escapes happened (diagnosis only). -/
  escapePcs : List Nat := []
  /-- Syscalls reached whose charge has no bound from this program alone: a CPI (the callee's cost), or an argument
      without a usable bound. -/
  unbounded : List String := []
  deriving BEq, Inhabited

/-- Effects of one part of a run plus another, with no order between their writes (unions; no definite values). -/
def Effects.join (a b : Effects) : Effects :=
  { syscalls := (a.syscalls ++ b.syscalls).eraseDups, writes := (a.writes ++ b.writes).eraseDups,
    escapes := (a.escapes ++ b.escapes).eraseDups, ptrStores := (a.ptrStores ++ b.ptrStores).eraseDups,
    clobbers := (a.clobbers ++ b.clobbers).eraseDups,
    escapePcs := (a.escapePcs ++ b.escapePcs).eraseDups.take 8,
    unbounded := (a.unbounded ++ b.unbounded).eraseDups,
    mustVals := (a.mustVals ++ b.mustVals).filter fun (k, _) =>
      !((a.mustVals.any (·.1 == k)) && (b.mustVals.any (·.1 == k))) }

/-- A range containing both values (unknown for pointers). -/
def joinRange (a b : Val) : Val :=
  if a == b then a else
  match a.lattice, b.lattice with
  | some (l1, h1, k1), some (l2, h2, k2) =>
    -- Both lattices lie on the one through the lower start with the gcd of the strides and of the starts' distance.
    let lo := min l1 l2
    Val.ofLattice lo (max h1 h2) (Nat.gcd (Nat.gcd k1 k2) (max l1 l2 - lo))
  | _, _ => .unknown

/-- `a` then `b`: `b`'s definite values override `a`'s, and a write of `b` without a definite value ends `a`'s. -/
def Effects.seq (a b : Effects) : Effects :=
  let overwritten (k : Nat × Int) : Bool :=
    b.mustVals.any (·.1 == k) || b.clobbers.contains k.1 ||
      b.writes.any fun (i, o, n) => i == k.1 && o < k.2 + 8 && k.2 < o + n
  { syscalls := (a.syscalls ++ b.syscalls).eraseDups, writes := (a.writes ++ b.writes).eraseDups,
    escapes := (a.escapes ++ b.escapes).eraseDups, ptrStores := (a.ptrStores ++ b.ptrStores).eraseDups,
    clobbers := (a.clobbers ++ b.clobbers).eraseDups,
    escapePcs := (a.escapePcs ++ b.escapePcs).eraseDups.take 8,
    unbounded := (a.unbounded ++ b.unbounded).eraseDups,
    mustVals := b.mustVals ++ a.mustVals.filter fun (k, _) => !overwritten k }

/-- `a` or `b` (alternative paths): definite values only where both write, joined. -/
def Effects.alt (a b : Effects) : Effects :=
  { syscalls := (a.syscalls ++ b.syscalls).eraseDups, writes := (a.writes ++ b.writes).eraseDups,
    escapes := (a.escapes ++ b.escapes).eraseDups, ptrStores := (a.ptrStores ++ b.ptrStores).eraseDups,
    clobbers := (a.clobbers ++ b.clobbers).eraseDups,
    escapePcs := (a.escapePcs ++ b.escapePcs).eraseDups.take 8,
    unbounded := (a.unbounded ++ b.unbounded).eraseDups,
    mustVals := a.mustVals.filterMap fun (k, v) => (b.mustVals.lookup k).map fun w => (k, joinRange v w) }

/-- The value of an operand: a register, or a sign-extended immediate. -/
def operand (s : AState) : Operand → Val
  | .reg r => s.reg r.val
  | .imm i => .known (sx32 i)

/-- Unsigned range arithmetic for the operations whose result range is simple, when nothing wraps; else unknown. -/
def rangeAlu (op : AluOp) (a b : Nat × Nat × Nat) : Val :=
  let (la, ha, ka) := a
  let (lb, hb, kb) := b
  let mk (lo hi : Nat) : Val := Val.ofLattice lo hi 1
  -- Adding a constant at or above 2^63 is subtracting its two's complement (`x + (2^64 - d) = x - d` mod 2^64): exact
  -- when nothing goes below zero. Likewise subtracting one is adding. A stride survives adding a constant, and sums
  -- step by the gcd of their strides.
  let neg (x : Nat) : Nat := 2 ^ 64 - x
  match op with
  | .add =>
    if lb == hb && lb ≥ 2 ^ 63 then (if la ≥ neg lb then Val.ofLattice (la - neg lb) (ha - neg lb) ka else .unknown)
    else if la == ha && la ≥ 2 ^ 63 then (if lb ≥ neg la then Val.ofLattice (lb - neg la) (hb - neg la) kb else .unknown)
    else Val.ofLattice (la + lb) (ha + hb) (Nat.gcd ka kb)
  | .sub =>
    if lb == hb && lb ≥ 2 ^ 63 then Val.ofLattice (la + neg lb) (ha + neg lb) ka
    else if la ≥ hb then Val.ofLattice (la - hb) (ha - lb) (Nat.gcd ka kb) else .unknown
  -- A product by a constant steps by the constant times the stride.
  | .mul =>
    if lb == hb then Val.ofLattice (la * lb) (ha * lb) (ka * lb)
    else if la == ha then Val.ofLattice (la * lb) (la * hb) (kb * la)
    else mk (la * lb) (ha * hb)
  | .lsh => if lb == hb && lb < 64 then Val.ofLattice (la <<< lb) (ha <<< lb) (ka <<< lb) else .unknown
  | .rsh => if lb == hb && lb < 64 then mk (la >>> lb) (ha >>> lb) else .unknown
  -- `a &&& b` is at most each of them.
  | .and => mk 0 (min ha hb)
  -- `a ||| b` is at least each of them; `a ||| b` and `a ^^^ b` have no bit above the highest of either.
  | .or => mk (max la lb) (2 ^ (Nat.log2 (max ha hb) + 1) - 1)
  | .xor => mk 0 (2 ^ (Nat.log2 (max ha hb) + 1) - 1)
  -- Unsigned division by a known nonzero value (`aluEval`: `d / s`; zero faults).
  | .div => if lb == hb && lb > 0 then mk (la / lb) (ha / lb) else .unknown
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
  -- Addition commutes: a known offset plus a pointer is the pointer moved by the offset.
  | .w64, .add, .known b, .frame o => (some (.frame (o + b.toInt64.toInt)), none)
  | .w64, .add, .known b, .arg i o => (some (.arg i (o + b.toInt64.toInt)), none)
  | .w64, .sub, .frame o, .known b =>
    if swapped then (some .unknown, some d) else (some (.frame (o - b.toInt64.toInt)), none)
  | .w64, .sub, .arg i o, .known b =>
    if swapped then (some .unknown, some d) else (some (.arg i (o - b.toInt64.toInt)), none)
  -- A pointer moved by an amount not known stays in its region, at an offset not known.
  | .w64, .add, p, x =>
    if p.isPtr && !x.isPtr then (some p.shiftAny, none)
    else if x.isPtr && !p.isPtr then (some x.shiftAny, none)
    else if p.isPtr then (some .unknown, some p) else
    match d.lattice, s.lattice with
    | some a, some b => (some (rangeAlu op a b), none)
    | _, _ => (some .unknown, none)
  | .w64, .sub, p, x =>
    if swapped then (if p.isPtr then (some .unknown, some p) else if x.isPtr then (some .unknown, some x) else (some .unknown, none))
    else if p.isPtr && !x.isPtr then (some p.shiftAny, none)
    -- The distance between two pointers is a number; neither pointer is lost.
    else if p.isPtr && x.isPtr then (some .unknown, none)
    else if x.isPtr then (some .unknown, some x) else
    match d.lattice, s.lattice with
    | some a, some b => (some (rangeAlu op a b), none)
    | _, _ => (some .unknown, none)
  | _, _, p, _ =>
    if p.isPtr then (some .unknown, some p) else
    if s.isPtr then (some .unknown, some s) else
    match w, d.lattice, s.lattice with
    | .w64, some a, some b => (some (if swapped then .unknown else rangeAlu op a b), none)
    | _, _, _ => (some .unknown, none)

/-- After a check narrowed some registers: each derived register is narrowed to what its source's value, put through
    its operations, allows (`none`: no value is left, so the side of the check cannot happen). Sound: the derived
    register's value is the source's put through the operations, so it lies in both its own value and that image. -/
def AState.rederive (v : SbpfVersion) (s : AState) : Option AState :=
  s.derived.foldlM (init := s) fun st (d, x, ops) =>
    let img : Option Val := ops.foldlM (init := st.reg x) fun acc (o, isImm, k) =>
      if acc.isPtr then none else (alu v .w64 o.alu isImm acc (.known k)).1
    match img with
    | none => some st
    | some fv =>
      match fv.bounds, (st.reg d).bounds with
      | some (flo, fhi), some (dlo, dhi) =>
        let lo := max flo dlo
        let hi := min fhi dhi
        if lo > hi then none else
        -- Both are sound; the image clamped to the current bounds is kept when it is no wider.
        match fv.clamp lo.toNat hi.toNat with
        | none => none
        | some m =>
          let width (w : Val) : Nat := match w.lattice with
            | some (a, b, k) => (b - a) / (max k 1) + 1
            | none => 2 ^ 64
          if width m < width (st.reg d) then some (st.narrow (.reg d) m) else some st
      | _, _ => some st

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
  -- The values of `d` within `[lo, hi]`, on its lattice (a strided value keeps its stride).
  let side (lo hi : UInt64) : Option Val := if lo ≤ hi then d.clamp lo.toNat hi.toNat else none
  match c with
  | .ge => some (side (max ld ls) hd, if hs == 0 then none else side ld (min hd (hs - 1)))
  | .gt => some (if ls == maxU64 then none else side (max ld (ls + 1)) hd, side ld (min hd hs))
  | .lt => some (if hs == 0 then none else side ld (min hd (hs - 1)), side (max ld ls) hd)
  | .le => some (side ld (min hd hs), if ls == maxU64 then none else side (max ld (ls + 1)) hd)
  | .eq | .ne =>
    if ls != hs then none else
    let eqSide := d.clamp ls.toNat ls.toNat
    let neSide := if ld == ls && hd == ls then none
      else if ld == ls then side (ld + 1) hd else if hd == ls then side ld (hd - 1) else some d
    some (if c == .eq then (eqSide, neSide) else (neSide, eqSide))
  | _ => none

/-- The same comparison with its operands swapped (`a < b` is `b > a`). -/
def swapCond : Cond → Cond
  | .gt => .lt | .ge => .le | .lt => .gt | .le => .ge
  | .sgt => .slt | .sge => .sle | .slt => .sgt | .sle => .sge
  | c => c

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

/-- The upper bounds of the 8-byte values at `ptr + off` for each `off`, read from what the state knows about that
    memory (its own frame slots, or the caller's values behind an argument pointer). -/
def memHi (s : AState) (ptr : Val) (offs : List Int) : Option (List Nat) :=
  offs.mapM fun off =>
    let v := match ptr with
      | .frame o => if s.escaped then none else s.slots.lookup (o + off)
      | .arg i o => s.argMem.lookup (i, o + off)
      | _ => none
    v.bind fun v => v.bounds.map (·.2.toNat)

/-- The most a syscall charges beyond its `call` instruction, from the abstract arguments at the call; `none` when it
    depends on something without a usable bound (always, for a CPI: the callee's own cost). Charges are the model's
    (`Svm/Spec/Syscall`): memory operations max(10, n / 250), hashes 85 plus max(10, len / 2) per slice, typed sysvar
    getters 100 plus their size, `sol_try_find_program_address` 1,500 per bump tried, up to 256. -/
def syscallCharge (name : String) (s : AState) : Option Nat :=
  let hi (r : Nat) : Option Nat := (s.reg r).bounds.map (·.2.toNat)
  let slices (k : Nat) : Option (List Nat) := do
    -- `k` (pointer, length) pairs at the pointer in r1; their lengths.
    memHi s (s.reg 1) ((List.range k).map fun j => ((16 * j + 8 : Nat) : Int))
  match name with
  | "sol_memcpy_" | "sol_memmove_" | "sol_memset_" | "sol_memcmp_" => (hi 3).map fun n => max 10 (n / 250)
  | "sol_sha256" | "sol_keccak256" | "sol_sha512" => do
    let k ← hi 2
    if k > 512 then none else
    let lens ← slices k
    some (85 + (lens.map fun n => max 10 (n / 2)).sum)
  | "sol_log_" => (hi 2).map (max 100)
  | "sol_log_64_" | "sol_log_compute_units_" | "sol_log_pubkey" | "sol_get_stack_height" => some 100
  | "sol_log_data" => do
    let k ← hi 2
    if k > 512 then none else
    let lens ← slices k
    some (100 + 100 * k + lens.sum)
  | "sol_get_clock_sysvar" | "sol_get_epoch_schedule_sysvar" => some 140
  | "sol_get_rent_sysvar" => some 124
  | "sol_get_last_restart_slot" => some 108
  | "sol_set_return_data" => (hi 2).map fun n => 100 + n / 250
  | "sol_get_return_data" => (hi 2).map fun n => 100 + (n + 32) / 250
  | "sol_create_program_address" => some 1500
  | "sol_try_find_program_address" => some (256 * 1500)
  | "sol_secp256k1_recover" => some 25000
  | "abort" => some 0
  | "sol_panic_" => hi 2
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
    | .frame _ | .within none => (s.escape, e)
    | .arg i _ | .within (some i) => (s.loseArg i, { e with escapes := (i :: e.escapes).eraseDups })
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
    match value, sz with
    | .arg k o', .q => (s1, { writes := [(i, at_, 8)], ptrStores := [(i, at_, .arg k o')] })
    | .within (some k), .q => (s1, { writes := [(i, at_, 8)], ptrStores := [(i, at_, .within (some k))] })
    | v, .q => if v.isPtr then leak s1 { writes := [(i, at_, 8)] }
               else (s1, { writes := [(i, at_, 8)], mustVals := if s.lost.contains i then [] else [((i, at_), v)] })
    | _, _ => leak s1 { writes := [(i, at_, sz.bytes)] }
  -- Somewhere in the frame: every slot may have changed. A pointer into the frame stored there is not tracked.
  | .within none =>
    let s1 := s.clobberAll
    match value with
    | .frame _ | .within none => ({ s1 with selfPtrs := true }, {})
    | _ => leak s1 {}
  -- Somewhere behind an argument pointer: everything known there may have changed.
  | .within (some i) => leak (s.forgetArg i) { clobbers := [i] }
  | .known _ | .range _ _ | .steps _ _ _ => leak s {}
  -- Anywhere: the frame if its address is stored somewhere, and any lost argument region.
  | .unknown => leak (if s.escaped || s.selfPtrs then s.escape else s) { clobbers := s.lost }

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
          | some (.frame _) | some (.within none) => (s.escape, {})
          | some (.arg j _) | some (.within (some j)) => (s.loseArg j, { escapes := [j], escapePcs := [pc] })
          | _ => (s, {})
        let s' := s'.setReg d.val v
        -- A 64-bit move copies: the destination holds the same value as the source.
        let s' := match w, op, src with
          | .w64, .mov, .reg r => s'.link (.reg d.val) (.reg r.val)
          | _, _, _ => s'
        -- Derivations: a 64-bit move starts one; a 64-bit operation by a known amount extends the destination's.
        let s' := match w, op, src with
          | .w64, .mov, .reg r => s'.derive d.val r.val []
          | .w64, _, _ =>
            match DOp.of? op, operand s src, s.derived.find? (·.1 == d.val) with
            | some o, .known k, some (_, x, ops) => s'.derive d.val x (ops ++ [(o, src.isImm, k)])
            | _, _, _ => s'
          | _, _, _ => s'
        .next [(pc + 1, s')] eff
    | .neg w d =>
      match s.reg d.val with
      | .known a => .next [(pc + 1, s.setReg d.val (.known (negEval w a)))] {}
      | .frame _ | .within none => .next [(pc + 1, s.escape.setReg d.val .unknown)] {}
      | .arg j _ | .within (some j) => .next [(pc + 1, s.loseArg j |>.setReg d.val .unknown)] { escapes := [j] }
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
        | .known a, .q =>
          if a + sx16 off == inputRegionStart then Val.ofBounds 0 (UInt64.ofNat c.maxAccounts)
          else ((c.readRo (a + sx16 off) 8).map Val.known).getD .unknown
        -- The read-only region never changes: a load from a known address there is known (vtables, constants).
        | .known a, sz => ((c.readRo (a + sx16 off) sz.bytes).map Val.known).getD .unknown
        -- Somewhere in a region: any value there, so a pointer if the region holds pointers (all into one region).
        | .within r, .q =>
          match ((s.storedPtrs r).filterMap (·.region.map (·.1))).eraseDups with
          | [] => .unknown
          | [r'] => .within r'
          | _ => .unknown
        | _, _ => .unknown
      -- Pointers into several regions, loaded from a place not known: they are no longer tracked.
      let (s, eff) : AState × Effects := match s.reg src.val, sz with
        | .within r, .q =>
          let rs := ((s.storedPtrs r).filterMap (·.region.map (·.1))).eraseDups
          if rs.length ≤ 1 then (s, {}) else
          rs.foldl (fun (acc : AState × Effects) r' => match r' with
            | none => (acc.1.escape, acc.2)
            | some k => (acc.1.loseArg k, { acc.2 with escapes := (k :: acc.2.escapes).eraseDups, escapePcs := [pc] }))
            (s, {})
        | _, _ => (s, {})
      let s' := s.setReg d.val v
      -- A load of a tracked frame slot copies it.
      let s' := match s.reg src.val, sz with
        | .frame o, .q => if s.escaped then s' else s'.link (.reg d.val) (.slot (o + (sx16 off).toInt64.toInt))
        | _, _ => s'
      .next [(pc + 1, s')] eff
    | .store sz d off src =>
      let (s', eff) := storeEffect s (s.reg d.val) (sx16 off).toInt64.toInt sz (operand s src)
      let eff := if eff.escapes.isEmpty then eff else { eff with escapePcs := [pc] }
      -- The slot written is overwritten; a 64-bit store of a register into a frame slot copies it.
      let s' := match s.reg d.val with
        | .frame o =>
          let at_ := o + (sx16 off).toInt64.toInt
          let s'' := s'.dropLoc (.slot at_)
          match sz, src with
          | .q, .reg r => if s''.escaped then s'' else s''.link (.slot at_) (.reg r.val)
          | _, _ => s''
        | _ => s'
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
        -- Both operands are refined: the destination by the comparison, a source register by the swapped one (the
        -- counter is as often in the source as in the destination).
        let rd := refine w cnd dv sv
        let rs : Option (Nat × Option Val × Option Val) := match src with
          | .reg r => if r.val == d.val then none else (refine w (swapCond cnd) sv dv).map fun (t, f) => (r.val, t, f)
          | .imm _ => none
        -- The state on one side, or `none` when that side cannot happen.
        let sideState (taken? : Bool) : Option AState := do
          let st ← match rd with
            | some (t, f) => (if taken? then t else f).map fun v => s.narrow (.reg d.val) v
            | none => some s
          match rs with
          | some (r, t, f) => (if taken? then t else f).map fun v => st.narrow (.reg r) v
          | none => some st
        let sideState (taken? : Bool) : Option AState := (sideState taken?).bind (·.rederive c.version)
        let opts : List (Nat × AState) :=
          (match sideState true with | some st => [(taken, note st true)] | none => []) ++
          (match sideState false with | some st => [(pc + 1, note st false)] | none => [])
        .next opts {}
    | .call _ _ =>
      match c.flow pc with
      | .call target ret => .call target s ret
      | .syscall key ret => .syscall ((syscallName? key).getD s!"syscall {key}") s ret
      | _ => .fault
    -- An indirect call through a known address (a vtable entry read from the read-only region) is a call.
    | .callx d src imm =>
      let r : Nat := if c.version.callxUsesSrcReg then src.val else if c.version.callxUsesDstReg then d.val
        else (imm.toNat % 16)
      match s.reg r with
      | .known a => match c.callxTarget a with
        | some target => .call target s (pc + 1)
        | none => .fault
      | _ => .indirect
    | .exit => .exit (s.reg 0)

/-- How far past a pointer argument a callee is shown the caller's known values. -/
def argWindow : Int := callWindow

/-- A callee's entry state, and what each of its argument regions is in the caller (`arg j 0` in the callee is the
    caller's pointer bound to `j`).

    Every caller region the callee can reach (the caller's frame, or one of the caller's argument regions) is one
    callee region: named by the lowest argument register pointing into it, or, when it is reached only through a
    pointer stored in memory, by a new index from 6 on. One name per region means the callee never holds two copies of
    the same memory, and a pointer it loads from memory is still a pointer it can account writes through. What the
    caller knows there is copied: every pointer, and other values within `argWindow` bytes past a pointer into it. -/
def calleeEntry (s : AState) : AState × List (Nat × Val) := Id.run do
  let mem (r : Option Nat) : List (Int × Val) :=
    match r with
    | none => if s.escaped then [] else s.slots
    | some i => s.argMem.filterMap fun ((k, o), v) => if k == i then some (o, v) else none
  -- The caller regions the callee can reach, in index order: (caller region, callee index).
  let mut found : List (Option Nat × Nat) := []
  for j in [1, 2, 3, 4, 5] do
    if let some (r, _) := (s.reg j).region then
      if !(found.any (·.1 == r)) then found := found ++ [(r, j)]
  -- Regions reached through stored pointers, until no new one appears (there are finitely many).
  let mut next := 6
  let mut seen := 0
  while seen < found.length do
    let (r, _) := found[seen]!
    for (_, v) in mem r do
      if let some (r', _) := v.region then
        if !(found.any (·.1 == r')) then
          found := found ++ [(r', next)]
          next := next + 1
    seen := seen + 1
  -- Every pointer the callee can see: registers, then pointers in reachable memory.
  let visible : List Val :=
    [1, 2, 3, 4, 5].map s.reg ++ found.flatMap (fun (r, _) => (mem r).map (·.2))
  -- Per region, the caller offset of the callee's `arg j 0`: the first known offset of a pointer into it (none: every
  -- pointer into it has an offset not known, and the callee knows nothing there).
  let base (r : Option Nat) : Option Int :=
    visible.findSome? fun v => match v.region with
      | some (r', some o) => if r' == r then some o else none
      | _ => none
  let regions : List (Option Nat × Nat × Option Int) := found.map fun (r, j) => (r, j, base r)
  let tr (v : Val) : Val :=
    match v.region with
    | some (r, o) => match regions.find? (·.1 == r) with
      | some (_, j, some b) => match o with
        | some o => .arg j (o - b)
        | none => .within (some j)
      | some (_, j, none) => .within (some j)
      | none => .unknown
    | none => v
  -- Where the callee is pointed at, per region (caller offsets).
  let anchors (r : Option Nat) : List Int :=
    visible.filterMap fun v => match v.region with
      | some (r', some o) => if r' == r then some o else none
      | _ => none
  let known : List ((Nat × Int) × Val) := regions.flatMap fun (r, j, b?) =>
    match b? with
    | none => []
    | some b =>
      let as := anchors r
      (mem r).filterMap fun (o, v) =>
        if v.isPtr || as.any (fun a => a ≤ o && o < a + argWindow) then some ((j, o - b), tr v) else none
  let entry : AState :=
    { regs := #[.unknown, tr (s.reg 1), tr (s.reg 2), tr (s.reg 3), tr (s.reg 4), tr (s.reg 5), .unknown, .unknown,
                .unknown, .unknown, .frame 0],
      slots := [], escaped := false, argMem := known.filter (·.2 != .unknown),
      -- What has escaped in the caller is lost to the callee too.
      lost := regions.filterMap fun (r, j, _) =>
        if (match r with | none => s.escaped | some m => s.lost.contains m) then some j else none }
  let binds := regions.map fun (r, j, b?) =>
    (j, match r, b? with
      | none, some b => Val.frame b
      | some i, some b => Val.arg i b
      | r, none => Val.within r)
  return (entry, binds)

/-- A pointer stored where it is no longer tracked: the memory it points to may be written through it. -/
def AState.lose (s : AState) (v : Val) : AState × Effects :=
  match v.region with
  | some (none, _) => (s.escape, {})
  | some (some m, _) => (s.loseArg m, { escapes := [m] })
  | none => (s, {})

/-- Forget everything known in the region `v` points into, at offsets not known. -/
def AState.clobberRegion (s : AState) (v : Val) : AState × Effects :=
  match v.region with
  | some (none, _) => (s.clobberAll, {})
  | some (some i, _) => (s.forgetArg i, { clobbers := [i] })
  | none => (s, {})

/-- Apply writes and escapes reported in terms of argument regions `j`, each bound by `bind` to a pointer of the
    caller: the caller's new state, and the part that is the caller's own effect (writes through its own argument
    pointers). A region bound to a pointer at an offset not known is written somewhere in it. -/
def applyWrites (s : AState) (bind : Nat → Val) (writes : List (Nat × Int × Nat)) (escapes : List Nat)
    (ptrStores : List (Nat × Int × Val) := []) (mustVals : List ((Nat × Int) × Val) := [])
    (clobbers : List Nat := []) : AState × Effects := Id.run do
  let mut st := s
  let mut eff : Effects := {}
  for (j, o, n) in writes do
    match bind j with
    | .frame fo => st := st.clobber (fo + o) n
    | .arg i ao =>
      st := st.clobberArg i (ao + o) n
      eff := eff.join { writes := [(i, ao + o, n)] }
    | target => let (s', e) := st.clobberRegion target; st := s'; eff := eff.join e
  for j in clobbers do
    let (s', e) := st.clobberRegion (bind j); st := s'; eff := eff.join e
  for j in escapes do
    let (s', e) := st.lose (bind j); st := s'; eff := eff.join e
  -- Pointers the callee may have stored (on some path): the place holds the old value or a pointer into the stored
  -- pointer's region. Both are covered by a pointer somewhere in that region, which is what is kept (when the old value
  -- pointed elsewhere, that pointer is no longer tracked).
  for (j, o, v) in ptrStores do
    let stored : Val := match v with
      | .arg k _ | .within (some k) => (bind k).blur
      | _ => .unknown
    let keep (old : Option Val) (st : AState) : AState × Effects :=
      match old with
      | some w => if w.isPtr && w.blur != stored then st.lose w else (st, {})
      | none => (st, {})
    match bind j with
    | .frame fo =>
      if st.escaped then
        let (s', e) := st.lose stored; st := s'; eff := eff.join e
      else
        let (s', e) := keep (st.slots.lookup (fo + o)) st
        st := (s'.dropLoc (.slot (fo + o))).putSlot (fo + o) stored
        eff := eff.join e
    | .arg i ao =>
      let (s', e) := keep (st.argMem.lookup (i, ao + o)) st
      st := s'.putArg i (ao + o) stored
      eff := eff.join e
      match v with
      | .arg k off => match bind k with
        | .arg m mo => eff := eff.join { ptrStores := [(i, ao + o, .arg m (mo + off))] }
        | .within (some m) => eff := eff.join { ptrStores := [(i, ao + o, .within (some m))] }
        | w => let (s', e) := st.lose w; st := s'; eff := eff.join e
      | .within (some k) => match bind k with
        | .arg m _ | .within (some m) => eff := eff.join { ptrStores := [(i, ao + o, .within (some m))] }
        | w => let (s', e) := st.lose w; st := s'; eff := eff.join e
      | _ => pure ()
    | .within none =>
      st := st.clobberAll
      match stored.region with
      | some (none, _) => st := { st with selfPtrs := true }
      | _ => let (s', e) := st.lose stored; st := s'; eff := eff.join e
    | target =>
      let (s1, e1) := st.clobberRegion target
      let (s2, e2) := s1.lose stored
      st := s2
      eff := (eff.join e1).join e2
  -- Values the callee wrote on every path, last: now known in our frame, or passed on to our caller.
  for ((j, o), v) in mustVals do
    match bind j with
    | .frame fo => if !st.escaped then st := (st.dropLoc (.slot (fo + o))).putSlot (fo + o) v
    | .arg i ao =>
      st := st.putArg i (ao + o) v
      if !st.lost.contains i then
        eff := { eff with mustVals := ((i, ao + o), v) :: eff.mustVals.filter (·.1 != (i, ao + o)) }
    | target => let (s', e) := st.clobberRegion target; st := s'; eff := eff.join e
  return (st, eff)

/-- How the runs of a function that return with one kind of outcome end: the value they return (joined) and their
    effects on memory behind argument pointers (joined over those runs). -/
structure Out where
  r0 : Val
  eff : Effects
  /-- The most compute these runs spend, from this point until they return. -/
  cu : Nat := 0
  deriving Inhabited

/-- Either outcome, or both. -/
def Out.alt? : Option Out → Option Out → Option Out
  | none, b => b
  | a, none => a
  | some a, some b => some { r0 := joinRange a.r0 b.r0, eff := a.eff.alt b.eff, cu := max a.cu b.cu }

/-- A function's worst case from one entry state: the most compute any run spends, how its successful runs end
    (`r0 = 0`), how its other returning runs end, and what any run (faulting ones included) reaches: syscalls and
    charges without a bound. Callers check the returned code, so keeping success apart keeps what a function always
    writes when it succeeds. -/
structure Summary where
  cu : Nat
  ok : Option Out
  err : Option Out
  global : Effects
  deriving Inhabited

/-- Everything a summary says, merged (for reporting). -/
def Summary.eff (s : Summary) : Effects :=
  let b := match Out.alt? s.ok s.err with | some o => o.eff | none => {}
  { b with syscalls := (b.syscalls ++ s.global.syscalls).eraseDups, unbounded := s.global.unbounded }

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
  /-- The most nodes to visit before giving up. -/
  budget : Nat := 20_000_000
  /-- Nodes visited per function, and distinct entry states summarised per function (for reporting). -/
  perFn : Std.HashMap Nat (Nat × Nat) := {}
  /-- Nodes visited per program counter (for reporting). -/
  perPc : Std.HashMap Nat Nat := {}
  /-- Entry states seen for one function (debugging). -/
  debugFn : Option Nat := none
  debugPc : Option Nat := none
  debugEntries : Array AState := #[]
  /-- The worst path of the entry function, as program counters (when asked for). -/
  trace : Array Nat := #[]
  wantTrace : Bool := false
  /-- The functions being analysed, outermost first, with the call sites into them (for reporting a failure). -/
  callStack : Array (Nat × Nat) := #[]
  /-- The call site being expanded (for `callStack`). -/
  callSite : Nat := 0
  /-- Only runs that return matter (`Code.boundSucceeding`): a call to a function that can never return ends the
      path unexplored. -/
  liveOnly : Bool := false
  /-- The functions that can return (`Code.returning`). -/
  returns : Std.HashSet Nat := {}
  /-- Indirect calls not resolved, gone past with an unknown cost (only when `liveOnly`). -/
  indirects : List Nat := []
  /-- Control relevance per function: per pc, and whether all slots are kept. -/
  rels : Std.HashMap Nat (Std.HashMap Nat Rel × Bool) := {}

/-- The cost of an indirect call whose target is not known, when only runs that return matter: more than any run can
    spend, so a bound at least this large means such a call may be on a successful run (`Summary.succeeding`). -/
def unknownCost : Nat := 2 ^ 60

/-- The most nodes the analysis visits before giving up. -/
def nodeBudget : Nat := 20_000_000

/-- The most times one program counter may appear on the current path of one function. -/
def iterationCap : Nat := 65_536

def joinVal (a b : Val) : Val := if a == b then a else .unknown

/-- A node's result: worst remaining cost, how the runs through it end (successful, other), and what they reach. -/
structure Res where
  cost : Nat
  ok : Option Out
  err : Option Out
  global : Effects
  deriving Inhabited

/-- Alternative paths. -/
def Res.join (a b : Res) : Res :=
  { cost := max a.cost b.cost, ok := Out.alt? a.ok b.ok, err := Out.alt? a.err b.err, global := a.global.join b.global }

/-- The part of a node's own effects that follows the outcome (memory), and the part that is global (reach). -/
def Effects.split (e : Effects) : Effects × Effects :=
  ({ e with syscalls := [], unbounded := [] }, { syscalls := e.syscalls, unbounded := e.unbounded })

/-- A node with its own cost and effects, then `r`. `live` is its own cost on runs that go on (at a call: the most
    the callee spends on runs that return, less than `own` when its worst runs fail). -/
def Res.after (own live : Nat) (eff : Effects) (r : Res) : Res :=
  let (mem, reach) := eff.split
  { cost := own + r.cost, ok := r.ok.map fun o => { o with eff := mem.seq o.eff, cu := live + o.cu },
    err := r.err.map fun o => { o with eff := mem.seq o.eff, cu := live + o.cu }, global := reach.join r.global }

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
      -- Pointers are kept while live (a store through a forgotten pointer could not be tracked); a dead register's
      -- value is never used. Other values are kept while they can influence a decision.
      if i == 10 then v else if v.isPtr then (if r.isLive i then v else .unknown) else if r.hasReg i then v else .unknown
    let slots := if allSlots then s.slots else s.slots.filter fun (o, v) => v.isPtr || r.hasSlot o
    let keepLoc : Loc → Bool
      | .reg i => i == 10 || r.hasReg i || ((s.reg i).isPtr && r.isLive i)
      | .slot o => allSlots || r.hasSlot o || slots.any (·.1 == o)
    let eqs := (s.eqs.map (·.filter keepLoc)).filter (·.length ≥ 2)
    -- A derivation matters while both registers can influence a decision.
    let derived := s.derived.filter fun (d, x, _) => r.hasReg d && r.hasReg x
    { s with regs, slots, eqs, derived }

/-- Widening: wide ranges become unknown (known values, small ranges, pointers and the frame are kept). Applied where states pile up, so
    values that vary without bound (a read position advanced by data) stop multiplying states. Sound: unknown contains
    every range. -/
def widenWider (width : Nat) (s : AState) : AState :=
  -- Only wide ranges: a value a check has narrowed to a small range cannot keep growing, and is often what a later
  -- loop bound needs (a count checked to be at most 32).
  let w (v : Val) : Val := match v with
    | .range lo hi | .steps lo hi _ => if (hi - lo).toNat ≥ width then .unknown else v
    | v => v
  { s with regs := s.regs.map w, slots := (s.slots.map (fun (o, v) => (o, w v))).filter (·.2 != .unknown),
           argMem := (s.argMem.map fun (k, v) => (k, w v)).filter (·.2 != .unknown) }

def widen (s : AState) : AState := widenWider (2 ^ 32) s

/-- Widening of the caller's memory: values known behind argument pointers that differ from what the first state at
    this program counter knew are forgotten (they change around a loop); unchanged ones (a length, a limit) and pointers
    (a store through a forgotten pointer could not be tracked) are kept. The function's own registers and stack slots,
    where loop counters live, keep theirs.
    Applied only where states pile up (`widenMemAfter`), e.g. a loop saving a different value into memory on every
    iteration. Sound: forgetting is. -/
def widenMem (ref : List ((Nat × Int) × Val)) (s : AState) : AState :=
  -- Values the first state here also had are kept: they did not change around the loop (a length, a limit).
  { s with argMem := s.argMem.filter fun e => e.2.isPtr || ref.contains e }

/-- States one program counter may take, in one function summary, before ranges in memory are widened. -/
def widenMemAfter : Nat := 256

/-- States one program counter may take, in one function summary, before all its new states are widened. -/
def widenAfter : Nat := 4096

/-- Entry states one function may be summarised from before new entry states are widened. -/
def widenEntriesAfter : Nat := 256

/-- Ranges this small, passed to a callee, are analysed one value at a time. -/
def splitLimit : Nat := 8

/-- A value worth splitting before a call: a small range in an argument register the callee's decisions depend on,
    or in the caller's slots a pointer argument shows the callee. Splitting is sound: the cases cover the range. -/
def splitCandidate (rels : Std.HashMap Nat (Std.HashMap Nat Rel × Bool)) (callee : Nat) (s : AState) :
    Option (Loc × List UInt64) :=
  let calleeRel := ((rels.getD callee ({}, false)).1.getD callee Rel.all)
  -- A value with at most `splitLimit` possibilities: the list of them.
  let small (v : Val) : Option (List UInt64) :=
    match v with
    | .range _ _ | .steps _ _ _ =>
      match v.lattice with
      | some (lo, hi, k) =>
        let n := (hi - lo) / (max k 1) + 1
        if n ≤ splitLimit then some ((List.range n).map fun i => UInt64.ofNat (lo + i * max k 1)) else none
      | none => none
    | _ => none
  let fromRegs := [1, 2, 3, 4, 5].findSome? fun i =>
    if calleeRel.hasReg i then (small (s.reg i)).map fun vs => (Loc.reg i, vs) else none
  let fromSlots := [1, 2, 3, 4, 5].findSome? fun i =>
    match s.reg i with
    | .frame fo =>
      if s.escaped then none else
      s.slots.findSome? fun (o, v) =>
        if fo ≤ o && o < fo + argWindow then (small v).map fun vs => (Loc.slot o, vs) else none
    | _ => none
  fromRegs.orElse fun _ => fromSlots

def bumpNodes (p : Nat × Nat) : Nat × Nat := (p.1 + 1, p.2)
def bumpEntries (p : Nat × Nat) : Nat × Nat := (p.1, p.2 + 1)

/-- The worst case of the function at `fn` from `entry`: longest path over (pc, state) nodes, depth first with an
    explicit stack and a table of finished nodes. -/
partial def Code.summarise (c : Code) (fn : Nat) (entry : AState) : M Summary := do
  let rels := (← get).rels
  let entry := forget rels fn fn entry
  let entry := if ((← get).perFn.getD fn (0, 0)).2 ≥ widenEntriesAfter then widen entry else entry
  -- The last 64 distinct entry states.
  if (← get).debugFn == some fn && !((← get).debugEntries.contains entry) then
    modify fun m => { m with debugEntries := (m.debugEntries.push entry).extract (m.debugEntries.size + 1 - 64) (m.debugEntries.size + 1) }
  if let some sm := (← get).summaries.get? (fn, entry) then return sm
  if (← get).active.contains (fn, entry) then throw (.recursion fn)
  modify fun m => { m with active := m.active.insert (fn, entry), callStack := m.callStack.push (m.callSite, fn) }
  modify fun m => { m with perFn := m.perFn.insert fn (bumpEntries (m.perFn.getD fn (0, 0))) }
  -- Expand a node: its own cost (on any run, and on runs that go on), its successors, its own effects, and its
  -- result if it ends a path.
  let expand : Nat × AState → M ((Nat × Nat) × List (Nat × AState) × Effects × Option Res) := fun (pc, s) => do
    modify fun m => { m with nodes := m.nodes + 1 }
    -- The last 40 distinct states seen here.
    if (← get).debugPc == some pc && !((← get).debugEntries.contains s) then
      modify fun m => { m with debugEntries := (m.debugEntries.push s).extract (m.debugEntries.size + 1 - 40) (m.debugEntries.size + 1) }
    modify fun m => { m with perFn := m.perFn.insert fn (bumpNodes (m.perFn.getD fn (0, 0))),
                             perPc := m.perPc.insert pc (m.perPc.getD pc 0 + 1) }
    if (← get).nodes > (← get).budget then throw .budget
    match c.step pc s with
    | .next succs eff => pure ((1, 1), succs.map (fun (p, st) => (p, forget rels fn p st)), eff, none)
    | .call callee st ret =>
      -- Only runs that return matter, and every run through this call fails: it ends here.
      if (← get).liveOnly && !(← get).returns.contains callee then
        return ((1, 1), [], {}, some { cost := 0, ok := none, err := none, global := {} })
      match splitCandidate rels callee st with
      | some (loc, vs) =>
        -- Not an instruction: the same call, once per value of a small range.
        let cases := vs.map fun v => (pc, st.narrow loc (.known v))
        pure ((0, 0), cases, {}, none)
      | none =>
        let (calleeSt, binds) := calleeEntry st
        let bind (j : Nat) : Val := (binds.lookup j).getD .unknown
        modify fun m => { m with callSite := pc }
        let sm ← c.summarise callee calleeSt
        -- Continue once per way the callee can return (none: it always faults, and the run ends there).
        let cont : List (Option Out) := [sm.ok, sm.err]
        let outs : List ((Nat × AState) × Effects) := (cont.filterMap id).map fun (o : Out) =>
          let (after, eff) := applyWrites st bind o.eff.writes o.eff.escapes o.eff.ptrStores o.eff.mustVals o.eff.clobbers
          let after := [1, 2, 3, 4, 5].foldl (fun (a : AState) r => a.setReg r Val.unknown) after
          -- A returned pointer into one of the callee's argument regions is the caller's pointer there; one into the
          -- callee's own frame dangles.
          let r0 : Val := match o.r0 with
            | .arg j off => (bind j).shift off
            | .within (some j) => (bind j).blur
            | .frame _ | .within none => .unknown
            | v => v
          ((ret, forget rels fn ret (after.setReg 0 r0)), eff)
        -- What this call does to memory behind our own arguments: both outcomes, joined.
        let eff : Effects := match outs with
          | [] => ({} : Effects)
          | (_, e) :: more => more.foldl (fun (a : Effects) (x : (Nat × AState) × Effects) => a.alt x.2) e
        -- The callee may write our lost regions through pointers it loads from memory.
        let eff := eff.join { syscalls := sm.global.syscalls, unbounded := sm.global.unbounded, clobbers := st.lost }
        let ends : Option Res := if outs.isEmpty then some { cost := 0, ok := none, err := none, global := {} } else none
        let live := max ((sm.ok.map (·.cu)).getD 0) ((sm.err.map (·.cu)).getD 0)
        pure ((1 + sm.cu, 1 + live), outs.map (·.1), eff, ends)
    | .syscall name st ret =>
      let (after, eff) :=
        match syscallWrites name with
        | some ws => let (w, e) := syscallResolve st ws; applyWrites st st.reg w e
        | none => applyWrites st st.reg [] ([1, 2, 3, 4, 5].filter fun r => (st.reg r).isPtr)
      let after := [0, 1, 2, 3, 4, 5].foldl (fun a r => a.setReg r .unknown) after
      let charge := syscallCharge name st
      let eff := eff.join { syscalls := [name], unbounded := if charge.isSome then [] else [s!"{name} (pc {pc})"] }
      -- `abort` and `sol_panic_` always fail (`Svm/Spec/Syscall/Util.lean`): the run ends there. Compiled code puts
      -- the next function right after a call that never returns, so continuing would run into it.
      if name == "abort" || name == "sol_panic_" then
        pure ((1 + charge.getD 0, 1 + charge.getD 0), [], eff, some { cost := 0, ok := none, err := none, global := {} })
      else
        pure ((1 + charge.getD 0, 1 + charge.getD 0), [(ret, forget rels fn ret after)], eff, none)
    | .exit r0 =>
      let out : Out := { r0, eff := {} }
      pure ((1, 1), [], {}, some (if r0 == .known 0 then { cost := 0, ok := some out, err := none, global := {} }
                                else { cost := 0, ok := none, err := some out, global := {} }))
    -- A fault ends the whole run: no outcome returns to the caller.
    | .fault => pure ((1, 1), [], {}, some { cost := 0, ok := none, err := none, global := {} })
    | .indirect =>
      if !(← get).liveOnly then throw (.indirect pc) else
      -- Only runs that return matter: go past the call at a cost more than any run can spend, so a successful run
      -- through it leaves no bound, while one that fails later does not matter. The callee does what an unmodelled
      -- syscall may: write wherever the pointers it is given reach, and the regions already lost.
      modify fun m => { m with indirects := (pc :: m.indirects).eraseDups }
      let (after, eff) := applyWrites s s.reg [] ([1, 2, 3, 4, 5].filter fun r => (s.reg r).isPtr)
      let eff := eff.join { clobbers := s.lost }
      let after := [0, 1, 2, 3, 4, 5].foldl (fun a r => a.setReg r .unknown) after
      pure ((unknownCost, unknownCost), [(pc + 1, forget rels fn (pc + 1) after)], eff, none)
  let mut done : Std.HashMap (Nat × AState) Res := {}
  -- The successor each finished node's worst case goes through (for the trace).
  let mut via : Std.HashMap (Nat × AState) (Nat × AState) := {}
  let mut onStack : Std.HashSet (Nat × AState) := {}
  let mut pcCount : Std.HashMap Nat Nat := {}
  let mut pcStates : Std.HashMap Nat Nat := {}
  -- The caller's memory as the first state at each program counter saw it.
  let mut pcMem : Std.HashMap Nat (List ((Nat × Int) × Val)) := {}
  -- Frames: node, own cost, own effects, successors left, best result over finished successors.
  let mut stack : Array ((Nat × AState) × (Nat × Nat) × Effects × List (Nat × AState) × Option Res) := #[]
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
      -- No finished successor (every branch impossible): the run cannot continue here.
      let result : Res := Res.after own.1 own.2 eff (best.getD { cost := 0, ok := none, err := none, global := {} })
      done := done.insert node result
      if stack.size > 0 then
        let (pn, po, pe, ps, pb) := stack[stack.size - 1]!
        if pb.all (fun b => result.cost > b.cost) then via := via.insert pn node
        stack := stack.set! (stack.size - 1) (pn, po, pe, ps, some (match pb with | none => result | some b => b.join result))
      else root := some result
    | nxt :: rest =>
      stack := stack.set! (stack.size - 1) (node, own, eff, rest, best)
      if let some r := done.get? nxt then
        if best.all (fun b => r.cost > b.cost) then via := via.insert node nxt
        stack := stack.set! (stack.size - 1) (node, own, eff, rest, some (match best with | none => r | some b => b.join r))
      else if onStack.contains nxt then
        throw (.loop nxt.1)
      else if pcStates.getD nxt.1 0 ≥ widenAfter && widen nxt.2 != nxt.2 then
        -- Too many states here: continue from the widened state instead (it may already be finished).
        let wide := (nxt.1, widen nxt.2)
        stack := stack.set! (stack.size - 1) (node, own, eff, wide :: rest, best)
      else if pcStates.getD nxt.1 0 ≥ widenMemAfter && widenMem (pcMem.getD nxt.1 []) nxt.2 != nxt.2 then
        let wide := (nxt.1, widenMem (pcMem.getD nxt.1 []) nxt.2)
        stack := stack.set! (stack.size - 1) (node, own, eff, wide :: rest, best)
      else
        let k := pcCount.getD nxt.1 0
        if k ≥ iterationCap then throw (.loop nxt.1)
        pcStates := pcStates.insert nxt.1 (pcStates.getD nxt.1 0 + 1)
        if !pcMem.contains nxt.1 then pcMem := pcMem.insert nxt.1 nxt.2.argMem
        let (o, ss, e, ends) ← expand nxt
        stack := stack.push (nxt, o, e, ss, ends)
        onStack := onStack.insert nxt
        pcCount := pcCount.insert nxt.1 (k + 1)
  if (← get).wantTrace && fn == c.entry && (← get).trace.isEmpty then
    let mut path : Array Nat := #[]
    let mut cur := some start
    while path.size < 100_000 do
      match cur with
      | none => break
      | some n => path := path.push n.1; cur := via.get? n
    modify fun m => { m with trace := path }
  let r := root.getD { cost := 0, ok := none, err := none, global := {} }
  let sm : Summary := { cu := r.cost, ok := r.ok, err := r.err, global := r.global }
  modify fun m => { m with summaries := m.summaries.insert (fn, entry) sm, active := m.active.erase (fn, entry),
                           callStack := m.callStack.pop }
  return sm

/-- The program's entry state, as the VM sets it up (`Program.initState`): `r1` the start of the input region, `r2`
    a parameter, `r10` the stack, every other register zero. -/
def programEntry : AState :=
  { regs := #[.known 0, .known inputRegionStart, .unknown, .known 0, .known 0, .known 0, .known 0, .known 0, .known 0,
              .known 0, .frame 0],
    slots := [], escaped := false }

/-- The worst case of a whole program run from its entry point, the nodes explored, and per function the nodes
    visited and entry states summarised. -/
def Code.bound (c : Code) (trace := false) (debugFn : Option Nat := none) (budget : Nat := nodeBudget)
    (debugPc : Option Nat := none) (liveOnly := false) :
    Except Failure Summary × Nat × List (Nat × Nat × Nat) × Array Nat × Array AState × List (Nat × Nat) ×
      Array (Nat × Nat) × List Nat :=
  let (r, m) := (c.summarise c.entry programEntry).run.run
    { rels := c.allRelevance, wantTrace := trace, debugFn, budget, debugPc, liveOnly,
      returns := if liveOnly then c.returning else {} }
  (r, m.nodes, m.perFn.toList.map (fun (f, n, k) => (f, n, k)), m.trace, m.debugEntries, m.perPc.toList, m.callStack, m.indirects)

/-- The most compute a successful run spends: one that ends with `exit` and `r0 = 0`. A run that fails (a fault, an
    abort, a panic, an error code, or running out of compute) fails under any compute limit, so this is the limit
    that every transaction that can succeed needs. `none`: no run can succeed. -/
def Summary.succeeding (s : Summary) : Option Nat :=
  let mayBeZero (v : Val) : Bool := match v.bounds with | some (lo, _) => lo == 0 | none => true
  let errs := match s.err with | some o => if mayBeZero o.r0 then some o.cu else none | none => none
  match s.ok.map (·.cu), errs with
  | some a, some b => some (max a b)
  | a, b => a.orElse fun _ => b

/-- Functions whose summaries let pointer arguments escape or store pointers (for diagnosis). -/
def Code.escapeReport (c : Code) : List (Nat × List Nat × List Nat × List (Nat × Int × Val)) :=
  let (_, m) := (c.summarise c.entry programEntry).run.run { rels := c.allRelevance }
  (m.summaries.toList.filterMap fun ((f, _), sm) =>
    if sm.eff.escapes.isEmpty && sm.eff.ptrStores.isEmpty then none
    else some (f, sm.eff.escapes, sm.eff.escapePcs, sm.eff.ptrStores)).eraseDups

end CuBound
