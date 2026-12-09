import CuBound.Program
import Std.Data.HashSet

/-!
# Control flow

Where execution can go after each instruction, read off the model's `exec` (`Svm/Spec/Sbpf/Vm.lean`): jumps go to
`jumpTarget`, a two-word `lddw` skips its second word, a `call` is a syscall or an internal call (by `src` from sBPF
v3, SIMD-0178; by key before), `callx` jumps to an address held in a register, and `exit` returns.
-/

namespace CuBound

open Svm

/-- Where execution goes after the instruction at a program counter. -/
inductive Flow where
  /-- Falls through to `next`. -/
  | next (next : Nat)
  /-- A conditional jump: `taken` or `fallthrough`. -/
  | branch (taken fallthrough : Nat)
  /-- An unconditional jump. -/
  | jump (target : Nat)
  /-- An internal call to `target`, returning to `ret`. -/
  | call (target ret : Nat)
  /-- A syscall, returning to `ret`. -/
  | syscall (key : UInt32) (ret : Nat)
  /-- `callx`: a call to an address held in a register, returning to `ret`. -/
  | indirect (ret : Nat)
  /-- Returns from the function (or ends the program). -/
  | exit
  /-- Faults: an undecodable instruction, or a call the VM refuses. -/
  | fault
  deriving Repr, BEq, Inhabited

/-- The flow after the instruction at `pc`. -/
def Code.flow (c : Code) (pc : Nat) : Flow :=
  match c.instr? pc with
  | none => .fault
  | some i =>
    match i with
    | .lddw .. => .next (pc + 2)
    | .ja off => .jump (jumpTarget pc off)
    | .jmp _ _ _ _ off => .branch (jumpTarget pc off) (pc + 1)
    | .call src imm =>
      if c.version.staticSyscalls then
        if src.val = 0 then .syscall imm (pc + 1)
        else if src.val = 1 then
          let target : Int := (pc : Int) + imm.toInt32.toInt + 1
          if target < 0 ∨ target ≥ (c.text.size : Int) then .fault else .call target.toNat (pc + 1)
        else .fault
      else if (syscallName? imm).isSome then .syscall imm (pc + 1)
      else if imm = entrypointKey then .call c.entry (pc + 1)
      else .call (pchashInverse imm).toNat (pc + 1)
    | .callx .. => .indirect (pc + 1)
    | .exit => .exit
    | _ => .next (pc + 1)

/-- The program counters execution can continue at within the same function (calls return to the next one). -/
def Flow.succs : Flow → List Nat
  | .next n => [n]
  | .branch t f => [t, f]
  | .jump t => [t]
  | .call _ r => [r]
  | .syscall _ r => [r]
  | .indirect r => [r]
  | .exit => []
  | .fault => []

/-- A syscall that never returns: `abort` and `sol_panic_` always fail (`Svm/Spec/Syscall/Util.lean`). -/
def neverReturns (key : UInt32) : Bool :=
  match syscallName? key with
  | some "abort" | some "sol_panic_" => true
  | _ => false

/-- Where execution can continue within the function, given the functions that can return: a call to one that cannot
    (a panic handler) ends the path, as `abort` does. Compiled code puts the next function right after such a call. -/
def Code.succsWith (c : Code) (returns : Std.HashSet Nat) (pc : Nat) : List Nat :=
  match c.flow pc with
  | .call t r => if returns.contains t then [r] else []
  | .syscall k r => if neverReturns k then [] else [r]
  | f => f.succs

/-- Every internal call target in the text, and the entry: the starts of functions. -/
def Code.functions (c : Code) : List Nat := Id.run do
  let mut starts : Std.HashSet Nat := {}
  starts := starts.insert c.entry
  for pc in [0:c.text.size] do
    if let .call t _ := c.flow pc then starts := starts.insert t
  return starts.toList.mergeSort

/-- Whether some path from `fn` reaches an `exit`, through calls only to functions in `returns`. -/
partial def Code.reachesExit (c : Code) (returns : Std.HashSet Nat) (fn : Nat) : Bool := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut work : List Nat := [fn]
  while true do
    match work with
    | [] => break
    | pc :: rest =>
      work := rest
      if seen.contains pc then continue
      seen := seen.insert pc
      if c.flow pc == .exit then return true
      work := c.succsWith returns pc ++ work
  return false

/-- The functions that can return: the least set closed under "reaches an `exit` calling only functions in it". A
    function every path of which panics, aborts or faults is not in it. -/
partial def Code.returning (c : Code) : Std.HashSet Nat := Id.run do
  let fns := c.functions
  let mut ret : Std.HashSet Nat := {}
  let mut changed := true
  while changed do
    changed := false
    for f in fns do
      if !ret.contains f && c.reachesExit ret f then
        ret := ret.insert f
        changed := true
  return ret

end CuBound
