import CuBound.Flow
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Worst-case instruction counts

Every executed instruction costs one compute unit (the model charges it before executing; a two-word `lddw` costs
one). For a function without loops, the most instructions any run can execute is the longest path through its
control-flow graph, where a call counts its callee's bound. This file computes that, and says why when it cannot:
a loop, recursion, an indirect call, or a callee without a bound.

Syscall charges (`Svm/Spec/Syscall`) depend on their arguments and are not in the count yet: the report lists the
syscall sites a function can reach. This is the executable analysis; the proof that its bounds hold is separate.
-/

namespace CuBound

/-- What the analysis concludes about a function. -/
inductive Verdict where
  /-- No run executes more than `instructions` instructions, callees included; `syscalls` are the syscall sites it
      can reach (their charges are not counted). -/
  | bounded (instructions : Nat) (syscalls : List String)
  /-- A loop, entered at these program counters. -/
  | loops (headers : List Nat)
  /-- Calls itself, directly or through other functions. -/
  | recursion
  /-- A `callx` at this program counter: the target is only known at run time. -/
  | indirect (pc : Nat)
  /-- Calls a function the analysis cannot bound. -/
  | unboundedCallee (callee : Nat)
  deriving Repr, Inhabited

/-- The program counters a function can reach, in depth-first post-order, and the targets of its back edges (loop
    headers). -/
partial def Code.explore (c : Code) (start : Nat) : Array Nat × List Nat := Id.run do
  -- Colours: absent = unvisited, false = on the stack, true = done.
  let mut colour : Std.HashMap Nat Bool := {}
  let mut post : Array Nat := #[]
  let mut headers : Std.HashSet Nat := {}
  -- The stack holds (pc, successors still to visit).
  let mut stack : Array (Nat × List Nat) := #[(start, (c.flow start).succs)]
  colour := colour.insert start false
  while h : stack.size > 0 do
    let (pc, succs) := stack[stack.size - 1]
    match succs with
    | [] =>
      stack := stack.pop
      colour := colour.insert pc true
      post := post.push pc
    | s :: rest =>
      stack := stack.set (stack.size - 1) (pc, rest) (by omega)
      match colour.get? s with
      | some false => headers := headers.insert s
      | some true => pure ()
      | none =>
        colour := colour.insert s false
        stack := stack.push (s, (c.flow s).succs)
  return (post, headers.toList.mergeSort)

/-- The analysis state: verdicts so far, and the functions being analysed (to detect recursion). -/
structure State where
  verdicts : Std.HashMap Nat Verdict := {}
  active : Std.HashSet Nat := {}

/-- The verdict for the function starting at `start`. -/
partial def Code.analyse (c : Code) (start : Nat) : StateM State Verdict := do
  if let some v := (← get).verdicts.get? start then return v
  if (← get).active.contains start then return .recursion
  modify fun s => { s with active := s.active.insert start }
  let (post, headers) := c.explore start
  let verdict ← do
    if !headers.isEmpty then pure (Verdict.loops headers)
    else
      -- Post-order visits successors first, so each pc's worst case is known when it is reached.
      let mut worst : Std.HashMap Nat Nat := {}
      let mut sys : Std.HashMap Nat (List String) := {}
      let mut failure : Option Verdict := none
      for pc in post do
        if failure.isSome then break
        let flow := c.flow pc
        let mut extra := 0
        let mut here : List String := []
        match flow with
        | .call target _ =>
          match ← c.analyse target with
          | .bounded n s => extra := n; here := s
          | .recursion => failure := some .recursion
          | _ => failure := some (.unboundedCallee target)
        | .syscall key _ => here := [(syscallName? key).getD s!"syscall {key}"]
        | .indirect _ => failure := some (.indirect pc)
        | _ => pure ()
        let after := flow.succs.foldl (fun m s => max m (worst.getD s 0)) 0
        let below := flow.succs.foldl (fun l s => l ++ sys.getD s []) []
        worst := worst.insert pc (1 + extra + after)
        sys := sys.insert pc (here ++ below).eraseDups
      pure (failure.getD (.bounded (worst.getD start 0) (sys.getD start [])))
  modify fun s => { verdicts := s.verdicts.insert start verdict, active := s.active.erase start }
  return verdict

/-- Verdicts for every function of the program, by start. -/
def Code.analyseAll (c : Code) : List (Nat × Verdict) :=
  let fns := c.functions
  let (vs, _) := (fns.mapM fun f => do return (f, ← c.analyse f)).run {}
  vs

end CuBound
