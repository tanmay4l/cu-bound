import CuBound

/-!
`cu-bound <program.so>`: load a Solana program with the model's loader and report, for every function, the most
instructions any run can execute, or why the analysis cannot bound it yet.
-/

open CuBound

def describe : Verdict → String
  | .bounded n [] => s!"at most {n} instructions"
  | .bounded n s => s!"at most {n} instructions, plus the charges of: {", ".intercalate s}"
  | .loops hs => s!"loop at pc {", ".intercalate (hs.map toString)}"
  | .recursion => "recursion"
  | .indirect pc => s!"indirect call (callx) at pc {pc}"
  | .unboundedCallee f => s!"calls fn@{f}, which has no bound"

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: cu-bound <program.so>"; return 2
  match Code.load (← IO.FS.readBinFile path) with
  | .error e => IO.eprintln e; return 1
  | .ok c =>
    let vs := c.analyseAll
    IO.println s!"{path}: sBPF {repr c.version}, {c.text.size} words, entry pc {c.entry}, {vs.length} functions"
    let bounded := vs.filter fun (_, v) => match v with | .bounded .. => true | _ => false
    IO.println s!"bounded: {bounded.length} of {vs.length}"
    for (f, v) in vs do
      IO.println s!"  fn@{f}{if f == c.entry then " (entry)" else ""}: {describe v}"
    return 0
