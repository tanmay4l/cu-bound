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

/-- `--disasm <program.so> <from> <to>`: the decoded instructions in a range, with their flow. -/
def disasm (path : String) (lo hi : Nat) : IO UInt32 := do
  match Code.load (← IO.FS.readBinFile path) with
  | .error e => IO.eprintln e; return 1
  | .ok c =>
    for pc in [lo:hi + 1] do
      IO.println s!"{pc}: {repr (c.instr? pc)}  -> {repr (c.flow pc)}"
    return 0

def main (args : List String) : IO UInt32 := do
  if let ["--disasm", path, lo, hi] := args then
    return ← disasm path lo.toNat! hi.toNat!
  -- `--max-accounts N`: assume the input holds at most N accounts (the runtime's limit is 255).
  let (maxAccounts, args) := match args with
    | "--max-accounts" :: n :: rest => (n.toNat!, rest)
    | _ => (255, args)
  let [path] := args | IO.eprintln "usage: cu-bound [--max-accounts N] <program.so> | --disasm <program.so> <from> <to>"; return 2
  match Code.load (← IO.FS.readBinFile path) with
  | .error e => IO.eprintln e; return 1
  | .ok c =>
    let c := { c with maxAccounts := min maxAccounts 255 }
    let vs := c.analyseAll
    IO.println s!"{path}: sBPF {repr c.version}, {c.text.size} words, entry pc {c.entry}, {vs.length} functions"
    let bounded := vs.filter fun (_, v) => match v with | .bounded .. => true | _ => false
    IO.println s!"bounded: {bounded.length} of {vs.length}"
    for (f, v) in vs do
      IO.println s!"  fn@{f}{if f == c.entry then " (entry)" else ""}: {describe v}"
    if (← IO.getEnv "CU_BOUND_ESCAPES").isSome then
      for (f, es, pcs, ps) in c.escapeReport do
        IO.println s!"  escapes fn@{f}: args {es} at pcs {pcs}, pointer stores {repr ps}"
    let debugFn := (← IO.getEnv "CU_BOUND_DEBUG_FN").bind String.toNat?
    let budget := ((← IO.getEnv "CU_BOUND_BUDGET").bind String.toNat?).getD nodeBudget
    let debugPc := (← IO.getEnv "CU_BOUND_DEBUG_PC").bind String.toNat?
    let (r, nodes, perFn, trace, entries, perPc) := c.bound (← IO.getEnv "CU_BOUND_TRACE").isSome debugFn budget debugPc
    for e in entries do
      IO.println s!"  entry state of fn@{debugFn.getD 0}: {repr e}"
    unless trace.isEmpty do
      IO.println s!"  worst path of the entry function: {trace.toList}"
    if (← IO.getEnv "CU_BOUND_STATS").isSome then
      for (f, n, k) in (perFn.toArray.qsort (fun a b => a.2.1 > b.2.1)).toList.take 12 do
        IO.println s!"  stats fn@{f}: {n} nodes, {k} entry states"
      for (pc, n) in (perPc.toArray.qsort (fun a b => a.2 > b.2)).toList.take 12 do
        IO.println s!"  stats pc {pc}: {n} nodes"
    match r with
    | .ok sm =>
      if sm.eff.unbounded.isEmpty then
        IO.println s!"whole program, from the entry point: at most {sm.cu} compute units, syscall charges included ({nodes} states explored)"
      else
        IO.println s!"whole program, from the entry point: at most {sm.cu} compute units, plus what these syscalls charge beyond what this program determines: {", ".intercalate sm.eff.unbounded} ({nodes} states explored)"
      unless sm.eff.syscalls.isEmpty do
        IO.println s!"  syscalls it can reach: {", ".intercalate sm.eff.syscalls}"
    | .error f =>
      let why := match f with
        | .loop pc => s!"a loop at pc {pc} whose counter is not known"
        | .recursion fn => s!"recursion through fn@{fn}"
        | .indirect pc => s!"an indirect call at pc {pc}"
        | .budget => "the analysis budget ran out"
      IO.println s!"whole program: no bound ({why}; {nodes} states explored)"
    return 0
