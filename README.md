# cu-bound

The most compute a Solana program can use, read off its bytecode.

`cu-bound` loads a deployed sBPF program and works out the most compute units any run from its entry point can spend,
syscall charges included, or says exactly why it cannot. Programs request a compute limit for every transaction: too
high wastes block space the scheduler reserves for it, too low fails the transaction. Today that limit is a guess from
a few measured runs; this tool computes it from the code.

It is built on [asymmetric-research/lean-svm](https://github.com/asymmetric-research/lean-svm), a Lean 4 model of the
Solana runtime checked against Firedancer's conformance fixtures. The ELF loader, the instruction decoder, the compute
metering and the syscall charges are the model's, so the analysis sees exactly the instructions the VM executes and
charges them as the VM does.

## Status: v0.3, whole-program bounds with syscall charges (analysis; the proof is next)

The program runs on an abstract machine where each register is a known value, a range, a pointer (into the stack frame
or into memory a caller passed, at a known offset or somewhere in that region), or unknown. Known values are computed
with the model's own `aluEval` and `Cond.eval`. A branch whose condition is decided goes one way; otherwise both sides
are explored, each with what the condition implies for both operands. The worst case is the longest path over
(instruction, abstract state), each call adding its callee's worst case for the arguments it gets.

- **Loops** with known counters or checked limits run exactly their trip count; a loop whose limit is unknown is
  reported with its address.
- **Copies.** Registers and stack slots known to hold the same value form a class; a check on one narrows them all.
  Two registers compared once are not assumed to compare differently later.
- **Memory across calls.** A callee sees what its caller knows in the memory it can reach, including pointers stored
  there (argument structs, arrays of pointers). Its summary says what it writes there: where, which values on every
  successful path, which pointers it stores. Summaries are split by outcome (success, error), since callers branch on it.
- **Syscall charges** are counted from the model's cost rules, with their size arguments bounded by the analysis:
  memory operations, hashes (per slice), logging, sysvars, return data, program addresses, `secp256k1_recover`. A CPI
  is listed separately: its cost is the called program's.
- **Pruning.** Values that cannot influence a later decision are forgotten (backward relevance and liveness), and where
  states pile up, wide ranges are widened. Both only lose precision.

Assumptions, both about the runtime rather than the program:

- the input holds at most 255 accounts (`maxInstrAccounts`), or fewer with `--max-accounts`;
- address arithmetic stays in the memory region it starts in (a pointer into one stack frame or one argument buffer is
  never moved into another). Compiled code indexes within its buffers; a program that relies on reaching past one is
  outside the model.

### Checked against a proof

Toly's lean-svm proves, in Lean, the exact compute of every path through its certified counter example (the shipped
1,160-byte ELF, `prodElfBytes` in `equiv-asymmetric-svm/EquivAsymmetricSvm/ProductionFaultFreedom.lean`): 4 CU with no
account, and at most 51 CU with one. cu-bound, on the same ELF (`scripts/check.sh counter.so` checks this):

| Input | Proof | cu-bound |
| --- | ---: | ---: |
| no account | 4 | 4 |
| one account, worst path | 51 | 51 |
| up to 255 accounts | | 2,591 |

### On real programs

From [falcon-lean](https://github.com/tanmay4l/falcon-lean):

| Program | Size | Bound | Time |
| --- | --- | --- | --- |
| Falcon-512 verifier, one account | 2,952 instructions | 491,745 CU, all charges included | 3 s |
| Falcon-512 verifier, any input | | 494,285 CU plus one CPI (the stage path) | 12 s |
| Falcon guard, any input | 3,472 instructions | 194,069 CU plus its CPIs and two hash charges | 3 s |

Measured verifies use up to about 204,000 CU. The gap is real: hash-to-point may squeeze up to 32 Keccak blocks
(9 is typical). The guard's worst case is an 8-instruction batch, whose duplicate-account checks are quadratic.

### Not done yet

- **Hashes over arrays a loop fills.** The guard's digests (`sol_sha256` at two sites) hash an array whose length
  depends on a checked count: the analysis knows the count is at most 32 but not that the loop wrote exactly that many
  entries, nor how long the instruction's payload is. They are reported, not counted.
- **Indirect calls and recursion** are reported, not analysed.
- **The proof.** The goal is a Lean theorem per program that no run from the entry point spends more than the bound,
  against the model's `Svm.step`, checked from a certificate the analysis emits. Until then the numbers are an
  analysis, not a guarantee.

## Use

```sh
lake build
.lake/build/bin/cu-bound program.so                    # every function, then the whole program
.lake/build/bin/cu-bound --max-accounts 1 program.so   # assume at most one input account
.lake/build/bin/cu-bound --disasm program.so 0 40      # decoded instructions and their flow
scripts/check.sh counter.so                            # regression against the proven counter
```

```
falcon_verifier_lean.so: sBPF v3, 2952 words, entry pc 0, 37 functions
whole program, from the entry point: at most 494285 compute units, plus what these syscalls charge beyond what this
program determines: sol_invoke_signed_c (pc 980), sol_invoke_signed_c (pc 897)
```

Diagnosis, through the environment: `CU_BOUND_TRACE` (worst path of the entry function), `CU_BOUND_STATS` (states per
function), `CU_BOUND_ESCAPES` (regions functions let escape), `CU_BOUND_DEBUG_FN=pc` / `CU_BOUND_DEBUG_PC=pc` (abstract
states at a function entry or an instruction), `CU_BOUND_BUDGET=n` (states to explore before giving up, default 20M).

## Layout

```
CuBound/Program.lean   loading and decoding, with the model's loader and decoder
CuBound/Flow.lean      where execution goes after each instruction, from the model's exec
CuBound/Analysis.lean  per-function worst cases for loop-free functions (the quick structural view)
CuBound/Relevance.lean which values can still influence a decision (backward, per function)
CuBound/Exec.lean      abstract execution: the whole-program worst case
Main.lean              the cu-bound command
scripts/check.sh       regression against the proven counter
PINS                   the model's commit
```

## License

AGPL-3.0, as the model it builds on. The programs it analyses are not affected.
