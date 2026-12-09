# cu-bound

The most compute a Solana program can use, read off its bytecode.

`cu-bound` loads a deployed sBPF program and works out, for every function, the most compute units any run can
spend, or says exactly why it cannot yet. Programs request a compute limit for every transaction: too high wastes
block space the scheduler reserves for it, too low fails the transaction. Today that limit is a guess from a few
measured runs; this tool computes it from the code.

It is built on [asymmetric-research/lean-svm](https://github.com/asymmetric-research/lean-svm), a Lean 4 model of the
Solana runtime checked against Firedancer's conformance fixtures. The ELF loader, the instruction decoder and the
compute metering are the model's, so the analysis sees exactly the instructions the VM executes and charges them as
the VM does: one compute unit per executed instruction, charged before it runs.

## Status: v0.2, whole-program bounds (analysis; the proof is next)

How it works: the program runs on an abstract machine where each register is a known value, a range, a pointer into
a stack frame or behind an argument, or unknown. Known values are computed with the model's own `aluEval` and
`Cond.eval`. A branch whose condition is decided goes one way; otherwise both sides are explored, each with the range
the condition implies. The worst case is the longest path over (instruction, abstract state), with each call adding its
callee's worst case for the arguments it gets. On top of that:

- loops with known counters or checked limits run exactly their trip count; a loop whose limit is unknown is reported;
- a callee's writes through the pointers it is given are tracked, so the caller keeps its other stack values;
- values that cannot influence any later decision are forgotten (a backward relevance analysis), and where states pile
  up, ranges are widened: both only lose precision, never soundness;
- two registers compared once are not assumed to compare differently later;
- one assumption about the input: it holds at most 255 accounts, the runtime's limit (`maxInstrAccounts`), or fewer
  with `--max-accounts`.

### Checked against a proof

Toly's lean-svm proves, in Lean, the exact compute of every path through its certified counter example (the shipped
1,160-byte ELF, `equiv-asymmetric-svm/EquivAsymmetricSvm/ProductionFaultFreedom.lean`): 4 CU with no account, and at
most 51 CU with one. cu-bound, on the same ELF:

| Input | Proof | cu-bound |
| --- | ---: | ---: |
| no account | 4 | 4 |
| one account, worst path | 51 | 51 |
| up to 255 accounts | | 2,591 |

### On a real program

The Falcon-512 verifier of [falcon-lean](https://github.com/tanmay4l/falcon-lean) (2,952 instructions, 37 functions):
at most 494,265 instructions over every input and instruction, 491,725 for one account, in about 8 seconds. Measured
verifies use up to about 204,000. The gap is real: hash-to-point may squeeze up to 32 Keccak blocks (9 is typical).

### Not done yet

- **Copies of a checked value.** A check narrows the register it compares; another register holding the same value is
  not narrowed. The Falcon guard needs this (it checks the account count on one copy and subtracts from another), so
  its bound stops at one loop for now.
- **Syscall charges.** Listed, not yet counted (`sol_sha256` charges per byte, `sol_memcpy_` per 250 bytes, a CPI the
  callee's cost).
- **The proof.** The goal is a Lean theorem per program that no run from the entry point spends more than the bound,
  against the model's `Svm.step`, checked from a certificate the analysis emits. Until then the numbers are an
  analysis, not a guarantee.

## Use

```sh
lake build
.lake/build/bin/cu-bound program.so                    # every function, then the whole program
.lake/build/bin/cu-bound --max-accounts 1 program.so   # assume at most one input account
CU_BOUND_TRACE=1 .lake/build/bin/cu-bound program.so   # print the worst path of the entry function
.lake/build/bin/cu-bound --disasm program.so 0 40      # decoded instructions and their flow
```

```
falcon_verifier_lean.so: sBPF v3, 2952 words, entry pc 0, 37 functions
whole program, from the entry point: at most 494265 instructions (5405994 states explored)
  plus the charges of the syscalls it can reach: sol_memcpy_, sol_memset_, sol_sha256, sol_get_rent_sysvar, ...
```

## Layout

```
CuBound/Program.lean   loading and decoding, with the model's loader and decoder
CuBound/Flow.lean      where execution goes after each instruction, from the model's exec
CuBound/Analysis.lean  per-function worst cases for loop-free functions (the quick structural view)
CuBound/Relevance.lean which values can still influence a decision (backward, per function)
CuBound/Exec.lean      abstract execution: the whole-program worst case
Main.lean              the cu-bound command
PINS                   the model's commit
```

## License

AGPL-3.0, as the model it builds on. The programs it analyses are not affected.
