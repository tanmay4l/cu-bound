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

## Status: v0.1, analysis only

Done:

- Load an ELF with the model's loader and decode it with the model's decoder.
- Split the program into functions (the entry and every internal call target) and follow every edge: jumps,
  branches, internal calls, syscalls, `callx`.
- For each function without loops: the exact worst case, the longest path through its control flow, with callees'
  bounds included.
- For every other function, why not: the loop headers, recursion, an indirect call, or a callee without a bound.

Not done yet:

- **Loop bounds.** Most loops compiled from Lean or Rust count to a value known at the call site. Next: an interval
  analysis of the registers, per call site, to bound their trip counts.
- **Syscall charges.** They depend on arguments (`sol_sha256` charges per byte hashed, `sol_memcpy_` per 250 bytes).
  v0.1 lists the syscalls a function can reach and leaves their charges out of the count.
- **The proof.** The goal is a Lean theorem, per program, that no run from the entry point spends more than the
  bound, stated against the model's `Svm.step`. The analysis will emit a certificate and a small checker, proved once,
  will check it.

Until the proof exists, the numbers are an analysis, not a guarantee.

## Use

```sh
lake build
.lake/build/bin/cu-bound program.so
```

```
falcon_verifier_lean.so: sBPF v3, 2952 words, entry pc 0, 37 functions
bounded: 11 of 37
  fn@227: at most 258 instructions
  fn@855: at most 91 instructions, plus the charges of: sol_invoke_signed_c
  fn@613: loop at pc 613
  ...
```

## Layout

```
CuBound/Program.lean   loading and decoding, with the model's loader and decoder
CuBound/Flow.lean      where execution goes after each instruction, from the model's exec
CuBound/Analysis.lean  worst-case instruction counts per function
Main.lean              the cu-bound command
PINS                   the model's commit
```

## License

AGPL-3.0, as the model it builds on. The programs it analyses are not affected.
