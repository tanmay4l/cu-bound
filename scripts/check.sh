#!/bin/sh
# Regression check.
#
# 1. cu-bound must reproduce the compute that lean-svm proves for its certified counter ELF (`prodElfBytes`, 1,160
#    bytes, in equiv-asymmetric-svm/EquivAsymmetricSvm/ProductionFaultFreedom.lean): exactly 4 CU with no account and
#    at most 51 with one.
# 2. Optionally, with falcon-lean's build output directory, the bounds of its two programs must not change. These are
#    the analysis's own earlier results, not proofs: a change is either a precision gain or a bug, and needs a look.
#
#   scripts/check.sh path/to/counter.so [path/to/falcon-lean/out]
set -eu
[ $# -ge 1 ] || { echo "usage: $0 path/to/counter.so [path/to/falcon-lean/out]" >&2; exit 2; }
bin=.lake/build/bin/cu-bound
[ -x "$bin" ] || lake build
expect() { # accounts elf expected-text label
  out=$("$bin" --max-accounts "$1" "$2" | grep '^whole program')
  case "$out" in
    *"$3"*) echo "ok    $4" ;;
    *) echo "FAIL  $4: expected '$3', got: $out" >&2; exit 1 ;;
  esac
}
expect 0 "$1" "at most 4 compute units, syscall charges included" "counter, no account: 4 CU"
expect 1 "$1" "at most 51 compute units, syscall charges included" "counter, one account: 51 CU"
if [ $# -ge 2 ]; then
  expect 255 "$2/falcon_verifier_lean.so" "at most 488153 compute units" "falcon verifier: 488,153 CU plus CPI"
  expect 1 "$2/falcon_verifier_lean.so" "at most 485613 compute units, syscall charges included" \
    "falcon verifier, one account: 485,613 CU"
  expect 255 "$2/falcon_guard_lean.so" "at most 194069 compute units" "falcon guard: 194,069 CU plus CPIs and hashes"
fi
