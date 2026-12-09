#!/bin/sh
# Regression check: cu-bound must reproduce the compute that lean-svm proves for its certified counter ELF
# (`prodElfBytes`, 1,160 bytes, in equiv-asymmetric-svm/EquivAsymmetricSvm/ProductionFaultFreedom.lean): exactly 4 CU
# with no account and at most 51 with one.
#
#   scripts/check.sh path/to/counter.so
set -eu
[ $# -eq 1 ] || { echo "usage: $0 path/to/counter.so" >&2; exit 2; }
bin=.lake/build/bin/cu-bound
[ -x "$bin" ] || lake build
expect() {
  out=$("$bin" --max-accounts "$1" "$2" | tail -1)
  case "$out" in
    *"at most $3 compute units, syscall charges included"*) echo "ok    $1 account(s): $3 CU" ;;
    *) echo "FAIL  $1 account(s): expected $3 CU, got: $out" >&2; exit 1 ;;
  esac
}
expect 0 "$1" 4
expect 1 "$1" 51
