#!/bin/sh
# Fetch the counter ELF whose compute lean-svm proves (`prodElfBytes`, 1,160 bytes) from Toly's lean-svm at a pinned
# commit, and check its hash.
#
#   scripts/counter.sh out/counter.so
set -eu
[ $# -eq 1 ] || { echo "usage: $0 out/counter.so" >&2; exit 2; }
rev=03d9f4f13317302b36c2e708e0324e96bb85b4da
url="https://raw.githubusercontent.com/aeyakovenko/lean-svm/$rev/equiv-asymmetric-svm/EquivAsymmetricSvm/ProductionArtifact.lean"
src=$(mktemp)
trap 'rm -f "$src"' EXIT
curl -sSfL "$url" -o "$src"
python3 -I - "$src" "$1" <<'PY'
import re, sys
s = open(sys.argv[1]).read()
i = s.index('def prodElfBytes'); j = s.index('#[', i); k = s.index(']', j)
open(sys.argv[2], 'wb').write(bytes(int(x) for x in re.findall(r'\d+', s[j + 2:k])))
PY
want=98851bb4918dc4e52abafd604cb36544749204f5f2c281a55ace6c03f905b69f
got=$( (sha256sum "$1" 2>/dev/null || shasum -a 256 "$1") | cut -d' ' -f1)
[ "$got" = "$want" ] || { echo "counter ELF hash mismatch: $got" >&2; exit 1; }
echo "counter ELF: $1 ($(wc -c < "$1" | tr -d ' ') bytes)"
