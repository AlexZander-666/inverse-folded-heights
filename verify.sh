#!/bin/bash
# Run from a clean checkout with the locked packages already built.
set -euo pipefail
umask 077
cd "$(dirname "$0")"
root="$PWD"
cd lean
export DEPS="${MATH_DEPS:-$PWD/.lake/packages}"
test -d "$DEPS/mathlib/.lake/build/lib/lean"
export LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
out="$root/check"
mkdir "$out"
mkdir "$out/tmp" "$out/modules"
export TMPDIR="$out/tmp"
export LEAN_PATH="$out/modules"
for dep in "$DEPS"/*; do export LEAN_PATH="$LEAN_PATH:$dep/.lake/build/lib/lean"; done
sha256sum -c --quiet SOURCE.sha256
lean --version
lake --version
python3 --version
python3 -IB dependencies.py
while read -r m; do
  echo "compile $m"
  lean -j1 -DwarningAsError=true -o "$out/modules/$m.olean" "$m.lean"
done < modules
lean -j1 -DwarningAsError=true ../examples/Audit.lean > "$out/types.log"
python3 -IB audit_source.py "$out/types.log"
while read -r m; do
  leanchecker -v "$m" > "$out/$m.kernel" 2>&1 || { cat "$out/$m.kernel"; exit 1; }
  grep -Fxq "replaying $m" "$out/$m.kernel"
  echo "replayed $m"
  cat "$out/$m.kernel" >> "$out/kernel.log"
done < modules
lean -j1 -DwarningAsError=true ../examples/Replay.lean > "$out/replay.log"
lean -j1 -DwarningAsError=true ../examples/WireVectors.lean > "$out/wire.bits"
sha256sum -c --quiet SOURCE.sha256
cd ../examples
cmp "$out/wire.bits" wire.bits
for p in check_first verify72 cli_check wire_check; do
  python3 -B "$p.py" > "$out/$p.log"
  tail -1 "$out/$p.log"
done
echo 'VERIFIED'
