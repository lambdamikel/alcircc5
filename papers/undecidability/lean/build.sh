#!/bin/sh
# Builds the proof and the reviewer's additions, prints the axioms, then replays everything in Lean's kernel.
# Lean 4.33.1 (see ../lean-toolchain), no libraries. About 20 seconds. Object files go to ./out.
set -e
cd "$(dirname "$0")"; mkdir -p out
lean -o out/UndecidableStandalone.olean UndecidableStandalone.lean
for m in Machine Additional Scope Transfer FO2Rank FO2Clock FO2Orders Report2003; do
  LEAN_PATH=out lean -o "out/$m.olean" "$m.lean"
done
LEAN_PATH=out leanchecker UndecidableStandalone Machine Additional Scope Transfer FO2Rank FO2Clock FO2Orders Report2003
echo "all modules built and replayed"
