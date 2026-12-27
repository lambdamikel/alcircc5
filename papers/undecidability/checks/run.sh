#!/bin/sh
# Runs all the author's checks in parallel; under a minute. Needs Lean and Python 3, no packages.
set -e
export PYTHONDONTWRITEBYTECODE=1; H="$(cd "$(dirname "$0")" && pwd)"; mkdir -p "$H/out"
(cd "$H/../lean" && lean -o "$H/out/UndecidableStandalone.olean" UndecidableStandalone.lean > /dev/null)
cd "$H/out"
python3 ../one_counter_probe.py > one.txt & python3 ../two_counter_probe.py 150 > two.txt &
cp ../Export.lean . && LEAN_PATH=. lean Export.lean && python3 ../eval_exported_concept.py > eval.txt
wait; cat one.txt two.txt eval.txt
