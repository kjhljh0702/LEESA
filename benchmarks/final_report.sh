#!/bin/sh
# Assemble the final LEESA ledgers and Infer-style alarm reports from chosen result directories.
# Usage: benchmarks/final_report.sh OUT    (edit the directory choices below; each is a typed_run.py result)
set -e
cd "$(dirname "$0")/.."
OUT=${1:?output directory}
[ -e "$OUT" ] && { echo "fresh output directory required: $OUT" >&2; exit 1; }
PY="env PYTHONPATH=.:benchmarks ../.venv/bin/python"

# Juliet result directories, one per checker (rows.json with full findings per side)
J_BUFFER=${J_BUFFER:-build/stage-index-full}
J="release=${J_RELEASE:-build/typed-release-runs/juliet-final29}
nullinit=${J_NULLINIT:-build/typed-nullinit-runs/juliet-final29}
lifetime=${J_LIFETIME:-build/typed-lifetime-runs/juliet-final33}
intconv=${J_INTCONV:-build/typed-intconv-runs/juliet-final37}
bounds=${J_BOUNDS:-build/typed-bounds-runs/juliet-final37}
retcheck=${J_RETCHECK:-build/typed-retcheck-runs/juliet-final26}
unused=${J_UNUSED:-build/typed-unused-runs/juliet-final21}
syntax=${J_SYNTAX:-build/typed-syntax-runs/juliet-final21}
secrets=${J_SECRETS:-build/typed-secrets-runs/juliet-final29}
misc=${J_MISC:-build/typed-misc-runs/juliet-final29}
intover=${J_INTOVER:-build/typed-intover-runs/verify-r2-juliet}
injection=${J_INJECTION:-build/typed-injection-runs/juliet-final31}
index=${J_INDEX:-build/typed-index-runs/juliet-i7}"
# Debian result directories (summary/rows/units.json per checker)
D="release=${D_RELEASE:-build/typed-release-runs/debian-final29}
nullinit=${D_NULLINIT:-build/typed-nullinit-runs/debian-final29}
lifetime=${D_LIFETIME:-build/typed-lifetime-runs/debian-final33}
intconv=${D_INTCONV:-build/typed-intconv-runs/debian-final37}
bounds=${D_BOUNDS:-build/typed-bounds-runs/debian-final37}
retcheck=${D_RETCHECK:-build/typed-retcheck-runs/debian-final26}
unused=${D_UNUSED:-build/typed-unused-runs/debian-final21}
syntax=${D_SYNTAX:-build/typed-syntax-runs/debian-final21}
secrets=${D_SECRETS:-build/typed-secrets-runs/debian-final29}
misc=${D_MISC:-build/typed-misc-runs/debian-final29}
intover=${D_INTOVER:-build/typed-intover-runs/verify-r2-debian}
injection=${D_INJECTION:-build/typed-injection-runs/debian-final31}
index=${D_INDEX:-build/typed-index-runs/debian-i7}"
D_EXTENTS=${D_EXTENTS:-build/stage-index-debian}
SINKCOND=${SINKCOND:-build/residual-work/sink-conditions-final23}

JC=""; for x in $J; do JC="$JC --checker $x"; done
DC=""; for x in $D; do DC="$DC --checker $x"; done
mkdir -p "$OUT"
$PY benchmarks/unified_ledger.py juliet "$OUT/juliet-ledger" --checker buffer=$J_BUFFER $JC > "$OUT/juliet-ledger.log"
$PY benchmarks/unified_ledger.py debian "$OUT/debian-ledger" --realigned benchmarks/debian405_realigned \
    --residual benchmarks/debian405_residual_paths --lifetime build/residual-work/lifetime-realigned \
    --extended benchmarks/debian405_extended_rules --extents $D_EXTENTS --sink-conditions $SINKCOND $DC > "$OUT/debian-ledger.log"
$PY benchmarks/leesa_report.py juliet "$OUT/juliet-report" --buffer $J_BUFFER $JC > "$OUT/juliet-report.log"
$PY benchmarks/leesa_report.py debian "$OUT/debian-report" --ledger "$OUT/debian-ledger" --sink-conditions $SINKCOND $DC > "$OUT/debian-report.log"
echo "$J" > "$OUT/juliet-inputs.txt"; echo "$D" > "$OUT/debian-inputs.txt"
echo "done: $OUT"
