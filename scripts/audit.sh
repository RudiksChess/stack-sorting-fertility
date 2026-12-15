#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
out=$(lake env lean Audit.lean)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import re
import sys
expected = {"uniformize", "seeds", "all_fertilities", "question_5_4", "uniform_spectrum"}
allowed = {"propext", "Classical.choice", "Quot.sound"}
found = set()
for name, axioms in re.findall(r"'Fertility\.(\w+)' depends on axioms: \[([^\]]*)\]", sys.argv[1]):
    found.add(name)
    extra = set(axioms.split(", ")) - allowed
    if extra:
        raise SystemExit(f"Unexpected dependencies in {name} {extra}")
if found != expected:
    raise SystemExit(f"Unexpected audit coverage {found}")
PY
