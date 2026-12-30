#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --strict -c SHA256SUMS
python3 reduction/prepare.py
python3 - <<'PY'
from pathlib import Path
import re

for path in (Path("Shore.lean"), Path("Reduction.lean")):
    forbidden = r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b"
    if re.search(forbidden, path.read_text()):
        raise SystemExit(f"forbidden declaration or proof shortcut in {path}")
PY

lean --version
mapfile -t imports < <(awk '/^import Mathlib\./ {print $2}' Shore.lean Reduction.lean | sort -u)
lake exe cache get "${imports[@]}"
python3 - <<'PY'
import json
from pathlib import Path
from subprocess import check_output

manifest = json.loads(Path("lake-manifest.json").read_text())
for package in manifest["packages"]:
    path = Path(".lake/packages") / package["name"]
    revision = check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
    if revision != package["rev"]:
        raise SystemExit(f"wrong revision for {path}")
print("Dependency revisions match the manifest")
PY
rm -rf .lake/build
lake build Shore Reduction
export LEAN_NUM_THREADS=1
checker="$(lean --print-prefix)/bin/leanchecker"
for module in Shore Reduction; do
    lake env "$checker" "$module"
    echo "Kernel replay passed for $module"
done
python3 checks/audit.py
python3 checks/gate.py
sha256sum --quiet --strict -c SHA256SUMS
echo "Verification passed"
