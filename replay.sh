#!/usr/bin/env bash
# Downloads the two certificates the tables come from (pinned commits and SHA-256), applies our changes, runs the exact check and the Lean proof.
# Needs curl, Python 3.10+ and elan.   PYTHON=python3 by default
set -euo pipefail
cd "$(dirname "$0")"
PY=${PYTHON:-python3}
mkdir -p work
curl -fsSL -o work/ahmed.json https://raw.githubusercontent.com/mustafa-sec/shannon-capacity-c11-c13/0a5b310b3c4cd77e5e910a1bcea7d886763f84ae/data/c13_d540_witness.json
curl -fsSL -o work/sparks.json https://raw.githubusercontent.com/zpsparks2026/falsifai-c11-shannon-capacity/2e6b8ce927da33243b1fac220dc3b92ec44d04d3/certificate.json
$PY build.py work/ahmed.json work/sparks.json changes.json code.txt
echo "4d85709c02faa83d3828aa4f80a366f411ab85cf22d34d018dd3c28d3ba1a4bc  code.txt" | sha256sum -c -
$PY -I check.py code.txt
for bad in base row free twin; do
  if $PY -I check.py code.txt $bad; then echo "control $bad was not caught"; exit 1; fi
done
$PY -I gen.py code.txt C13
if [ "${1:-}" = "nolean" ]; then exit 0; fi
lake exe cache get
lake build
