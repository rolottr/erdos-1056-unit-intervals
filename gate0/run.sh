#!/usr/bin/env bash
set -euo pipefail
tmp=$1
cd gate0

expect_fault() {
  local reason=$1 status=0
  shift
  "$@" > "$tmp/fault" 2>&1 || status=$?
  if [[ $status != 10 ]] || ! grep -Fq "VIOLATION: $reason" "$tmp/fault"; then
    cat "$tmp/fault"
    echo "Expected exit 10 for $reason" >&2
    exit 1
  fi
  echo "Rejected $reason (exit 10)"
}

g++ -O3 -std=c++17 -fopenmp census.cpp -o "$tmp/census"
expect_fault 'wrong multiplicity at 5' "$tmp/census" --fault
echo 'Scanning odd primes through 2200000'
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-6}"
"$tmp/census" > "$tmp/census.txt"
diff -u census.txt "$tmp/census.txt"
echo 'PASS census, record primes and histograms'
"$tmp/census" --samples > "$tmp/samples.txt"
diff -u samples.txt "$tmp/samples.txt"
echo 'PASS prime samples and landmark multiplicities'

g++ -std=c++20 -O2 -Wall -Wextra cuts/probe.cpp -o "$tmp/probe"
"$tmp/probe" --self-test
expect_fault 'wrong FC maximum at 5' "$tmp/probe" --fault
"$tmp/probe" > "$tmp/witness.txt"
cmp cuts/witness.txt "$tmp/witness.txt"
python3 cuts/verify_1056_r1.py --self-test
python3 widths/verify.py --self-test --control
expect_fault "('interval', 11, 5, 7)" python3 widths/verify.py --self-test
python3 - <<'PY'
from pathlib import Path
from hashlib import sha256
import json
from cuts import verify_1056_r1 as cuts
from widths import verify as widths

widths.calibrate(False)
for module, actual in [(cuts, cuts.replay()[1]), (widths, widths.scan())]:
    script = Path(module.__file__)
    expected = json.loads(script.with_name("constants.json").read_text())
    if (expected["script_sha256"] != sha256(script.read_bytes()).hexdigest()
            or expected["constants"] != actual):
        raise SystemExit(f"Certificate mismatch for {script.name}")
    print(f"PASS {script.name}", actual)
PY
python3 centered.py --self-test
python3 centered.py
python3 -m widths.families
python3 collisions.py
expect_fault 'p=11: interval [5, 9)' python3 collisions.py --self-test
grep -Fxq 'CONTROL_OK' "$tmp/fault"
