#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

rm -rf .lake/build
python3 scripts/lean_gate.py \
  --root . \
  --module Erdos1056 \
  --module Erdos1056.Main \
  --module Erdos1056.Witnesses \
  --theorem Erdos1056.allModProdEqualsOne_iff_factorial_modEq \
  --theorem Erdos1056.exists_canonical_of_allModProdEqualsOne \
  --theorem Erdos1056.nontrivial_of_canonical_ge_two \
  --theorem Erdos1056.exists_nontrivial_of_succ \
  --theorem Erdos1056.wilson_factorial_reflection_zmod \
  --theorem Erdos1056.wilson_reflection_odd_eq \
  --theorem Erdos1056.wilson_reflection_even_eq \
  --theorem Erdos1056.allModProdEqualsOne_reflect \
  --theorem Erdos1056.noll_simmons_of_allModProdEqualsOne \
  --theorem Erdos1056.noll_simmons_prepend_zero \
  --theorem Erdos1056.infinitely_many_primes_k3 \
  --theorem Erdos1056.infinitely_many_primes_noll_simmons_5 \
  --theorem Erdos1056.prime_of_lucas \
  --theorem Erdos1056.modProdFast64_eq \
  --theorem Erdos1056.erdos_1056_seven_to_thirteen \
  --theorem Erdos1056.erdos_1056_seven_to_thirteen_upstream \
  --theorem Erdos1056.erdos_1056_two_to_thirteen \
  --theorem Erdos1056.erdos_1056_two_to_thirteen_upstream \
  --theorem Erdos1056.noll_simmons_up_to_fourteen \
  --theorem Erdos1056.noll_simmons_k13_explicit \
  --theorem Erdos1056.noll_simmons_k14_explicit

for source in Erdos1056.lean Erdos1056/*.lean; do
  module=${source%.lean}
  module=${module//\//.}
  echo "Replaying $module"
  lake env leanchecker "$module"
done

{
  echo 'import Erdos1056'
  awk '$1 == "--theorem" {print "#print axioms", $2}' verify.sh
} > "$tmp/Axioms.lean"
lake env lean "$tmp/Axioms.lean"

python3 checks/1056_check.py --self-test
python3 checks/1056_check.py

bash gate0/run.sh "$tmp"
python3 - <<'PY'
from pathlib import Path
import subprocess

paths = subprocess.check_output(["git", "ls-files", "-z"]).split(b"\0")[:-1]
symlinks = [p.decode() for p in paths if Path(p.decode()).is_symlink()]
if symlinks:
    raise SystemExit(f"Tracked symlinks are not allowed: {symlinks}")
manifest = Path("SHA256SUMS").read_bytes().splitlines()
if [line[66:] for line in manifest] != [p for p in paths if p != b"SHA256SUMS"]:
    raise SystemExit("Checksum list must cover every tracked file except itself")
print(f"PASS manifest coverage ({len(paths)} files)")
PY
sha256sum -c SHA256SUMS
