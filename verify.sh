#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

python3 scripts/lean_gate.py \
  --root . \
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

python3 checks/1056_check.py --self-test
python3 checks/1056_check.py
