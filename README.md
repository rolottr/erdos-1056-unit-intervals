# Erdős Problem #1056 — Structural Theorems and Kernel-Verified Extension to $k = 13$

Partial formal result for [Erdős Problem #1056](https://www.erdosproblems.com/1056), formalized in Lean 4 (`v4.34.1`, Mathlib `v4.34.1`) with zero `sorry`, `admit`, `native_decide`, or custom axioms.

**Author:** Nicolas Fernando Martini (`nmartini.dev@gmail.com`)  
**Upstream target:** `google-deepmind/formal-conjectures` — `FormalConjectures/ErdosProblems/1056.lean` at commit `e688457d92e4b8e29c5b1d9929df72c01d00191a`  
**Status:** Partial result (the general unbounded conjectures `erdos_1056` and `erdos_1056.variants.noll_simmons` remain open).

## What changed in v0.2.0

The Lean results below are unchanged. The new [Gate-0 computations](gate0/README.md)
extend the scan from one million to **2,200,000**. Among 162,661 odd primes,
17 reach multiplicity 13 when index zero is allowed, and 10 reach 13 using
positive indices alone. Neither convention reaches 14. Together with the
existing Lean witness, this puts the least prime for 13 intervals in
**(2,200,000, 2,374,649]** under either convention. The lower bound is
computational. No claim is made about the intervening primes.

The release also checks fixed interval widths, centered examples, and
two finite tests for factorial collisions. Python and C++ independently
reproduce the same 968 certificate rows, including Paul J. Lee's 16-block
example. These calculations do not prove an unbounded family.

## What Is Proved in Lean 4

1. **Factorial-Residue Equivalence (`allModProdEqualsOne_iff_factorial_modEq`):** For a prime $p$ and canonical strictly increasing boundaries $1 \le b_0 < \dots < b_k \le p$, `AllModProdEqualsOne p b` holds if and only if $(b_i - 1)! \equiv (b_j - 1)! \pmod p$ for all $i, j$.
2. **Localization & Non-Degeneracy (`exists_canonical_of_allModProdEqualsOne`, `nontrivial_of_canonical_ge_two`, `exists_nontrivial_of_succ`):** Every solution lies in a single residue block $(mp, (m+1)p]$, shifts into $[1, p]$, and has at most one length-1 interval ($[1, 2)$). Thus any canonical $(k+1)$-interval solution induces a strictly nontrivial $k$-interval solution ($2 \le b_0$, $b_k \le p$, $|I_i| \ge 2$).
3. **Wilson Reflection Symmetry (`wilson_factorial_reflection_zmod`, `wilson_reflection_odd_eq`, `wilson_reflection_even_eq`, `allModProdEqualsOne_reflect`):** For every prime $p$ and $r < p$, $(p - 1 - r)! \, r! \equiv (-1)^{r+1} \pmod p$. A collision value $c$ is preserved under reflection precisely when $c^2 \equiv (-1)^{r+1} \pmod p$ (and a midpoint index can reflect to itself).
4. **Infinitely Many Primes for $k = 3$ and Noll–Simmons $m = 5$ (`infinitely_many_primes_k3`, `infinitely_many_primes_noll_simmons_5`):** Elementary construction using prime divisors of $(30N + 7)! - 1$.
5. **Pure-Kernel Explicit Extension Past `k ≤ 6` (`erdos_1056_seven_to_thirteen`, `erdos_1056_two_to_thirteen`, `noll_simmons_up_to_fourteen`):** Extends the `FormalConjectures` verified range from $k \le 6$ to every nontrivial $2 \le k \le 13$ (and Noll–Simmons equal-factorial collisions for every $m \le 14$) using certified Lucas primality proofs (`prime_of_lucas`) and a certified binary-tree modular product evaluator (`modProdFast64_eq`). For $k = 13$ ($p = 2{,}374{,}649$), the proof evaluates $967{,}379$ factors (including the prefix), skipping $1{,}407{,}269$ factors relative to a full factorial pass ($2{,}374{,}648$), or $753{,}671$ relative to direct interval products.

| $k$ | $p$ | First boundary | Last boundary | Smallest gap | Noll–Simmons $m$ |
|---:|---:|---:|---:|---:|---:|
| 7 | 599 | 29 | 540 | 22 | 8 |
| 8 | 599 | 29 | 556 | 16 | 9 |
| 9 | 3,011 | 2 | 3,010 | 26 | 11 |
| 10 | 27,901 | 2,452 | 27,264 | 376 | 11 |
| 11 | 52,163 | 2 | 52,162 | 136 | 13 |
| 12 | 778,699 | 9,081 | 730,035 | 2,566 | 13 |
| 13 | 2,374,649 | 653,599 | 2,374,649 | 3,525 | 14 |

## Companion Computation & What Is Not Claimed

- **Exhaustive odd-prime scan for $p \le 1{,}000{,}000$ (`search/search_1056.c`, `logs/search_1056_1M.log`):** Single-program C Montgomery sieve (now restricted to $p \le 2{,}000{,}000{,}000 < 2^{31}$ for 32-bit carry safety). Confirms minimal primes for **nontrivial** ($|I_i| \ge 2$) $k \in \{7,\dots,12\}$ and equal-factorial collisions $m \in \{9, 11, 13\}$.
- **Not claimed as proved here:**
  - The general unbounded conjectures `erdos_1056` and `erdos_1056.variants.noll_simmons` remain open.
  - For nontrivial $k = 13$ and $m = 14$, the v0.2.0 scan establishes $2{,}200{,}000 < p_{\min} \le 2{,}374{,}649$; exact minimality of $2{,}374{,}649$ is attributed to [OEIS A060427](https://oeis.org/A060427).
  - Without the nontriviality requirement (`2 ≤ b 0`, `|I_i| ≥ 2`), prepending `[1, 2)` yields smaller upstream primes (for example, $k = 10$ at $p = 3{,}011$ and $k = 12$ at $p = 52{,}163$); likewise a 14-way collision may include $0!$. The table of Lean witnesses uses the nontrivial convention. The new scan reports both conventions separately.
  - No kernel `--bridge` import against the upstream `formal-conjectures` repository is bundled; statement alignment was checked by independent blind review.
  - Cases $k = 14, 15, 16$ are computational checks only (not Lean-verified).

## Prior work and credits

The [2026-12-30 survey](PRIOR_WORK.md) credits the original examples,
prior formalizations, and computations. [OEIS A060427](https://oeis.org/A060427)
uses positive indices. Andersen exhibited 14 intervals and
[Lee](https://github.com/Paulee314/erdos1056) reported 15 and 16.
We claim no priority for those witnesses, the three-interval infinitude
result, or any least prime.

## Verification

Use a Git checkout on Linux with Bash, Python 3.9+, GNU coreutils, g++
with C++20 and OpenMP support, and elan. On a fresh checkout fetch the
pinned Mathlib cache before the first run.

```bash
lake exe cache get
./verify.sh
```

The script clears the local project build, keeps dependency caches, verifies
the manifest pins, builds and replays all eight project modules including
the import root, and audits 21 theorem dependencies both programmatically
and with `#print axioms`. It runs the original witness checks, the new
finite computations and planted faults, manifest coverage, and SHA-256
verification. The census evaluates over 171 billion factorial terms and
can take several minutes. Set `OMP_NUM_THREADS` to change the default of six.

Licensed under Apache-2.0. See [LICENSE](LICENSE), [NOTICE](NOTICE) and [CITATION.cff](CITATION.cff).
