import Erdos1056.ExplicitLarge
import Mathlib.Tactic.IntervalCases

/-!
# Erdős Problem #1056 — Verified Structural Theorems and Kernel-Checked Extension to k = 13

This module collects the headline results of the `Erdos1056` Lean 4 package:

1. **Equivalence Theorem (`allModProdEqualsOne_iff_factorial_modEq`):**
   For prime `p` and canonical strictly monotone boundaries `1 ≤ b 0 < ... < b k ≤ p`,
   `AllModProdEqualsOne p b` holds if and only if `(b i - 1)! ≡ (b j - 1)! [MOD p]` for all `i, j`.
2. **Localization & Upstream Non-Degeneracy (`exists_canonical_of_allModProdEqualsOne`,
   `nontrivial_of_canonical_ge_two`, `exists_nontrivial_of_succ`):**
   Every solution lies inside a single residue block `(m * p, (m + 1) * p]`, shifts canonically
   into `[1, p]`, and has at most one length-1 interval (`[1, 2)`), so any solution at `k + 1`
   induces a strictly nontrivial solution (`2 ≤ b 0`, `b k ≤ p`, `|I_i| ≥ 2`) at `k`.
3. **Wilson Reflection Symmetry (`wilson_factorial_reflection_zmod`, `wilson_reflection_odd_eq`,
   `wilson_reflection_even_eq`, `allModProdEqualsOne_reflect`):**
   `((p - 1 - r)! : ZMod p) * (r! : ZMod p) = (-1 : ZMod p) ^ (r + 1)` for every prime `p`
   and `r < p`. A collision value `c` is preserved under reflection precisely when
   `c ^ 2 = (-1) ^ (r + 1)` in `ZMod p` (and a midpoint index can reflect to itself),
   which lets us skip part of the kernel evaluation for `p = 3011, 52163, 2374649`
   (for `k = 13`, the proof evaluates `967,379` factors including the prefix, skipping
   `1,407,269` relative to a full factorial pass or `753,671` relative to direct interval products).
4. **Infinitely Many Primes for `k = 3` and Noll–Simmons `k = 5` (`infinitely_many_primes_k3`,
   `infinitely_many_primes_noll_simmons_5`):**
   Elementary Wilson-reflection construction via prime factors of `(30 * N + 7)! - 1`.
5. **Explicit Kernel-Verified Extension Strictly Past `FormalConjectures` (`k ≤ 6`):**
   Using a certified binary-tree modular product evaluator (`modProdFast`, `modProdFast64`)
   and certified Lucas primality tests (`prime_of_lucas`) with zero `native_decide`,
   proves nontrivial (`2 ≤ b 0`, `b k ≤ p`, `|I_i| ≥ 2`) witnesses for every
   `k ∈ {7, 8, 9, 10, 11, 12, 13}` (and `2 ≤ k ≤ 13`), plus Noll–Simmons equal-factorial
   collisions for every `m ≤ 14`. The companion scan over odd primes `p ≤ 1,000,000`
   confirms minimality for nontrivial `7 ≤ k ≤ 12` and `m ∈ {9, 11, 13}`, and shows
   `1,000,000 < p_min ≤ 2,374,649` for nontrivial `k = 13` and `m = 14` (exact
   minimality of `2,374,649` for `k = 13` is attributed to OEIS A060427).
-/

open Nat

namespace Erdos1056

/--
Nontrivial (`2 ≤ b 0`, `b (Fin.last k) ≤ p`, `|I_i| ≥ 2`) kernel-verified witnesses for
`7 ≤ k ≤ 13`, using `p ∈ {599, 599, 3011, 27901, 52163, 778699, 2374649}` (exact minimality
for nontrivial `7 ≤ k ≤ 12` is verified by scanning all odd primes `≤ 1,000,000`; `2374649`
for `k = 13` is the reported OEIS A060427 term, with our scan proving `1,000,000 < p_min ≤ 2,374,649`).
-/
theorem erdos_1056_seven_to_thirteen (k : ℕ) (hk : 7 ≤ k) (hk' : k ≤ 13) :
    ∃ (p : ℕ) (_ : p.Prime) (boundaries : Fin (k + 1) → ℕ),
      NontrivialBoundaries p boundaries ∧ AllModProdEqualsOne p boundaries := by
  interval_cases k
  · exact ⟨599, prime_599, boundaries_k7, erdos_1056_k7_explicit⟩
  · exact ⟨599, prime_599, boundaries_k8, erdos_1056_k8_explicit⟩
  · exact ⟨3011, prime_3011, boundaries_k9, erdos_1056_k9_explicit⟩
  · exact ⟨27901, prime_27901, boundaries_k10, erdos_1056_k10_explicit⟩
  · exact ⟨52163, prime_52163, boundaries_k11, erdos_1056_k11_explicit⟩
  · exact ⟨778699, prime_778699, boundaries_k12, erdos_1056_k12_explicit⟩
  · exact ⟨2374649, prime_2374649, boundaries_k13, erdos_1056_k13_explicit⟩

/--
Upstream-signature extension of `FormalConjectures/ErdosProblems/1056.lean`'s
`erdos_1056.variants.four_to_six` strictly from `k ≤ 6` to `7 ≤ k ≤ 13`.
-/
theorem erdos_1056_seven_to_thirteen_upstream (k : ℕ) (hk : 7 ≤ k) (hk' : k ≤ 13) :
    ∃ (p : ℕ) (_ : p.Prime) (boundaries : Fin (k + 1) → ℕ) (_ : StrictMono boundaries),
      AllModProdEqualsOne p boundaries := by
  obtain ⟨p, hp, b, hb, hall⟩ := erdos_1056_seven_to_thirteen k hk hk'
  exact ⟨p, hp, b, strictMono_of_nontrivial hb, hall⟩

/-- Complete nontrivial kernel-verified range `2 ≤ k ≤ 13` (every interval length `≥ 2`). -/
theorem erdos_1056_two_to_thirteen (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 13) :
    ∃ (p : ℕ) (_ : p.Prime) (boundaries : Fin (k + 1) → ℕ),
      NontrivialBoundaries p boundaries ∧ AllModProdEqualsOne p boundaries := by
  by_cases h7 : 7 ≤ k
  · exact erdos_1056_seven_to_thirteen k h7 hk'
  · interval_cases k
    · refine ⟨11, by decide, ![3, 5, 8], ⟨by decide, by decide, by decide⟩, ?_⟩
      unfold AllModProdEqualsOne; decide
    · refine ⟨17, by decide, ![2, 6, 12, 16], ⟨by decide, by decide, by decide⟩, ?_⟩
      unfold AllModProdEqualsOne; decide
    · refine ⟨23, by decide, ![2, 5, 9, 12, 22], ⟨by decide, by decide, by decide⟩, ?_⟩
      unfold AllModProdEqualsOne; decide
    · refine ⟨71, by decide, ![8, 10, 20, 52, 62, 64], ⟨by decide, by decide, by decide⟩, ?_⟩
      unfold AllModProdEqualsOne; decide
    · refine ⟨71, by decide, ![8, 10, 20, 52, 62, 64, 71], ⟨by decide, by decide, by decide⟩, ?_⟩
      unfold AllModProdEqualsOne; decide

/-- Upstream-signature complete range `2 ≤ k ≤ 13`. -/
theorem erdos_1056_two_to_thirteen_upstream (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 13) :
    ∃ (p : ℕ) (_ : p.Prime) (boundaries : Fin (k + 1) → ℕ) (_ : StrictMono boundaries),
      AllModProdEqualsOne p boundaries := by
  obtain ⟨p, hp, b, hb, hall⟩ := erdos_1056_two_to_thirteen k hk hk'
  exact ⟨p, hp, b, strictMono_of_nontrivial hb, hall⟩

/--
Noll–Simmons equal-factorial collisions for every `m ≤ 14`, in the exact inner existential
form of `FormalConjectures`'s `erdos_1056.variants.noll_simmons`.
-/
theorem noll_simmons_up_to_fourteen (m : ℕ) (hm : m ≤ 14) :
    ∃ (p : ℕ) (_ : p.Prime) (Q : Fin m → ℕ) (_ : StrictMono Q) (_ : ∀ i, Q i < p),
      ∀ i j : Fin m, (Q i)! ≡ (Q j)! [MOD p] := by
  obtain ⟨p, hp, Q14, hmono, hlt, hmod⟩ := noll_simmons_k14_explicit
  refine ⟨p, hp, fun i => Q14 (Fin.castLE hm i), ?_, ?_, ?_⟩
  · intro i j hij
    exact hmono (by exact hij)
  · intro i
    exact hlt (Fin.castLE hm i)
  · intro i j
    exact hmod (Fin.castLE hm i) (Fin.castLE hm j)

end Erdos1056
