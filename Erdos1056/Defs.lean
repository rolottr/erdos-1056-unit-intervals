import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

open Nat

namespace Erdos1056

/--
Verbatim definition from `FormalConjectures/ErdosProblems/1056.lean`
(commit `e688457d92e4b8e29c5b1d9929df72c01d00191a`):
the modular product of each consecutive interval `[boundaries i, boundaries (i + 1))`
equals `1` modulo `p`.
-/
def AllModProdEqualsOne (p : ℕ) {k : ℕ} (boundaries : Fin (k + 1) → ℕ) : Prop :=
  ∀ i : Fin k,
    (∏ n ∈ Finset.Ico (boundaries i.castSucc) (boundaries (i.castSucc + 1)), n) ≡ 1 [MOD p]

/-- Canonical boundaries lie inside the principal residue block `[1, p]`. -/
def CanonicalBoundaries (p : ℕ) {k : ℕ} (boundaries : Fin (k + 1) → ℕ) : Prop :=
  1 ≤ boundaries 0 ∧ boundaries (Fin.last k) ≤ p

/--
Strictly nontrivial boundaries: every interval lies inside `[2, p)` and has length at least `2`,
ruling out degenerate length-1 intervals such as `[1, 2) = {1}` or shifted blocks above `p`.
-/
def NontrivialBoundaries (p : ℕ) {k : ℕ} (boundaries : Fin (k + 1) → ℕ) : Prop :=
  2 ≤ boundaries 0 ∧ boundaries (Fin.last k) ≤ p ∧
    ∀ i j : Fin (k + 1), i < j → boundaries i + 2 ≤ boundaries j

/--
A `k`-way Noll–Simmons factorial collision modulo `p`: strictly increasing integers
`Q 0 < ... < Q (k - 1) < p` with pairwise congruent factorials modulo `p`.
-/
def NollSimmonsCollision (p : ℕ) {k : ℕ} (Q : Fin k → ℕ) : Prop :=
  StrictMono Q ∧ (∀ i : Fin k, Q i < p) ∧ ∀ i j : Fin k, (Q i)! ≡ (Q j)! [MOD p]

lemma fin_castSucc_add_one {k : ℕ} (i : Fin k) : i.castSucc + 1 = i.succ := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ m =>
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_castSucc, Fin.val_succ, Fin.val_one']
    rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2)]
    exact Nat.mod_eq_of_lt (by omega)

lemma allModProdEqualsOne_iff_succ {p k : ℕ} {boundaries : Fin (k + 1) → ℕ} :
    AllModProdEqualsOne p boundaries ↔
      ∀ i : Fin k,
        (∏ n ∈ Finset.Ico (boundaries i.castSucc) (boundaries i.succ), n) ≡ 1 [MOD p] := by
  unfold AllModProdEqualsOne
  constructor <;> intro h i
  · simpa only [fin_castSucc_add_one] using h i
  · simpa only [fin_castSucc_add_one] using h i

lemma strictMono_of_nontrivial {p k : ℕ} {b : Fin (k + 1) → ℕ}
    (hb : NontrivialBoundaries p b) : StrictMono b := by
  intro i j hij
  have := hb.2.2 i j hij
  omega

lemma canonical_of_nontrivial {p k : ℕ} {b : Fin (k + 1) → ℕ}
    (hb : NontrivialBoundaries p b) : CanonicalBoundaries p b :=
  ⟨by have := hb.1; omega, hb.2.1⟩

end Erdos1056
