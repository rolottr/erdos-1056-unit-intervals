import Erdos1056.Explicit

open Nat Finset

namespace Erdos1056.Witnesses

/-!
# Non-Vacuity Witnesses and Concrete Sanity Checks

Every definition and theorem hypothesis in `Erdos1056` is witnessed on concrete small instances
so no theorem can hold vacuously.
-/

/-- Hand check of `AllModProdEqualsOne` on Erdős's 1979 example `p = 11`, `3*4 ≡ 5*6*7 ≡ 1 [MOD 11]`. -/
example : NontrivialBoundaries 11 ![3, 5, 8] ∧ AllModProdEqualsOne 11 ![3, 5, 8] := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_⟩
  unfold AllModProdEqualsOne
  decide

/-- Hand check of Makowski's 1983 example `p = 17`, `k = 3`, `![2, 6, 12, 16]`. -/
example : NontrivialBoundaries 17 ![2, 6, 12, 16] ∧ AllModProdEqualsOne 17 ![2, 6, 12, 16] := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_⟩
  unfold AllModProdEqualsOne
  decide

/-- Non-vacuity witness for `exists_canonical_of_allModProdEqualsOne` with shifted boundaries `> p`. -/
example : ∃ (p : ℕ) (_ : p.Prime) (b : Fin 3 → ℕ) (_ : StrictMono b),
    p < b 0 ∧ AllModProdEqualsOne p b := by
  refine ⟨11, by decide, ![14, 16, 19], by decide, by decide, ?_⟩
  unfold AllModProdEqualsOne
  decide

/-- Non-vacuity witness for `exists_nontrivial_of_succ` with a degenerate length-1 first interval `[1, 2)`. -/
example : ∃ (p : ℕ) (_ : p.Prime) (b : Fin 4 → ℕ) (_ : StrictMono b),
    b 0 = 1 ∧ b 1 = 2 ∧ AllModProdEqualsOne p b := by
  refine ⟨17, by decide, ![1, 2, 6, 12], by decide, rfl, rfl, ?_⟩
  unfold AllModProdEqualsOne
  decide

/-- Non-vacuity witness for `allModProdEqualsOne_reflect` (all intervals of even length, `p = 71`, `k = 5`). -/
example : ∃ (p : ℕ) (_ : p.Prime) (b : Fin 6 → ℕ) (_ : StrictMono b),
    CanonicalBoundaries p b ∧ AllModProdEqualsOne p b ∧
      ∀ i : Fin 5, Even (b i.succ - b i.castSucc) := by
  refine ⟨71, by decide, ![8, 10, 20, 52, 62, 64], by decide, ⟨by decide, by decide⟩, ?_, ?_⟩
  · unfold AllModProdEqualsOne; decide
  · intro i; fin_cases i <;> decide

/-- Concrete check of `wilson_factorial_reflection_zmod` for `p = 11, r = 4`: `6! * 4! ≡ -1 [MOD 11]`. -/
example : (6 : ℕ).factorial * (4 : ℕ).factorial ≡ 10 [MOD 11] := by decide

/-- Concrete check of `prod8`: `2 * 3 * 4 * 5 * 6 * 7 * 8 * 9 = 362880`. -/
example : prod8 2 = 362880 := rfl

/-- Concrete check of `modProdFast` against `Finset.Ico`: `3 * 4 ≡ 1 [MOD 11]`. -/
example : modProdFast 11 0 3 2 = 1 := rfl

/-- Concrete check of `modPow`: `7 ^ 598 % 599 = 1`. -/
example : modPow 7 598 599 10 = 1 := rfl

/-- Concrete check of `NollSimmonsCollision` on `p = 17`, `Q = ![0, 1, 5, 11, 15]` (5 equal factorials). -/
example : NollSimmonsCollision 17 ![0, 1, 5, 11, 15] := by
  refine ⟨by decide, by decide, by decide⟩

/-- Non-vacuity of the `r = 30 * 0 + 7 = 7` infinite-family witness at `p = 5039`. -/
lemma prime_229 : Nat.Prime 229 := by
  refine prime_of_lucas (a := 6) (fuel := 8) (fs := [2, 2, 3, 19])
    (by decide) (by decide) rfl ?_ rfl ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide

example : Nat.Prime 5039 ∧ (7 : ℕ).factorial % 5039 = 1 := by
  refine ⟨?_, rfl⟩
  refine prime_of_lucas (a := 11) (fuel := 13) (fs := [2, 11, 229])
    (by decide) (by decide) rfl ?_ rfl ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide
    · decide
    · exact prime_229
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide

end Erdos1056.Witnesses
