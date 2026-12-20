import Erdos1056.KernelCert

open Nat Finset

namespace Erdos1056

/-! ## Certified Primality Proofs (Lucas Certificates, Zero `native_decide`) -/

theorem prime_599 : Nat.Prime 599 := by
  refine prime_of_lucas (a := 7) (fuel := 10) (fs := [2, 13, 23])
    (by decide) (by decide) rfl ?_ rfl ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide

theorem prime_3011 : Nat.Prime 3011 := by
  refine prime_of_lucas (a := 2) (fuel := 12) (fs := [2, 5, 7, 43])
    (by decide) (by decide) rfl ?_ rfl ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide

theorem prime_27901 : Nat.Prime 27901 := by
  refine prime_of_lucas (a := 2) (fuel := 15) (fs := [2, 2, 3, 3, 5, 5, 31])
    (by decide) (by decide) rfl ?_ rfl ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem prime_2371 : Nat.Prime 2371 := by
  refine prime_of_lucas (a := 2) (fuel := 12) (fs := [2, 3, 5, 79])
    (by decide) (by decide) rfl ?_ rfl ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide

theorem prime_52163 : Nat.Prime 52163 := by
  refine prime_of_lucas (a := 2) (fuel := 16) (fs := [2, 11, 2371])
    (by decide) (by decide) rfl ?_ rfl ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide
    · decide
    · exact prime_2371
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide

/-! ## Explicit Kernel-Verified Cases Beyond FormalConjectures (k = 7, 8, 9, 10, 11) -/

/-- Minimal OEIS A060427 boundaries for `k = 8` (and prefix for `k = 7`) modulo `p = 599`. -/
def boundaries_k8 : Fin 9 → ℕ :=
  ![29, 51, 123, 184, 251, 290, 501, 540, 556]

def boundaries_k7 : Fin 8 → ℕ :=
  ![29, 51, 123, 184, 251, 290, 501, 540]

theorem erdos_1056_k8_explicit :
    NontrivialBoundaries 599 boundaries_k8 ∧ AllModProdEqualsOne 599 boundaries_k8 := by
  have hall : AllModProdEqualsOne 599 boundaries_k8 := by
    rw [allModProdEqualsOne_iff_succ]
    intro i
    fin_cases i
    · exact modEq_one_of_modProdFast (d := 1) (by decide) rfl
    · exact modEq_one_of_modProdFast (d := 2) (by decide) rfl
    · exact modEq_one_of_modProdFast (d := 2) (by decide) rfl
    · exact modEq_one_of_modProdFast (d := 2) (by decide) rfl
    · exact modEq_one_of_modProdFast (d := 1) (by decide) rfl
    · exact modEq_one_of_modProdFast (d := 3) (by decide) rfl
    · exact modEq_one_of_modProdFast (d := 1) (by decide) rfl
    · exact modEq_one_of_modProdFast (d := 0) (by decide) rfl
  have hnontriv : NontrivialBoundaries 599 boundaries_k8 := by
    refine ⟨by decide, by decide, by decide⟩
  exact ⟨hnontriv, hall⟩

theorem erdos_1056_k7_explicit :
    NontrivialBoundaries 599 boundaries_k7 ∧ AllModProdEqualsOne 599 boundaries_k7 := by
  have hall : AllModProdEqualsOne 599 boundaries_k7 := by
    rw [allModProdEqualsOne_iff_succ]
    intro i
    have h8 := (allModProdEqualsOne_iff_succ.mp erdos_1056_k8_explicit.2) i.castSucc
    fin_cases i <;> exact h8
  have hnontriv : NontrivialBoundaries 599 boundaries_k7 := by
    refine ⟨by decide, by decide, by decide⟩
  exact ⟨hnontriv, hall⟩

/-- Minimal OEIS A060427 boundaries for `k = 9` modulo `p = 3011` (Wilson-symmetric at `c = 1`). -/
def boundaries_k9 : Fin 10 → ℕ :=
  ![2, 612, 724, 750, 806, 2206, 2262, 2288, 2400, 3010]

theorem erdos_1056_k9_explicit :
    NontrivialBoundaries 3011 boundaries_k9 ∧ AllModProdEqualsOne 3011 boundaries_k9 := by
  have h1 : (1 : ℕ).factorial ≡ 1 [MOD 3011] := Nat.ModEq.refl 1
  have h611 : (611 : ℕ).factorial ≡ 1 [MOD 3011] :=
    factorial_step_of_modProdFast (a := 2) (b := 612) (d := 5) (by decide) (by decide) h1 rfl
  have h723 : (723 : ℕ).factorial ≡ 1 [MOD 3011] :=
    factorial_step_of_modProdFast (a := 612) (b := 724) (d := 3) (by decide) (by decide) h611 rfl
  have h749 : (749 : ℕ).factorial ≡ 1 [MOD 3011] :=
    factorial_step_of_modProdFast (a := 724) (b := 750) (d := 0) (by decide) (by decide) h723 rfl
  have h805 : (805 : ℕ).factorial ≡ 1 [MOD 3011] :=
    factorial_step_of_modProdFast (a := 750) (b := 806) (d := 1) (by decide) (by decide) h749 rfl
  -- Second half proved symbolically in O(1) via Wilson Reflection!
  have h2205 : (2205 : ℕ).factorial ≡ 1 [MOD 3011] :=
    wilson_reflection_modEq_one prime_3011 (r := 805) (by decide) ⟨402, rfl⟩ h805
  have h2261 : (2261 : ℕ).factorial ≡ 1 [MOD 3011] :=
    wilson_reflection_modEq_one prime_3011 (r := 749) (by decide) ⟨374, rfl⟩ h749
  have h2287 : (2287 : ℕ).factorial ≡ 1 [MOD 3011] :=
    wilson_reflection_modEq_one prime_3011 (r := 723) (by decide) ⟨361, rfl⟩ h723
  have h2399 : (2399 : ℕ).factorial ≡ 1 [MOD 3011] :=
    wilson_reflection_modEq_one prime_3011 (r := 611) (by decide) ⟨305, rfl⟩ h611
  have h3009 : (3009 : ℕ).factorial ≡ 1 [MOD 3011] :=
    wilson_reflection_modEq_one prime_3011 (r := 1) (by decide) ⟨0, rfl⟩ h1
  have hnontriv : NontrivialBoundaries 3011 boundaries_k9 := by
    refine ⟨by decide, by decide, by decide⟩
  have hfact : ∀ i : Fin 10, (boundaries_k9 i - 1).factorial ≡ 1 [MOD 3011] := by
    intro i
    fin_cases i
    · exact h1
    · exact h611
    · exact h723
    · exact h749
    · exact h805
    · exact h2205
    · exact h2261
    · exact h2287
    · exact h2399
    · exact h3009
  have hall : AllModProdEqualsOne 3011 boundaries_k9 :=
    (allModProdEqualsOne_iff_factorial_modEq prime_3011
      (strictMono_of_nontrivial hnontriv) (canonical_of_nontrivial hnontriv)).mpr
      fun i j => (hfact i).trans (hfact j).symm
  exact ⟨hnontriv, hall⟩

/-- Minimal OEIS A060427 boundaries for `k = 10` modulo `p = 27901`. -/
def boundaries_k10 : Fin 11 → ℕ :=
  ![2452, 2868, 4769, 10384, 18708, 19590, 19966, 22982, 24674, 26323, 27264]

theorem erdos_1056_k10_explicit :
    NontrivialBoundaries 27901 boundaries_k10 ∧ AllModProdEqualsOne 27901 boundaries_k10 := by
  have hall : AllModProdEqualsOne 27901 boundaries_k10 := by
    rw [allModProdEqualsOne_iff_succ]
    intro i
    fin_cases i
    · exact modEq_one_of_modProdFast (d := 4) (by decide) rfl
    · exact modEq_one_of_modProdFast (d := 6) (by decide) rfl
    · exact modEq_one_of_modProdFast (d := 8) (by decide) rfl
    · exact modEq_one_of_modProdFast (d := 9) (by decide) rfl
    · exact modEq_one_of_modProdFast (d := 5) (by decide) rfl
    · exact modEq_one_of_modProdFast (d := 4) (by decide) rfl
    · exact modEq_one_of_modProdFast (d := 7) (by decide) rfl
    · exact modEq_one_of_modProdFast (d := 6) (by decide) rfl
    · exact modEq_one_of_modProdFast (d := 6) (by decide) rfl
    · exact modEq_one_of_modProdFast (d := 5) (by decide) rfl
  have hnontriv : NontrivialBoundaries 27901 boundaries_k10 := by
    refine ⟨by decide, by decide, by decide⟩
  exact ⟨hnontriv, hall⟩

/-- Minimal OEIS A060427 boundaries for `k = 11` modulo `p = 52163` (Wilson-symmetric at `c = 1`). -/
def boundaries_k11 : Fin 12 → ℕ :=
  ![2, 3925, 7292, 7428, 18520, 24932, 26082, 27232, 33644, 44736, 44872, 52162]

theorem erdos_1056_k11_explicit :
    NontrivialBoundaries 52163 boundaries_k11 ∧ AllModProdEqualsOne 52163 boundaries_k11 := by
  have h1 : (1 : ℕ).factorial ≡ 1 [MOD 52163] := Nat.ModEq.refl 1
  have h3924 : (3924 : ℕ).factorial ≡ 1 [MOD 52163] :=
    factorial_step_of_modProdFast (a := 2) (b := 3925) (d := 7) (by decide) (by decide) h1 rfl
  have h7291 : (7291 : ℕ).factorial ≡ 1 [MOD 52163] :=
    factorial_step_of_modProdFast (a := 3925) (b := 7292) (d := 7) (by decide) (by decide) h3924 rfl
  have h7427 : (7427 : ℕ).factorial ≡ 1 [MOD 52163] :=
    factorial_step_of_modProdFast (a := 7292) (b := 7428) (d := 3) (by decide) (by decide) h7291 rfl
  have h18519 : (18519 : ℕ).factorial ≡ 1 [MOD 52163] :=
    factorial_step_of_modProdFast (a := 7428) (b := 18520) (d := 9) (by decide) (by decide) h7427 rfl
  have h24931 : (24931 : ℕ).factorial ≡ 1 [MOD 52163] :=
    factorial_step_of_modProdFast (a := 18520) (b := 24932) (d := 8) (by decide) (by decide) h18519 rfl
  have h26081 : (26081 : ℕ).factorial ≡ 1 [MOD 52163] :=
    factorial_step_of_modProdFast (a := 24932) (b := 26082) (d := 6) (by decide) (by decide) h24931 rfl
  -- Second half proved symbolically in O(1) via Wilson Reflection!
  have h27231 : (27231 : ℕ).factorial ≡ 1 [MOD 52163] :=
    wilson_reflection_modEq_one prime_52163 (r := 24931) (by decide) ⟨12465, rfl⟩ h24931
  have h33643 : (33643 : ℕ).factorial ≡ 1 [MOD 52163] :=
    wilson_reflection_modEq_one prime_52163 (r := 18519) (by decide) ⟨9259, rfl⟩ h18519
  have h44735 : (44735 : ℕ).factorial ≡ 1 [MOD 52163] :=
    wilson_reflection_modEq_one prime_52163 (r := 7427) (by decide) ⟨3713, rfl⟩ h7427
  have h44871 : (44871 : ℕ).factorial ≡ 1 [MOD 52163] :=
    wilson_reflection_modEq_one prime_52163 (r := 7291) (by decide) ⟨3645, rfl⟩ h7291
  have h52161 : (52161 : ℕ).factorial ≡ 1 [MOD 52163] :=
    wilson_reflection_modEq_one prime_52163 (r := 1) (by decide) ⟨0, rfl⟩ h1
  have hnontriv : NontrivialBoundaries 52163 boundaries_k11 := by
    refine ⟨by decide, by decide, by decide⟩
  have hfact : ∀ i : Fin 12, (boundaries_k11 i - 1).factorial ≡ 1 [MOD 52163] := by
    intro i
    fin_cases i
    · exact h1
    · exact h3924
    · exact h7291
    · exact h7427
    · exact h18519
    · exact h24931
    · exact h26081
    · exact h27231
    · exact h33643
    · exact h44735
    · exact h44871
    · exact h52161
  have hall : AllModProdEqualsOne 52163 boundaries_k11 :=
    (allModProdEqualsOne_iff_factorial_modEq prime_52163
      (strictMono_of_nontrivial hnontriv) (canonical_of_nontrivial hnontriv)).mpr
      fun i j => (hfact i).trans (hfact j).symm
  exact ⟨hnontriv, hall⟩

/-! ## Noll–Simmons Explicit Collisions up to 13 Equal Factorials -/

theorem noll_simmons_k9_explicit :
    ∃ (p : ℕ) (_ : p.Prime) (Q : Fin 9 → ℕ), NollSimmonsCollision p Q :=
  ⟨599, prime_599, fun i => boundaries_k8 i - 1,
    noll_simmons_of_allModProdEqualsOne prime_599
      (strictMono_of_nontrivial erdos_1056_k8_explicit.1)
      (canonical_of_nontrivial erdos_1056_k8_explicit.1)
      erdos_1056_k8_explicit.2⟩

theorem noll_simmons_k11_explicit :
    ∃ (p : ℕ) (_ : p.Prime) (Q : Fin 11 → ℕ), NollSimmonsCollision p Q :=
  ⟨3011, prime_3011, Fin.cons (α := fun _ => ℕ) 0 (fun i => boundaries_k9 i - 1),
    noll_simmons_prepend_zero prime_3011
      (strictMono_of_nontrivial erdos_1056_k9_explicit.1)
      erdos_1056_k9_explicit.1.1 erdos_1056_k9_explicit.1.2.1
      erdos_1056_k9_explicit.2 (Nat.ModEq.refl 1)⟩

theorem noll_simmons_k13_explicit :
    ∃ (p : ℕ) (_ : p.Prime) (Q : Fin 13 → ℕ), NollSimmonsCollision p Q :=
  ⟨52163, prime_52163, Fin.cons (α := fun _ => ℕ) 0 (fun i => boundaries_k11 i - 1),
    noll_simmons_prepend_zero prime_52163
      (strictMono_of_nontrivial erdos_1056_k11_explicit.1)
      erdos_1056_k11_explicit.1.1 erdos_1056_k11_explicit.1.2.1
      erdos_1056_k11_explicit.2 (Nat.ModEq.refl 1)⟩

end Erdos1056
