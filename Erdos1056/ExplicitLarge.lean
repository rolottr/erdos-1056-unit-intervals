import Erdos1056.Explicit

open Nat Finset

namespace Erdos1056

/-! ## Certified Primality Proofs for a(12) = 778699 and a(13) = 2374649 -/

theorem prime_43261 : Nat.Prime 43261 := by
  refine prime_of_lucas (a := 2) (fuel := 16) (fs := [2, 2, 3, 5, 7, 103])
    (by decide) (by decide) rfl ?_ rfl ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem prime_778699 : Nat.Prime 778699 := by
  refine prime_of_lucas (a := 3) (fuel := 20) (fs := [2, 3, 3, 43261])
    (by decide) (by decide) rfl ?_ rfl ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact prime_43261
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide

theorem prime_29683 : Nat.Prime 29683 := by
  refine prime_of_lucas (a := 11) (fuel := 15) (fs := [2, 3, 3, 17, 97])
    (by decide) (by decide) rfl ?_ rfl ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide

theorem prime_296831 : Nat.Prime 296831 := by
  refine prime_of_lucas (a := 13) (fuel := 19) (fs := [2, 5, 29683])
    (by decide) (by decide) rfl ?_ rfl ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide
    · decide
    · exact prime_29683
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide

theorem prime_2374649 : Nat.Prime 2374649 := by
  refine prime_of_lucas (a := 3) (fuel := 22) (fs := [2, 2, 2, 296831])
    (by decide) (by decide) rfl ?_ rfl ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact prime_296831
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide

/-! ## Explicit Kernel-Verified Case k = 12 (OEIS A060427 minimal prime p = 778699) -/

def boundaries_k12 : Fin 13 → ℕ :=
  ![9081, 137132, 163150, 240820, 382405, 473720, 476286, 482828, 486834, 565419, 592883, 624738, 730035]

private lemma k12_seg0 : modProdFast64 778699 11 9081 128051 = 1 := rfl
private lemma k12_seg1 : modProdFast64 778699 9 137132 26018 = 1 := rfl
private lemma k12_seg2 : modProdFast64 778699 11 163150 77670 = 1 := rfl
private lemma k12_seg3 : modProdFast64 778699 12 240820 141585 = 1 := rfl
private lemma k12_seg4 : modProdFast64 778699 11 382405 91315 = 1 := rfl
private lemma k12_seg5 : modProdFast64 778699 6 473720 2566 = 1 := rfl
private lemma k12_seg6 : modProdFast64 778699 7 476286 6542 = 1 := rfl
private lemma k12_seg7 : modProdFast64 778699 6 482828 4006 = 1 := rfl
private lemma k12_seg8 : modProdFast64 778699 11 486834 78585 = 1 := rfl
private lemma k12_seg9 : modProdFast64 778699 9 565419 27464 = 1 := rfl
private lemma k12_seg10 : modProdFast64 778699 9 592883 31855 = 1 := rfl
private lemma k12_seg11 : modProdFast64 778699 11 624738 105297 = 1 := rfl

theorem erdos_1056_k12_explicit :
    NontrivialBoundaries 778699 boundaries_k12 ∧ AllModProdEqualsOne 778699 boundaries_k12 := by
  have hall : AllModProdEqualsOne 778699 boundaries_k12 := by
    rw [allModProdEqualsOne_iff_succ]
    intro i
    fin_cases i
    · exact modEq_one_of_modProdFast64 (d := 11) (by decide) k12_seg0
    · exact modEq_one_of_modProdFast64 (d := 9) (by decide) k12_seg1
    · exact modEq_one_of_modProdFast64 (d := 11) (by decide) k12_seg2
    · exact modEq_one_of_modProdFast64 (d := 12) (by decide) k12_seg3
    · exact modEq_one_of_modProdFast64 (d := 11) (by decide) k12_seg4
    · exact modEq_one_of_modProdFast64 (d := 6) (by decide) k12_seg5
    · exact modEq_one_of_modProdFast64 (d := 7) (by decide) k12_seg6
    · exact modEq_one_of_modProdFast64 (d := 6) (by decide) k12_seg7
    · exact modEq_one_of_modProdFast64 (d := 11) (by decide) k12_seg8
    · exact modEq_one_of_modProdFast64 (d := 9) (by decide) k12_seg9
    · exact modEq_one_of_modProdFast64 (d := 9) (by decide) k12_seg10
    · exact modEq_one_of_modProdFast64 (d := 11) (by decide) k12_seg11
  have hnontriv : NontrivialBoundaries 778699 boundaries_k12 :=
    ⟨by decide, by decide, by decide⟩
  exact ⟨hnontriv, hall⟩

/-!
## Explicit Kernel-Verified Case k = 13 (reported OEIS A060427 prime p = 2374649)

Uses Wilson's Theorem + Wilson Reflection Symmetry (`wilson_reflection_modEq_neg_one`)
to evaluate `967,379` factors (including the prefix) instead of `2,374,648` for a full
factorial pass (skipping `1,407,269` factors, or `753,671` relative to direct interval
products), verifying all 13 consecutive intervals (and a 14-way Noll–Simmons collision)
in pure Lean 4 kernel arithmetic with zero `native_decide`.
-/

def boundaries_k13 : Fin 14 → ℕ :=
  ![653599, 689780, 789934, 845578, 869140, 946502, 950027,
    1410795, 1428148, 1505510, 1529072, 1584716, 1684870, 2374649]

private lemma k13_pre0 : modProdFast64 2374649 12 1 131072 = 1019829 := rfl
private lemma k13_pre1 : modProdFast64 2374649 12 131073 131072 = 1287979 := rfl
private lemma k13_pre2 : modProdFast64 2374649 12 262145 131072 = 1265125 := rfl
private lemma k13_pre3 : modProdFast64 2374649 12 393217 131072 = 1047301 := rfl
private lemma k13_pre4 : modProdFast64 2374649 11 524289 129310 = 2073737 := rfl

private lemma k13_seg0 : modProdFast64 2374649 10 653599 36181 = 1 := rfl
private lemma k13_seg1 : modProdFast64 2374649 11 689780 100154 = 1 := rfl
private lemma k13_seg2 : modProdFast64 2374649 10 789934 55644 = 1 := rfl
private lemma k13_seg3 : modProdFast64 2374649 9 845578 23562 = 1 := rfl
private lemma k13_seg4 : modProdFast64 2374649 11 869140 77362 = 1 := rfl
private lemma k13_seg5 : modProdFast64 2374649 6 946502 3525 = 1 := rfl
private lemma k13_seg7 : modProdFast64 2374649 9 1410795 17353 = 1 := rfl

theorem erdos_1056_k13_explicit :
    NontrivialBoundaries 2374649 boundaries_k13 ∧ AllModProdEqualsOne 2374649 boundaries_k13 := by
  have h0 : (0 : ℕ).factorial ≡ 1 [MOD 2374649] := Nat.ModEq.refl 1
  have hp0 : (131072 : ℕ).factorial ≡ 1019829 [MOD 2374649] :=
    factorial_mul_step_modProdFast64 (a := 1) (b := 131073) (d := 12)
      (by decide) (by decide) h0 k13_pre0 rfl
  have hp1 : (262144 : ℕ).factorial ≡ 238433 [MOD 2374649] :=
    factorial_mul_step_modProdFast64 (a := 131073) (b := 262145) (d := 12)
      (by decide) (by decide) hp0 k13_pre1 rfl
  have hp2 : (393216 : ℕ).factorial ≡ 635953 [MOD 2374649] :=
    factorial_mul_step_modProdFast64 (a := 262145) (b := 393217) (d := 12)
      (by decide) (by decide) hp1 k13_pre2 rfl
  have hp3 : (524288 : ℕ).factorial ≡ 2159929 [MOD 2374649] :=
    factorial_mul_step_modProdFast64 (a := 393217) (b := 524289) (d := 12)
      (by decide) (by decide) hp2 k13_pre3 rfl
  have h653598 : (653598 : ℕ).factorial ≡ 2374648 [MOD 2374649] :=
    factorial_mul_step_modProdFast64 (a := 524289) (b := 653599) (d := 11)
      (by decide) (by decide) hp3 k13_pre4 rfl
  have h689779 : (689779 : ℕ).factorial ≡ 2374648 [MOD 2374649] :=
    factorial_step_of_modProdFast64 (a := 653599) (b := 689780) (d := 10)
      (by decide) (by decide) h653598 k13_seg0
  have h789933 : (789933 : ℕ).factorial ≡ 2374648 [MOD 2374649] :=
    factorial_step_of_modProdFast64 (a := 689780) (b := 789934) (d := 11)
      (by decide) (by decide) h689779 k13_seg1
  have h845577 : (845577 : ℕ).factorial ≡ 2374648 [MOD 2374649] :=
    factorial_step_of_modProdFast64 (a := 789934) (b := 845578) (d := 10)
      (by decide) (by decide) h789933 k13_seg2
  have h869139 : (869139 : ℕ).factorial ≡ 2374648 [MOD 2374649] :=
    factorial_step_of_modProdFast64 (a := 845578) (b := 869140) (d := 9)
      (by decide) (by decide) h845577 k13_seg3
  have h946501 : (946501 : ℕ).factorial ≡ 2374648 [MOD 2374649] :=
    factorial_step_of_modProdFast64 (a := 869140) (b := 946502) (d := 11)
      (by decide) (by decide) h869139 k13_seg4
  have h950026 : (950026 : ℕ).factorial ≡ 2374648 [MOD 2374649] :=
    factorial_step_of_modProdFast64 (a := 946502) (b := 950027) (d := 6)
      (by decide) (by decide) h946501 k13_seg5
  -- Five reflected factorials in O(1) via Wilson Reflection!
  have h1428147 : (1428147 : ℕ).factorial ≡ 2374648 [MOD 2374649] :=
    wilson_reflection_modEq_neg_one prime_2374649 (r := 946501) (by decide) ⟨473250, rfl⟩ h946501
  have h1505509 : (1505509 : ℕ).factorial ≡ 2374648 [MOD 2374649] :=
    wilson_reflection_modEq_neg_one prime_2374649 (r := 869139) (by decide) ⟨434569, rfl⟩ h869139
  have h1529071 : (1529071 : ℕ).factorial ≡ 2374648 [MOD 2374649] :=
    wilson_reflection_modEq_neg_one prime_2374649 (r := 845577) (by decide) ⟨422788, rfl⟩ h845577
  have h1584715 : (1584715 : ℕ).factorial ≡ 2374648 [MOD 2374649] :=
    wilson_reflection_modEq_neg_one prime_2374649 (r := 789933) (by decide) ⟨394966, rfl⟩ h789933
  have h1684869 : (1684869 : ℕ).factorial ≡ 2374648 [MOD 2374649] :=
    wilson_reflection_modEq_neg_one prime_2374649 (r := 689779) (by decide) ⟨344889, rfl⟩ h689779
  -- Backward step across [1410795, 1428148) skips the 460,768-element central gap!
  have h1410794 : (1410794 : ℕ).factorial ≡ 2374648 [MOD 2374649] :=
    factorial_step_back_of_modProdFast64 (a := 1410795) (b := 1428148) (d := 9)
      (by decide) (by decide) h1428147 k13_seg7
  -- Endpoint (p - 1)! ≡ -1 directly from Wilson's Theorem!
  have h2374648 : (2374648 : ℕ).factorial ≡ 2374648 [MOD 2374649] :=
    wilson_p_sub_one_modEq prime_2374649
  have hnontriv : NontrivialBoundaries 2374649 boundaries_k13 :=
    ⟨by decide, by decide, by decide⟩
  have hfact : ∀ i : Fin 14, (boundaries_k13 i - 1).factorial ≡ 2374648 [MOD 2374649] := by
    intro i
    fin_cases i
    · exact h653598
    · exact h689779
    · exact h789933
    · exact h845577
    · exact h869139
    · exact h946501
    · exact h950026
    · exact h1410794
    · exact h1428147
    · exact h1505509
    · exact h1529071
    · exact h1584715
    · exact h1684869
    · exact h2374648
  have hall : AllModProdEqualsOne 2374649 boundaries_k13 :=
    (allModProdEqualsOne_iff_factorial_modEq prime_2374649
      (strictMono_of_nontrivial hnontriv) (canonical_of_nontrivial hnontriv)).mpr
      fun i j => (hfact i).trans (hfact j).symm
  exact ⟨hnontriv, hall⟩

/-- Noll–Simmons 14-way equal-factorial collision modulo `p = 2374649` (pure kernel verified). -/
theorem noll_simmons_k14_explicit :
    ∃ (p : ℕ) (_ : p.Prime) (Q : Fin 14 → ℕ), NollSimmonsCollision p Q :=
  ⟨2374649, prime_2374649, fun i => boundaries_k13 i - 1,
    noll_simmons_of_allModProdEqualsOne prime_2374649
      (strictMono_of_nontrivial erdos_1056_k13_explicit.1)
      (canonical_of_nontrivial erdos_1056_k13_explicit.1)
      erdos_1056_k13_explicit.2⟩

end Erdos1056
