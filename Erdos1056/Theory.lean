import Erdos1056.Defs
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Nat Finset

namespace Erdos1056

/-! ## Interval Products and Factorials -/

lemma factorial_mul_prod_Ico {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a - 1)! * (∏ n ∈ Finset.Ico a b, n) = (b - 1)! := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
    rw [Finset.prod_Ico_succ_top ham, ← mul_assoc, ih]
    have hm : 1 ≤ m := le_trans ha ham
    have hm1 : m - 1 + 1 = m := by omega
    rw [Nat.add_sub_cancel]
    conv_rhs => rw [← hm1, Nat.factorial_succ, hm1]
    ring

lemma prod_Ico_one_eq_factorial (r : ℕ) :
    (∏ n ∈ Finset.Ico 1 (r + 1), n) = r ! := by
  have h := factorial_mul_prod_Ico (a := 1) (b := r + 1) (by omega) (by omega)
  simp only [Nat.sub_self, Nat.factorial_zero, one_mul, Nat.add_sub_cancel] at h
  exact h

lemma coprime_factorial_of_lt {p r : ℕ} (hp : p.Prime) (hr : r < p) :
    Nat.Coprime (r !) p := by
  rw [Nat.coprime_comm]
  exact hp.coprime_iff_not_dvd.mpr (by rw [hp.dvd_factorial]; omega)

lemma prod_modEq_of_forall {α : Type*} {s : Finset α} {f g : α → ℕ} {p : ℕ}
    (h : ∀ x ∈ s, f x ≡ g x [MOD p]) :
    (∏ x ∈ s, f x) ≡ (∏ x ∈ s, g x) [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact Finset.prod_congr rfl fun x hx => (ZMod.natCast_eq_natCast_iff (f x) (g x) p).mpr (h x hx)

/-! ## Equivalence Theorem: Consecutive Interval Products ↔ Equal Factorial Residues -/

theorem allModProdEqualsOne_iff_factorial_modEq
    {p k : ℕ} (hp : p.Prime) {b : Fin (k + 1) → ℕ}
    (hb_mono : StrictMono b) (hb_can : CanonicalBoundaries p b) :
    AllModProdEqualsOne p b ↔
      ∀ i j : Fin (k + 1), (b i - 1)! ≡ (b j - 1)! [MOD p] := by
  rw [allModProdEqualsOne_iff_succ]
  have hb_ge : ∀ i : Fin (k + 1), 1 ≤ b i := fun i =>
    le_trans hb_can.1 (hb_mono.monotone (Fin.zero_le i))
  have hb_le : ∀ i : Fin (k + 1), b i ≤ p := fun i =>
    le_trans (hb_mono.monotone (Fin.le_last i)) hb_can.2
  constructor
  · intro h
    have h0 : ∀ i : Fin (k + 1), (b i - 1)! ≡ (b 0 - 1)! [MOD p] := by
      intro i
      induction i using Fin.induction with
      | zero => exact Nat.ModEq.refl _
      | succ j ih =>
        have hmul := factorial_mul_prod_Ico (hb_ge j.castSucc)
          (le_of_lt (hb_mono (Fin.castSucc_lt_succ)))
        have hstep : (b j.succ - 1)! ≡ (b j.castSucc - 1)! [MOD p] := by
          rw [← hmul]
          simpa using (Nat.ModEq.refl (b j.castSucc - 1)!).mul (h j)
        exact hstep.trans ih
    intro i j
    exact (h0 i).trans (h0 j).symm
  · intro h i
    have hmul := factorial_mul_prod_Ico (hb_ge i.castSucc)
      (le_of_lt (hb_mono (Fin.castSucc_lt_succ)))
    have hcop : Nat.Coprime (b i.castSucc - 1)! p :=
      coprime_factorial_of_lt hp (by have := hb_ge i.castSucc; have := hb_le i.castSucc; omega)
    have hmod : (b i.castSucc - 1)! * (∏ n ∈ Finset.Ico (b i.castSucc) (b i.succ), n) ≡
        (b i.castSucc - 1)! * 1 [MOD p] := by
      rw [hmul, mul_one]
      exact h i.succ i.castSucc
    exact Nat.ModEq.cancel_left_of_coprime hcop.symm hmod

/-! ## Localization and Automatic Spacing (Upstream Non-Degeneracy) -/

lemma not_dvd_prod_Ico_of_modEq_one {p a b : ℕ} (hp : p.Prime)
    (h : (∏ n ∈ Finset.Ico a b, n) ≡ 1 [MOD p]) :
    ∀ n ∈ Finset.Ico a b, ¬ (p ∣ n) := by
  intro n hn hdvd
  have hprod : p ∣ ∏ m ∈ Finset.Ico a b, m := dvd_trans hdvd (Finset.dvd_prod_of_mem _ hn)
  have h1 : p ∣ 1 := by
    have hmod : (∏ m ∈ Finset.Ico a b, m) % p = 1 % p := h
    have hp2 : 2 ≤ p := hp.two_le
    rw [Nat.dvd_iff_mod_eq_zero] at hprod ⊢
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod
    omega
  exact hp.not_dvd_one h1

lemma no_multiple_in_range_of_allModProdEqualsOne
    {p k : ℕ} (hp : p.Prime) {b : Fin (k + 1) → ℕ}
    (hall : AllModProdEqualsOne p b)
    {q : ℕ} (hlo : b 0 ≤ q * p) (hhi : q * p < b (Fin.last k)) : False := by
  rw [allModProdEqualsOne_iff_succ] at hall
  let S : Finset (Fin (k + 1)) := Finset.univ.filter (fun i => b i ≤ q * p)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩⟩
  let j := S.max' hS
  have hj_le : b j ≤ q * p := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hj_lt_last : j < Fin.last k := by
    by_contra hge
    have hj_eq : j = Fin.last k := le_antisymm (Fin.le_last j) (not_lt.mp hge)
    rw [hj_eq] at hj_le
    omega
  let i : Fin k := ⟨j.val, by
    have : j.val < (Fin.last k).val := hj_lt_last
    simpa using this⟩
  have hi_cast : i.castSucc = j := Fin.ext rfl
  have hi_succ_gt : q * p < b i.succ := by
    by_contra hle
    have hmem : i.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩
    have hle_max : i.succ ≤ j := Finset.le_max' S i.succ hmem
    have : j < i.succ := by rw [← hi_cast]; exact Fin.castSucc_lt_succ
    exact not_lt.mpr hle_max this
  have hqp_mem : q * p ∈ Finset.Ico (b i.castSucc) (b i.succ) := by
    rw [Finset.mem_Ico, hi_cast]
    exact ⟨hj_le, hi_succ_gt⟩
  exact not_dvd_prod_Ico_of_modEq_one hp (hall i) (q * p) hqp_mem (dvd_mul_left p q)

theorem exists_canonical_of_allModProdEqualsOne
    {p k : ℕ} (hk : 1 ≤ k) (hp : p.Prime) {b : Fin (k + 1) → ℕ}
    (hb_mono : StrictMono b) (hall : AllModProdEqualsOne p b) :
    ∃ m : ℕ,
      (∀ i : Fin (k + 1), m * p < b i ∧ b i ≤ (m + 1) * p) ∧
      StrictMono (fun i => b i - m * p) ∧
      CanonicalBoundaries p (fun i => b i - m * p) ∧
      AllModProdEqualsOne p (fun i => b i - m * p) := by
  let m := b 0 / p
  have hp_pos : 0 < p := hp.pos
  have hmp_le : m * p ≤ b 0 := by
    rw [mul_comm]
    exact Nat.mul_div_le (b 0) p
  have hb0_lt_last : b 0 < b (Fin.last k) :=
    hb_mono (by change (0 : ℕ) < k; omega)
  have hmp_lt : m * p < b 0 := by
    rcases lt_or_eq_of_le hmp_le with hlt | heq
    · exact hlt
    · exfalso
      exact no_multiple_in_range_of_allModProdEqualsOne hp hall
        (le_of_eq heq.symm) (heq ▸ hb0_lt_last)
  have hlast_le : b (Fin.last k) ≤ (m + 1) * p := by
    by_contra hgt
    have hlt_b0 : b 0 < (m + 1) * p := by
      have h1 := Nat.div_add_mod (b 0) p
      have h2 := Nat.mod_lt (b 0) hp_pos
      dsimp [m]
      nlinarith
    exact no_multiple_in_range_of_allModProdEqualsOne hp hall
      (le_of_lt hlt_b0) (not_le.mp hgt)
  have hrange : ∀ i : Fin (k + 1), m * p < b i ∧ b i ≤ (m + 1) * p := by
    intro i
    exact ⟨lt_of_lt_of_le hmp_lt (hb_mono.monotone (Fin.zero_le i)),
      le_trans (hb_mono.monotone (Fin.le_last i)) hlast_le⟩
  refine ⟨m, hrange, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only
    have hi := (hrange i).1
    have hlt := hb_mono hij
    omega
  · constructor
    · dsimp only
      have := (hrange 0).1
      omega
    · dsimp only
      have := (hrange (Fin.last k)).2
      have hmul : (m + 1) * p = m * p + p := by ring
      omega
  · rw [allModProdEqualsOne_iff_succ] at hall ⊢
    intro i
    have hi1 : m * p ≤ b i.castSucc := le_of_lt (hrange i.castSucc).1
    have hi2 : m * p ≤ b i.succ := le_of_lt (hrange i.succ).1
    have hshift :
        (∏ n ∈ Finset.Ico (b i.castSucc) (b i.succ), n) =
        (∏ n ∈ Finset.Ico (b i.castSucc - m * p) (b i.succ - m * p), (n + m * p)) := by
      have h1 : b i.castSucc - m * p + m * p = b i.castSucc := Nat.sub_add_cancel hi1
      have h2 : b i.succ - m * p + m * p = b i.succ := Nat.sub_add_cancel hi2
      conv_lhs => rw [← h1, ← h2]
      exact (Finset.prod_Ico_add' (fun n => n) (b i.castSucc - m * p) (b i.succ - m * p) (m * p)).symm
    have hmod_eq :
        (∏ n ∈ Finset.Ico (b i.castSucc - m * p) (b i.succ - m * p), (n + m * p)) ≡
        (∏ n ∈ Finset.Ico (b i.castSucc - m * p) (b i.succ - m * p), n) [MOD p] := by
      apply prod_modEq_of_forall
      intro x _
      show (x + m * p) % p = x % p
      exact Nat.add_mul_mod_self_right x m p
    exact hmod_eq.symm.trans (hshift ▸ hall i)

theorem nontrivial_of_canonical_ge_two
    {p k : ℕ} (hp : p.Prime) {b : Fin (k + 1) → ℕ}
    (hb_mono : StrictMono b) (hb0 : 2 ≤ b 0) (hblast : b (Fin.last k) ≤ p)
    (hall : AllModProdEqualsOne p b) :
    NontrivialBoundaries p b := by
  refine ⟨hb0, hblast, ?_⟩
  rw [allModProdEqualsOne_iff_succ] at hall
  have hstep : ∀ i : Fin k, b i.castSucc + 2 ≤ b i.succ := by
    intro i
    have hlt : b i.castSucc < b i.succ := hb_mono Fin.castSucc_lt_succ
    by_contra hle
    have heq : b i.succ = b i.castSucc + 1 := by omega
    have hi_prod : (∏ n ∈ Finset.Ico (b i.castSucc) (b i.succ), n) = b i.castSucc := by
      rw [heq, Nat.Ico_succ_singleton, Finset.prod_singleton]
    have hmod : b i.castSucc ≡ 1 [MOD p] := by
      rw [← hi_prod]
      exact hall i
    have hge2 : 2 ≤ b i.castSucc := le_trans hb0 (hb_mono.monotone (Fin.zero_le _))
    have hltp : b i.castSucc < p :=
      lt_of_lt_of_le hlt (le_trans (hb_mono.monotone (Fin.le_last _)) hblast)
    have hp2 : 2 ≤ p := hp.two_le
    have hm1 : b i.castSucc % p = b i.castSucc := Nat.mod_eq_of_lt hltp
    have hm2 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    change b i.castSucc % p = 1 % p at hmod
    omega
  intro i j hij
  have hlt_succ : i.val < k := by
    have : i.val < j.val := hij
    omega
  let i' : Fin k := ⟨i.val, hlt_succ⟩
  have hi'_cast : i'.castSucc = i := Fin.ext rfl
  have hi'_le_j : i'.succ ≤ j := by
    change i.val + 1 ≤ j.val
    exact hij
  have h1 := hstep i'
  rw [hi'_cast] at h1
  have h2 : b i'.succ ≤ b j := hb_mono.monotone hi'_le_j
  omega

theorem exists_nontrivial_of_succ
    {p k : ℕ} (hk : 1 ≤ k) (hp : p.Prime) {b : Fin (k + 2) → ℕ}
    (hb_mono : StrictMono b) (hall : AllModProdEqualsOne p b) :
    ∃ b' : Fin (k + 1) → ℕ, NontrivialBoundaries p b' ∧ AllModProdEqualsOne p b' := by
  obtain ⟨m, _, hc_mono, hc_can, hc_all⟩ :=
    exists_canonical_of_allModProdEqualsOne (by omega : 1 ≤ k + 1) hp hb_mono hall
  let c : Fin (k + 2) → ℕ := fun i => b i - m * p
  let b' : Fin (k + 1) → ℕ := fun i => c i.succ
  have hb'_mono : StrictMono b' := fun i j hij => hc_mono (Fin.succ_lt_succ_iff.mpr hij)
  have hb'0 : 2 ≤ b' 0 := by
    have h0 : 1 ≤ c 0 := hc_can.1
    have h1 : c 0 < c (0 : Fin (k + 1)).succ := hc_mono (Fin.succ_pos 0)
    change 2 ≤ c (0 : Fin (k + 1)).succ
    omega
  have hb'last : b' (Fin.last k) ≤ p := by
    change c (Fin.last k).succ ≤ p
    have : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
    rw [this]
    exact hc_can.2
  have hb'_all : AllModProdEqualsOne p b' := by
    rw [allModProdEqualsOne_iff_succ] at hc_all ⊢
    intro i
    have h := hc_all i.succ
    have hcast : i.succ.castSucc = i.castSucc.succ := Fin.succ_castSucc i
    rw [hcast] at h
    exact h
  exact ⟨b', nontrivial_of_canonical_ge_two hp hb'_mono hb'0 hb'last hb'_all, hb'_all⟩

/-! ## Wilson Reflection Symmetry Theorem -/

lemma neg_one_pow_sub_of_prime {p r : ℕ} [Fact p.Prime] (hr : r < p) :
    (-1 : ZMod p) ^ (p - 1 - r) = (-1 : ZMod p) ^ r := by
  have hp : p.Prime := Fact.out
  rcases hp.eq_two_or_odd with rfl | hodd
  · have hneg : (-1 : ZMod 2) = 1 := rfl
    rw [hneg, one_pow, one_pow]
  · have heven : Even (p - 1) := by
      rw [Nat.even_iff]
      omega
    have hsum : (p - 1 - r) + r = p - 1 := by omega
    have hmul : (-1 : ZMod p) ^ (p - 1 - r) * (-1 : ZMod p) ^ r = 1 := by
      rw [← pow_add, hsum]
      exact heven.neg_one_pow
    have hsq : (-1 : ZMod p) ^ r * (-1 : ZMod p) ^ r = 1 := by
      rw [← pow_add, ← two_mul]
      exact (even_two_mul r).neg_one_pow
    calc
      (-1 : ZMod p) ^ (p - 1 - r)
          = (-1 : ZMod p) ^ (p - 1 - r) * ((-1 : ZMod p) ^ r * (-1 : ZMod p) ^ r) := by
            rw [hsq, mul_one]
      _ = ((-1 : ZMod p) ^ (p - 1 - r) * (-1 : ZMod p) ^ r) * (-1 : ZMod p) ^ r := by ring
      _ = (-1 : ZMod p) ^ r := by rw [hmul, one_mul]

theorem wilson_factorial_reflection_zmod {p r : ℕ} [Fact p.Prime] (hr : r < p) :
    ((p - 1 - r)! : ZMod p) * (r ! : ZMod p) = (-1 : ZMod p) ^ (r + 1) := by
  have hp : p.Prime := Fact.out
  have hsplit : r ! * (∏ n ∈ Finset.Ico (r + 1) p, n) = (p - 1)! := by
    have h := factorial_mul_prod_Ico (a := r + 1) (b := p) (by omega) (by omega)
    simpa using h
  have hwilson : ((p - 1)! : ZMod p) = -1 := ZMod.wilsons_lemma p
  have hreindex :
      (∏ n ∈ Finset.Ico (r + 1) p, (n : ZMod p)) =
      ∏ j ∈ Finset.Ico 1 (p - r), (-(j : ZMod p)) := by
    refine Finset.prod_bij (fun n _ => p - n) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Ico] at hn ⊢
      omega
    · intro n₁ hn₁ n₂ hn₂ heq
      rw [Finset.mem_Ico] at hn₁ hn₂
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      refine ⟨p - j, ?_, by omega⟩
      rw [Finset.mem_Ico]
      omega
    · intro n hn
      rw [Finset.mem_Ico] at hn
      have hcast : ((p - n : ℕ) : ZMod p) = (p : ZMod p) - (n : ZMod p) :=
        Nat.cast_sub (le_of_lt hn.2)
      rw [hcast, ZMod.natCast_self, zero_sub, neg_neg]
  have hprod_neg :
      (∏ j ∈ Finset.Ico 1 (p - r), (-(j : ZMod p))) =
      (-1 : ZMod p) ^ (p - 1 - r) * ((p - 1 - r)! : ZMod p) := by
    have h1 : ∀ j : ℕ, -(j : ZMod p) = (-1 : ZMod p) * (j : ZMod p) := fun j => by ring
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
    have hlen : p - r - 1 = p - 1 - r := by omega
    rw [hlen]
    congr 1
    have hpr : p - r = (p - 1 - r) + 1 := by omega
    rw [hpr, ← Nat.cast_prod, prod_Ico_one_eq_factorial]
  have hmain : (r ! : ZMod p) * ((-1 : ZMod p) ^ r * ((p - 1 - r)! : ZMod p)) = -1 := by
    calc
      (r ! : ZMod p) * ((-1 : ZMod p) ^ r * ((p - 1 - r)! : ZMod p))
          = (r ! : ZMod p) * ((-1 : ZMod p) ^ (p - 1 - r) * ((p - 1 - r)! : ZMod p)) := by
            rw [neg_one_pow_sub_of_prime hr]
      _ = (r ! : ZMod p) * (∏ n ∈ Finset.Ico (r + 1) p, (n : ZMod p)) := by
            rw [hreindex, hprod_neg]
      _ = ((r ! * (∏ n ∈ Finset.Ico (r + 1) p, n) : ℕ) : ZMod p) := by push_cast; rfl
      _ = ((p - 1)! : ZMod p) := by rw [hsplit]
      _ = -1 := hwilson
  have hsq : (-1 : ZMod p) ^ r * (-1 : ZMod p) ^ r = 1 := by
    rw [← pow_add, ← two_mul]
    exact (even_two_mul r).neg_one_pow
  calc
    ((p - 1 - r)! : ZMod p) * (r ! : ZMod p)
        = ((-1 : ZMod p) ^ r * (-1 : ZMod p) ^ r) *
            (((p - 1 - r)! : ZMod p) * (r ! : ZMod p)) := by rw [hsq, one_mul]
    _ = (-1 : ZMod p) ^ r *
          ((r ! : ZMod p) * ((-1 : ZMod p) ^ r * ((p - 1 - r)! : ZMod p))) := by ring
    _ = (-1 : ZMod p) ^ r * (-1) := by rw [hmain]
    _ = (-1 : ZMod p) ^ (r + 1) := by rw [pow_succ]

theorem wilson_reflection_odd_eq {p r : ℕ} [Fact p.Prime] {c : ZMod p}
    (hr : r < p) (hodd : Odd r) (hrc : (r ! : ZMod p) = c) (hc : c * c = 1) :
    ((p - 1 - r)! : ZMod p) = c := by
  have h := wilson_factorial_reflection_zmod (p := p) hr
  have heven : Even (r + 1) := hodd.add_one
  rw [hrc, heven.neg_one_pow] at h
  calc
    ((p - 1 - r)! : ZMod p)
        = ((p - 1 - r)! : ZMod p) * (c * c) := by rw [hc, mul_one]
    _ = (((p - 1 - r)! : ZMod p) * c) * c := by ring
    _ = 1 * c := by rw [h]
    _ = c := one_mul c

theorem wilson_reflection_even_eq {p r : ℕ} [Fact p.Prime] {c : ZMod p}
    (hr : r < p) (heven : Even r) (hrc : (r ! : ZMod p) = c) (hc : c * c = -1) :
    ((p - 1 - r)! : ZMod p) = c := by
  have h := wilson_factorial_reflection_zmod (p := p) hr
  have hodd : Odd (r + 1) := heven.add_one
  rw [hrc, hodd.neg_one_pow] at h
  calc
    ((p - 1 - r)! : ZMod p)
        = ((p - 1 - r)! : ZMod p) * (-(c * c)) := by rw [hc, neg_neg, mul_one]
    _ = -(((p - 1 - r)! : ZMod p) * c) * c := by ring
    _ = -(-1) * c := by rw [h]
    _ = c := by ring

theorem wilson_reflection_modEq_one {p r : ℕ} (hp : p.Prime)
    (hr : r < p) (hodd : Odd r) (hmod : r ! ≡ 1 [MOD p]) :
    (p - 1 - r)! ≡ 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff] at hmod ⊢
  simp only [Nat.cast_one] at hmod ⊢
  exact wilson_reflection_odd_eq hr hodd hmod (one_mul 1)

theorem wilson_reflection_modEq_neg_one {p r : ℕ} (hp : p.Prime)
    (hr : r < p) (hodd : Odd r) (hmod : r ! ≡ p - 1 [MOD p]) :
    (p - 1 - r)! ≡ p - 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff] at hmod ⊢
  have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [hp1] at hmod ⊢
  exact wilson_reflection_odd_eq hr hodd hmod (by ring)

theorem allModProdEqualsOne_reflect
    {p k : ℕ} {b : Fin (k + 1) → ℕ}
    (hb_mono : StrictMono b) (hb_can : CanonicalBoundaries p b)
    (hall : AllModProdEqualsOne p b)
    (heven : ∀ i : Fin k, Even (b i.succ - b i.castSucc)) :
    StrictMono (fun i : Fin (k + 1) => p + 1 - b i.rev) ∧
    CanonicalBoundaries p (fun i : Fin (k + 1) => p + 1 - b i.rev) ∧
    AllModProdEqualsOne p (fun i : Fin (k + 1) => p + 1 - b i.rev) := by
  have hb_ge : ∀ i : Fin (k + 1), 1 ≤ b i := fun i =>
    le_trans hb_can.1 (hb_mono.monotone (Fin.zero_le i))
  have hb_le : ∀ i : Fin (k + 1), b i ≤ p := fun i =>
    le_trans (hb_mono.monotone (Fin.le_last i)) hb_can.2
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    dsimp only
    have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    have hlt := hb_mono hrev
    have hle := hb_le i.rev
    omega
  · constructor
    · dsimp only
      have := hb_le (0 : Fin (k + 1)).rev
      omega
    · dsimp only
      have := hb_ge (Fin.last k).rev
      omega
  · rw [allModProdEqualsOne_iff_succ] at hall ⊢
    intro i
    let j : Fin k := i.rev
    have hrev_cast : i.castSucc.rev = j.succ := Fin.rev_castSucc i
    have hrev_succ : i.succ.rev = j.castSucc := Fin.rev_succ i
    rw [hrev_cast, hrev_succ]
    have hj_lt : b j.castSucc < b j.succ := hb_mono Fin.castSucc_lt_succ
    have hj_le : b j.succ ≤ p := hb_le j.succ
    have hj_ge : 1 ≤ b j.castSucc := hb_ge j.castSucc
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have hbij :
        (∏ n ∈ Finset.Ico (p + 1 - b j.succ) (p + 1 - b j.castSucc), (n : ZMod p)) =
        ∏ m ∈ Finset.Ico (b j.castSucc) (b j.succ), (-(m : ZMod p)) := by
      refine Finset.prod_bij (fun n _ => p - n) ?_ ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_Ico] at hn ⊢
        omega
      · intro n₁ hn₁ n₂ hn₂ heq
        rw [Finset.mem_Ico] at hn₁ hn₂
        omega
      · intro m hm
        rw [Finset.mem_Ico] at hm
        refine ⟨p - m, ?_, by omega⟩
        rw [Finset.mem_Ico]
        omega
      · intro n hn
        rw [Finset.mem_Ico] at hn
        have hnp : n ≤ p := by omega
        rw [Nat.cast_sub hnp, ZMod.natCast_self, zero_sub, neg_neg]
    rw [hbij]
    have hneg : ∀ m : ℕ, -(m : ZMod p) = (-1 : ZMod p) * (m : ZMod p) := fun m => by ring
    simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
    rw [(heven j).neg_one_pow, one_mul]
    have hj_mod := hall j
    rw [← ZMod.natCast_eq_natCast_iff] at hj_mod
    simpa using hj_mod

/-! ## Bridge to the Noll–Simmons Variant -/

theorem noll_simmons_of_allModProdEqualsOne
    {p k : ℕ} (hp : p.Prime) {b : Fin (k + 1) → ℕ}
    (hb_mono : StrictMono b) (hb_can : CanonicalBoundaries p b)
    (hall : AllModProdEqualsOne p b) :
    NollSimmonsCollision p (fun i : Fin (k + 1) => b i - 1) := by
  have hb_ge : ∀ i : Fin (k + 1), 1 ≤ b i := fun i =>
    le_trans hb_can.1 (hb_mono.monotone (Fin.zero_le i))
  have hb_le : ∀ i : Fin (k + 1), b i ≤ p := fun i =>
    le_trans (hb_mono.monotone (Fin.le_last i)) hb_can.2
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    dsimp only
    have hi := hb_ge i
    have hlt := hb_mono hij
    omega
  · intro i
    dsimp only
    have := hb_ge i
    have := hb_le i
    omega
  · exact (allModProdEqualsOne_iff_factorial_modEq hp hb_mono hb_can).mp hall

theorem noll_simmons_prepend_zero
    {p k : ℕ} (hp : p.Prime) {b : Fin (k + 1) → ℕ}
    (hb_mono : StrictMono b) (hb0 : 2 ≤ b 0) (hblast : b (Fin.last k) ≤ p)
    (hall : AllModProdEqualsOne p b) (hmod1 : (b 0 - 1)! ≡ 1 [MOD p]) :
    NollSimmonsCollision p (Fin.cons (α := fun _ => ℕ) 0 (fun i : Fin (k + 1) => b i - 1)) := by
  have hns := noll_simmons_of_allModProdEqualsOne hp hb_mono ⟨by omega, hblast⟩ hall
  let Q : Fin (k + 2) → ℕ := Fin.cons (α := fun _ => ℕ) 0 (fun i : Fin (k + 1) => b i - 1)
  change NollSimmonsCollision p Q
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases ?_ ?_ j
      · intro h; exact (lt_irrefl _ h).elim
      · intro j' _
        simp only [Q, Fin.cons_zero, Fin.cons_succ]
        have : 2 ≤ b j' := le_trans hb0 (hb_mono.monotone (Fin.zero_le j'))
        omega
    · intro i'
      refine Fin.cases ?_ ?_ j
      · intro h; exact (not_lt.mpr (Fin.zero_le i'.succ) h).elim
      · intro j' h
        simp only [Q, Fin.cons_succ]
        exact hns.1 (Fin.succ_lt_succ_iff.mp h)
  · intro i
    refine Fin.cases ?_ ?_ i
    · simpa [Q] using hp.pos
    · intro i'
      simpa [Q] using hns.2.1 i'
  · have h_all_one : ∀ i : Fin (k + 2), (Q i)! ≡ 1 [MOD p] := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simp [Q, Nat.ModEq.refl]
      · intro j
        simp only [Q, Fin.cons_succ]
        exact (hns.2.2 j 0).trans hmod1
    intro i j
    exact (h_all_one i).trans (h_all_one j).symm

/-! ## Infinitely Many Primes for k = 3 (|I_i| ≥ 2) and Noll–Simmons k = 5 -/

lemma infinitely_many_primes_k3_aux (N : ℕ) :
    ∃ (p : ℕ) (_ : p.Prime) (_ : N < p) (b : Fin 4 → ℕ),
      b 0 = 2 ∧ NontrivialBoundaries p b ∧ AllModProdEqualsOne p b := by
  let r : ℕ := 30 * N + 7
  have hr_ge7 : 7 ≤ r := by omega
  have hr_odd : Odd r := ⟨15 * N + 3, by omega⟩
  have hsub_ne_one : r.factorial - 1 ≠ 1 := by
    have h7 : (7 : ℕ).factorial ≤ r.factorial := Nat.factorial_le hr_ge7
    have h7val : (7 : ℕ).factorial = 5040 := by decide
    omega
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hsub_ne_one
  have hp_gt_r : r < p := by
    by_contra hle
    have h1 : p ∣ r.factorial := hp.dvd_factorial.mpr (not_lt.mp hle)
    have h2 : p ∣ r.factorial - (r.factorial - 1) := Nat.dvd_sub h1 hpdvd
    have hpos : 1 ≤ r.factorial := Nat.factorial_pos r
    have h3 : r.factorial - (r.factorial - 1) = 1 := by omega
    rw [h3] at h2
    exact hp.not_dvd_one h2
  have hp_ne_r1 : p ≠ r + 1 := by
    intro heq
    have h2dvd : 2 ∣ p := by rw [heq]; exact ⟨15 * N + 4, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd
    omega
  have hp_ne_r2 : p ≠ r + 2 := by
    intro heq
    have h3dvd : 3 ∣ p := by rw [heq]; exact ⟨10 * N + 3, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3dvd
    omega
  have hp_ne_2r1 : p ≠ 2 * r + 1 := by
    intro heq
    have h5dvd : 5 ∣ p := by rw [heq]; exact ⟨12 * N + 3, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h5dvd
    omega
  have hp_odd : Odd p := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · omega
    · exact Nat.odd_iff.mpr hodd
  have hr_mod : r.factorial ≡ 1 [MOD p] := by
    obtain ⟨t, ht⟩ := hpdvd
    have hpos : 1 ≤ r.factorial := Nat.factorial_pos r
    have h1 : r.factorial = 1 + p * t := by omega
    rw [h1]
    change (1 + p * t) % p = 1 % p
    exact Nat.add_mul_mod_self_left 1 p t
  have href_mod : (p - 1 - r).factorial ≡ 1 [MOD p] :=
    wilson_reflection_modEq_one hp hp_gt_r hr_odd hr_mod
  have h1_mod : (1 : ℕ).factorial ≡ 1 [MOD p] := Nat.ModEq.refl 1
  have hp2_mod : (p - 2).factorial ≡ 1 [MOD p] := by
    have h := wilson_reflection_modEq_one hp (r := 1) (by omega) ⟨0, rfl⟩ h1_mod
    have hsub : p - 1 - 1 = p - 2 := by omega
    rwa [hsub] at h
  let s : ℕ := min r (p - 1 - r)
  have hs_odd : Odd s := by
    dsimp only [s]
    rcases le_total r (p - 1 - r) with hle | hle
    · rw [min_eq_left hle]; exact hr_odd
    · rw [min_eq_right hle]
      obtain ⟨kp, hkp⟩ := hp_odd
      obtain ⟨kr, hkr⟩ := hr_odd
      exact ⟨kp - kr - 1, by omega⟩
  have hs_ge3 : 3 ≤ s := by
    dsimp only [s]
    rcases le_total r (p - 1 - r) with hle | hle
    · rw [min_eq_left hle]; omega
    · rw [min_eq_right hle]
      obtain ⟨kp, hkp⟩ := hp_odd
      obtain ⟨kr, hkr⟩ := hr_odd
      omega
  have hs_gap : s + 2 ≤ p - 1 - s := by
    dsimp only [s]
    obtain ⟨kp, hkp⟩ := hp_odd
    obtain ⟨kr, hkr⟩ := hr_odd
    rcases le_total r (p - 1 - r) with hle | hle
    · rw [min_eq_left hle]; omega
    · rw [min_eq_right hle]; omega
  have hs_mod : s.factorial ≡ 1 [MOD p] := by
    dsimp only [s]
    rcases le_total r (p - 1 - r) with hle | hle
    · rw [min_eq_left hle]; exact hr_mod
    · rw [min_eq_right hle]; exact href_mod
  have hs_ref_mod : (p - 1 - s).factorial ≡ 1 [MOD p] :=
    wilson_reflection_modEq_one hp (by omega) hs_odd hs_mod
  let b : Fin 4 → ℕ := ![2, s + 1, p - s, p - 1]
  have hb_nontriv : NontrivialBoundaries p b := by
    refine ⟨by simp [b], by simp [b], ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [b] <;> omega
  have hb_mono : StrictMono b := strictMono_of_nontrivial hb_nontriv
  have hb_can : CanonicalBoundaries p b := canonical_of_nontrivial hb_nontriv
  have hb_fact : ∀ i : Fin 4, (b i - 1).factorial ≡ 1 [MOD p] := by
    intro i
    fin_cases i
    · simpa [b] using h1_mod
    · simpa [b] using hs_mod
    · have hsub : p - s - 1 = p - 1 - s := by omega
      simpa [b, hsub] using hs_ref_mod
    · have hsub : p - 1 - 1 = p - 2 := by omega
      simpa [b, hsub] using hp2_mod
  have hb_all : AllModProdEqualsOne p b :=
    (allModProdEqualsOne_iff_factorial_modEq hp hb_mono hb_can).mpr fun i j =>
      (hb_fact i).trans (hb_fact j).symm
  exact ⟨p, hp, by omega, b, rfl, hb_nontriv, hb_all⟩

theorem infinitely_many_primes_k3 (N : ℕ) :
    ∃ (p : ℕ) (_ : p.Prime) (_ : N < p) (b : Fin 4 → ℕ),
      NontrivialBoundaries p b ∧ AllModProdEqualsOne p b := by
  obtain ⟨p, hp, hNp, b, _, hb_nontriv, hb_all⟩ := infinitely_many_primes_k3_aux N
  exact ⟨p, hp, hNp, b, hb_nontriv, hb_all⟩

theorem infinitely_many_primes_noll_simmons_5 (N : ℕ) :
    ∃ (p : ℕ) (_ : p.Prime) (_ : N < p) (Q : Fin 5 → ℕ),
      NollSimmonsCollision p Q := by
  obtain ⟨p, hp, hNp, b, hb0, hb_nontriv, hb_all⟩ := infinitely_many_primes_k3_aux N
  have hb0_eq : (b 0 - 1)! ≡ 1 [MOD p] := by
    rw [hb0]
    exact Nat.ModEq.refl 1
  exact ⟨p, hp, hNp, Fin.cons (α := fun _ => ℕ) 0 (fun i => b i - 1),
    noll_simmons_prepend_zero hp (strictMono_of_nontrivial hb_nontriv)
      hb_nontriv.1 hb_nontriv.2.1 hb_all hb0_eq⟩

end Erdos1056
