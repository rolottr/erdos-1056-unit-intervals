import Erdos1056.Theory
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement

open Nat Finset

namespace Erdos1056

/-! ## Certified Fast Binary-Tree Modular Product Evaluator -/

/-- Product of 8 consecutive natural numbers in a balanced tree (reduces kernel overhead). -/
def prod8 (a : ℕ) : ℕ :=
  ((a * (a + 1)) * ((a + 2) * (a + 3))) * (((a + 4) * (a + 5)) * ((a + 6) * (a + 7)))

/-- Product of 16 consecutive natural numbers. -/
def prod16 (a : ℕ) : ℕ :=
  prod8 a * prod8 (a + 8)

/-- Product of 32 consecutive natural numbers. -/
def prod32 (a : ℕ) : ℕ :=
  prod16 a * prod16 (a + 16)

/-- Product of 64 consecutive natural numbers. -/
def prod64 (a : ℕ) : ℕ :=
  prod32 a * prod32 (a + 32)

/-- Modular product of `32 * 2^d` consecutive natural numbers starting at `a`, modulo `p`. -/
def modProd32Pow2 (p : ℕ) : ℕ → ℕ → ℕ
  | 0, a => prod32 a % p
  | d + 1, a => (modProd32Pow2 p d a * modProd32Pow2 p d (a + 32 * 2 ^ d)) % p

/-- Modular product of `64 * 2^d` consecutive natural numbers starting at `a`, modulo `p`. -/
def modProd64Pow2 (p : ℕ) : ℕ → ℕ → ℕ
  | 0, a => prod64 a % p
  | d + 1, a => (modProd64Pow2 p d a * modProd64Pow2 p d (a + 64 * 2 ^ d)) % p

/-- Modular product of `n` consecutive natural numbers starting at `a`, modulo `p`. -/
def modProdSmall (p a : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | n + 1 => (modProdSmall p a n * (a + n)) % p

/--
Fast branch-light modular product of `Finset.Ico a (a + len)` modulo `p`,
decomposing `len` into power-of-two blocks of 32 numbers plus a remainder `< 32`.
Recursion depth is `O(log len)`, avoiding `maxRecDepth` blowup in the Lean kernel.
-/
def modProdFast (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, len => modProdSmall p a len
  | d + 1, a, len =>
    let step := 32 * 2 ^ d
    if step ≤ len then
      (modProd32Pow2 p d a * modProdFast p d (a + step) (len - step)) % p
    else
      modProdFast p d a len

lemma prod8_eq (a : ℕ) : prod8 a = ∏ n ∈ Finset.Ico a (a + 8), n := by
  have h1 : a + 8 = (a + 7) + 1 := by omega
  have h2 : a + 7 = (a + 6) + 1 := by omega
  have h3 : a + 6 = (a + 5) + 1 := by omega
  have h4 : a + 5 = (a + 4) + 1 := by omega
  have h5 : a + 4 = (a + 3) + 1 := by omega
  have h6 : a + 3 = (a + 2) + 1 := by omega
  have h7 : a + 2 = (a + 1) + 1 := by omega
  rw [h1, Finset.prod_Ico_succ_top (by omega)]
  rw [h2, Finset.prod_Ico_succ_top (by omega)]
  rw [h3, Finset.prod_Ico_succ_top (by omega)]
  rw [h4, Finset.prod_Ico_succ_top (by omega)]
  rw [h5, Finset.prod_Ico_succ_top (by omega)]
  rw [h6, Finset.prod_Ico_succ_top (by omega)]
  rw [h7, Finset.prod_Ico_succ_top (by omega)]
  rw [Finset.prod_Ico_succ_top (le_refl a), Finset.Ico_self, Finset.prod_empty, one_mul]
  unfold prod8
  ring

lemma prod16_eq (a : ℕ) : prod16 a = ∏ n ∈ Finset.Ico a (a + 16), n := by
  unfold prod16
  rw [prod8_eq a, prod8_eq (a + 8)]
  have h := Finset.prod_Ico_consecutive (f := fun n : ℕ => n) (m := a) (n := a + 8) (k := a + 16)
    (by omega) (by omega)
  have h16 : a + 8 + 8 = a + 16 := by omega
  rw [h16]
  exact h

lemma prod32_eq (a : ℕ) : prod32 a = ∏ n ∈ Finset.Ico a (a + 32), n := by
  unfold prod32
  rw [prod16_eq a, prod16_eq (a + 16)]
  have h := Finset.prod_Ico_consecutive (f := fun n : ℕ => n) (m := a) (n := a + 16) (k := a + 32)
    (by omega) (by omega)
  have h32 : a + 16 + 16 = a + 32 := by omega
  rw [h32]
  exact h

lemma modProd32Pow2_eq (p d a : ℕ) :
    modProd32Pow2 p d a = (∏ n ∈ Finset.Ico a (a + 32 * 2 ^ d), n) % p := by
  induction d generalizing a with
  | zero =>
    simp [modProd32Pow2, prod32_eq]
  | succ d ih =>
    simp only [modProd32Pow2]
    rw [ih a, ih (a + 32 * 2 ^ d), ← Nat.mul_mod]
    have hsplit := Finset.prod_Ico_consecutive (f := fun n : ℕ => n)
      (m := a) (n := a + 32 * 2 ^ d) (k := a + 32 * 2 ^ (d + 1))
      (by omega) (by ring_nf; omega)
    have hsum : a + 32 * 2 ^ d + 32 * 2 ^ d = a + 32 * 2 ^ (d + 1) := by ring
    rw [hsum, hsplit]

lemma modProdSmall_eq (p a n : ℕ) :
    modProdSmall p a n = (∏ k ∈ Finset.Ico a (a + n), k) % p := by
  induction n with
  | zero => simp [modProdSmall]
  | succ n ih =>
    simp only [modProdSmall]
    rw [ih, ← Nat.add_assoc, Finset.prod_Ico_succ_top (by omega), Nat.mod_mul_mod]

theorem modProdFast_eq (p d a len : ℕ) :
    modProdFast p d a len = (∏ n ∈ Finset.Ico a (a + len), n) % p := by
  induction d generalizing a len with
  | zero => exact modProdSmall_eq p a len
  | succ d ih =>
    simp only [modProdFast]
    split_ifs with hle
    · rw [modProd32Pow2_eq p d a, ih (a + 32 * 2 ^ d) (len - 32 * 2 ^ d), ← Nat.mul_mod]
      have hsum : a + 32 * 2 ^ d + (len - 32 * 2 ^ d) = a + len := by omega
      rw [hsum]
      have hsplit := Finset.prod_Ico_consecutive (f := fun n : ℕ => n)
        (m := a) (n := a + 32 * 2 ^ d) (k := a + len) (by omega) (by omega)
      rw [hsplit]
    · exact ih a len

lemma modEq_one_of_modProdFast {p d a b : ℕ} (hab : a ≤ b)
    (h : modProdFast p d a (b - a) = 1 % p) :
    (∏ n ∈ Finset.Ico a b, n) ≡ 1 [MOD p] := by
  change (∏ n ∈ Finset.Ico a b, n) % p = 1 % p
  rw [← h, modProdFast_eq, Nat.add_sub_of_le hab]

lemma factorial_modEq_of_modProdFast {p d r c : ℕ}
    (h : modProdFast p d 1 r = c % p) :
    r ! ≡ c [MOD p] := by
  change r ! % p = c % p
  rw [← prod_Ico_one_eq_factorial, show r + 1 = 1 + r by omega, ← modProdFast_eq p d 1 r]
  exact h

lemma factorial_step_of_modProdFast {p d a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hprev : (a - 1)! ≡ c [MOD p])
    (hseg : modProdFast p d a (b - a) = 1 % p) :
    (b - 1)! ≡ c [MOD p] := by
  have h1 : (∏ n ∈ Finset.Ico a b, n) ≡ 1 [MOD p] := modEq_one_of_modProdFast hab hseg
  rw [← factorial_mul_prod_Ico ha hab]
  simpa using hprev.mul h1

/--
64-wide leaf variant of `modProdFast` for verifying intervals of length up to `10^6+`
in the Lean kernel with half the recursive calls.
-/
def modProdFast64 (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, len => modProdFast p 1 a len
  | d + 1, a, len =>
    let step := 64 * 2 ^ d
    if step ≤ len then
      (modProd64Pow2 p d a * modProdFast64 p d (a + step) (len - step)) % p
    else
      modProdFast64 p d a len

lemma prod64_eq (a : ℕ) : prod64 a = ∏ n ∈ Finset.Ico a (a + 64), n := by
  unfold prod64
  rw [prod32_eq a, prod32_eq (a + 32)]
  have h := Finset.prod_Ico_consecutive (f := fun n : ℕ => n) (m := a) (n := a + 32) (k := a + 64)
    (by omega) (by omega)
  have h64 : a + 32 + 32 = a + 64 := by omega
  rw [h64]
  exact h

lemma modProd64Pow2_eq (p d a : ℕ) :
    modProd64Pow2 p d a = (∏ n ∈ Finset.Ico a (a + 64 * 2 ^ d), n) % p := by
  induction d generalizing a with
  | zero => simp [modProd64Pow2, prod64_eq]
  | succ d ih =>
    simp only [modProd64Pow2]
    rw [ih a, ih (a + 64 * 2 ^ d), ← Nat.mul_mod]
    have hsplit := Finset.prod_Ico_consecutive (f := fun n : ℕ => n)
      (m := a) (n := a + 64 * 2 ^ d) (k := a + 64 * 2 ^ (d + 1))
      (by omega) (by ring_nf; omega)
    have hsum : a + 64 * 2 ^ d + 64 * 2 ^ d = a + 64 * 2 ^ (d + 1) := by ring
    rw [hsum, hsplit]

theorem modProdFast64_eq (p d a len : ℕ) :
    modProdFast64 p d a len = (∏ n ∈ Finset.Ico a (a + len), n) % p := by
  induction d generalizing a len with
  | zero => exact modProdFast_eq p 1 a len
  | succ d ih =>
    simp only [modProdFast64]
    split_ifs with hle
    · rw [modProd64Pow2_eq p d a, ih (a + 64 * 2 ^ d) (len - 64 * 2 ^ d), ← Nat.mul_mod]
      have hsum : a + 64 * 2 ^ d + (len - 64 * 2 ^ d) = a + len := by omega
      rw [hsum]
      have hsplit := Finset.prod_Ico_consecutive (f := fun n : ℕ => n)
        (m := a) (n := a + 64 * 2 ^ d) (k := a + len) (by omega) (by omega)
      rw [hsplit]
    · exact ih a len

lemma modEq_one_of_modProdFast64 {p d a b : ℕ} (hab : a ≤ b)
    (h : modProdFast64 p d a (b - a) = 1 % p) :
    (∏ n ∈ Finset.Ico a b, n) ≡ 1 [MOD p] := by
  change (∏ n ∈ Finset.Ico a b, n) % p = 1 % p
  rw [← h, modProdFast64_eq, Nat.add_sub_of_le hab]

lemma factorial_modEq_of_modProdFast64 {p d r c : ℕ}
    (h : modProdFast64 p d 1 r = c % p) :
    r ! ≡ c [MOD p] := by
  change r ! % p = c % p
  rw [← prod_Ico_one_eq_factorial, show r + 1 = 1 + r by omega, ← modProdFast64_eq p d 1 r]
  exact h

lemma factorial_step_of_modProdFast64 {p d a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hprev : (a - 1)! ≡ c [MOD p])
    (hseg : modProdFast64 p d a (b - a) = 1 % p) :
    (b - 1)! ≡ c [MOD p] := by
  have h1 : (∏ n ∈ Finset.Ico a b, n) ≡ 1 [MOD p] := modEq_one_of_modProdFast64 hab hseg
  rw [← factorial_mul_prod_Ico ha hab]
  simpa using hprev.mul h1

lemma factorial_step_back_of_modProdFast64 {p d a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hnext : (b - 1)! ≡ c [MOD p])
    (hseg : modProdFast64 p d a (b - a) = 1 % p) :
    (a - 1)! ≡ c [MOD p] := by
  have h1 : (∏ n ∈ Finset.Ico a b, n) ≡ 1 [MOD p] := modEq_one_of_modProdFast64 hab hseg
  have h2 : (a - 1)! ≡ (a - 1)! * (∏ n ∈ Finset.Ico a b, n) [MOD p] := by
    simpa using (Nat.ModEq.refl (a - 1)!).mul h1.symm
  rw [factorial_mul_prod_Ico ha hab] at h2
  exact h2.trans hnext

lemma wilson_p_sub_one_modEq {p : ℕ} (hp : p.Prime) : (p - 1)! ≡ p - 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [ZMod.wilsons_lemma p, Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]

lemma factorial_mul_step_modProdFast64 {p d a b c seg c' : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hprev : (a - 1)! ≡ c [MOD p])
    (hseg : modProdFast64 p d a (b - a) = seg)
    (hcomb : (c * seg) % p = c' % p) :
    (b - 1)! ≡ c' [MOD p] := by
  have h1 : (∏ n ∈ Finset.Ico a b, n) % p = seg := by
    rw [← hseg, modProdFast64_eq, Nat.add_sub_of_le hab]
  have h2 : (∏ n ∈ Finset.Ico a b, n) ≡ seg [MOD p] := by
    change (∏ n ∈ Finset.Ico a b, n) % p = seg % p
    rw [h1, ← h1, Nat.mod_mod]
  rw [← factorial_mul_prod_Ico ha hab]
  exact (hprev.mul h2).trans hcomb

/-! ## Certified Fast Lucas Primality Test (Zero `native_decide`) -/

/-- Fuel-bounded binary modular exponentiation `acc * base ^ exp mod m`. -/
def modPowAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, base, exp, acc =>
    if exp == 0 then acc % m
    else
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc % m
      modPowAux m fuel ((base * base) % m) (exp / 2) acc'

/-- Compute `base ^ exp % m` using `fuel` bits of binary exponentiation. -/
def modPow (base exp m fuel : ℕ) : ℕ :=
  modPowAux m fuel (base % m) exp (1 % m)

lemma modPowAux_eq (m fuel base exp acc : ℕ) (h : exp < 2 ^ fuel) :
    modPowAux m fuel base exp acc = (acc * base ^ exp) % m := by
  induction fuel generalizing base exp acc with
  | zero =>
    have hexp : exp = 0 := by simp at h; omega
    subst hexp
    simp [modPowAux]
  | succ fuel ih =>
    simp only [modPowAux]
    by_cases h0 : exp = 0
    · subst h0
      simp
    · have hbeq : (exp == 0) = false := by simp [h0]
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hdiv : exp / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih _ _ _ hdiv]
      by_cases hodd : exp % 2 = 1
      · have hodd_b : (exp % 2 == 1) = true := by simp [hodd]
        rw [hodd_b]
        simp only [↓reduceIte]
        have hexp : exp = 2 * (exp / 2) + 1 := by omega
        change acc * base % m * (base * base % m) ^ (exp / 2) ≡ acc * base ^ exp [MOD m]
        have h1 : acc * base % m * (base * base % m) ^ (exp / 2) ≡
            (acc * base) * (base * base) ^ (exp / 2) [MOD m] :=
          (Nat.mod_modEq (acc * base) m).mul ((Nat.mod_modEq (base * base) m).pow (exp / 2))
        have h2 : (acc * base) * (base * base) ^ (exp / 2) = acc * base ^ exp := by
          conv_rhs => rw [hexp, pow_add, pow_one, pow_mul, sq]
          ring
        rw [h2] at h1
        exact h1
      · have hodd_b : (exp % 2 == 1) = false := by simp [hodd]
        rw [hodd_b]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hexp : exp = 2 * (exp / 2) := by omega
        change acc % m * (base * base % m) ^ (exp / 2) ≡ acc * base ^ exp [MOD m]
        have h1 : acc % m * (base * base % m) ^ (exp / 2) ≡
            acc * (base * base) ^ (exp / 2) [MOD m] :=
          (Nat.mod_modEq acc m).mul ((Nat.mod_modEq (base * base) m).pow (exp / 2))
        have h2 : acc * (base * base) ^ (exp / 2) = acc * base ^ exp := by
          conv_rhs => rw [hexp, pow_mul, sq]
        rw [h2] at h1
        exact h1

theorem modPow_eq (base exp m fuel : ℕ) (h : exp < 2 ^ fuel) :
    modPow base exp m fuel = base ^ exp % m := by
  unfold modPow
  rw [modPowAux_eq m fuel (base % m) exp (1 % m) h]
  rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, one_mul]

lemma mem_of_prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ {fs : List ℕ}, (∀ r ∈ fs, r.Prime) → q ∣ fs.prod → q ∈ fs
  | [], _, hdvd => by
    simp only [List.prod_nil] at hdvd
    exact (hq.not_dvd_one hdvd).elim
  | r :: rs, hprimes, hdvd => by
    simp only [List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqr | hqrs
    · have hr : r.Prime := hprimes r (List.mem_cons_self ..)
      have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp hqr
      rw [heq]
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem r
        (mem_of_prime_dvd_list_prod hq (fun x hx => hprimes x (List.mem_cons_of_mem r hx)) hqrs)

/--
Lucas primality theorem: if `2 ≤ p`, `fs` is a list of primes with `fs.prod = p - 1`,
`a ^ (p - 1) ≡ 1 [MOD p]`, and `a ^ ((p - 1) / q) ≢ 1 [MOD p]` for every `q ∈ fs`,
then `p` is prime.
-/
theorem prime_of_lucas {p a fuel : ℕ} {fs : List ℕ}
    (hp2 : 2 ≤ p)
    (hfuel : p - 1 < 2 ^ fuel)
    (hprod : fs.prod = p - 1)
    (hprimes : ∀ q ∈ fs, q.Prime)
    (hfermat : modPow a (p - 1) p fuel = 1)
    (hcheck : ∀ q ∈ fs, modPow a ((p - 1) / q) p fuel ≠ 1) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have hmod1 : (a : ZMod p) ^ (p - 1) = 1 := by
    have hm : a ^ (p - 1) % p = 1 := by
      rw [← modPow_eq a (p - 1) p fuel hfuel]; exact hfermat
    have hmeq : a ^ (p - 1) ≡ 1 [MOD p] := by
      change a ^ (p - 1) % p = 1 % p
      rw [hm, Nat.mod_eq_of_lt (by omega : 1 < p)]
    simpa [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmeq
  have hunit : IsUnit (a : ZMod p) := by
    have hsplit : (a : ZMod p) * (a : ZMod p) ^ (p - 2) = 1 := by
      calc
        (a : ZMod p) * (a : ZMod p) ^ (p - 2)
            = (a : ZMod p) ^ (p - 2 + 1) := (pow_succ' (a : ZMod p) (p - 2)).symm
        _ = (a : ZMod p) ^ (p - 1) := by congr 1; omega
        _ = 1 := hmod1
    exact isUnit_iff_exists_inv.mpr ⟨(a : ZMod p) ^ (p - 2), hsplit⟩
  obtain ⟨u, hu⟩ := hunit
  have hu_pow : u ^ (p - 1) = 1 := by
    apply Units.ext
    simpa [hu] using hmod1
  have hdvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_pos : 0 < orderOf u := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hord_eq : orderOf u = p - 1 := by
    by_contra hne
    have hlt : orderOf u < p - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
    obtain ⟨m, hm⟩ := hdvd
    have hm_gt1 : 1 < m := by nlinarith
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hqp : q ∣ p - 1 := dvd_trans hqm ⟨orderOf u, by linarith⟩
    have hq_mem : q ∈ fs := mem_of_prime_dvd_list_prod hq hprimes (hprod.symm ▸ hqp)
    have hord_dvd_div : orderOf u ∣ (p - 1) / q := by
      obtain ⟨t, ht⟩ := hqm
      refine ⟨t, ?_⟩
      have hmul : p - 1 = (orderOf u * t) * q := by rw [hm, ht]; ring
      rw [hmul, Nat.mul_div_cancel _ hq.pos]
    have hu_div : u ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_div
    have ha_div : (a : ZMod p) ^ ((p - 1) / q) = 1 := by
      have := congrArg Units.val hu_div
      simpa [hu] using this
    have hmeq : a ^ ((p - 1) / q) ≡ 1 [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa using ha_div
    have hmod_div : a ^ ((p - 1) / q) % p = 1 := by
      change a ^ ((p - 1) / q) % p = 1 % p at hmeq
      rw [hmeq, Nat.mod_eq_of_lt (by omega : 1 < p)]
    have hfuel_div : (p - 1) / q < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    have hmp : modPow a ((p - 1) / q) p fuel = 1 := by
      rw [modPow_eq a ((p - 1) / q) p fuel hfuel_div]
      exact hmod_div
    exact hcheck q hq_mem hmp
  have hlag : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [hord_eq, ZMod.card_units_eq_totient] at hlag
  have htot_le : p - 1 ≤ Nat.totient p := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hlag
  have htot_lt : Nat.totient p < p := Nat.totient_lt p (by omega)
  exact (Nat.totient_eq_iff_prime (by omega)).mp (by omega)

end Erdos1056
