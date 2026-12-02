import Mathlib

/-!
# Turán–Kubilius: counting lemmas (Euler)

Counts of `n ≤ S` with `p ^ ν ∥ n`, and of `n ≤ S` with `p ^ ν ∥ n` and `p' ^ ν' ∥ n`.
-/

namespace TuriMath.TuranKubilius.Aux

open Finset

/-- indicator of `v_p(n) = ν` -/
noncomputable def ind (p ν n : ℕ) : ℝ := if n.factorization p = ν then 1 else 0

/-- indicator of `m ∣ n` -/
noncomputable def dv (m n : ℕ) : ℝ := if m ∣ n then 1 else 0

/-- `1 / p^ν * (1 - 1/p)` -/
noncomputable def al (p ν : ℕ) : ℝ := ((p : ℝ) ^ ν)⁻¹ * (1 - (p : ℝ)⁻¹)

lemma ind_eq {p ν n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    ind p ν n = dv (p ^ ν) n - dv (p ^ (ν + 1)) n := by
  simp only [ind, dv, hp.pow_dvd_iff_le_factorization hn]
  by_cases h1 : n.factorization p = ν
  · have : ν ≤ n.factorization p := h1.ge
    have h2 : ¬ ν + 1 ≤ n.factorization p := by omega
    simp [h1, h2]
  · by_cases h3 : ν ≤ n.factorization p
    · have : ν + 1 ≤ n.factorization p := by omega
      simp [h1, h3, this]
    · have : ¬ ν + 1 ≤ n.factorization p := by omega
      simp [h1, h3, this]

lemma sum_dv (S m : ℕ) : ∑ n ∈ Icc 1 S, dv m n = ((S / m : ℕ) : ℝ) := by
  have h1 : (Icc 1 S) = Ioc 0 S := by ext; simp; omega
  unfold dv
  rw [h1, Finset.sum_boole, Nat.Ioc_filter_dvd_card_eq_div]

lemma div_cast_bounds (S m : ℕ) (hm : 0 < m) :
    0 ≤ (S : ℝ) / m - ((S / m : ℕ) : ℝ) ∧ (S : ℝ) / m - ((S / m : ℕ) : ℝ) < 1 := by
  have h := Nat.floor_div_eq_div (K := ℝ) S m
  have h2 : ((S / m : ℕ) : ℝ) = ⌊(S : ℝ) / m⌋₊ := by rw [← h]
  rw [h2]
  have hnn : (0 : ℝ) ≤ (S : ℝ) / m := by positivity
  constructor
  · linarith [Nat.floor_le hnn]
  · linarith [Nat.lt_floor_add_one ((S : ℝ) / m)]

/-- number of `n ≤ S` with `v_p(n) = ν`. -/
lemma sum_ind {p ν : ℕ} (S : ℕ) (hp : p.Prime) :
    ∑ n ∈ Icc 1 S, ind p ν n = ((S / p ^ ν : ℕ) : ℝ) - ((S / p ^ (ν + 1) : ℕ) : ℝ) := by
  rw [← sum_dv, ← sum_dv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have : n ≠ 0 := by simp at hn; omega
  exact ind_eq hp this

lemma sum_ind_le {p ν : ℕ} (S : ℕ) (hp : p.Prime) :
    ∑ n ∈ Icc 1 S, ind p ν n ≤ (S : ℝ) / (p : ℝ) ^ ν := by
  rw [sum_ind S hp]
  have := div_cast_bounds S (p ^ ν) (pow_pos hp.pos ν)
  have h0 : (0 : ℝ) ≤ ((S / p ^ (ν + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at this
  linarith [this.1]

lemma sum_ind_err {p ν : ℕ} (S : ℕ) (hp : p.Prime) :
    |∑ n ∈ Icc 1 S, ind p ν n - S * al p ν| ≤ 1 := by
  rw [sum_ind S hp]
  have h1 := div_cast_bounds S (p ^ ν) (pow_pos hp.pos ν)
  have h2 := div_cast_bounds S (p ^ (ν + 1)) (pow_pos hp.pos (ν + 1))
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have key : (S : ℝ) * al p ν = (S : ℝ) / ((p ^ ν : ℕ) : ℝ) - (S : ℝ) / ((p ^ (ν + 1) : ℕ) : ℝ) := by
    unfold al; push_cast; field_simp; ring
  rw [key, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- joint count -/
noncomputable def NN (S p ν p' ν' : ℕ) : ℝ := ∑ n ∈ Icc 1 S, ind p ν n * ind p' ν' n

lemma NN_same_ne {p ν ν' : ℕ} (S : ℕ) (h : ν ≠ ν') : NN S p ν p ν' = 0 := by
  unfold NN
  refine Finset.sum_eq_zero fun n _ => ?_
  unfold ind
  by_cases h1 : n.factorization p = ν
  · have : ¬ n.factorization p = ν' := by omega
    simp [this]
  · simp [h1]

lemma NN_same_eq {p ν : ℕ} (S : ℕ) : NN S p ν p ν = ∑ n ∈ Icc 1 S, ind p ν n := by
  unfold NN
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold ind
  split_ifs <;> simp

lemma NN_zero {p ν p' ν' : ℕ} (S : ℕ) (hp : p.Prime) (hp' : p'.Prime) (hne : p ≠ p')
    (hS : S < p ^ ν * p' ^ ν') : NN S p ν p' ν' = 0 := by
  unfold NN
  refine Finset.sum_eq_zero fun n hn => ?_
  have hn0 : n ≠ 0 := by simp at hn; omega
  have hnS : n ≤ S := by simp at hn; omega
  by_contra hne0
  have h1 : ind p ν n ≠ 0 := left_ne_zero_of_mul hne0
  have h2 : ind p' ν' n ≠ 0 := right_ne_zero_of_mul hne0
  unfold ind at h1 h2
  have e1 : n.factorization p = ν := by by_contra h; simp [h] at h1
  have e2 : n.factorization p' = ν' := by by_contra h; simp [h] at h2
  have d1 : p ^ ν ∣ n := (hp.pow_dvd_iff_le_factorization hn0).2 e1.ge
  have d2 : p' ^ ν' ∣ n := (hp'.pow_dvd_iff_le_factorization hn0).2 e2.ge
  have cop : Nat.Coprime (p ^ ν) (p' ^ ν') :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hp').2 hne)
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (cop.mul_dvd_of_dvd_of_dvd d1 d2)
  omega

lemma dv_mul {a b : ℕ} (h : Nat.Coprime a b) (n : ℕ) : dv a n * dv b n = dv (a * b) n := by
  unfold dv
  by_cases ha : a ∣ n <;> by_cases hb : b ∣ n
  · simp [ha, hb, h.mul_dvd_of_dvd_of_dvd ha hb]
  · have : ¬ a * b ∣ n := fun hh => hb (Dvd.dvd.trans (Dvd.intro_left _ rfl) hh)
    simp [ha, hb, this]
  · have : ¬ a * b ∣ n := fun hh => ha (Dvd.dvd.trans (Dvd.intro _ rfl) hh)
    simp [ha, hb, this]
  · have : ¬ a * b ∣ n := fun hh => ha (Dvd.dvd.trans (Dvd.intro _ rfl) hh)
    simp [ha, hb, this]

lemma NN_err {p ν p' ν' : ℕ} (S : ℕ) (hp : p.Prime) (hp' : p'.Prime) (hne : p ≠ p') :
    |NN S p ν p' ν' - S * (al p ν * al p' ν')| ≤ 2 := by
  have cop : ∀ a b : ℕ, Nat.Coprime (p ^ a) (p' ^ b) := fun a b =>
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hp').2 hne)
  have hform : NN S p ν p' ν' =
      ((S / (p ^ ν * p' ^ ν') : ℕ) : ℝ) - ((S / (p ^ (ν + 1) * p' ^ ν') : ℕ) : ℝ)
        - ((S / (p ^ ν * p' ^ (ν' + 1)) : ℕ) : ℝ)
        + ((S / (p ^ (ν + 1) * p' ^ (ν' + 1)) : ℕ) : ℝ) := by
    unfold NN
    have : ∀ n ∈ Icc 1 S, ind p ν n * ind p' ν' n =
        dv (p ^ ν * p' ^ ν') n - dv (p ^ (ν + 1) * p' ^ ν') n
          - dv (p ^ ν * p' ^ (ν' + 1)) n + dv (p ^ (ν + 1) * p' ^ (ν' + 1)) n := by
      intro n hn
      have hn0 : n ≠ 0 := by simp at hn; omega
      rw [ind_eq hp hn0, ind_eq hp' hn0, ← dv_mul (cop _ _), ← dv_mul (cop _ _),
        ← dv_mul (cop _ _), ← dv_mul (cop _ _)]
      ring
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_dv]
  have e := fun a b => div_cast_bounds S (p ^ a * p' ^ b) (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hp'.pos b))
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp0' : (p' : ℝ) ≠ 0 := by exact_mod_cast hp'.ne_zero
  have key : (S : ℝ) * (al p ν * al p' ν') =
      (S : ℝ) / ((p ^ ν * p' ^ ν' : ℕ) : ℝ) - (S : ℝ) / ((p ^ (ν + 1) * p' ^ ν' : ℕ) : ℝ)
        - (S : ℝ) / ((p ^ ν * p' ^ (ν' + 1) : ℕ) : ℝ)
        + (S : ℝ) / ((p ^ (ν + 1) * p' ^ (ν' + 1) : ℕ) : ℝ) := by
    unfold al; push_cast; field_simp; ring
  rw [hform, key, abs_le]
  have a1 := e ν ν'
  have a2 := e (ν + 1) ν'
  have a3 := e ν (ν' + 1)
  have a4 := e (ν + 1) (ν' + 1)
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

end TuriMath.TuranKubilius.Aux
