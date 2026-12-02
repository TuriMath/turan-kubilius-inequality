import Theorems.TuranKubilius.Equiv

/-!
# Turán–Kubilius: the number of prime powers up to `y` is `o(y)` (Euler)

Uses Mathlib's Chebyshev-type bound `Chebyshev.pi_le_log4_mul_div`.
-/

namespace TuriMath.TuranKubilius.Aux

open Filter Topology Finset

lemma mem_pp (y : ℝ) (p ν : ℕ) :
    (p, ν) ∈ A.primePowPairs y ↔ p.Prime ∧ 1 ≤ ν ∧ ((p : ℝ) ^ ν ≤ y) := by
  rw [pairs_eq, B.mem_primePowerPairs]

lemma card_pp_le_nat (y : ℝ) :
    #(A.primePowPairs y) ≤ Nat.primeCounting ⌊y⌋₊ + ⌊√y⌋₊ * Nat.log 2 ⌊y⌋₊ := by
  have hsub : A.primePowPairs y ⊆ ((Nat.primesLE ⌊y⌋₊).image fun p => (p, 1)) ∪
      (Icc 1 ⌊√y⌋₊ ×ˢ Icc 2 (Nat.log 2 ⌊y⌋₊)) := by
    rintro ⟨p, ν⟩ h
    rw [mem_pp] at h
    obtain ⟨hp, hν, hle⟩ := h
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    by_cases h1 : ν = 1
    · subst h1
      refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨p, ?_, rfl⟩)
      rw [Nat.mem_primesLE]
      exact ⟨Nat.le_floor (by simpa using hle), hp⟩
    · have h2 : 2 ≤ ν := by omega
      refine Finset.mem_union_right _ (Finset.mem_product.2 ⟨?_, ?_⟩)
      · rw [Finset.mem_Icc]
        refine ⟨hp.one_lt.le, Nat.le_floor ?_⟩
        apply Real.le_sqrt_of_sq_le
        calc (p : ℝ) ^ 2 ≤ (p : ℝ) ^ ν := pow_le_pow_right₀ hp1 h2
          _ ≤ y := hle
      · rw [Finset.mem_Icc]
        refine ⟨h2, Nat.le_log_of_pow_le (by norm_num) ?_⟩
        have : p ^ ν ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hle)
        exact le_trans (Nat.pow_le_pow_left hp.two_le ν) this
  calc #(A.primePowPairs y) ≤ _ := Finset.card_le_card hsub
    _ ≤ #((Nat.primesLE ⌊y⌋₊).image fun p => (p, 1)) + #(Icc 1 ⌊√y⌋₊ ×ˢ Icc 2 (Nat.log 2 ⌊y⌋₊)) :=
        Finset.card_union_le _ _
    _ ≤ Nat.primeCounting ⌊y⌋₊ + ⌊√y⌋₊ * Nat.log 2 ⌊y⌋₊ := by
        refine add_le_add ?_ ?_
        · exact (Finset.card_image_le).trans (by rw [Nat.primesLE_card_eq_primeCounting])
        · rw [Finset.card_product]
          simp only [Nat.card_Icc]
          exact Nat.mul_le_mul (by omega) (by omega)

lemma card_pp_le (y : ℝ) (hy : 1 < y) :
    (#(A.primePowPairs y) : ℝ) ≤ (Real.log 4 / Real.log √y + 1 / √y) * y
      + (2 / Real.log 2) * (Real.log √y / √y) * y := by
  have h1 := card_pp_le_nat y
  have hpi := Chebyshev.pi_le_log4_mul_div hy
  have hsq : 0 < √y := Real.sqrt_pos.2 (by linarith)
  have hlogsq : 0 < Real.log √y := Real.log_pos (by
    rw [Real.lt_sqrt (by norm_num)]; linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfl : (0 : ℝ) < ⌊y⌋₊ := by exact_mod_cast Nat.floor_pos.2 hy.le
  have hlog : ((Nat.log 2 ⌊y⌋₊ : ℕ) : ℝ) ≤ 2 * Real.log √y / Real.log 2 := by
    have := Real.natLog_le_logb ⌊y⌋₊ 2
    refine this.trans ?_
    rw [Real.logb, Real.log_sqrt (by linarith)]
    refine div_le_div_of_nonneg_right ?_ hl2.le
    have := Real.log_le_log hfl (Nat.floor_le (by linarith : (0 : ℝ) ≤ y))
    linarith
  have hsfl : (⌊√y⌋₊ : ℝ) ≤ √y := Nat.floor_le hsq.le
  have h1' : (#(A.primePowPairs y) : ℝ) ≤
      (Nat.primeCounting ⌊y⌋₊ : ℝ) + (⌊√y⌋₊ : ℝ) * (Nat.log 2 ⌊y⌋₊ : ℝ) := by exact_mod_cast h1
  have h2 : (⌊√y⌋₊ : ℝ) * (Nat.log 2 ⌊y⌋₊ : ℝ) ≤ √y * (2 * Real.log √y / Real.log 2) :=
    mul_le_mul hsfl hlog (Nat.cast_nonneg _) hsq.le
  have h3 : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ Real.log 4 * y / Real.log √y + √y := hpi
  have h4 : √y * (2 * Real.log √y / Real.log 2) =
      (2 / Real.log 2) * (Real.log √y / √y) * y := by
    have : y = √y * √y := (Real.mul_self_sqrt (by linarith)).symm
    field_simp
    rw [this]; ring_nf
    rw [Real.sq_sqrt (by linarith)]
  have h5 : Real.log 4 * y / Real.log √y + √y = (Real.log 4 / Real.log √y + 1 / √y) * y := by
    have key : ∀ s L4 L : ℝ, 0 < s → L ≠ 0 → L4 * s ^ 2 / L + s = (L4 / L + 1 / s) * s ^ 2 := by
      intro s L4 L hs hL
      field_simp
    have := key (√y) (Real.log 4) (Real.log √y) hsq hlogsq.ne'
    rwa [Real.sq_sqrt (by linarith)] at this
  linarith

theorem density : Tendsto (fun y : ℝ => (#(A.primePowPairs y) : ℝ) / y) atTop (𝓝 0) := by
  have hs : Tendsto (fun y : ℝ => √y) atTop atTop := Real.tendsto_sqrt_atTop
  have hl : Tendsto (fun y : ℝ => Real.log √y) atTop atTop := Real.tendsto_log_atTop.comp hs
  have t1 : Tendsto (fun y : ℝ => Real.log 4 / Real.log √y) atTop (𝓝 0) :=
    hl.const_div_atTop _ |>.congr (fun _ => rfl)
  have t2 : Tendsto (fun y : ℝ => 1 / √y) atTop (𝓝 0) := by
    exact (tendsto_inv_atTop_zero.comp hs).congr (fun y => by simp [one_div])
  have t3 : Tendsto (fun y : ℝ => (2 / Real.log 2) * (Real.log √y / √y)) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h := this.comp hs
    have h' := h.const_mul (2 / Real.log 2)
    simp only [mul_zero] at h'
    refine h'.congr fun y => ?_
    simp
  have tt : Tendsto (fun y : ℝ => (Real.log 4 / Real.log √y + 1 / √y)
      + (2 / Real.log 2) * (Real.log √y / √y)) atTop (𝓝 0) := by
    simpa using (t1.add t2).add t3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tt ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with y hy
    positivity
  · filter_upwards [eventually_gt_atTop 1] with y hy
    rw [div_le_iff₀ (by linarith)]
    have := card_pp_le y hy
    nlinarith

end TuriMath.TuranKubilius.Aux
