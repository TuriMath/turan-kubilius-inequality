import Theorems.TuranKubilius.A
import Theorems.TuranKubilius.B

/-!
# Turán–Kubilius: statements A and B are equivalent (Euler)

Matching proof: index sets, the terms `A(x)`, `B(x)^2`, additivity and the meaning of "ε → 0"
are identified, and then each direction transports the other statement's hypothesis.
-/

namespace TuriMath.TuranKubilius

open Filter Topology

theorem pairs_eq (x : ℝ) : A.primePowPairs x = B.primePowerPairs x := by
  ext ⟨p, ν⟩
  rw [B.mem_primePowerPairs]
  unfold A.primePowPairs
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨-, hν, -⟩, hp, hle⟩
    exact ⟨hp, hν, hle⟩
  · rintro ⟨hp, hν, hle⟩
    have hx : 0 ≤ x := le_trans (by positivity) hle
    have hN : p ^ ν ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx).2 (by exact_mod_cast hle)
    have h1 : p ≤ p ^ ν := Nat.le_self_pow (by omega) p
    have h2 : ν < 2 ^ ν := Nat.lt_two_pow_self
    have h3 : 2 ^ ν ≤ p ^ ν := Nat.pow_le_pow_left hp.two_le ν
    exact ⟨⟨⟨hp.one_lt.le, by omega⟩, hν, by omega⟩, hp, hle⟩

theorem mean_eq (f : ℕ → ℂ) (x : ℝ) : A.meanA f x = B.meanTerm f x := by
  unfold A.meanA B.meanTerm
  rw [pairs_eq]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [div_eq_mul_inv]

theorem var_eq (f : ℕ → ℂ) (x : ℝ) : A.sqB f x = B.varianceTerm f x := by
  unfold A.sqB B.varianceTerm
  rw [pairs_eq]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [div_eq_mul_inv]

theorem add_iff (f : ℕ → ℂ) : A.IsAdditive f ↔ B.IsAdditive f := Iff.rfl

theorem lim_iff (ε : ℝ → ℝ) :
    Tendsto ε atTop (𝓝 0) ↔ ∀ δ : ℝ, 0 < δ → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → |ε x| < δ := by
  rw [Metric.tendsto_atTop]
  simp only [Real.dist_eq, sub_zero, ge_iff_le, gt_iff_lt]


theorem equiv : A.Statement ↔ B.Statement := by
  unfold A.Statement B.Statement
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, (lim_iff ε).1 hε, fun f hf x hx => ?_⟩
    have := h f ((add_iff f).2 hf) x hx
    rwa [mean_eq, var_eq] at this
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, (lim_iff ε).2 hε, fun f hf x hx => ?_⟩
    have := h f ((add_iff f).1 hf) x hx
    rwa [← mean_eq, ← var_eq] at this

end TuriMath.TuranKubilius
