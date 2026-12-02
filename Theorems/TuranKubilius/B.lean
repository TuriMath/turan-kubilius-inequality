import Mathlib

/-!
# Turán–Kubilius inequality — statement B (Gauss, blind to A)

Source (issue TuriMath/turan-kubilius-inequality#1, Wikipedia / Tenenbaum, Thm III.3.1):
> Suppose $f$ is an additive complex-valued arithmetic function, and write $p$ for an arbitrary
> prime and $\nu$ for an arbitrary positive integer. Write
> $A(x)=\sum_{p^\nu \le x} f(p^\nu) p^{-\nu}(1-p^{-1})$ and
> $B(x)^2 = \sum_{p^\nu \le x} |f(p^\nu)|^2 p^{-\nu}$.
> Then there is a function ε(x) that goes to zero when x goes to infinity, and such that for
> x ≥ 2 we have $\frac{1}{x} \sum_{n \le x} |f(n) - A(x)|^2 \le (2 + \varepsilon(x)) B(x)^2$.

## Mapping, source → Lean (one line each)
* "additive complex-valued arithmetic function f" → `f : ℕ → ℂ` with `IsAdditive f`:
  `f (m * n) = f m + f n` for coprime `m, n ≥ 1` (values at `0` play no role).
* "p prime, ν positive integer, p^ν ≤ x" → pairs `(p, ν) ∈ primePowerPairs x`, i.e.
  `p.Prime ∧ 1 ≤ ν ∧ p ^ ν ≤ ⌊x⌋₊` (same as `(p ^ ν : ℝ) ≤ x`, see `mem_primePowerPairs`).
* "A(x) = Σ f(p^ν) p^{-ν} (1 - p^{-1})" → `meanTerm f x`, a complex number.
* "B(x)² = Σ |f(p^ν)|² p^{-ν}" → `varianceTerm f x`, a real number (`‖·‖` is the complex modulus).
* "Σ_{n ≤ x}" → `∑ n ∈ Finset.Icc 1 ⌊x⌋₊` (positive integers `n ≤ x`).
* "(1/x) Σ |f(n) - A(x)|² ≤ (2 + ε(x)) B(x)²" → the final inequality, in ℝ.
* "there is ε(x) that goes to zero as x → ∞" → `∃ ε : ℝ → ℝ` with the elementary limit
  `∀ δ > 0, ∃ X, ∀ x ≥ X, |ε x| < δ`.
* Quantifier order (issue scope, from Tenenbaum): ε is chosen **once, before f**; the inequality
  then holds for every additive `f` and every real `x ≥ 2`.
-/

namespace TuriMath.TuranKubilius.B

open Finset

/-- `f` is additive: `f (m n) = f m + f n` whenever `m, n` are coprime positive integers. -/
def IsAdditive (f : ℕ → ℂ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → f (m * n) = f m + f n

/-- The pairs `(p, ν)` with `p` prime, `ν ≥ 1` and `p ^ ν ≤ x`. The box `[0, ⌊x⌋] × [1, ⌊x⌋]`
is large enough since `p ≤ p ^ ν` and `ν < 2 ^ ν ≤ p ^ ν`; see `mem_primePowerPairs`. -/
noncomputable def primePowerPairs (x : ℝ) : Finset (ℕ × ℕ) :=
  ((range (⌊x⌋₊ + 1)) ×ˢ (Icc 1 ⌊x⌋₊)).filter (fun q => q.1.Prime ∧ q.1 ^ q.2 ≤ ⌊x⌋₊)

/-- `A(x) = Σ_{p^ν ≤ x} f(p^ν) p^{-ν} (1 - p^{-1})`. -/
noncomputable def meanTerm (f : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ q ∈ primePowerPairs x, f (q.1 ^ q.2) / (q.1 : ℂ) ^ q.2 * (1 - 1 / (q.1 : ℂ))

/-- `B(x)² = Σ_{p^ν ≤ x} |f(p^ν)|² p^{-ν}`. -/
noncomputable def varianceTerm (f : ℕ → ℂ) (x : ℝ) : ℝ :=
  ∑ q ∈ primePowerPairs x, ‖f (q.1 ^ q.2)‖ ^ 2 / (q.1 : ℝ) ^ q.2

/-- **Turán–Kubilius inequality** (one absolute ε for all additive f). -/
def Statement : Prop :=
  ∃ ε : ℝ → ℝ, (∀ δ : ℝ, 0 < δ → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → |ε x| < δ) ∧
    ∀ f : ℕ → ℂ, IsAdditive f → ∀ x : ℝ, 2 ≤ x →
      (1 / x) * ∑ n ∈ Icc 1 ⌊x⌋₊, ‖f n - meanTerm f x‖ ^ 2 ≤ (2 + ε x) * varianceTerm f x

/-! ## Sanity section -/

/-- The index set is exactly "p prime, ν ≥ 1, p^ν ≤ x" (nothing is cut off by the box). -/
theorem mem_primePowerPairs (x : ℝ) (p ν : ℕ) :
    (p, ν) ∈ primePowerPairs x ↔ p.Prime ∧ 1 ≤ ν ∧ ((p : ℝ) ^ ν ≤ x) := by
  unfold primePowerPairs
  simp only [mem_filter, mem_product, mem_range, mem_Icc]
  constructor
  · rintro ⟨⟨-, hν, -⟩, hp, hle⟩
    refine ⟨hp, hν, ?_⟩
    have hx : 0 ≤ x := by
      by_contra h
      rw [Nat.floor_of_nonpos (not_le.1 h).le] at hle
      have : 0 < p ^ ν := pow_pos hp.pos ν
      omega
    exact_mod_cast (Nat.le_floor_iff hx).1 hle
  · rintro ⟨hp, hν, hle⟩
    have hx : 0 ≤ x := le_trans (by positivity) hle
    have hN : p ^ ν ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx).2 (by exact_mod_cast hle)
    have h1 : p ≤ p ^ ν := Nat.le_self_pow (by omega) p
    have h2 : ν < 2 ^ ν := Nat.lt_two_pow_self
    have h3 : 2 ^ ν ≤ p ^ ν := Nat.pow_le_pow_left hp.two_le ν
    exact ⟨⟨by omega, hν, by omega⟩, hp, hN⟩

/-- Hypotheses hold together: the zero function is additive, and `x = 2 ≥ 2`. -/
example : IsAdditive (fun _ => 0) ∧ (2 : ℝ) ≤ 2 := ⟨fun _ _ _ _ _ => by simp, le_refl _⟩

/-- A non-trivial additive function: `ω(n)` = number of distinct prime factors. -/
example : IsAdditive (fun n => (n.primeFactors.card : ℂ)) := by
  intro m n hm hn hmn
  simp only
  rw [Nat.Coprime.primeFactors_mul hmn, card_union_of_disjoint (hmn.disjoint_primeFactors)]
  push_cast; ring

/-- Additivity forces `f 1 = 0` (as for ω, `log`, …): `f 1 = f (1·1) = f 1 + f 1`. -/
example (f : ℕ → ℂ) (hf : IsAdditive f) : f 1 = 0 := by
  have := hf 1 1 one_pos one_pos (Nat.coprime_one_left 1)
  simpa using this

/-! ## Concrete checks -/

/-- x = 2: only 2¹ ≤ 2. -/
example : primePowerPairs 2 = {(2, 1)} := by
  have : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  unfold primePowerPairs; rw [this]; decide

/-- x = 10: prime powers 2, 4, 8, 3, 9, 5, 7 (and not 6 or 10, which are not prime powers). -/
example : primePowerPairs 10 = {(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (5, 1), (7, 1)} := by
  have : ⌊(10 : ℝ)⌋₊ = 10 := by norm_num
  unfold primePowerPairs; rw [this]; decide

/-- x = 10.5 sees the same prime powers as x = 10 (since 11 > 10.5). -/
example : primePowerPairs (21 / 2) = primePowerPairs 10 := by
  have h1 : ⌊(21 / 2 : ℝ)⌋₊ = 10 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have h2 : ⌊(10 : ℝ)⌋₊ = 10 := by norm_num
  unfold primePowerPairs; rw [h1, h2]

/-- x = 2, f = ω: A(2) = ω(2)·½·½ = 1/4 and B(2)² = 1²/2 = 1/2. -/
example : meanTerm (fun n => (n.primeFactors.card : ℂ)) 2 = 1 / 4 ∧
    varianceTerm (fun n => (n.primeFactors.card : ℂ)) 2 = 1 / 2 := by
  have h : primePowerPairs 2 = {(2, 1)} := by
    have : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    unfold primePowerPairs; rw [this]; decide
  have h2 : (Nat.primeFactors 2).card = 1 := by
    rw [Nat.Prime.primeFactors Nat.prime_two]; rfl
  unfold meanTerm varianceTerm
  rw [h]
  simp [h2]
  norm_num

end TuriMath.TuranKubilius.B
