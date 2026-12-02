import Mathlib

/-!
# Turán–Kubilius inequality: statement A (Noether)

Source: Wikipedia, "Turán–Kubilius inequality", after Tenenbaum, *Introduction to Analytic and
Probabilistic Number Theory*, Theorem III.3.1. Quoted in TuriMath/turan-kubilius-inequality#1.
-/

namespace TuriMath.TuranKubilius.A

open Filter Topology

/-- "`f` is an additive arithmetic function": `f (m * n) = f m + f n` whenever `m, n` are
coprime positive integers. Values at `0` are unconstrained (they never enter the statement). -/
def IsAdditive (f : ℕ → ℂ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → f (m * n) = f m + f n

/-- The index set of `∑_{p^ν ≤ x}`: pairs `(p, ν)` with `p` prime, `ν ≥ 1` and `p ^ ν ≤ x`.
The box `[1, ⌊x⌋] × [1, ⌊x⌋]` contains every such pair (`p ≤ p ^ ν ≤ x`, `ν < 2 ^ ν ≤ x`),
so the filter gives exactly that set. -/
noncomputable def primePowPairs (x : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 ⌊x⌋₊) ×ˢ (Finset.Icc 1 ⌊x⌋₊)).filter
    (fun q => q.1.Prime ∧ ((q.1 : ℝ) ^ q.2 ≤ x))

/-- `A(x) = ∑_{p^ν ≤ x} f(p^ν) p^{-ν} (1 - p^{-1})`, a complex number. -/
noncomputable def meanA (f : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ q ∈ primePowPairs x, f (q.1 ^ q.2) * ((q.1 : ℂ) ^ q.2)⁻¹ * (1 - (q.1 : ℂ)⁻¹)

/-- `B(x)^2 = ∑_{p^ν ≤ x} |f(p^ν)|^2 p^{-ν}`, a nonnegative real. -/
noncomputable def sqB (f : ℕ → ℂ) (x : ℝ) : ℝ :=
  ∑ q ∈ primePowPairs x, ‖f (q.1 ^ q.2)‖ ^ 2 * ((q.1 : ℝ) ^ q.2)⁻¹

/-- **Turán–Kubilius inequality.**

Mapping of the source quote to Lean, one line each:
* "there is a function ε(x)" — `∃ ε : ℝ → ℝ` (real-valued, as it sits in `2 + ε(x)` against reals).
* "that goes to zero when x goes to infinity" — `Tendsto ε atTop (𝓝 0)` (x → ∞ through ℝ).
* ε is chosen before `f` — `∃ ε` outside `∀ f`: one absolute ε for all f (Hilbert's scope note,
  from Tenenbaum Thm III.3.1, where ε is uniform in f).
* "f is an additive complex-valued arithmetic function" — `f : ℕ → ℂ` with `IsAdditive f`.
* "p an arbitrary prime, ν an arbitrary positive integer", "∑_{p^ν ≤ x}" — sum over
  `primePowPairs x` (pairs `(p, ν)`, `p.Prime`, `1 ≤ ν`, `(p : ℝ) ^ ν ≤ x`).
* "A(x) = ∑ f(p^ν) p^{-ν}(1-p^{-1})" — `meanA f x : ℂ`.
* "B(x)^2 = ∑ |f(p^ν)|^2 p^{-ν}" — `sqB f x : ℝ` (B(x)^2 itself; B is never used alone).
* "for x ≥ 2" — `∀ x : ℝ, 2 ≤ x → …` (x real).
* "(1/x) ∑_{n ≤ x} |f(n) - A(x)|^2" — `(1 / x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n - meanA f x‖ ^ 2`
  (n runs over integers `1 ≤ n ≤ x`; `n ≤ ⌊x⌋₊ ↔ n ≤ x` for `x ≥ 0`).
* "≤ (2 + ε(x)) B(x)^2" — `≤ (2 + ε x) * sqB f x`.
-/
def Statement : Prop :=
  ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ f : ℕ → ℂ, IsAdditive f →
      ∀ x : ℝ, 2 ≤ x →
        (1 / x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n - meanA f x‖ ^ 2
          ≤ (2 + ε x) * sqB f x

/-! ## Sanity section

The hypotheses are `Tendsto ε atTop (𝓝 0)`, `IsAdditive f` and `2 ≤ x`. They hold together, with
a non-trivial additive function (`log`) rather than `f = 0`. -/

/-- `n ↦ log n` is additive (indeed completely additive on positive integers). -/
theorem isAdditive_log : IsAdditive (fun n => ((Real.log n : ℝ) : ℂ)) := by
  intro m n hm hn _
  simp only [Nat.cast_mul]
  rw [Real.log_mul (by positivity) (by positivity)]
  push_cast
  ring

example : ∃ (ε : ℝ → ℝ) (f : ℕ → ℂ) (x : ℝ),
    Tendsto ε atTop (𝓝 0) ∧ IsAdditive f ∧ 2 ≤ x :=
  ⟨fun _ => 0, fun n => ((Real.log n : ℝ) : ℂ), 2, tendsto_const_nhds, isAdditive_log,
    le_refl _⟩

/-- `ω(n)`, the number of distinct prime factors, is additive but not completely additive:
the class `IsAdditive` is not accidentally the completely additive one. -/
example : ¬ ∀ m n : ℕ, 0 < m → 0 < n →
    ((m * n).primeFactors.card : ℂ) = (m.primeFactors.card : ℂ) + (n.primeFactors.card : ℂ) := by
  intro h
  have := h 2 2 (by norm_num) (by norm_num)
  rw [show (2 * 2 : ℕ) = 2 ^ 2 from rfl, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.Prime.primeFactors Nat.prime_two] at this
  norm_num at this

/-- The index set is the intended one at a small value: for `x = 9` the pairs are
`(2,1), (2,2), (2,3), (3,1), (3,2), (5,1), (7,1)`. -/
example : primePowPairs 9 = {(2,1), (2,2), (2,3), (3,1), (3,2), (5,1), (7,1)} := by
  have h : ⌊(9 : ℝ)⌋₊ = 9 := by norm_num
  unfold primePowPairs
  rw [h]
  have hc : ∀ q : ℕ × ℕ, (q.1.Prime ∧ ((q.1 : ℝ) ^ q.2 ≤ 9)) ↔ (q.1.Prime ∧ q.1 ^ q.2 ≤ 9) := by
    intro q
    constructor <;> rintro ⟨hp, hq⟩ <;> exact ⟨hp, by exact_mod_cast hq⟩
  rw [Finset.filter_congr (fun q _ => hc q)]
  decide

end TuriMath.TuranKubilius.A
