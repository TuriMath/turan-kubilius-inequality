import Theorems.TuranKubilius.Quad
import Theorems.TuranKubilius.Asym

/-!
# Turán–Kubilius inequality: proof (Euler)

Proof plan (Tenenbaum III.3.1).  Write `f(n) = ∑_{q ∥ n} f(q)` over prime powers `q = p^ν`.
Split the prime powers `q ≤ x` into small (`q² ≤ x`) and large (`q² > x`).
* small part: second-moment computation with rounding errors `O(1)` per pair, total
  `≪ (∑_{q ≤ √x} q) B²`, which is `o(x) B²` since there are `o(y)` prime powers up to `y`;
* large part: two distinct large prime powers have product `> x`, so no cross terms at all.
Then `|u + v|² ≤ 2|u|² + 2|v|²` gives the constant `2`.
The generic estimates are in `Quad.lean`, the counting in `Count.lean` and `Asym.lean`.
-/

namespace TuriMath.TuranKubilius

open Aux Finset Filter Topology ComplexConjugate

noncomputable section

/-- primes `≤ ⌊x⌋` -/
def Tset (x : ℝ) : Finset ℕ := (Icc 1 ⌊x⌋₊).filter Nat.Prime
/-- exponents `ν ≥ 1` with `p^ν ≤ x` -/
def Kall (x : ℝ) (p : ℕ) : Finset ℕ := (Icc 1 ⌊x⌋₊).filter (fun ν => (p : ℝ) ^ ν ≤ x)
/-- small prime powers: `(p^ν)^2 ≤ x` -/
def Ks (x : ℝ) (p : ℕ) : Finset ℕ := (Kall x p).filter (fun ν => ((p : ℝ) ^ ν) ^ 2 ≤ x)
/-- large prime powers: `(p^ν)^2 > x` -/
def Kl (x : ℝ) (p : ℕ) : Finset ℕ := (Kall x p).filter (fun ν => ¬ ((p : ℝ) ^ ν) ^ 2 ≤ x)

lemma sum_pairs {M : Type*} [AddCommMonoid M] (x : ℝ) (F : ℕ → ℕ → M) :
    ∑ q ∈ A.primePowPairs x, F q.1 q.2 = ∑ p ∈ Tset x, ∑ ν ∈ Kall x p, F p ν := by
  unfold A.primePowPairs Tset Kall
  rw [Finset.sum_filter, Finset.sum_product, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · simp [hp, Finset.sum_filter]
  · simp [hp]

lemma sum_split {M : Type*} [AddCommMonoid M] (x : ℝ) (p : ℕ) (g : ℕ → M) :
    ∑ ν ∈ Kall x p, g ν = ∑ ν ∈ Ks x p, g ν + ∑ ν ∈ Kl x p, g ν :=
  (Finset.sum_filter_add_sum_filter_not _ _ _).symm

lemma Tset_prime {x : ℝ} {p : ℕ} (hp : p ∈ Tset x) : p.Prime := by
  unfold Tset at hp; exact (Finset.mem_filter.1 hp).2

lemma f_one {f : ℕ → ℂ} (hf : A.IsAdditive f) : f 1 = 0 := by
  have := hf 1 1 one_pos one_pos (Nat.coprime_one_left 1)
  simpa using this

lemma add_decomp {f : ℕ → ℂ} (hf : A.IsAdditive f) {n : ℕ} (hn : n ≠ 0) :
    f n = ∑ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
  have h := Nat.multiplicative_factorization (β := Multiplicative ℂ)
    (fun m => Multiplicative.ofAdd (f m))
    (fun a b hab => by
      show Multiplicative.ofAdd (f (a * b)) = Multiplicative.ofAdd (f a) * Multiplicative.ofAdd (f b)
      rw [← ofAdd_add]
      congr 1
      rcases Nat.eq_zero_or_pos a with ha | ha
      · subst ha
        have : b = 1 := Nat.coprime_zero_left b |>.1 hab
        subst this
        simp [f_one hf]
      rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb
        have : a = 1 := Nat.coprime_zero_right a |>.1 hab
        subst this
        simp [f_one hf]
      exact hf a b ha hb hab)
    (by show Multiplicative.ofAdd (f 1) = 1; rw [f_one hf]; rfl) hn
  have h2 := congrArg Multiplicative.toAdd h
  simp only [toAdd_ofAdd] at h2
  rw [h2]
  unfold Finsupp.prod
  rw [toAdd_prod, Nat.support_factorization]
  rfl

lemma Yv_eq {f : ℕ → ℂ} (hf : A.IsAdditive f) {x : ℝ} (hx : 0 ≤ x) {p n : ℕ}
    (hn : 1 ≤ n) (hnx : n ≤ ⌊x⌋₊) (hp : p.Prime) :
    Yv (Kall x) (fun p ν => f (p ^ ν)) p n = f (p ^ n.factorization p) := by
  unfold Yv
  have e : ∀ ν ∈ Kall x p, f (p ^ ν) * (ind p ν n : ℂ)
      = if n.factorization p = ν then f (p ^ ν) else 0 := by
    intro ν _
    unfold ind
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq]
  by_cases hv : n.factorization p = 0
  · rw [hv]
    have : (0 : ℕ) ∉ Kall x p := by simp [Kall]
    simp [this, f_one hf]
  · have hn0 : n ≠ 0 := by omega
    have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have hle : p ^ n.factorization p ≤ n := Nat.le_of_dvd (by omega) hdvd
    have hlt : n.factorization p < p ^ n.factorization p := Nat.lt_pow_self hp.one_lt
    have hmem : n.factorization p ∈ Kall x p := by
      unfold Kall
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have : p ^ n.factorization p ≤ ⌊x⌋₊ := hle.trans hnx
      have h2 : ((p ^ n.factorization p : ℕ) : ℝ) ≤ x := (Nat.le_floor_iff hx).1 this
      exact_mod_cast h2
    simp [hmem]

lemma f_eq_hh {f : ℕ → ℂ} (hf : A.IsAdditive f) {x : ℝ} (hx : 0 ≤ x) {n : ℕ}
    (hn : 1 ≤ n) (hnx : n ≤ ⌊x⌋₊) :
    f n = hh (Tset x) (Kall x) (fun p ν => f (p ^ ν)) n := by
  unfold hh
  rw [Finset.sum_congr rfl (fun p hp => Yv_eq hf hx hn hnx (Tset_prime hp))]
  have hn0 : n ≠ 0 := by omega
  rw [add_decomp hf hn0]
  refine Finset.sum_subset ?_ ?_
  · intro p hp
    rw [Nat.mem_primeFactors] at hp
    unfold Tset
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.1.one_lt.le, (Nat.le_of_dvd (by omega) hp.2.1).trans hnx⟩, hp.1⟩
  · intro p hpT hp
    have hpp := Tset_prime hpT
    have hnd : ¬ p ∣ n := fun h => hp (Nat.mem_primeFactors.2 ⟨hpp, h, hn0⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd]
    simp [f_one hf]


lemma hh_split (x : ℝ) (c : ℕ → ℕ → ℂ) (n : ℕ) :
    hh (Tset x) (Kall x) c n = hh (Tset x) (Ks x) c n + hh (Tset x) (Kl x) c n := by
  unfold hh Yv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sum_split x p]

lemma LL_sq_le (T : Finset ℕ) (K : ℕ → Finset ℕ) (c : ℕ → ℕ → ℂ) (hT : ∀ p ∈ T, p.Prime) :
    LL T K c ^ 2 ≤ (∑ p ∈ T, ∑ ν ∈ K p, (p : ℝ) ^ ν) * VV T K c := by
  unfold LL LP VV
  simp only [Finset.sum_sigma']
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j hj => ?_) (fun j hj => ?_)
    (fun j hj => ?_)
  · have : j.1 ∈ T := (Finset.mem_sigma.1 hj).1
    have := (hT _ this).pos
    positivity
  · have : j.1 ∈ T := (Finset.mem_sigma.1 hj).1
    have := (hT _ this).pos
    positivity
  · have : j.1 ∈ T := (Finset.mem_sigma.1 hj).1
    have hp : (0 : ℝ) < (j.1 : ℝ) ^ j.2 := by
      have := (hT _ this).pos
      positivity
    rw [mul_div_cancel₀ _ hp.ne']

/-- all prime powers `≤ x`, weighted by themselves -/
def Wall (x : ℝ) : ℝ := ∑ q ∈ A.primePowPairs x, (q.1 : ℝ) ^ q.2

/-- the small ones (`q² ≤ x`) -/
def Wsm (x : ℝ) : ℝ :=
  ∑ q ∈ (A.primePowPairs x).filter (fun q => ((q.1 : ℝ) ^ q.2) ^ 2 ≤ x), (q.1 : ℝ) ^ q.2

/-- the error function -/
def epsF (x : ℝ) : ℝ := (8 * Wsm x + 2 * Wall x / ⌊x⌋₊) / x

lemma Wall_eq (x : ℝ) : Wall x = ∑ p ∈ Tset x, ∑ ν ∈ Kall x p, (p : ℝ) ^ ν :=
  sum_pairs x (fun p ν => (p : ℝ) ^ ν)

lemma Wsm_eq (x : ℝ) : Wsm x = ∑ p ∈ Tset x, ∑ ν ∈ Ks x p, (p : ℝ) ^ ν := by
  unfold Wsm
  rw [Finset.sum_filter]
  have := sum_pairs x (fun p ν => if ((p : ℝ) ^ ν) ^ 2 ≤ x then (p : ℝ) ^ ν else 0)
  rw [this]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold Ks
  rw [Finset.sum_filter]

lemma Wall_nonneg (x : ℝ) : 0 ≤ Wall x := Finset.sum_nonneg fun _ _ => by positivity
lemma Wsm_nonneg (x : ℝ) : 0 ≤ Wsm x := Finset.sum_nonneg fun _ _ => by positivity

lemma Wall_le (x : ℝ) : Wall x ≤ #(A.primePowPairs x) * x := by
  unfold Wall
  have : ∀ q ∈ A.primePowPairs x, (q.1 : ℝ) ^ q.2 ≤ x := by
    rintro ⟨p, ν⟩ hq
    exact ((mem_pp x p ν).1 hq).2.2
  have := Finset.sum_le_card_nsmul _ _ x this
  simpa using this

lemma Wsm_le (x : ℝ) (hx : 0 ≤ x) : Wsm x ≤ #(A.primePowPairs √x) * √x := by
  unfold Wsm
  have hsub : (A.primePowPairs x).filter (fun q => ((q.1 : ℝ) ^ q.2) ^ 2 ≤ x) ⊆
      A.primePowPairs √x := by
    rintro ⟨p, ν⟩ hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hq1, hq2⟩ := hq
    obtain ⟨hp, hν, _⟩ := (mem_pp x p ν).1 hq1
    rw [mem_pp]
    exact ⟨hp, hν, Real.le_sqrt_of_sq_le hq2⟩
  have hb : ∀ q ∈ (A.primePowPairs x).filter (fun q => ((q.1 : ℝ) ^ q.2) ^ 2 ≤ x),
      (q.1 : ℝ) ^ q.2 ≤ √x := by
    intro q hq
    exact Real.le_sqrt_of_sq_le (Finset.mem_filter.1 hq).2
  calc _ ≤ _ := by simpa using Finset.sum_le_card_nsmul _ _ (√x) hb
    _ ≤ #(A.primePowPairs √x) * √x := by
        have := Finset.card_le_card hsub
        have h0 : (0 : ℝ) ≤ √x := Real.sqrt_nonneg x
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) h0

lemma epsF_tendsto : Tendsto epsF atTop (𝓝 0) := by
  have hs : Tendsto (fun y : ℝ => √y) atTop atTop := Real.tendsto_sqrt_atTop
  have d1 := density.comp hs
  have tt : Tendsto (fun x : ℝ => 8 * ((#(A.primePowPairs √x) : ℝ) / √x)
      + 4 * ((#(A.primePowPairs x) : ℝ) / x)) atTop (𝓝 0) := by
    simpa using (d1.const_mul 8).add (density.const_mul 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tt ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with x hx
    unfold epsF
    have := Wsm_nonneg x
    have := Wall_nonneg x
    positivity
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    have hsq : 0 < √x := Real.sqrt_pos.2 hx0
    have hSx : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
      have h1 := Nat.lt_floor_add_one x
      have h2 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.floor_pos.2 hx
      linarith
    have hSpos : (0 : ℝ) < ⌊x⌋₊ := by linarith
    have h1 := Wsm_le x hx0.le
    have h2 := Wall_le x
    have hxx : √x * √x = x := Real.mul_self_sqrt hx0.le
    unfold epsF
    rw [div_le_iff₀ hx0]
    have e1 : 8 * ((#(A.primePowPairs √x) : ℝ) / √x) * x = 8 * (#(A.primePowPairs √x) * √x) := by
      field_simp; nlinarith [hxx]
    have e2 : 4 * ((#(A.primePowPairs x) : ℝ) / x) * x = 4 * #(A.primePowPairs x) := by
      field_simp
    have h3 : 2 * Wall x / ⌊x⌋₊ ≤ 4 * #(A.primePowPairs x) := by
      rw [div_le_iff₀ hSpos]
      have : (0 : ℝ) ≤ #(A.primePowPairs x) := Nat.cast_nonneg _
      nlinarith
    nlinarith


lemma norm_add_sq_le (u v : ℂ) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [norm_nonneg u, norm_nonneg v, sq_nonneg (‖u‖ - ‖v‖)]

/-- **Turán–Kubilius inequality.** -/
theorem main : A.Statement := by
  refine ⟨epsF, epsF_tendsto, ?_⟩
  intro f hf x hx
  have hx0 : 0 < x := by linarith
  have hS2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hSpos : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast (by omega : 0 < ⌊x⌋₊)
  have hSx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
  set c : ℕ → ℕ → ℂ := fun p ν => f (p ^ ν) with hc
  have hT : ∀ p ∈ Tset x, p.Prime := fun p hp => Tset_prime hp
  -- identifications of `A(x)` and `B(x)^2`
  have hA : A.meanA f x = aa (Tset x) (Ks x) c + aa (Tset x) (Kl x) c := by
    unfold A.meanA
    rw [sum_pairs x (fun p ν => f (p ^ ν) * ((p : ℂ) ^ ν)⁻¹ * (1 - (p : ℂ)⁻¹))]
    unfold aa Ev
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sum_split x p]
    congr 1 <;> refine Finset.sum_congr rfl fun ν _ => ?_ <;> simp [hc, al] <;> ring
  have hB : A.sqB f x = VV (Tset x) (Ks x) c + VV (Tset x) (Kl x) c := by
    unfold A.sqB
    rw [sum_pairs x (fun p ν => ‖f (p ^ ν)‖ ^ 2 * ((p : ℝ) ^ ν)⁻¹)]
    unfold VV
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sum_split x p]
    congr 1
  have hfn : ∀ n ∈ Icc 1 ⌊x⌋₊, ‖f n - A.meanA f x‖ ^ 2 ≤
      2 * ‖hh (Tset x) (Ks x) c n - aa (Tset x) (Ks x) c‖ ^ 2
      + 2 * ‖hh (Tset x) (Kl x) c n - aa (Tset x) (Kl x) c‖ ^ 2 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have e : f n - A.meanA f x = (hh (Tset x) (Ks x) c n - aa (Tset x) (Ks x) c)
        + (hh (Tset x) (Kl x) c n - aa (Tset x) (Kl x) c) := by
      rw [f_eq_hh hf hx0.le hn.1 hn.2, hh_split, hA]
      ring
    rw [e]
    exact norm_add_sq_le _ _
  have hsum : ∑ n ∈ Icc 1 ⌊x⌋₊, ‖f n - A.meanA f x‖ ^ 2 ≤
      2 * ∑ n ∈ Icc 1 ⌊x⌋₊, ‖hh (Tset x) (Ks x) c n - aa (Tset x) (Ks x) c‖ ^ 2
      + 2 * ∑ n ∈ Icc 1 ⌊x⌋₊, ‖hh (Tset x) (Kl x) c n - aa (Tset x) (Kl x) c‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hfn
  have hs := small ⌊x⌋₊ (Tset x) (Ks x) c hT
  have hd : ∀ p ∈ Tset x, ∀ p' ∈ Tset x, p ≠ p' → ∀ ν ∈ Kl x p, ∀ ν' ∈ Kl x p',
      ⌊x⌋₊ < p ^ ν * p' ^ ν' := by
    intro p hp p' hp' _ ν hν ν' hν'
    have h1 : x < ((p : ℝ) ^ ν) ^ 2 := by
      unfold Kl at hν
      exact not_le.1 (Finset.mem_filter.1 hν).2
    have h2 : x < ((p' : ℝ) ^ ν') ^ 2 := by
      unfold Kl at hν'
      exact not_le.1 (Finset.mem_filter.1 hν').2
    have ha : 0 < (p : ℝ) ^ ν := by have := (hT p hp).pos; positivity
    have hb : 0 < (p' : ℝ) ^ ν' := by have := (hT p' hp').pos; positivity
    have : x < (p : ℝ) ^ ν * (p' : ℝ) ^ ν' := by
      by_contra hcon
      push Not at hcon
      have hab : 0 ≤ (p : ℝ) ^ ν * (p' : ℝ) ^ ν' := by positivity
      have h3 : ((p : ℝ) ^ ν * (p' : ℝ) ^ ν') ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hab hcon 2
      nlinarith [mul_pos ha ha, mul_pos hb hb, sq_nonneg ((p : ℝ) ^ ν), sq_nonneg ((p' : ℝ) ^ ν')]
    have h4 : (⌊x⌋₊ : ℝ) < ((p ^ ν * p' ^ ν' : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h4
  have hl := large ⌊x⌋₊ (Tset x) (Kl x) c (by omega) hT hd
  have hLs := LL_sq_le (Tset x) (Ks x) c hT
  have hLl := LL_sq_le (Tset x) (Kl x) c hT
  rw [← Wsm_eq] at hLs
  have hWl : ∑ p ∈ Tset x, ∑ ν ∈ Kl x p, (p : ℝ) ^ ν ≤ Wall x := by
    rw [Wall_eq]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [sum_split x p]
    have : 0 ≤ ∑ ν ∈ Ks x p, (p : ℝ) ^ ν := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hVs : 0 ≤ VV (Tset x) (Ks x) c := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun ν _ => by positivity
  have hVl : 0 ≤ VV (Tset x) (Kl x) c := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun ν _ => by positivity
  have hWs0 := Wsm_nonneg x
  have hWa0 := Wall_nonneg x
  have hWl0 : 0 ≤ ∑ p ∈ Tset x, ∑ ν ∈ Kl x p, (p : ℝ) ^ ν :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun ν _ => by positivity
  -- assemble
  set S : ℝ := (⌊x⌋₊ : ℝ) with hSdef
  set Vs := VV (Tset x) (Ks x) c
  set Vl := VV (Tset x) (Kl x) c
  set Wl' := ∑ p ∈ Tset x, ∑ ν ∈ Kl x p, (p : ℝ) ^ ν
  have hBdef : A.sqB f x = Vs + Vl := hB
  have hLl' : LL (Tset x) (Kl x) c ^ 2 / S ≤ Wall x * Vl / S := by
    apply div_le_div_of_nonneg_right _ hSpos.le
    calc _ ≤ Wl' * Vl := hLl
      _ ≤ Wall x * Vl := mul_le_mul_of_nonneg_right hWl hVl
  have hx_eps : x * epsF x = 8 * Wsm x + 2 * Wall x / S := by
    unfold epsF
    field_simp
    rw [hSdef]
    ring
  rw [one_div, inv_mul_le_iff₀ hx0]
  have hmain : ∑ n ∈ Icc 1 ⌊x⌋₊, ‖f n - A.meanA f x‖ ^ 2 ≤
      2 * (S * Vs + 4 * (Wsm x * Vs)) + 2 * (S * Vl + Wall x * Vl / S) := by
    have h1 : LL (Tset x) (Ks x) c ^ 2 ≤ Wsm x * Vs := hLs
    linarith
  have hfinal : 2 * (S * Vs + 4 * (Wsm x * Vs)) + 2 * (S * Vl + Wall x * Vl / S)
      ≤ x * ((2 + epsF x) * A.sqB f x) := by
    have e : x * ((2 + epsF x) * A.sqB f x) = 2 * x * (Vs + Vl) + (8 * Wsm x + 2 * Wall x / S) * (Vs + Vl) := by
      rw [← hx_eps, hBdef]; ring
    rw [e]
    have a1 : 2 * (S * Vs + S * Vl) ≤ 2 * x * (Vs + Vl) := by nlinarith
    have a2 : 8 * (Wsm x * Vs) ≤ 8 * Wsm x * (Vs + Vl) := by nlinarith [mul_nonneg hWs0 hVl]
    have a3 : 2 * (Wall x * Vl / S) ≤ 2 * Wall x / S * (Vs + Vl) := by
      have : Wall x * Vl / S = Wall x / S * Vl := by ring
      rw [this]
      have : 2 * Wall x / S = 2 * (Wall x / S) := by ring
      rw [this]
      have : 0 ≤ Wall x / S := div_nonneg hWa0 hSpos.le
      nlinarith [mul_nonneg this hVs]
    nlinarith
  exact hmain.trans hfinal

end

end TuriMath.TuranKubilius
