import Theorems.TuranKubilius.Count

/-!
# Turán–Kubilius: the quadratic estimate for a family of prime-power indicators (Euler)

Generic data: a finite set `T` of primes, finite sets `K p` of exponents, coefficients `c p ν`.
-/

namespace TuriMath.TuranKubilius.Aux

open Finset ComplexConjugate

lemma cast_sq (z : ℂ) : (((‖z‖ ^ 2 : ℝ)) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma sum_sub_sq (s : Finset ℕ) (g : ℕ → ℂ) (a : ℂ) :
    ∑ n ∈ s, ‖g n - a‖ ^ 2 = ∑ n ∈ s, ‖g n‖ ^ 2 - s.card * ‖a‖ ^ 2
      - 2 * (conj a * (∑ n ∈ s, g n - s.card * a)).re := by
  have h : ∀ n, ‖g n - a‖ ^ 2 = ‖g n‖ ^ 2 + ‖a‖ ^ 2 - 2 * (conj a * g n).re := by
    intro n
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, mul_comm (g n)]
  simp_rw [h]
  have h2 : (conj a * (∑ n ∈ s, g n - s.card * a)).re
      = (∑ n ∈ s, (conj a * g n).re) - s.card * ‖a‖ ^ 2 := by
    rw [mul_sub, Complex.sub_re, Finset.mul_sum, Complex.re_sum]
    congr 1
    rw [← mul_assoc, mul_comm (conj a) _, mul_assoc, Complex.conj_mul']
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp
  ring

section
variable (S : ℕ) (T : Finset ℕ) (K : ℕ → Finset ℕ) (c : ℕ → ℕ → ℂ)

noncomputable def Yv (p n : ℕ) : ℂ := ∑ ν ∈ K p, c p ν * (ind p ν n : ℂ)
noncomputable def hh (n : ℕ) : ℂ := ∑ p ∈ T, Yv K c p n
noncomputable def Ev (p : ℕ) : ℂ := ∑ ν ∈ K p, c p ν * (al p ν : ℂ)
noncomputable def aa : ℂ := ∑ p ∈ T, Ev K c p
noncomputable def LP (p : ℕ) : ℝ := ∑ ν ∈ K p, ‖c p ν‖
noncomputable def LL : ℝ := ∑ p ∈ T, LP K c p
noncomputable def VV : ℝ := ∑ p ∈ T, ∑ ν ∈ K p, ‖c p ν‖ ^ 2 / (p : ℝ) ^ ν
noncomputable def Qv (p p' : ℕ) : ℂ := ∑ n ∈ Icc 1 S, Yv K c p n * conj (Yv K c p' n)

lemma Qform (p p' : ℕ) : Qv S K c p p' =
    ∑ ν ∈ K p, ∑ ν' ∈ K p', c p ν * conj (c p' ν') * (NN S p ν p' ν' : ℂ) := by
  unfold Qv Yv
  simp only [map_sum, map_mul, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν' _ => ?_
  unfold NN
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [Complex.conj_ofReal]
  ring

lemma Qdiag (p : ℕ) : Qv S K c p p =
    ((∑ ν ∈ K p, ‖c p ν‖ ^ 2 * ∑ n ∈ Icc 1 S, ind p ν n : ℝ) : ℂ) := by
  rw [Qform]
  have : ∀ ν ∈ K p, ∑ ν' ∈ K p, c p ν * conj (c p ν') * (NN S p ν p ν' : ℂ)
      = c p ν * conj (c p ν) * ((∑ n ∈ Icc 1 S, ind p ν n : ℝ) : ℂ) := by
    intro ν hν
    rw [Finset.sum_eq_single ν]
    · rw [NN_same_eq]
    · intro ν' _ hne; rw [NN_same_ne S (Ne.symm hne)]; simp
    · intro h; exact absurd hν h
  rw [Finset.sum_congr rfl this]
  push_cast
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← cast_sq]; push_cast; ring

lemma Qdiag_le {p : ℕ} (hp : p.Prime) :
    ∑ ν ∈ K p, ‖c p ν‖ ^ 2 * ∑ n ∈ Icc 1 S, ind p ν n
      ≤ S * ∑ ν ∈ K p, ‖c p ν‖ ^ 2 / (p : ℝ) ^ ν := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ν _ => ?_
  calc ‖c p ν‖ ^ 2 * ∑ n ∈ Icc 1 S, ind p ν n ≤ ‖c p ν‖ ^ 2 * ((S : ℝ) / (p : ℝ) ^ ν) :=
        mul_le_mul_of_nonneg_left (sum_ind_le S hp) (sq_nonneg _)
    _ = S * (‖c p ν‖ ^ 2 / (p : ℝ) ^ ν) := by ring

lemma LP_nonneg (p : ℕ) : 0 ≤ LP K c p := Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma Qoff {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) (hne : p ≠ p') :
    ‖Qv S K c p p' - S * Ev K c p * conj (Ev K c p')‖ ≤ 2 * LP K c p * LP K c p' := by
  rw [Qform]
  have e : (S : ℂ) * Ev K c p * conj (Ev K c p') = ∑ ν ∈ K p, ∑ ν' ∈ K p',
      c p ν * conj (c p' ν') * ((S * (al p ν * al p' ν') : ℝ) : ℂ) := by
    unfold Ev
    rw [Finset.mul_sum, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ν' _ => ?_
    simp [Complex.conj_ofReal]
    ring
  rw [e]
  have e2 : ∑ ν ∈ K p, ∑ ν' ∈ K p', c p ν * conj (c p' ν') * (NN S p ν p' ν' : ℂ)
      - ∑ ν ∈ K p, ∑ ν' ∈ K p',
      c p ν * conj (c p' ν') * ((S * (al p ν * al p' ν') : ℝ) : ℂ)
      = ∑ ν ∈ K p, ∑ ν' ∈ K p', c p ν * conj (c p' ν') *
        ((NN S p ν p' ν' - S * (al p ν * al p' ν') : ℝ) : ℂ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν' _ => ?_
    push_cast
    ring
  rw [e2]
  calc ‖∑ ν ∈ K p, ∑ ν' ∈ K p', c p ν * conj (c p' ν') *
        ((NN S p ν p' ν' - S * (al p ν * al p' ν') : ℝ) : ℂ)‖
      ≤ ∑ ν ∈ K p, ∑ ν' ∈ K p', ‖c p ν‖ * ‖c p' ν'‖ * 2 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν' _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (NN_err S hp hp' hne) (by positivity)
    _ = 2 * LP K c p * LP K c p' := by
        unfold LP
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν' _ => ?_
        ring

lemma Qzero {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) (hne : p ≠ p')
    (hS : ∀ ν ∈ K p, ∀ ν' ∈ K p', S < p ^ ν * p' ^ ν') : Qv S K c p p' = 0 := by
  rw [Qform]
  refine Finset.sum_eq_zero fun ν hν => Finset.sum_eq_zero fun ν' hν' => ?_
  rw [NN_zero S hp hp' hne (hS ν hν ν' hν')]
  simp

lemma al_abs_le {p : ℕ} (ν : ℕ) (hp : p.Prime) : |al p ν| ≤ 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : (1 : ℝ) ≤ (p : ℝ) ^ ν := one_le_pow₀ (by linarith)
  have hi : ((p : ℝ) ^ ν)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hi0 : 0 ≤ ((p : ℝ) ^ ν)⁻¹ := by positivity
  have hj : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hj0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  unfold al
  rw [abs_of_nonneg (mul_nonneg hi0 (by linarith))]
  nlinarith

lemma remainder (hT : ∀ p ∈ T, p.Prime) :
    ‖∑ n ∈ Icc 1 S, hh T K c n - S * aa T K c‖ ≤ LL T K c ∧ ‖aa T K c‖ ≤ LL T K c := by
  constructor
  · have e : ∑ n ∈ Icc 1 S, hh T K c n - S * aa T K c = ∑ p ∈ T, ∑ ν ∈ K p,
        c p ν * (((∑ n ∈ Icc 1 S, ind p ν n) - S * al p ν : ℝ) : ℂ) := by
      have h1 : ∑ n ∈ Icc 1 S, hh T K c n = ∑ p ∈ T, ∑ ν ∈ K p,
          c p ν * ((∑ n ∈ Icc 1 S, ind p ν n : ℝ) : ℂ) := by
        unfold hh Yv
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => ?_
        push_cast
        rw [Finset.mul_sum]
      have h2 : (S : ℂ) * aa T K c = ∑ p ∈ T, ∑ ν ∈ K p, c p ν * ((S * al p ν : ℝ) : ℂ) := by
        unfold aa Ev
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        push_cast
        ring
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      push_cast
      ring
    rw [e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖c p ν‖ * _ ≤ ‖c p ν‖ * 1 :=
          mul_le_mul_of_nonneg_left (sum_ind_err S (hT p hp)) (norm_nonneg _)
      _ = ‖c p ν‖ := mul_one _
  · unfold aa Ev LL LP
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖c p ν‖ * |al p ν| ≤ ‖c p ν‖ * 1 :=
          mul_le_mul_of_nonneg_left (al_abs_le ν (hT p hp)) (norm_nonneg _)
      _ = ‖c p ν‖ := mul_one _

lemma norm_sq_expand :
    ((∑ n ∈ Icc 1 S, ‖hh T K c n‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ T, ∑ p' ∈ T, Qv S K c p p' := by
  push_cast
  have : ∀ n, ((‖hh T K c n‖ : ℂ)) ^ 2 = ∑ p ∈ T, ∑ p' ∈ T, Yv K c p n * conj (Yv K c p' n) := by
    intro n
    have := cast_sq (hh T K c n)
    push_cast at this
    rw [this]
    unfold hh
    rw [map_sum, Finset.sum_mul_sum]
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  rfl

lemma aa_sq : ((‖aa T K c‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ T, ∑ p' ∈ T, Ev K c p * conj (Ev K c p') := by
  rw [cast_sq]
  unfold aa
  rw [map_sum, Finset.sum_mul_sum]

lemma VV_diag (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, ∑ ν ∈ K p, ‖c p ν‖ ^ 2 * ∑ n ∈ Icc 1 S, ind p ν n ≤ S * VV T K c := by
  unfold VV
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp => Qdiag_le S K c (hT p hp)

lemma card_Icc_S : ((Icc 1 S).card : ℝ) = S := by simp

/-- Small-prime-power family: cross terms are controlled by `LL`. -/
theorem small (hT : ∀ p ∈ T, p.Prime) :
    ∑ n ∈ Icc 1 S, ‖hh T K c n - aa T K c‖ ^ 2 ≤ S * VV T K c + 4 * LL T K c ^ 2 := by
  have hid := sum_sub_sq (Icc 1 S) (hh T K c) (aa T K c)
  have hc : ((Icc 1 S).card : ℂ) = (S : ℂ) := by simp
  rw [hc] at hid
  rw [card_Icc_S] at hid
  obtain ⟨hR, hA⟩ := remainder S T K c hT
  set R := ∑ n ∈ Icc 1 S, hh T K c n - S * aa T K c with hRdef
  -- the real number D
  set D : ℝ := ∑ n ∈ Icc 1 S, ‖hh T K c n‖ ^ 2 - S * ‖aa T K c‖ ^ 2 with hD
  have hDc : (D : ℂ) = ∑ p ∈ T, ∑ p' ∈ T,
      (Qv S K c p p' - S * Ev K c p * conj (Ev K c p')) := by
    rw [hD]
    push_cast
    have e1 := norm_sq_expand S T K c
    have e2 := aa_sq T K c
    push_cast at e1 e2
    rw [e1, e2, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p' _ => ?_
    ring
  have hDre : D = ∑ p ∈ T, ((Qv S K c p p - S * Ev K c p * conj (Ev K c p)).re +
      ∑ p' ∈ T.erase p, (Qv S K c p p' - S * Ev K c p * conj (Ev K c p')).re) := by
    have := congrArg Complex.re hDc
    rw [Complex.ofReal_re, Complex.re_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Complex.re_sum, ← Finset.add_sum_erase T _ hp]
  have hdiag : ∀ p ∈ T, (Qv S K c p p - S * Ev K c p * conj (Ev K c p)).re ≤
      S * ∑ ν ∈ K p, ‖c p ν‖ ^ 2 / (p : ℝ) ^ ν := by
    intro p hp
    rw [Complex.sub_re, Qdiag, Complex.ofReal_re]
    have h3 : (((S : ℂ) * Ev K c p * conj (Ev K c p))).re = S * ‖Ev K c p‖ ^ 2 := by
      rw [mul_assoc, ← cast_sq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    rw [h3]
    have := Qdiag_le S K c (hT p hp)
    nlinarith [sq_nonneg ‖Ev K c p‖, (Nat.cast_nonneg S : (0 : ℝ) ≤ S)]
  have hoff : ∀ p ∈ T, ∑ p' ∈ T.erase p,
      (Qv S K c p p' - S * Ev K c p * conj (Ev K c p')).re ≤ ∑ p' ∈ T, 2 * LP K c p * LP K c p' := by
    intro p hp
    calc _ ≤ ∑ p' ∈ T.erase p, 2 * LP K c p * LP K c p' := by
          refine Finset.sum_le_sum fun p' hp' => ?_
          have hne : p ≠ p' := (Finset.ne_of_mem_erase hp').symm
          exact (Complex.re_le_norm _).trans
            (Qoff S K c (hT p hp) (hT p' (Finset.mem_of_mem_erase hp')) hne)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun p' _ _ => by have := LP_nonneg K c p; have := LP_nonneg K c p'; positivity)
  have hDle : D ≤ S * VV T K c + 2 * LL T K c ^ 2 := by
    rw [hDre]
    calc _ ≤ ∑ p ∈ T, (S * ∑ ν ∈ K p, ‖c p ν‖ ^ 2 / (p : ℝ) ^ ν +
          ∑ p' ∈ T, 2 * LP K c p * LP K c p') :=
          Finset.sum_le_sum fun p hp => add_le_add (hdiag p hp) (hoff p hp)
      _ = S * VV T K c + 2 * LL T K c ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          unfold VV LL
          congr 1
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p' _ => ?_
          ring
  have hre : -(2 * (conj (aa T K c) * R).re) ≤ 2 * LL T K c ^ 2 := by
    have h1 : (conj (aa T K c) * R).re ≤ ‖conj (aa T K c) * R‖ := Complex.re_le_norm _
    have h2 : -(conj (aa T K c) * R).re ≤ ‖conj (aa T K c) * R‖ := by
      have := Complex.abs_re_le_norm (conj (aa T K c) * R)
      linarith [neg_abs_le (conj (aa T K c) * R).re]
    rw [norm_mul, Complex.norm_conj] at h2
    have h3 : ‖aa T K c‖ * ‖R‖ ≤ LL T K c * LL T K c :=
      mul_le_mul hA hR (norm_nonneg _) (le_trans (norm_nonneg _) hA)
    nlinarith
  rw [hid]
  nlinarith

/-- Large-prime-power family: pairwise products exceed `S`, so there are no cross terms. -/
theorem large (hS : 0 < S) (hT : ∀ p ∈ T, p.Prime)
    (hd : ∀ p ∈ T, ∀ p' ∈ T, p ≠ p' → ∀ ν ∈ K p, ∀ ν' ∈ K p', S < p ^ ν * p' ^ ν') :
    ∑ n ∈ Icc 1 S, ‖hh T K c n - aa T K c‖ ^ 2 ≤ S * VV T K c + LL T K c ^ 2 / S := by
  have hid := sum_sub_sq (Icc 1 S) (hh T K c) (aa T K c)
  have hc : ((Icc 1 S).card : ℂ) = (S : ℂ) := by simp
  rw [hc] at hid
  rw [card_Icc_S] at hid
  obtain ⟨hR, hA⟩ := remainder S T K c hT
  set R := ∑ n ∈ Icc 1 S, hh T K c n - S * aa T K c with hRdef
  have hSpos : (0 : ℝ) < S := by exact_mod_cast hS
  have hnorm : ∑ n ∈ Icc 1 S, ‖hh T K c n‖ ^ 2 ≤ S * VV T K c := by
    have e1 := norm_sq_expand S T K c
    have e2 : ∑ p ∈ T, ∑ p' ∈ T, Qv S K c p p' = ∑ p ∈ T,
        ((∑ ν ∈ K p, ‖c p ν‖ ^ 2 * ∑ n ∈ Icc 1 S, ind p ν n : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_eq_single p]
      · exact Qdiag S K c p
      · intro p' hp' hne
        exact Qzero S K c (hT p hp) (hT p' hp') (Ne.symm hne) (hd p hp p' hp' (Ne.symm hne))
      · intro h; exact absurd hp h
    rw [e2] at e1
    have e3 : ∑ n ∈ Icc 1 S, ‖hh T K c n‖ ^ 2 =
        ∑ p ∈ T, ∑ ν ∈ K p, ‖c p ν‖ ^ 2 * ∑ n ∈ Icc 1 S, ind p ν n := by
      have := congrArg Complex.re e1
      rw [Complex.ofReal_re, ← Complex.ofReal_sum, Complex.ofReal_re] at this
      exact this
    rw [e3]
    exact VV_diag S T K c hT
  have hre : -(S * ‖aa T K c‖ ^ 2) - 2 * (conj (aa T K c) * R).re ≤ LL T K c ^ 2 / S := by
    have h2 : -(conj (aa T K c) * R).re ≤ ‖conj (aa T K c) * R‖ := by
      have := Complex.abs_re_le_norm (conj (aa T K c) * R)
      linarith [neg_abs_le (conj (aa T K c) * R).re]
    rw [norm_mul, Complex.norm_conj] at h2
    have h3 : ‖R‖ ≤ LL T K c := hR
    have h4 : ‖R‖ ^ 2 ≤ LL T K c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    have h5 : 2 * (‖aa T K c‖ * ‖R‖) - S * ‖aa T K c‖ ^ 2 ≤ ‖R‖ ^ 2 / S := by
      rw [le_div_iff₀ hSpos]
      nlinarith [sq_nonneg (S * ‖aa T K c‖ - ‖R‖)]
    have h6 : ‖R‖ ^ 2 / S ≤ LL T K c ^ 2 / S := div_le_div_of_nonneg_right h4 hSpos.le
    linarith
  rw [hid]
  linarith

end

end TuriMath.TuranKubilius.Aux
