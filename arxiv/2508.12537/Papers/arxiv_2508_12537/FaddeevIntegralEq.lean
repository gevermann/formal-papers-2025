module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "On algebraic structures
   underlying the rational Kashiwara-Miwa-type models", arXiv:2508.12537 (v1),
   https://arxiv.org/abs/2508.12537v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12537.FaddeevIntegralDiff
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral-to-Product Identity for Faddeev's Quantum Dilogarithm (Section 6.4, Eq. 6.18)

Formalization of eq. (6.18) from Sergey Sergeev, *On algebraic structures underlying the rational
Kashiwara-Miwa-type models* (`arXiv:2508.12537v1`), equating the contour integral representation
`faddeevDilogIntegral` and the $q$-Pochhammer product representation `faddeevDilog` under
standard Lean axioms:

- Simplicity of every denominator zero `faddeevDilogDen b x₀ = 0` when $\mathrm{Re}(b) > 0$,
  $\mathrm{Im}(b) > 0$.
- Holomorphicity of the removable-singularity ratio `quotHolo` across all canceled zeros in the
  analyticity strip $|\mathrm{Im}(x)| < \mathrm{Im}(\eta)$.
- Strip periodicity along $i b$ and $i b^{-1}$, entire doubly-periodic extension `quotExt`,
  boundedness on the fundamental parallelogram, Liouville's theorem, and $x = -n \to -\infty$
  limit evaluation proving `faddeevDilogNum_eq_integral_mul_den` and `faddeevDilog_eq_integral`.
-/

public section

namespace Papers.arxiv_2508_12537

open Complex TauCeti Filter Topology

section FaddeevIntegralEq

private lemma differentiable_qPochhammer_left (q : ℂ) (m : ℕ) :
    Differentiable ℂ (fun a : ℂ => TauCeti.qPochhammer a q m) := by
  induction m with
  | zero =>
      simp only [TauCeti.qPochhammer_zero]
      exact differentiable_const 1
  | succ k ih =>
      simp only [TauCeti.qPochhammer_succ]
      exact ih.mul ((differentiable_const 1).sub (differentiable_id.mul_const (q ^ k)))

private lemma faddeevDilogDen_deriv_ne_zero {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    {x₀ : ℂ} (hx₀ : faddeevDilogDen b x₀ = 0) :
    deriv (faddeevDilogDen b) x₀ ≠ 0 := by
  have hb0 := mod_b_ne_zero_of_pos hbre
  set Q : ℂ := modQBar b ^ 2
  have hQ : ‖Q‖ < 1 := norm_modQBar_sq_lt_one hbre hbim
  set a : ℂ → ℂ := fun x => -modQBar b * exp (2 * Real.pi * b⁻¹ * x)
  have hqx₀ : TauCeti.qPochhammerInf (a x₀) Q = 0 := by
    simpa [faddeevDilogDen_eq hb0, a, Q] using hx₀
  have hex : ∃ n : ℕ, a x₀ * Q ^ n = 1 := by
    by_contra h
    push Not at h
    exact TauCeti.qPochhammerInf_ne_zero hQ h hqx₀
  obtain ⟨n, hn⟩ := hex
  set R : ℂ → ℂ := fun x =>
    TauCeti.qPochhammer (a x) Q n * TauCeti.qPochhammerInf (a x * Q ^ (n + 1)) Q
  have hfac : ∀ x : ℂ, faddeevDilogDen b x = (1 - a x * Q ^ n) * R x := by
    intro x
    rw [faddeevDilogDen_eq hb0]
    change TauCeti.qPochhammerInf (a x) Q = (1 - a x * Q ^ n) * R x
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hQ (a x) (n + 1), TauCeti.qPochhammer_succ]
    dsimp only [R]
    ring
  have hQpow_ne : ∀ k : ℕ, 0 < k → Q ^ k ≠ 1 := by
    intro k hk h1
    have hnorm : ‖Q‖ ^ k = 1 := by simpa [norm_pow] using congrArg norm h1
    have hlt : ‖Q‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg Q) hQ hk.ne'
    linarith
  have hqfin0 : TauCeti.qPochhammer (a x₀) Q n ≠ 0 := by
    intro h0
    obtain ⟨k, hk, hakeq⟩ := TauCeti.qPochhammer_eq_zero_iff.mp h0
    apply hQpow_ne (n - k) (Nat.sub_pos_of_lt hk)
    calc Q ^ (n - k) = (a x₀ * Q ^ k) * Q ^ (n - k) := by rw [hakeq, one_mul]
      _ = a x₀ * Q ^ n := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hk.le]
      _ = 1 := hn
  have hqinf0 : TauCeti.qPochhammerInf (a x₀ * Q ^ (n + 1)) Q ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hQ fun k => ?_
    have hpow : (a x₀ * Q ^ (n + 1)) * Q ^ k = Q ^ (k + 1) := by
      calc (a x₀ * Q ^ (n + 1)) * Q ^ k
          = (a x₀ * Q ^ n) * Q ^ (k + 1) := by ring
        _ = Q ^ (k + 1) := by rw [hn, one_mul]
    rw [hpow]
    exact hQpow_ne (k + 1) (Nat.succ_pos k)
  have hR0 : R x₀ ≠ 0 := mul_ne_zero hqfin0 hqinf0
  have ha_diff : Differentiable ℂ a := by
    intro x
    change DifferentiableAt ℂ (fun y : ℂ => -modQBar b * exp (2 * Real.pi * b⁻¹ * y)) x
    fun_prop
  have ha_deriv : HasDerivAt a (2 * Real.pi * b⁻¹ * a x₀) x₀ := by
    have hlin : HasDerivAt (fun x : ℂ => 2 * Real.pi * b⁻¹ * x) (2 * Real.pi * b⁻¹) x₀ := by
      simpa using (hasDerivAt_id x₀).const_mul (2 * Real.pi * b⁻¹)
    have hexp := hlin.cexp.const_mul (-modQBar b)
    refine hexp.congr_deriv ?_
    dsimp only [a]
    ring
  have hf0 : HasDerivAt (fun x : ℂ => 1 - a x * Q ^ n) (-(2 * Real.pi * b⁻¹)) x₀ := by
    have h := (ha_deriv.mul_const (Q ^ n)).const_sub (1 : ℂ)
    refine h.congr_deriv ?_
    calc -((2 * Real.pi * b⁻¹ * a x₀) * Q ^ n)
        = -(2 * Real.pi * b⁻¹ * (a x₀ * Q ^ n)) := by ring
      _ = -(2 * Real.pi * b⁻¹) := by rw [hn, mul_one]
  have hR_diff : DifferentiableAt ℂ R x₀ := by
    have h1 : Differentiable ℂ fun x : ℂ => TauCeti.qPochhammer (a x) Q n :=
      (differentiable_qPochhammer_left Q n).comp ha_diff
    have h2 : Differentiable ℂ fun x : ℂ => TauCeti.qPochhammerInf (a x * Q ^ (n + 1)) Q :=
      (TauCeti.differentiable_qPochhammerInf_left hQ).comp (ha_diff.mul_const _)
    exact (h1.mul h2) x₀
  have hprod := hf0.mul hR_diff.hasDerivAt
  have hval0 : 1 - a x₀ * Q ^ n = 0 := by rw [hn, sub_self]
  rw [hval0, zero_mul, add_zero] at hprod
  have hden_deriv : HasDerivAt (faddeevDilogDen b) (-(2 * Real.pi * b⁻¹) * R x₀) x₀ :=
    hprod.congr_of_eventuallyEq (Eventually.of_forall hfac)
  rw [hden_deriv.deriv]
  exact mul_ne_zero
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
      (inv_ne_zero hb0)))
    hR0

private lemma exists_ne_zero_nhds_faddeevDilogDen {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    (x₀ : ℂ) : ∀ᶠ x in 𝓝[≠] x₀, faddeevDilogDen b x ≠ 0 := by
  by_cases h0 : faddeevDilogDen b x₀ = 0
  · have hds_diff : Differentiable ℂ (dslope (faddeevDilogDen b) x₀) :=
      differentiableOn_univ.mp
        ((Complex.differentiableOn_dslope univ_mem).mpr
          ((faddeevDilogDen_differentiable hbre hbim).differentiableOn))
    have hds_ne : dslope (faddeevDilogDen b) x₀ x₀ ≠ 0 := by
      rw [dslope_same]
      exact faddeevDilogDen_deriv_ne_zero hbre hbim h0
    have hev : ∀ᶠ x in 𝓝 x₀, dslope (faddeevDilogDen b) x₀ x ≠ 0 :=
      hds_diff.continuous.continuousAt.eventually_ne hds_ne
    refine (hev.filter_mono nhdsWithin_le_nhds).mp ?_
    filter_upwards [self_mem_nhdsWithin] with x hx hds hden
    apply hds
    rw [dslope_of_ne _ hx, slope_def_field, hden, h0, sub_self, zero_div]
  · exact (faddeevDilogDen_differentiable hbre hbim).continuous.continuousAt.eventually_ne
      h0 |>.filter_mono nhdsWithin_le_nhds

private noncomputable def quotHolo (b : ℂ) (ε : ℝ) (x : ℂ) : ℂ :=
  if faddeevDilogDen b x = 0 then
    deriv (faddeevDilogNum b) x / (deriv (faddeevDilogDen b) x * faddeevDilogIntegral b x ε)
  else
    faddeevDilogNum b x / (faddeevDilogDen b x * faddeevDilogIntegral b x ε)

private noncomputable def stripSet (b : ℂ) : Set ℂ :=
  {x : ℂ | |x.im| < (modEta b).im}

private lemma isOpen_stripSet (b : ℂ) : IsOpen (stripSet b) :=
  isOpen_lt (Continuous.abs Complex.continuous_im) continuous_const

private lemma convex_stripSet (b : ℂ) : Convex ℝ (stripSet b) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b' ha hb' hab
  change |x.im| < (modEta b).im at hx
  change |y.im| < (modEta b).im at hy
  change |(a • x + b' • y).im| < (modEta b).im
  have him : (a • x + b' • y).im = a * x.im + b' * y.im := by simp [Complex.real_smul]
  rw [him]
  calc |a * x.im + b' * y.im| ≤ |a * x.im| + |b' * y.im| := abs_add_le _ _
    _ = a * |x.im| + b' * |y.im| := by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb']
    _ < a * (modEta b).im + b' * (modEta b).im := by nlinarith
    _ = (modEta b).im := by rw [← add_mul, hab, one_mul]

private lemma quotHolo_differentiableOn {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re)) :
    DifferentiableOn ℂ (quotHolo b ε) (stripSet b) := by
  intro x₀ hx₀
  have hS_open := isOpen_stripSet b
  have hint_diff : DifferentiableAt ℂ (fun x => faddeevDilogIntegral b x ε) x₀ :=
    ((faddeevDilogIntegral_differentiableOn hbre hε0 hε1) x₀ hx₀).differentiableAt
      (hS_open.mem_nhds hx₀)
  by_cases hden0 : faddeevDilogDen b x₀ = 0
  · have hnum0 : faddeevDilogNum b x₀ = 0 :=
      faddeevDilogDen_zero_implies_num_zero_in_strip hbre hbim (lt_of_abs_lt hx₀) hden0
    have hds_num : DifferentiableAt ℂ (dslope (faddeevDilogNum b) x₀) x₀ :=
      (differentiableOn_univ.mp
        ((Complex.differentiableOn_dslope univ_mem).mpr
          ((faddeevDilogNum_differentiable hbre hbim).differentiableOn))) x₀
    have hds_den : DifferentiableAt ℂ (dslope (faddeevDilogDen b) x₀) x₀ :=
      (differentiableOn_univ.mp
        ((Complex.differentiableOn_dslope univ_mem).mpr
          ((faddeevDilogDen_differentiable hbre hbim).differentiableOn))) x₀
    have hds_den_ne : dslope (faddeevDilogDen b) x₀ x₀ ≠ 0 := by
      rw [dslope_same]
      exact faddeevDilogDen_deriv_ne_zero hbre hbim hden0
    let g : ℂ → ℂ := fun x =>
      dslope (faddeevDilogNum b) x₀ x /
        (dslope (faddeevDilogDen b) x₀ x * faddeevDilogIntegral b x ε)
    have hg_diff : DifferentiableAt ℂ g x₀ :=
      hds_num.div (hds_den.mul hint_diff)
        (mul_ne_zero hds_den_ne (faddeevDilogIntegral_ne_zero b x₀ ε))
    have hev_ne : ∀ᶠ x in 𝓝 x₀, x ≠ x₀ → faddeevDilogDen b x ≠ 0 :=
      eventually_nhdsWithin_iff.mp (exists_ne_zero_nhds_faddeevDilogDen hbre hbim x₀)
    have hev_eq : quotHolo b ε =ᶠ[𝓝 x₀] g := by
      refine hev_ne.mono fun x hx => ?_
      by_cases hxx : x = x₀
      · subst hxx
        simp only [quotHolo, g, hden0, ↓reduceIte, dslope_same]
      · have hdx : faddeevDilogDen b x ≠ 0 := hx hxx
        simp only [quotHolo, g, hdx, ↓reduceIte, dslope_of_ne _ hxx, slope_def_field,
          hnum0, hden0, sub_zero]
        have hsub : x - x₀ ≠ 0 := sub_ne_zero.mpr hxx
        field_simp [hsub, hdx, faddeevDilogIntegral_ne_zero b x ε]
    exact (hg_diff.congr_of_eventuallyEq hev_eq).differentiableWithinAt
  · have hev_ne : ∀ᶠ x in 𝓝 x₀, faddeevDilogDen b x ≠ 0 :=
      (faddeevDilogDen_differentiable hbre hbim).continuous.continuousAt.eventually_ne hden0
    have hev_eq : quotHolo b ε =ᶠ[𝓝 x₀]
        fun x => faddeevDilogNum b x / (faddeevDilogDen b x * faddeevDilogIntegral b x ε) :=
      hev_ne.mono fun x hx => by simp only [quotHolo, hx, ↓reduceIte]
    have hf_diff : DifferentiableAt ℂ
        (fun x => faddeevDilogNum b x / (faddeevDilogDen b x * faddeevDilogIntegral b x ε)) x₀ :=
      ((faddeevDilogNum_differentiable hbre hbim) x₀).div
        (((faddeevDilogDen_differentiable hbre hbim) x₀).mul hint_diff)
        (mul_ne_zero hden0 (faddeevDilogIntegral_ne_zero b x₀ ε))
    exact (hf_diff.congr_of_eventuallyEq hev_eq).differentiableWithinAt

private lemma exists_mem_open_ne_zero_den {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    {U : Set ℂ} (hU : IsOpen U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∃ z₁ ∈ U, faddeevDilogDen b z₁ ≠ 0 := by
  by_cases h0 : faddeevDilogDen b z₀ = 0
  · have hev1 : ∀ᶠ z in 𝓝[≠] z₀, z ∈ U := nhdsWithin_le_nhds (hU.mem_nhds hz₀)
    have hev2 := exists_ne_zero_nhds_faddeevDilogDen hbre hbim z₀
    have hev : {z : ℂ | z ∈ U ∧ faddeevDilogDen b z ≠ 0} ∈ 𝓝[≠] z₀ := hev1.and hev2
    rw [nhdsWithin, Filter.mem_inf_principal] at hev
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
    have hz1 : z₀ + ((r / 2 : ℝ) : ℂ) ≠ z₀ := by
      intro heq
      have hre := congrArg Complex.re heq
      simp only [add_re, ofReal_re] at hre
      linarith
    have hz1_mem : z₀ + ((r / 2 : ℝ) : ℂ) ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
    have hp := hball hz1_mem hz1
    exact ⟨z₀ + ((r / 2 : ℝ) : ℂ), hp.1, hp.2⟩
  · exact ⟨z₀, hz₀, h0⟩

private lemma quotHolo_shift_b {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re))
    {z : ℂ} (hz1 : z ∈ stripSet b) (hz2 : z + I * b ∈ stripSet b) :
    quotHolo b ε (z + I * b) = quotHolo b ε z := by
  have hb0 := mod_b_ne_zero_of_pos hbre
  let U : Set ℂ := stripSet b ∩ {w : ℂ | w + I * b ∈ stripSet b}
  have hU_open : IsOpen U :=
    (isOpen_stripSet b).inter ((isOpen_stripSet b).preimage (continuous_id.add continuous_const))
  have hU_conv : Convex ℝ U := by
    refine (convex_stripSet b).inter ?_
    rw [convex_iff_forall_pos]
    intro x hx y hy a b' ha hb' hab
    change x + I * b ∈ stripSet b at hx
    change y + I * b ∈ stripSet b at hy
    change (a • x + b' • y) + I * b ∈ stripSet b
    have hlin : (a • x + b' • y) + I * b = a • (x + I * b) + b' • (y + I * b) := by
      simp only [Complex.real_smul]
      rw [show (a : ℂ) * (x + I * b) + (b' : ℂ) * (y + I * b) =
          ((a : ℂ) * x + (b' : ℂ) * y) + ((a + b' : ℝ) : ℂ) * (I * b) by push_cast; ring,
        hab, Complex.ofReal_one, one_mul]
    rw [hlin]
    exact (convex_stripSet b) hx hy ha.le hb'.le hab
  have hz0_mem : ((-b.re / 2 : ℝ) : ℂ) * I ∈ U := by
    have hbrei : 0 < (b⁻¹).re := inv_re_pos_of_pos hbre
    change ((-b.re / 2 : ℝ) : ℂ) * I ∈ stripSet b ∧
      ((-b.re / 2 : ℝ) : ℂ) * I + I * b ∈ stripSet b
    simp only [stripSet, Set.mem_ofPred_eq, modEta_im_eq]
    refine ⟨?_, ?_⟩
    · have him : ((((-b.re / 2 : ℝ) : ℂ) * I).im) = -(b.re / 2) := by simp; ring
      rw [him, abs_neg, abs_div, abs_of_pos hbre, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · have him : ((((-b.re / 2 : ℝ) : ℂ) * I + I * b).im) = b.re / 2 := by
        simp [Complex.mul_im]; ring
      rw [him, abs_div, abs_of_pos hbre, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  obtain ⟨z₁, hz1_mem, hden1⟩ := exists_mem_open_ne_zero_den hbre hbim hU_open hz0_mem
  have hcont_den : ContinuousAt (faddeevDilogDen b) z₁ :=
    (faddeevDilogDen_differentiable hbre hbim).continuous.continuousAt
  have hev_U : ∀ᶠ w in 𝓝 z₁, w ∈ U := hU_open.mem_nhds hz1_mem
  have hev_in : ∀ᶠ w in 𝓝 z₁, w ∈ U ∧ faddeevDilogDen b w ≠ 0 :=
    hev_U.and (hcont_den.eventually_ne hden1)
  have hev_eq : (fun w => quotHolo b ε (w + I * b)) =ᶠ[𝓝 z₁] quotHolo b ε := by
    refine hev_in.mono fun w ⟨hwU, hdw⟩ => ?_
    let x : ℂ := w + I * b / 2
    have hxm : x - I * b / 2 = w := by dsimp only [x]; ring
    have hxp : x + I * b / 2 = w + I * b := by dsimp only [x]; ring
    have hx_im : |x.im| < (b⁻¹).re / 2 := by
      have hw1 : -(modEta b).im < w.im := neg_lt_of_abs_lt hwU.1
      have hw2 : (w + I * b).im < (modEta b).im := lt_of_abs_lt hwU.2
      have hxim : x.im = w.im + b.re / 2 := by simp [x, Complex.mul_im]
      have hwpim : (w + I * b).im = w.im + b.re := by simp [Complex.mul_im]
      rw [modEta_im_eq] at hw1 hw2
      rw [abs_lt]
      constructor <;> linarith
    have hnum_sh := faddeevDilogNum_shift_b hbre hbim x
    have hden_sh := faddeevDilogDen_shift_b hb0 x
    have hint_sh := faddeevDilogIntegral_diff_b_mul hbre hx_im hε0 hε1
    rw [hxm, hxp] at hnum_sh hden_sh hint_sh
    have hdw' : faddeevDilogDen b (w + I * b) ≠ 0 := by rwa [← hden_sh]
    have hc_ne : 1 + exp (2 * Real.pi * b * x) ≠ 0 := by
      intro h0
      apply faddeevDilogIntegral_ne_zero b w ε
      rw [hint_sh, h0, zero_mul]
    simp only [quotHolo, hdw', hdw, ↓reduceIte]
    rw [hnum_sh, ← hden_sh, hint_sh,
      mul_left_comm (faddeevDilogDen b w) (1 + exp (2 * Real.pi * b * x)),
      mul_div_mul_left _ _ hc_ne]
  have hf_ana : AnalyticOnNhd ℂ (fun w => quotHolo b ε (w + I * b)) U := by
    have hf_diff : DifferentiableOn ℂ (fun w => quotHolo b ε (w + I * b)) U := fun w hw =>
      (((quotHolo_differentiableOn hbre hbim hε0 hε1 (w + I * b) hw.2).differentiableAt
        ((isOpen_stripSet b).mem_nhds hw.2)).comp w
        (differentiable_id.add_const (I * b) w)).differentiableWithinAt
    exact hf_diff.analyticOnNhd hU_open
  have hg_ana : AnalyticOnNhd ℂ (quotHolo b ε) U :=
    ((quotHolo_differentiableOn hbre hbim hε0 hε1).mono Set.inter_subset_left).analyticOnNhd hU_open
  exact (hf_ana.eqOn_of_preconnected_of_eventuallyEq hg_ana hU_conv.isPreconnected hz1_mem hev_eq
    ⟨hz1, hz2⟩).symm.symm

private lemma quotHolo_shift_bInv {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re))
    {z : ℂ} (hz1 : z ∈ stripSet b) (hz2 : z + I * b⁻¹ ∈ stripSet b) :
    quotHolo b ε (z + I * b⁻¹) = quotHolo b ε z := by
  let U : Set ℂ := stripSet b ∩ {w : ℂ | w + I * b⁻¹ ∈ stripSet b}
  have hU_open : IsOpen U :=
    (isOpen_stripSet b).inter ((isOpen_stripSet b).preimage (continuous_id.add continuous_const))
  have hU_conv : Convex ℝ U := by
    refine (convex_stripSet b).inter ?_
    rw [convex_iff_forall_pos]
    intro x hx y hy a b' ha hb' hab
    change x + I * b⁻¹ ∈ stripSet b at hx
    change y + I * b⁻¹ ∈ stripSet b at hy
    change (a • x + b' • y) + I * b⁻¹ ∈ stripSet b
    have hlin : (a • x + b' • y) + I * b⁻¹ = a • (x + I * b⁻¹) + b' • (y + I * b⁻¹) := by
      simp only [Complex.real_smul]
      rw [show (a : ℂ) * (x + I * b⁻¹) + (b' : ℂ) * (y + I * b⁻¹) =
          ((a : ℂ) * x + (b' : ℂ) * y) + ((a + b' : ℝ) : ℂ) * (I * b⁻¹) by push_cast; ring,
        hab, Complex.ofReal_one, one_mul]
    rw [hlin]
    exact (convex_stripSet b) hx hy ha.le hb'.le hab
  have hbrei : 0 < (b⁻¹).re := inv_re_pos_of_pos hbre
  have hz0_mem : ((-(b⁻¹).re / 2 : ℝ) : ℂ) * I ∈ U := by
    change ((-(b⁻¹).re / 2 : ℝ) : ℂ) * I ∈ stripSet b ∧
      ((-(b⁻¹).re / 2 : ℝ) : ℂ) * I + I * b⁻¹ ∈ stripSet b
    simp only [stripSet, Set.mem_ofPred_eq, modEta_im_eq]
    refine ⟨?_, ?_⟩
    · have him : ((((-(b⁻¹).re / 2 : ℝ) : ℂ) * I).im) = -((b⁻¹).re / 2) := by simp; ring
      rw [him, abs_neg, abs_div, abs_of_pos hbrei, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · have him : ((((-(b⁻¹).re / 2 : ℝ) : ℂ) * I + I * b⁻¹).im) = (b⁻¹).re / 2 := by
        simp [Complex.mul_im]; ring
      rw [him, abs_div, abs_of_pos hbrei, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  obtain ⟨z₁, hz1_mem, hden1⟩ := exists_mem_open_ne_zero_den hbre hbim hU_open hz0_mem
  have hcont_den : ContinuousAt (faddeevDilogDen b) z₁ :=
    (faddeevDilogDen_differentiable hbre hbim).continuous.continuousAt
  have hev_U : ∀ᶠ w in 𝓝 z₁, w ∈ U := hU_open.mem_nhds hz1_mem
  have hev_in : ∀ᶠ w in 𝓝 z₁, w ∈ U ∧ faddeevDilogDen b w ≠ 0 :=
    hev_U.and (hcont_den.eventually_ne hden1)
  have hev_eq : (fun w => quotHolo b ε (w + I * b⁻¹)) =ᶠ[𝓝 z₁] quotHolo b ε := by
    refine hev_in.mono fun w ⟨hwU, hdw⟩ => ?_
    let x : ℂ := w + I * b⁻¹ / 2
    have hxm : x - I * b⁻¹ / 2 = w := by dsimp only [x]; ring
    have hxp : x + I * b⁻¹ / 2 = w + I * b⁻¹ := by dsimp only [x]; ring
    have hx_im : |x.im| < b.re / 2 := by
      have hw1 : -(modEta b).im < w.im := neg_lt_of_abs_lt hwU.1
      have hw2 : (w + I * b⁻¹).im < (modEta b).im := lt_of_abs_lt hwU.2
      have hxim : x.im = w.im + (b⁻¹).re / 2 := by simp [x, Complex.mul_im]
      have hwpim : (w + I * b⁻¹).im = w.im + (b⁻¹).re := by simp [Complex.mul_im]
      rw [modEta_im_eq] at hw1 hw2
      rw [abs_lt]
      constructor <;> linarith
    have hnum_sh := faddeevDilogNum_shift_bInv (mod_b_ne_zero_of_pos hbre) x
    have hden_sh := faddeevDilogDen_shift_bInv hbre hbim x
    have hint_sh := faddeevDilogIntegral_diff_bInv_mul hbre hx_im hε0 hε1
    rw [hxm, hxp] at hnum_sh hden_sh hint_sh
    have hc_ne : 1 + exp (2 * Real.pi * b⁻¹ * x) ≠ 0 := by
      intro h0
      apply faddeevDilogIntegral_ne_zero b w ε
      rw [hint_sh, h0, zero_mul]
    have hdw' : faddeevDilogDen b (w + I * b⁻¹) ≠ 0 := by
      rw [hden_sh]; exact mul_ne_zero hc_ne hdw
    simp only [quotHolo, hdw', hdw, ↓reduceIte]
    rw [← hnum_sh, hden_sh, hint_sh]
    field_simp [hc_ne, hdw, faddeevDilogIntegral_ne_zero b (w + I * b⁻¹) ε]
  have hf_ana : AnalyticOnNhd ℂ (fun w => quotHolo b ε (w + I * b⁻¹)) U := by
    have hf_diff : DifferentiableOn ℂ (fun w => quotHolo b ε (w + I * b⁻¹)) U := fun w hw =>
      (((quotHolo_differentiableOn hbre hbim hε0 hε1 (w + I * b⁻¹) hw.2).differentiableAt
        ((isOpen_stripSet b).mem_nhds hw.2)).comp w
        (differentiable_id.add_const (I * b⁻¹) w)).differentiableWithinAt
    exact hf_diff.analyticOnNhd hU_open
  have hg_ana : AnalyticOnNhd ℂ (quotHolo b ε) U :=
    ((quotHolo_differentiableOn hbre hbim hε0 hε1).mono Set.inter_subset_left).analyticOnNhd hU_open
  exact hf_ana.eqOn_of_preconnected_of_eventuallyEq hg_ana hU_conv.isPreconnected hz1_mem hev_eq
    ⟨hz1, hz2⟩

private noncomputable def kShift (b z : ℂ) : ℤ :=
  ⌊(z.im - (modEta b).im) / b.re⌋ + 1

private noncomputable def quotExt (b : ℂ) (ε : ℝ) (z : ℂ) : ℂ :=
  quotHolo b ε (z - (kShift b z : ℂ) * (I * b))

private lemma sub_kShift_mem_strip {b : ℂ} (hbre : 0 < b.re) (z : ℂ) :
    z - (kShift b z : ℂ) * (I * b) ∈ stripSet b := by
  have hbrei : 0 < (b⁻¹).re := inv_re_pos_of_pos hbre
  set H : ℝ := (modEta b).im
  have hH : b.re < 2 * H := by dsimp only [H]; rw [modEta_im_eq]; linarith
  have hk_gt : (z.im - H) / b.re < (kShift b z : ℝ) := by
    dsimp only [kShift]
    push_cast
    exact Int.lt_floor_add_one _
  have hk_le : (kShift b z : ℝ) ≤ (z.im - H) / b.re + 1 := by
    dsimp only [kShift]
    push_cast
    linarith [Int.floor_le ((z.im - H) / b.re)]
  have hkb_gt : z.im - H < (kShift b z : ℝ) * b.re := (div_lt_iff₀ hbre).mp hk_gt
  have hkb_le : (kShift b z : ℝ) * b.re ≤ z.im - H + b.re := by
    calc (kShift b z : ℝ) * b.re ≤ ((z.im - H) / b.re + 1) * b.re :=
          mul_le_mul_of_nonneg_right hk_le hbre.le
      _ = z.im - H + b.re := by field_simp [hbre.ne']
  have him : (z - (kShift b z : ℂ) * (I * b)).im = z.im - (kShift b z : ℝ) * b.re := by
    simp [Complex.mul_im]
  change |(z - (kShift b z : ℂ) * (I * b)).im| < H
  rw [him, abs_lt]
  constructor <;> linarith

private lemma quotHolo_shift_b_nat {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re))
    {w : ℂ} : ∀ m : ℕ, w ∈ stripSet b → w + (m : ℂ) * (I * b) ∈ stripSet b →
    quotHolo b ε (w + (m : ℂ) * (I * b)) = quotHolo b ε w
  | 0, _, _ => by simp
  | k + 1, hw, hwk => by
      have hk_mem : w + (k : ℂ) * (I * b) ∈ stripSet b := by
        have h1 : -(modEta b).im < w.im := neg_lt_of_abs_lt hw
        have h2 : (w + ((k + 1 : ℕ) : ℂ) * (I * b)).im < (modEta b).im := lt_of_abs_lt hwk
        have him1 : (w + (k : ℂ) * (I * b)).im = w.im + (k : ℝ) * b.re := by
          simp [Complex.mul_im]
        have him2 : (w + ((k + 1 : ℕ) : ℂ) * (I * b)).im = w.im + ((k : ℝ) + 1) * b.re := by
          simp [Complex.mul_im]
        rw [him2] at h2
        change |(w + (k : ℂ) * (I * b)).im| < (modEta b).im
        rw [him1, abs_lt]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) * b.re := mul_nonneg (Nat.cast_nonneg k) hbre.le
        constructor <;> linarith
      have hk1_mem : w + (k : ℂ) * (I * b) + I * b ∈ stripSet b := by
        simpa [Nat.cast_succ, add_mul, add_assoc] using hwk
      have hstep := quotHolo_shift_b hbre hbim hε0 hε1 hk_mem hk1_mem
      have hrec := quotHolo_shift_b_nat hbre hbim hε0 hε1 k hw hk_mem
      simpa [Nat.cast_succ, add_mul, add_assoc] using hstep.trans hrec

private lemma quotHolo_eq_of_sub_mem_strip {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re))
    (z : ℂ) {k : ℤ} (hk : z - (k : ℂ) * (I * b) ∈ stripSet b) :
    quotHolo b ε (z - (k : ℂ) * (I * b)) = quotExt b ε z := by
  have hk0 := sub_kShift_mem_strip hbre z
  dsimp only [quotExt]
  rcases le_total k (kShift b z) with hle | hle
  · set m : ℕ := (kShift b z - k).toNat
    have hm : (m : ℤ) = kShift b z - k := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
    have hadd : (z - (kShift b z : ℂ) * (I * b)) + (m : ℂ) * (I * b) =
        z - (k : ℂ) * (I * b) := by
      have hmC : (m : ℂ) = (kShift b z : ℂ) - (k : ℂ) := by exact_mod_cast hm
      rw [hmC]; ring
    have hnat := quotHolo_shift_b_nat hbre hbim hε0 hε1 m hk0 (by rwa [hadd])
    rwa [hadd] at hnat
  · set m : ℕ := (k - kShift b z).toNat
    have hm : (m : ℤ) = k - kShift b z := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
    have hadd : (z - (k : ℂ) * (I * b)) + (m : ℂ) * (I * b) =
        z - (kShift b z : ℂ) * (I * b) := by
      have hmC : (m : ℂ) = (k : ℂ) - (kShift b z : ℂ) := by exact_mod_cast hm
      rw [hmC]; ring
    have hnat := quotHolo_shift_b_nat hbre hbim hε0 hε1 m hk (by rwa [hadd])
    exact (hadd ▸ hnat).symm

private lemma quotExt_eq_on_strip {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re))
    {z : ℂ} (hz : z ∈ stripSet b) : quotExt b ε z = quotHolo b ε z := by
  have h := quotHolo_eq_of_sub_mem_strip hbre hbim hε0 hε1 z
    (by simpa using hz : z - ((0 : ℤ) : ℂ) * (I * b) ∈ stripSet b)
  simpa using h.symm

private lemma quotExt_differentiable {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re)) :
    Differentiable ℂ (quotExt b ε) := by
  intro z₀
  set k₀ : ℤ := kShift b z₀
  have hmem0 : z₀ - (k₀ : ℂ) * (I * b) ∈ stripSet b := sub_kShift_mem_strip hbre z₀
  have hcont : Continuous (fun z : ℂ => z - (k₀ : ℂ) * (I * b)) :=
    continuous_id.sub continuous_const
  have hev_mem : ∀ᶠ z in 𝓝 z₀, z - (k₀ : ℂ) * (I * b) ∈ stripSet b :=
    hcont.continuousAt.preimage_mem_nhds ((isOpen_stripSet b).mem_nhds hmem0)
  have hev_eq : quotExt b ε =ᶠ[𝓝 z₀] fun z => quotHolo b ε (z - (k₀ : ℂ) * (I * b)) :=
    hev_mem.mono fun z hz => (quotHolo_eq_of_sub_mem_strip hbre hbim hε0 hε1 z hz).symm
  have hdiff : DifferentiableAt ℂ (fun z => quotHolo b ε (z - (k₀ : ℂ) * (I * b))) z₀ :=
    ((quotHolo_differentiableOn hbre hbim hε0 hε1 _ hmem0).differentiableAt
      ((isOpen_stripSet b).mem_nhds hmem0)).comp z₀
      ((differentiable_id.sub_const _).differentiableAt)
  exact hdiff.congr_of_eventuallyEq hev_eq

private lemma quotExt_periodic_b {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re))
    (z : ℂ) : quotExt b ε (z + I * b) = quotExt b ε z := by
  set k₀ : ℤ := kShift b z
  have hmem : (z + I * b) - ((k₀ + 1 : ℤ) : ℂ) * (I * b) ∈ stripSet b := by
    rw [show (z + I * b) - ((k₀ + 1 : ℤ) : ℂ) * (I * b) = z - (k₀ : ℂ) * (I * b) by
      push_cast; ring]
    exact sub_kShift_mem_strip hbre z
  have h := quotHolo_eq_of_sub_mem_strip hbre hbim hε0 hε1 (z + I * b) hmem
  rw [← h]
  have heq : (z + I * b) - ((k₀ + 1 : ℤ) : ℂ) * (I * b) = z - (k₀ : ℂ) * (I * b) := by
    push_cast; ring
  rw [heq]
  rfl

private lemma quotExt_periodic_bInv {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re))
    (z : ℂ) : quotExt b ε (z + I * b⁻¹) = quotExt b ε z := by
  let U : Set ℂ := stripSet b ∩ {w : ℂ | w + I * b⁻¹ ∈ stripSet b}
  have hU_open : IsOpen U :=
    (isOpen_stripSet b).inter ((isOpen_stripSet b).preimage (continuous_id.add continuous_const))
  have hbrei : 0 < (b⁻¹).re := inv_re_pos_of_pos hbre
  have hz0_mem : ((-(b⁻¹).re / 2 : ℝ) : ℂ) * I ∈ U := by
    change ((-(b⁻¹).re / 2 : ℝ) : ℂ) * I ∈ stripSet b ∧
      ((-(b⁻¹).re / 2 : ℝ) : ℂ) * I + I * b⁻¹ ∈ stripSet b
    simp only [stripSet, Set.mem_ofPred_eq, modEta_im_eq]
    refine ⟨?_, ?_⟩
    · have him : ((((-(b⁻¹).re / 2 : ℝ) : ℂ) * I).im) = -((b⁻¹).re / 2) := by simp; ring
      rw [him, abs_neg, abs_div, abs_of_pos hbrei, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · have him : ((((-(b⁻¹).re / 2 : ℝ) : ℂ) * I + I * b⁻¹).im) = (b⁻¹).re / 2 := by
        simp [Complex.mul_im]; ring
      rw [him, abs_div, abs_of_pos hbrei, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  have hev_U : ∀ᶠ w in 𝓝 (((-(b⁻¹).re / 2 : ℝ) : ℂ) * I), w ∈ U :=
    hU_open.mem_nhds hz0_mem
  have hev_eq : (fun w => quotExt b ε (w + I * b⁻¹)) =ᶠ[𝓝 (((-(b⁻¹).re / 2 : ℝ) : ℂ) * I)]
      quotExt b ε := by
    refine hev_U.mono fun w hw => ?_
    dsimp only
    rw [quotExt_eq_on_strip hbre hbim hε0 hε1 hw.2, quotExt_eq_on_strip hbre hbim hε0 hε1 hw.1]
    exact quotHolo_shift_bInv hbre hbim hε0 hε1 hw.1 hw.2
  have hdiff := quotExt_differentiable hbre hbim hε0 hε1
  have hf_ana : AnalyticOnNhd ℂ (fun w => quotExt b ε (w + I * b⁻¹)) Set.univ :=
    (hdiff.comp (differentiable_id.add_const (I * b⁻¹))).differentiableOn.analyticOnNhd isOpen_univ
  have hg_ana : AnalyticOnNhd ℂ (quotExt b ε) Set.univ :=
    hdiff.differentiableOn.analyticOnNhd isOpen_univ
  exact hf_ana.eqOn_of_preconnected_of_eventuallyEq hg_ana isPreconnected_univ
    (Set.mem_univ _) hev_eq (Set.mem_univ z)

private lemma quotExt_add_int_periodic {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re))
    (z : ℂ) (m n : ℤ) :
    quotExt b ε (z + (m : ℂ) * (I * b) + (n : ℂ) * (I * b⁻¹)) = quotExt b ε z := by
  have hstep_nat : ∀ (step : ℂ), (∀ u, quotExt b ε (u + step) = quotExt b ε u) →
      ∀ (w : ℂ) (k : ℤ), quotExt b ε (w + (k : ℂ) * step) = quotExt b ε w := by
    intro step hper w k
    have hpos : ∀ (u : ℂ) (m : ℕ), quotExt b ε (u + (m : ℂ) * step) = quotExt b ε u := by
      intro u m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hper, ih]
    rcases k with m | m
    · exact hpos w m
    · have hm := hpos (w + (Int.negSucc m : ℂ) * step) (m + 1)
      have heq : (w + (Int.negSucc m : ℂ) * step) + ((m + 1 : ℕ) : ℂ) * step = w := by
        rw [Int.negSucc_eq]
        push_cast
        ring
      rw [heq] at hm
      exact hm.symm
  rw [hstep_nat (I * b⁻¹) (quotExt_periodic_bInv hbre hbim hε0 hε1),
    hstep_nat (I * b) (quotExt_periodic_b hbre hbim hε0 hε1)]

private lemma quotExt_const_one {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re))
    (z : ℂ) : quotExt b ε z = 1 := by
  have hb0 := mod_b_ne_zero_of_pos hbre
  let v₁ : ℂ := I * b
  let v₂ : ℂ := I * b⁻¹
  have hbinv_im : (b⁻¹).im = -b.im / Complex.normSq b := by rw [Complex.inv_im]
  have hdet_ne : v₁.re * v₂.im - v₁.im * v₂.re ≠ 0 := by
    have hv1 : v₁.re = -b.im ∧ v₁.im = b.re := by simp [v₁]
    have hv2 : v₂.re = -(b⁻¹).im ∧ v₂.im = (b⁻¹).re := by simp [v₂]
    have hns : (0 : ℝ) < Complex.normSq b := Complex.normSq_pos.mpr hb0
    rw [hv1.1, hv1.2, hv2.1, hv2.2, Complex.inv_re, hbinv_im]
    have hcalc : (-b.im) * (b.re / Complex.normSq b) - b.re * -(-b.im / Complex.normSq b) =
        -(2 * b.re * b.im) / Complex.normSq b := by ring
    rw [hcalc]
    exact div_ne_zero (neg_ne_zero.mpr (by positivity)) hns.ne'
  let P : Set ℂ :=
    (fun p : ℝ × ℝ => (p.1 : ℂ) * v₁ + (p.2 : ℂ) * v₂) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
  have hP_comp : IsCompact P :=
    (isCompact_Icc.prod isCompact_Icc).image
      (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hdiff := quotExt_differentiable hbre hbim hε0 hε1
  have hImP_bd : Bornology.IsBounded (quotExt b ε '' P) :=
    (hP_comp.image hdiff.continuous).isBounded
  have hrange_sub : Set.range (quotExt b ε) ⊆ quotExt b ε '' P := by
    rintro _ ⟨w, rfl⟩
    let D : ℝ := v₁.re * v₂.im - v₁.im * v₂.re
    have hD_ne : D ≠ 0 := hdet_ne
    let t₁ : ℝ := (w.re * v₂.im - w.im * v₂.re) / D
    let t₂ : ℝ := (v₁.re * w.im - v₁.im * w.re) / D
    have hlin : (t₁ : ℂ) * v₁ + (t₂ : ℂ) * v₂ = w := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.re_ofReal_mul]
        dsimp only [t₁, t₂]
        field_simp [hD_ne]
        dsimp only [D]; ring
      · simp only [Complex.add_im, Complex.im_ofReal_mul]
        dsimp only [t₁, t₂]
        field_simp [hD_ne]
        dsimp only [D]; ring
    let m : ℤ := ⌊t₁⌋
    let n : ℤ := ⌊t₂⌋
    let r₁ : ℝ := t₁ - m
    let r₂ : ℝ := t₂ - n
    have hr1 : r₁ ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr (Int.floor_le t₁),
      sub_le_iff_le_add.mpr (by linarith [Int.lt_floor_add_one t₁])⟩
    have hr2 : r₂ ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr (Int.floor_le t₂),
      sub_le_iff_le_add.mpr (by linarith [Int.lt_floor_add_one t₂])⟩
    let w₀ : ℂ := (r₁ : ℂ) * v₁ + (r₂ : ℂ) * v₂
    have hw₀P : w₀ ∈ P := ⟨(r₁, r₂), ⟨hr1, hr2⟩, rfl⟩
    have hw_eq : w = w₀ + (m : ℂ) * v₁ + (n : ℂ) * v₂ := by
      dsimp only [w₀, r₁, r₂]; rw [← hlin]; push_cast; ring
    refine ⟨w₀, hw₀P, ?_⟩
    rw [hw_eq, quotExt_add_int_periodic hbre hbim hε0 hε1 w₀ m n]
  obtain ⟨c, hc⟩ := hdiff.exists_const_forall_eq_of_bounded (hImP_bd.subset hrange_sub)
  have hnum_lim : Tendsto (fun n : ℕ => faddeevDilogNum b (-(n : ℂ))) atTop (𝓝 1) := by
    have hexp : Tendsto (fun n : ℕ => -modQ b * exp (2 * Real.pi * b * (-(n : ℂ)))) atTop
        (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ n : ℕ, ‖-modQ b * exp (2 * Real.pi * b * (-(n : ℂ)))‖ =
          ‖modQ b‖ * Real.exp (-(2 * Real.pi * b.re) * (n : ℝ)) := by
        intro n
        rw [norm_mul, norm_neg, Complex.norm_exp]
        congr 1; simp [Complex.mul_re]
      simp_rw [hnorm]
      exact tendsto_exp_neg_mul_nat (mul_pos (mul_pos two_pos Real.pi_pos) hbre) ‖modQ b‖
    have hcont : ContinuousAt (fun a : ℂ => TauCeti.qPochhammerInf a (modQ b ^ 2)) 0 :=
      (TauCeti.differentiable_qPochhammerInf_left
        (norm_modQ_sq_lt_one hbre hbim)).continuous.continuousAt
    have hlim := hcont.tendsto.comp hexp
    rw [TauCeti.qPochhammerInf_zero_left] at hlim
    refine hlim.congr fun n => ?_
    rw [faddeevDilogNum_eq hb0]; rfl
  have hden_lim : Tendsto (fun n : ℕ => faddeevDilogDen b (-(n : ℂ))) atTop (𝓝 1) := by
    have hbrei : 0 < (b⁻¹).re := inv_re_pos_of_pos hbre
    have hexp : Tendsto (fun n : ℕ => -modQBar b * exp (2 * Real.pi * b⁻¹ * (-(n : ℂ)))) atTop
        (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ n : ℕ, ‖-modQBar b * exp (2 * Real.pi * b⁻¹ * (-(n : ℂ)))‖ =
          ‖modQBar b‖ * Real.exp (-(2 * Real.pi * (b⁻¹).re) * (n : ℝ)) := by
        intro n
        rw [norm_mul, norm_neg, Complex.norm_exp]
        congr 1; simp [Complex.mul_re]
      simp_rw [hnorm]
      exact tendsto_exp_neg_mul_nat (mul_pos (mul_pos two_pos Real.pi_pos) hbrei) ‖modQBar b‖
    have hcont : ContinuousAt (fun a : ℂ => TauCeti.qPochhammerInf a (modQBar b ^ 2)) 0 :=
      (TauCeti.differentiable_qPochhammerInf_left
        (norm_modQBar_sq_lt_one hbre hbim)).continuous.continuousAt
    have hlim := hcont.tendsto.comp hexp
    rw [TauCeti.qPochhammerInf_zero_left] at hlim
    refine hlim.congr fun n => ?_
    rw [faddeevDilogDen_eq hb0]; rfl
  have hint_lim : Tendsto (fun n : ℕ => faddeevDilogIntegral b (-(n : ℂ)) ε) atTop (𝓝 1) := by
    have h := faddeevDilogIntegral_tendsto_neg_nat hbre hbre (Or.inl rfl) hε0 hε1 0 (by norm_num)
    simpa using h
  have hratio_lim : Tendsto (fun n : ℕ => faddeevDilogNum b (-(n : ℂ)) /
      (faddeevDilogDen b (-(n : ℂ)) * faddeevDilogIntegral b (-(n : ℂ)) ε)) atTop (𝓝 1) := by
    have h1 := hnum_lim.div (hden_lim.mul hint_lim) (by norm_num)
    rw [mul_one, div_one] at h1
    exact h1.congr fun _ => rfl
  have hev_ne : ∀ᶠ n : ℕ in atTop, faddeevDilogDen b (-(n : ℂ)) ≠ 0 :=
    hden_lim.eventually_ne one_ne_zero
  have hquot_lim : Tendsto (fun n : ℕ => quotExt b ε (-(n : ℂ))) atTop (𝓝 1) := by
    have hbrei : 0 < (b⁻¹).re := inv_re_pos_of_pos hbre
    refine hratio_lim.congr' (hev_ne.mono fun n hn => ?_)
    have hmem : -(n : ℂ) ∈ stripSet b := by
      change |(-(n : ℂ)).im| < (modEta b).im
      rw [Complex.neg_im, Complex.natCast_im, neg_zero, abs_zero, modEta_im_eq]
      linarith
    dsimp only
    rw [quotExt_eq_on_strip hbre hbim hε0 hε1 hmem]
    simp only [quotHolo, hn, ↓reduceIte]
  have hc_lim : Tendsto (fun n : ℕ => quotExt b ε (-(n : ℂ))) atTop (𝓝 c) :=
    tendsto_const_nhds.congr fun n => (hc (-(n : ℂ))).symm
  have hc1 : c = 1 := tendsto_nhds_unique hc_lim hquot_lim
  rw [hc z, hc1]

/-- Cleared-denominator equality of the $q$-Pochhammer and contour-integral representations of
Faddeev's quantum dilogarithm (Section 6.4, eq. 6.18) throughout the analyticity strip
$|\mathrm{Im}(x)| < \mathrm{Im}(\eta)$. -/
theorem faddeevDilogNum_eq_integral_mul_den {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    {x : ℂ} (hx : |x.im| < (modEta b).im) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re)) :
    faddeevDilogNum b x = faddeevDilogIntegral b x ε * faddeevDilogDen b x := by
  have hx_mem : x ∈ stripSet b := hx
  by_cases hden : faddeevDilogDen b x = 0
  · rw [hden, mul_zero]
    exact faddeevDilogDen_zero_implies_num_zero_in_strip hbre hbim (lt_of_abs_lt hx) hden
  · have hq := quotExt_eq_on_strip hbre hbim hε0 hε1 hx_mem
    rw [quotExt_const_one hbre hbim hε0 hε1 x] at hq
    simp only [quotHolo, hden, ↓reduceIte] at hq
    have hmul := (eq_div_iff (mul_ne_zero hden (faddeevDilogIntegral_ne_zero b x ε))).mp hq
    linear_combination -hmul

/-- Equality of the product and contour-integral representations of Faddeev's quantum dilogarithm
(Section 6.4, eq. 6.18) on the strip $|\mathrm{Im}(x)| < \mathrm{Im}(\eta)$ away from the
removable-singularity zero locus of `faddeevDilogDen`. -/
theorem faddeevDilog_eq_integral {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    {x : ℂ} (hx : |x.im| < (modEta b).im) (hden : faddeevDilogDen b x ≠ 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re)) :
    faddeevDilog b x = faddeevDilogIntegral b x ε := by
  rw [faddeevDilog_def, faddeevDilogNum_eq_integral_mul_den hbre hbim hx hε0 hε1,
    mul_div_cancel_right₀ _ hden]

/-- Strong-coupling ($b = e^{i\theta}$, $0 < \theta < \pi / 2$) specialization of eq. (6.18) in the
paper's stated analyticity strip $|\mathrm{Im}(x)| < \mathrm{Re}(b)$. -/
theorem faddeevDilog_eq_integral_strongCoupling {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2)
    {x : ℂ} (hx : |x.im| < (exp (I * θ)).re) (hden : faddeevDilogDen (exp (I * θ)) x ≠ 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < Real.pi * (exp (I * θ)).re) :
    faddeevDilog (exp (I * θ)) x = faddeevDilogIntegral (exp (I * θ)) x ε := by
  have hbre := strongCoupling_re_pos hθ0 hθpi
  have hbim := strongCoupling_im_pos hθ0 hθpi
  have hinv_re : ((exp (I * θ))⁻¹).re = (exp (I * θ)).re := by
    rw [← star_strongCoupling_b θ, Complex.star_def, Complex.conj_re]
  have hx' : |x.im| < (modEta (exp (I * θ))).im := by
    rwa [modEta_strongCoupling_im]
  have hε1' : ε < min (Real.pi * (exp (I * θ)).re) (Real.pi * ((exp (I * θ))⁻¹).re) := by
    rw [hinv_re, min_self]; exact hε1
  exact faddeevDilog_eq_integral hbre hbim hx' hden hε0 hε1'

end FaddeevIntegralEq

end Papers.arxiv_2508_12537
