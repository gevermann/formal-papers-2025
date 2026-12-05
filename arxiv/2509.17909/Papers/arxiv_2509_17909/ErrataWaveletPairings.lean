module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snježana Maksimović, "Asymptotic results
   for the distributional fractional Stockwell and fractional wavelet transforms",
   arXiv:2509.17909v1, https://arxiv.org/abs/2509.17909. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_17909/README.md.
-/

public import Papers.arxiv_2509_17909.ErrataWavelet

import PaperLib.MeasureTheory.Function.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Literal Pairing and Inversion Counterexamples for `arXiv:2509.17909v1`

This module formalizes Counterexample 12 for Snježana Maksimović, *Asymptotic results for the
distributional fractional Stockwell and fractional wavelet transforms* (`arXiv:2509.17909v1`), under
standard Lean axioms:

* `erratum_anpair_literal_fails`: refutes literal `\eqref{anpair}` (lines 384–385) on a nonzero
  Lizorkin wavelet `g ∈ 𝓢₀(ℝ)` at `α = π / 4`, against both Eq. (4.2) synthesis `frwtSynthFun` and
  repaired-exponent unflipped synthesis `frwtHalfSynthRepairedFun`.
* `erratum_sypair_literal_fails`: refutes literal `\eqref{sypair}` (lines 388–389) both at
  `α = π / 4` (chirp-sign and weight failure) and at `α = π / 2` directly inside
  `chirpLizorkinSubmodule (-π / 2)` (weight failure `(2π)⁻¹ ξ⁻²`).
* `erratum_ivw_double_two_pi_fails`: refutes the double `(2π)` normalization in Theorem 4.4
  (`\label{ivw}`, lines 395–402) for every `Real.sin α ≠ 0` on a nonzero Lizorkin wavelet
  satisfying the even Fourier-norm condition `∀ w, ‖ℱ g (-w)‖ = ‖ℱ g w‖`, on both the full plane
  and the upper half-plane.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17909

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Private real-valued even Lizorkin wavelet and bump witnesses -/

private def bumpLow : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private lemma bumpLow_supp_subset {w : ℝ} (hw : bumpLow w ≠ 0) :
    w ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have hmem : w ∈ tsupport (bumpLow : ℝ → ℝ) := subset_closure (Function.mem_support.mpr hw)
  rw [bumpLow.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hmem
  dsimp [bumpLow] at hmem
  exact ⟨by linarith, by linarith⟩

private def psiLow : 𝓢(ℝ, ℂ) :=
  (bumpLow.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bumpLow.contDiff)

private def psiEven : 𝓢(ℝ, ℂ) :=
  psiLow + SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) psiLow

private lemma psiEven_apply (w : ℝ) :
    psiEven w = ((bumpLow w + bumpLow (-w) : ℝ) : ℂ) := by
  simp only [psiEven, add_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    ContinuousLinearEquiv.coe_neg, Function.comp_apply, psiLow, Complex.ofReal_add]
  rfl

private lemma psiEven_mem_psiSubmodule : psiEven ∈ SchwartzMap.psiSubmodule ℝ := by
  rw [SchwartzMap.psiSubmodule_def]
  refine SchwartzMap.mem_flatSubmodule_of_eq_zero_on_open_superset Metric.isOpen_ball
    (Set.singleton_subset_iff.mpr (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)))
    fun w hw ↦ ?_
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hw
  have h1 : bumpLow w = 0 := by
    by_contra h
    have := (bumpLow_supp_subset h).1
    linarith
  have h2 : bumpLow (-w) = 0 := by
    by_contra h
    have := (bumpLow_supp_subset h).1
    linarith
  rw [psiEven_apply, h1, h2, add_zero, Complex.ofReal_zero]

private def gEven : SchwartzMap.lizorkinSubmodule ℝ :=
  (SchwartzMap.lizorkinFourierPhysCLE ℝ).symm ⟨psiEven, psiEven_mem_psiSubmodule⟩

private lemma gEven_eq_fourierPhysInvCLM :
    (gEven : 𝓢(ℝ, ℂ)) = SchwartzMap.fourierPhysInvCLM ℝ ℂ psiEven :=
  SchwartzMap.lizorkinFourierPhysCLE_symm_apply_coe ⟨psiEven, psiEven_mem_psiSubmodule⟩

private lemma fourierSymm_gEven_even (w : ℝ) :
    ‖fourierSymm (gEven : 𝓢(ℝ, ℂ)) (-w)‖ = ‖fourierSymm (gEven : 𝓢(ℝ, ℂ)) w‖ := by
  have hfs (u : ℝ) : fourierSymm (gEven : 𝓢(ℝ, ℂ)) u =
      ((Real.sqrt (2 * Real.pi) : ℝ)⁻¹ : ℂ) * psiEven u := by
    have hcoe : fourierSymm (gEven : 𝓢(ℝ, ℂ)) u =
        ((Real.sqrt (2 * Real.pi) : ℝ)⁻¹ : ℂ) *
          SchwartzMap.fourierPhysCLM ℝ ℂ (gEven : 𝓢(ℝ, ℂ)) u := by
      rw [fourierSymm_def, SchwartzMap.fourierPhysCLM_apply_eq_integral]
      congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm ((gEven : 𝓢(ℝ, ℂ)) x)]
      congr 2; push_cast; ring
    rw [hcoe, gEven_eq_fourierPhysInvCLM, SchwartzMap.fourierPhysCLM_fourierPhysInvCLM]
  rw [hfs (-w), hfs w, psiEven_apply (-w), psiEven_apply w, neg_neg, add_comm (bumpLow (-w))]

private def gEvenReal (s : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ w : ℝ, Real.cos (s * w) * bumpLow w

private lemma integrable_cos_bumpLow (s : ℝ) :
    Integrable (fun w : ℝ ↦ Real.cos (s * w) * bumpLow w) volume :=
  ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
    bumpLow.continuous).integrable_of_hasCompactSupport bumpLow.hasCompactSupport.mul_left

private lemma gEven_apply (s : ℝ) : (gEven : 𝓢(ℝ, ℂ)) s = (gEvenReal s : ℂ) := by
  rw [gEven_eq_fourierPhysInvCLM, SchwartzMap.fourierPhysInvCLM_apply_eq_integral]
  simp only [Module.finrank_self, pow_one, RCLike.inner_apply, conj_trivial, smul_eq_mul,
    Complex.real_smul, Complex.ofReal_inv]
  have heq : (fun w : ℝ ↦ Complex.exp (Complex.I * ((s * w : ℝ) : ℂ)) * psiEven w) =
      fun w : ℝ ↦ Complex.exp (Complex.I * ((s * w : ℝ) : ℂ)) * (bumpLow w : ℂ) +
        Complex.exp (Complex.I * ((s * w : ℝ) : ℂ)) * (bumpLow (-w) : ℂ) := by
    ext w; rw [psiEven_apply, Complex.ofReal_add, mul_add]
  have hint_of (c : ℝ) : Integrable (fun w : ℝ ↦
      Complex.exp (Complex.I * ((c * w : ℝ) : ℂ)) * (bumpLow w : ℂ)) volume :=
    ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).mul
      (Complex.continuous_ofReal.comp bumpLow.continuous)).integrable_of_hasCompactSupport
        ((bumpLow.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left)
  have hint1 := hint_of s
  have hint1_neg := hint_of (-s)
  have hint2 : Integrable (fun w : ℝ ↦
      Complex.exp (Complex.I * ((s * w : ℝ) : ℂ)) * (bumpLow (-w) : ℂ)) volume := by
    have heq2 : (fun w : ℝ ↦ Complex.exp (Complex.I * ((s * w : ℝ) : ℂ)) * (bumpLow (-w) : ℂ)) =
        fun w : ℝ ↦ (fun u : ℝ ↦ Complex.exp (Complex.I * ((-s * u : ℝ) : ℂ)) *
          (bumpLow u : ℂ)) (-1 * w) := by
      ext w; rw [show (-1 : ℝ) * w = -w by ring]; congr 2; push_cast; ring
    rw [heq2]
    exact hint1_neg.comp_mul_left' (by norm_num)
  have hneg : ∫ w : ℝ, Complex.exp (Complex.I * ((s * w : ℝ) : ℂ)) * (bumpLow (-w) : ℂ) =
      ∫ w : ℝ, Complex.exp (Complex.I * ((-s * w : ℝ) : ℂ)) * (bumpLow w : ℂ) := by
    have hcomp := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ Complex.exp (Complex.I * ((-s * u : ℝ) : ℂ)) * (bumpLow u : ℂ)) (-1)
    rw [inv_neg, inv_one, abs_neg, abs_one, one_smul] at hcomp
    refine (integral_congr_ae (.of_forall fun w ↦ ?_)).trans hcomp
    rw [show (-1 : ℝ) * w = -w by ring]; congr 2; push_cast; ring
  have hsum : (∫ w : ℝ, Complex.exp (Complex.I * ((s * w : ℝ) : ℂ)) * psiEven w) =
      ∫ w : ℝ, (((2 * Real.cos (s * w) * bumpLow w : ℝ) : ℂ)) := by
    rw [integral_congr_ae (.of_forall fun w ↦ congrFun heq w), integral_add hint1 hint2, hneg,
      ← integral_add hint1 hint1_neg]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    have hexp1 : Complex.exp (Complex.I * ((s * w : ℝ) : ℂ)) =
        (Real.cos (s * w) : ℂ) + (Real.sin (s * w) : ℂ) * Complex.I := by
      simpa [mul_comm] using Complex.exp_mul_I (s * w : ℝ)
    have hexp2 : Complex.exp (Complex.I * ((-s * w : ℝ) : ℂ)) =
        (Real.cos (s * w) : ℂ) - (Real.sin (s * w) : ℂ) * Complex.I := by
      rw [neg_mul]
      simpa [mul_comm, Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using
        Complex.exp_mul_I (-(s * w) : ℝ)
    dsimp only
    rw [hexp1, hexp2]; push_cast; ring
  have hreal_int : (∫ w : ℝ, ((2 * Real.cos (s * w) * bumpLow w : ℝ) : ℂ)) =
      ((2 * ∫ w : ℝ, Real.cos (s * w) * bumpLow w : ℝ) : ℂ) := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm ((integrable_cos_bumpLow s).const_mul 2)
    have hmul : (fun w : ℝ ↦ ((2 * Real.cos (s * w) * bumpLow w : ℝ) : ℂ)) =
        fun w : ℝ ↦ Complex.ofRealCLM (2 * (Real.cos (s * w) * bumpLow w)) := by
      ext w; simp [mul_assoc]
    rw [hmul, hcomm, integral_const_mul]; rfl
  have hcomm_arg : (fun ξ : ℝ ↦ Complex.exp (Complex.I * ((ξ * s : ℝ) : ℂ)) * psiEven ξ) =
      fun w : ℝ ↦ Complex.exp (Complex.I * ((s * w : ℝ) : ℂ)) * psiEven w := by
    ext w; rw [mul_comm w s]
  rw [hcomm_arg, hsum, hreal_int]
  simp only [gEvenReal, Complex.ofReal_mul, Complex.ofReal_inv]
  have h2 : ((2 : ℝ) : ℂ) ≠ 0 := by norm_num
  field_simp [h2, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private lemma gEvenReal_eq_re (s : ℝ) : gEvenReal s = ((gEven : 𝓢(ℝ, ℂ)) s).re := by
  rw [gEven_apply, Complex.ofReal_re]

private lemma continuous_gEvenReal : Continuous gEvenReal := by
  have hc : gEvenReal = fun s ↦ ((gEven : 𝓢(ℝ, ℂ)) s).re := funext gEvenReal_eq_re
  rw [hc]
  exact Complex.continuous_re.comp (gEven : 𝓢(ℝ, ℂ)).continuous

private lemma conjSchwartz_gEven :
    conjSchwartz (gEven : 𝓢(ℝ, ℂ)) = (gEven : 𝓢(ℝ, ℂ)) := by
  ext s
  rw [conjSchwartz_apply, gEven_apply, Complex.star_def, Complex.conj_ofReal]

private lemma gEvenReal_pos_of_abs_le {s : ℝ} (hs : |s| ≤ 3 / 2) : 0 < gEvenReal s := by
  have hnonneg : (0 : ℝ → ℝ) ≤ fun w ↦ Real.cos (s * w) * bumpLow w := fun w ↦ by
    by_cases hw : bumpLow w ≠ 0
    · have hwI := bumpLow_supp_subset hw
      have harg : |s * w| < Real.pi / 2 := by
        rw [abs_mul]
        have hwabs : |w| ≤ 3 / 4 := abs_le.mpr ⟨by linarith [hwI.1], hwI.2⟩
        calc |s| * |w| ≤ (3 / 2) * (3 / 4) := mul_le_mul hs hwabs (abs_nonneg w) (by positivity)
          _ < Real.pi / 2 := by linarith [Real.pi_gt_three]
      exact mul_nonneg (Real.cos_pos_of_mem_Ioo (abs_lt.mp harg)).le (bumpLow.nonneg' w)
    · push Not at hw; dsimp only [Pi.zero_apply]; rw [hw, mul_zero]
  have hint_pos : 0 < ∫ w : ℝ, Real.cos (s * w) * bumpLow w := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hnonneg (integrable_cos_bumpLow s)]
    refine lt_of_lt_of_le
      (Metric.measure_ball_pos volume (1 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)) ?_
    refine measure_mono fun w hw ↦ ?_
    rw [Function.mem_support]
    have hball : |w - 1 / 2| < 1 / 8 := by simpa [Real.dist_eq] using hw
    have hw_abs : |w| ≤ 3 / 4 := abs_le.mpr ⟨by linarith [abs_lt.mp hball],
      by linarith [abs_lt.mp hball]⟩
    have harg : |s * w| < Real.pi / 2 := by
      rw [abs_mul]
      calc |s| * |w| ≤ (3 / 2) * (3 / 4) := mul_le_mul hs hw_abs (abs_nonneg w) (by positivity)
        _ < Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hcos : 0 < Real.cos (s * w) := Real.cos_pos_of_mem_Ioo (abs_lt.mp harg)
    have hb1 : bumpLow w = 1 := bumpLow.one_of_mem_closedBall (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by dsimp [bumpLow]; norm_num) hw))
    rw [hb1, mul_one]; exact hcos.ne'
  exact mul_pos (inv_pos.mpr Real.pi_pos) hint_pos

private lemma gEven_apply_zero_ne_zero : (gEven : 𝓢(ℝ, ℂ)) 0 ≠ 0 := by
  rw [gEven_apply]
  exact Complex.ofReal_ne_zero.mpr (gEvenReal_pos_of_abs_le (by norm_num)).ne'

private lemma gEven_ne_zero : (gEven : 𝓢(ℝ, ℂ)) ≠ 0 := by
  intro h0; apply gEven_apply_zero_ne_zero; simp [h0]

private def bumpTimeZero : ContDiffBump (0 : ℝ) :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

private def testTimeZero : 𝓢(ℝ, ℂ) :=
  (bumpTimeZero.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bumpTimeZero.contDiff)

private lemma testTimeZero_apply (t : ℝ) : testTimeZero t = (bumpTimeZero t : ℂ) := rfl

private lemma bumpTimeZero_supp_subset {t : ℝ} (ht : bumpTimeZero t ≠ 0) :
    t ∈ Icc (-(1 / 8 : ℝ)) (1 / 8) := by
  have hmem : t ∈ tsupport (bumpTimeZero : ℝ → ℝ) := subset_closure (Function.mem_support.mpr ht)
  rw [bumpTimeZero.tsupport_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    abs_le] at hmem
  exact hmem

private def bumpOne : ContDiffBump (1 : ℝ) :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

private lemma bumpOne_supp_subset {x : ℝ} (hx : bumpOne x ≠ 0) :
    x ∈ Icc (7 / 8 : ℝ) (9 / 8) := by
  have hmem : x ∈ tsupport (bumpOne : ℝ → ℝ) := subset_closure (Function.mem_support.mpr hx)
  rw [bumpOne.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hmem
  dsimp [bumpOne] at hmem
  exact ⟨by linarith, by linarith⟩

private def prodBumpSchwartz {a b r₁ r₂ s₁ s₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂)
    (hs₁ : 0 < s₁) (hs₂ : s₁ < s₂) (R : ℝ)
    (hR : |a| + r₂ ≤ R ∧ |b| + s₂ ≤ R) : 𝓢(ℝ × ℝ, ℂ) :=
  let bx : ContDiffBump a := ⟨r₁, r₂, hr₁, hr₂⟩
  let by_ : ContDiffBump b := ⟨s₁, s₂, hs₁, hs₂⟩
  let f : ℝ × ℝ → ℂ := fun p ↦ ((bx p.1 * by_ p.2 : ℝ) : ℂ)
  have hf_cont : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp ((bx.contDiff.comp contDiff_fst).mul
      (by_.contDiff.comp contDiff_snd))
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) R)
      fun p hp ↦ ?_
    rw [Function.mem_support, ne_eq, Complex.ofReal_eq_zero, mul_eq_zero] at hp
    push Not at hp
    have hx : p.1 ∈ Metric.closedBall a r₂ :=
      bx.tsupport_eq ▸ subset_closure (Function.mem_support.mpr hp.1)
    have hy : p.2 ∈ Metric.closedBall b s₂ :=
      by_.tsupport_eq ▸ subset_closure (Function.mem_support.mpr hp.2)
    rw [Metric.mem_closedBall, Real.dist_eq] at hx hy
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · calc ‖p.1‖ = |p.1| := Real.norm_eq_abs _
        _ ≤ |a| + |p.1 - a| := by
            have := abs_add_le a (p.1 - a); simpa [add_sub_cancel] using this
        _ ≤ |a| + r₂ := by gcongr
        _ ≤ R := hR.1
    · calc ‖p.2‖ = |p.2| := Real.norm_eq_abs _
        _ ≤ |b| + |p.2 - b| := by
            have := abs_add_le b (p.2 - b); simpa [add_sub_cancel] using this
        _ ≤ |b| + s₂ := by gcongr
        _ ≤ R := hR.2
  hf_supp.toSchwartzMap hf_cont

private lemma prodBumpSchwartz_integrable_norm {a b r₁ r₂ s₁ s₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : r₁ < r₂) (hs₁ : 0 < s₁) (hs₂ : s₁ < s₂) (R : ℝ)
    (hR : |a| + r₂ ≤ R ∧ |b| + s₂ ≤ R) :
    Integrable (fun p : ℝ × ℝ ↦ ‖prodBumpSchwartz hr₁ hr₂ hs₁ hs₂ R hR p‖) volume := by
  let f := prodBumpSchwartz hr₁ hr₂ hs₁ hs₂ R hR
  have hsupp : HasCompactSupport (fun p : ℝ × ℝ ↦ ‖f p‖) := by
    refine (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) R)
      fun p hp ↦ ?_).norm
    rw [Function.mem_support, ne_eq] at hp
    let bx : ContDiffBump a := ⟨r₁, r₂, hr₁, hr₂⟩
    let by_ : ContDiffBump b := ⟨s₁, s₂, hs₁, hs₂⟩
    change ((bx p.1 * by_ p.2 : ℝ) : ℂ) ≠ 0 at hp
    rw [ne_eq, Complex.ofReal_eq_zero, mul_eq_zero] at hp
    push Not at hp
    have hx : p.1 ∈ Metric.closedBall a r₂ :=
      bx.tsupport_eq ▸ subset_closure (Function.mem_support.mpr hp.1)
    have hy : p.2 ∈ Metric.closedBall b s₂ :=
      by_.tsupport_eq ▸ subset_closure (Function.mem_support.mpr hp.2)
    rw [Metric.mem_closedBall, Real.dist_eq] at hx hy
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
      Real.norm_eq_abs, Real.norm_eq_abs]
    refine ⟨?_, ?_⟩
    · calc |p.1| ≤ |a| + |p.1 - a| := by
            have := abs_add_le a (p.1 - a); simpa [add_sub_cancel] using this
        _ ≤ |a| + r₂ := by gcongr
        _ ≤ R := hR.1
    · calc |p.2| ≤ |b| + |p.2 - b| := by
            have := abs_add_le b (p.2 - b); simpa [add_sub_cancel] using this
        _ ≤ |b| + s₂ := by gcongr
        _ ≤ R := hR.2
  exact f.continuous.norm.integrable_of_hasCompactSupport hsupp

private def phiPosSch : 𝓢(ℝ × ℝ, ℂ) :=
  prodBumpSchwartz (a := 1) (b := 1) (r₁ := 1 / 16) (r₂ := 1 / 8)
    (s₁ := 1 / 16) (s₂ := 1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (2 : ℝ) ⟨by norm_num, by norm_num⟩

private lemma phiPosSch_apply (p : ℝ × ℝ) :
    phiPosSch p = ((bumpOne p.1 * bumpOne p.2 : ℝ) : ℂ) := rfl

private lemma phiPos_mem_yPlus : phiPosSch ∈ schwartzYPlusSubmodule := by
  rw [schwartzYPlusSubmodule_def]
  have hU : IsOpen {p : ℝ × ℝ | p.2 < (3 / 4 : ℝ)} := isOpen_lt continuous_snd continuous_const
  have hAU : {p : ℝ × ℝ | p.2 ≤ 0} ⊆ {p : ℝ × ℝ | p.2 < (3 / 4 : ℝ)} :=
    fun _ hp ↦ lt_of_le_of_lt hp (by norm_num : (0 : ℝ) < 3 / 4)
  refine SchwartzMap.mem_flatSubmodule_of_eq_zero_on_open_superset hU hAU
    fun p (hp : p.2 < 3 / 4) ↦ ?_
  have hb0 : bumpOne p.2 = 0 := by
    by_contra h
    have := (bumpOne_supp_subset h).1
    linarith
  rw [phiPosSch_apply, hb0, mul_zero, Complex.ofReal_zero]

private def phiPos : schwartzYPlusSubmodule := ⟨phiPosSch, phiPos_mem_yPlus⟩

private lemma phiPos_apply (p : ℝ × ℝ) :
    (phiPos : 𝓢(ℝ × ℝ, ℂ)) p = ((bumpOne p.1 * bumpOne p.2 : ℝ) : ℂ) := rfl

private lemma sin_half_sub_sq_pos {x t : ℝ} (hx : bumpOne x ≠ 0) (ht : bumpTimeZero t ≠ 0) :
    0 < Real.sin ((x ^ 2 - t ^ 2) / 2) := by
  have hxI := bumpOne_supp_subset hx
  have htI := bumpTimeZero_supp_subset ht
  have ht_sq : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [htI.1, htI.2]
  have hx_sq_lo : (7 / 8 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith [hxI.1, hxI.2]
  have hx_sq_hi : x ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by nlinarith [hxI.1, hxI.2]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [Real.pi_gt_three, sq_nonneg t])

private lemma double_integral_pos_of_nonneg {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {H : α → β → ℝ}
    (hnonneg : ∀ a b, 0 ≤ H a b) (hint_inner : ∀ a, Integrable (H a) ν)
    (hint_outer : Integrable (fun a ↦ ∫ b, H a b ∂ν) μ)
    {U : Set α} {V : Set β} (hU_pos : 0 < μ U) (hV_pos : 0 < ν V)
    (hH_pos : ∀ a ∈ U, ∀ b ∈ V, 0 < H a b) :
    0 < ∫ a, ∫ b, H a b ∂ν ∂μ := by
  have hinner_nonneg : (0 : α → ℝ) ≤ fun a ↦ ∫ b, H a b ∂ν := fun a ↦
    integral_nonneg (hnonneg a)
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg hinner_nonneg hint_outer]
  refine lt_of_lt_of_le hU_pos (measure_mono fun a ha ↦ ?_)
  rw [Function.mem_support]
  have ha_pos : 0 < ∫ b, H a b ∂ν := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (hnonneg a) (hint_inner a)]
    exact lt_of_lt_of_le hV_pos
      (measure_mono fun b hb ↦ Function.mem_support.mpr (hH_pos a ha b hb).ne')
  exact ha_pos.ne'

/-!
### 2. Literal `\eqref{anpair}` and `\eqref{sypair}` chirp/weight counterexamples at `α = π / 4`
-/

private lemma cexp_chirp_im_neg (t x : ℝ) :
    (chirpFun 1 t * chirpFun (-1) x).im = -Real.sin ((x ^ 2 - t ^ 2) / 2) := by
  simp only [chirpFun_apply]
  rw [← Complex.exp_add]
  have hexp : Complex.I * ((1 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 +
      Complex.I * ((-1 : ℝ) : ℂ) * (x : ℂ) ^ 2 / 2 =
      (((-( (x ^ 2 - t ^ 2) / 2 )) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_mul_I, Complex.add_im, Complex.mul_im, Complex.cos_ofReal_im,
    Complex.sin_ofReal_im, Complex.sin_ofReal_re, Complex.I_re, Complex.I_im]
  simp [Real.sin_neg]

private lemma cexp_chirp_im_pos (t x : ℝ) :
    (chirpFun (-1) t * chirpFun 1 x).im = Real.sin ((x ^ 2 - t ^ 2) / 2) := by
  simp only [chirpFun_apply]
  rw [← Complex.exp_add]
  have hexp : Complex.I * ((-1 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 +
      Complex.I * ((1 : ℝ) : ℂ) * (x : ℂ) ^ 2 / 2 =
      (((x ^ 2 - t ^ 2) / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_mul_I, Complex.add_im, Complex.mul_im, Complex.cos_ofReal_im,
    Complex.sin_ofReal_im, Complex.sin_ofReal_re, Complex.I_re, Complex.I_im]
  simp

private lemma frwt_anpair_im_neg {α : ℝ} (hsin : Real.sin α ≠ 0) (hcot : frftCot α = 1) :
    (frwtDist α hsin (gEven : 𝓢(ℝ, ℂ)) (testTimeZero : 𝓢'(ℝ, ℂ)) phiPos).im < 0 ∧
      (∫ p : ℝ × ℝ, if 0 < p.2 then
        (phiPos : 𝓢(ℝ × ℝ, ℂ)) p *
          frwtFun α (conjSchwartz (gEven : 𝓢(ℝ, ℂ))) testTimeZero p.1 p.2
      else 0).im < 0 := by
  have hdist_eq :
      frwtDist α hsin (gEven : 𝓢(ℝ, ℂ)) (testTimeZero : 𝓢'(ℝ, ℂ)) phiPos =
        ∫ p : ℝ × ℝ, if 0 < p.2 then
          (phiPos : 𝓢(ℝ × ℝ, ℂ)) p *
            frwtFun α (conjSchwartz (gEven : 𝓢(ℝ, ℂ))) testTimeZero p.1 p.2
        else 0 := by
    rw [frwtDist_coe_schwartz α hsin (gEven : 𝓢(ℝ, ℂ)) testTimeZero phiPos]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    by_cases hp : 0 < p.2
    · simp [hp, conjSchwartz_gEven, mul_comm]
    · simp [hp]
  suffices hlt : (frwtDist α hsin (gEven : 𝓢(ℝ, ℂ)) (testTimeZero : 𝓢'(ℝ, ℂ)) phiPos).im < 0 by
    exact ⟨hlt, hdist_eq ▸ hlt⟩
  let H : (ℝ × ℝ) → ℝ → ℝ := fun p t ↦
    if 0 < p.2 then
      bumpOne p.1 * bumpOne p.2 * (Real.sqrt p.2)⁻¹ * bumpTimeZero t *
        gEvenReal ((t - p.1) / p.2) * Real.sin ((p.1 ^ 2 - t ^ 2) / 2)
    else 0
  have hH_nonneg : ∀ p t, 0 ≤ H p t := fun p t ↦ by
    by_cases hp2 : 0 < p.2
    · simp only [H, hp2, ↓reduceIte]
      by_cases hbx : bumpOne p.1 = 0
      · simp [hbx]
      by_cases hby : bumpOne p.2 = 0
      · simp [hby]
      by_cases hbt : bumpTimeZero t = 0
      · simp [hbt]
      have hxI := bumpOne_supp_subset hbx
      have hyI := bumpOne_supp_subset hby
      have htI := bumpTimeZero_supp_subset hbt
      have hs_le : |(t - p.1) / p.2| ≤ 3 / 2 := by
        rw [abs_div, abs_of_pos hp2, div_le_iff₀ hp2]
        have hab : |t - p.1| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [htI.1, hxI.2],
          by linarith [htI.2, hxI.1]⟩
        linarith [hyI.1]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (bumpOne.nonneg' p.1) (bumpOne.nonneg' p.2))
        (inv_nonneg.mpr (Real.sqrt_nonneg p.2))) (bumpTimeZero.nonneg' t))
        (gEvenReal_pos_of_abs_le hs_le).le) (sin_half_sub_sq_pos hbx hbt).le
    · simp [H, hp2]
  have hinner_cplx : ∀ p : ℝ × ℝ, Integrable (fun t : ℝ ↦
      testTimeZero t * star ((gEven : 𝓢(ℝ, ℂ)) ((t - p.1) / p.2)) *
        chirpFun (frftCot α) t * chirpFun (-frftCot α) p.1) volume := fun p ↦ by
    by_cases hp2 : p.2 = 0
    · simp only [hp2, div_zero]
      refine (testTimeZero.integrable (μ := volume)).norm.const_mul
        (‖(gEven : 𝓢(ℝ, ℂ)) 0‖) |>.mono' ?_ (.of_forall fun t ↦ ?_)
      · refine ((testTimeZero.continuous.mul continuous_const).mul
          ((hasTemperateGrowth_chirpFun _).1.continuous.comp continuous_id) |>.mul
          continuous_const).aestronglyMeasurable
      · rw [norm_mul, norm_mul, norm_mul, norm_star, norm_chirpFun, norm_chirpFun, mul_one,
          mul_one, mul_comm ‖testTimeZero t‖]
    · have hc : Continuous (fun t : ℝ ↦
          testTimeZero t * star ((gEven : 𝓢(ℝ, ℂ)) ((t - p.1) / p.2)) *
            chirpFun (frftCot α) t * chirpFun (-frftCot α) p.1) :=
        (((testTimeZero.continuous.mul ((gEven : 𝓢(ℝ, ℂ)).continuous.comp
          ((continuous_id.sub continuous_const).div_const p.2)).star)).mul
          (hasTemperateGrowth_chirpFun _).1.continuous).mul continuous_const
      refine (testTimeZero.integrable (μ := volume)).norm.const_mul
        (SchwartzMap.seminorm ℂ 0 0 (gEven : 𝓢(ℝ, ℂ))) |>.mono' hc.aestronglyMeasurable
          (.of_forall fun t ↦ ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_star, norm_chirpFun, norm_chirpFun, mul_one,
        mul_one, mul_comm (SchwartzMap.seminorm ℂ 0 0 (gEven : 𝓢(ℝ, ℂ)))]
      exact mul_le_mul_of_nonneg_left ((gEven : 𝓢(ℝ, ℂ)).norm_le_seminorm ℂ _) (norm_nonneg _)
  have hinner_int : ∀ p, Integrable (H p) volume := fun p ↦ by
    by_cases hp2 : 0 < p.2
    · have hfun : H p = fun t : ℝ ↦
          (bumpOne p.1 * bumpOne p.2 * (Real.sqrt p.2)⁻¹) *
            (bumpTimeZero t * gEvenReal ((t - p.1) / p.2) * Real.sin ((p.1 ^ 2 - t ^ 2) / 2)) := by
        ext t; simp only [H, hp2, ↓reduceIte]; ring
      rw [hfun]
      have hcont : Continuous (fun t : ℝ ↦
          bumpTimeZero t * gEvenReal ((t - p.1) / p.2) * Real.sin ((p.1 ^ 2 - t ^ 2) / 2)) :=
        (bumpTimeZero.continuous.mul (continuous_gEvenReal.comp
          ((continuous_id.sub continuous_const).div_const p.2))).mul
          (Real.continuous_sin.comp ((continuous_const.sub (continuous_pow 2)).div_const 2))
      exact (hcont.integrable_of_hasCompactSupport
        bumpTimeZero.hasCompactSupport.mul_right.mul_right).const_mul _
    · simp only [H, hp2, ↓reduceIte]; exact integrable_zero ℝ ℝ volume
  have houter_cplx : Integrable (fun p : ℝ × ℝ ↦
      if 0 < p.2 then frwtFun α (gEven : 𝓢(ℝ, ℂ)) testTimeZero p.1 p.2 *
        (phiPos : 𝓢(ℝ × ℝ, ℂ)) p else 0) volume := by
    have h1 := (apply_frwtKernelTransposeCLM α hsin (gEven : 𝓢(ℝ, ℂ))
      (testTimeZero : 𝓢'(ℝ, ℂ)) phiPos).1
    refine h1.congr (.of_forall fun p ↦ ?_)
    by_cases hp : 0 < p.2
    · simp only [hp, ↓reduceIte, frwtKernelDist_def, SchwartzMap.coe_apply, frwtFun_def]
      rw [← integral_const_mul]
      congr 1
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [smul_eq_mul, frwtKernelSchwartz_apply_of_pos _ _ _ hp t, Complex.ofReal_inv]
      ring
    · simp [hp]
  have hH_im (p : ℝ × ℝ) : ∫ t : ℝ, H p t =
      -((if 0 < p.2 then frwtFun α (gEven : 𝓢(ℝ, ℂ)) testTimeZero p.1 p.2 *
        (phiPos : 𝓢(ℝ × ℝ, ℂ)) p else 0).im) := by
    by_cases hp : 0 < p.2
    · simp only [H, hp, ↓reduceIte]
      rw [frwtFun_def, phiPos_apply, mul_comm _ (((bumpOne p.1 * bumpOne p.2 : ℝ) : ℂ)),
        ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.im_ofReal_mul,
        ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (hinner_cplx p),
        ← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [Complex.imCLM_apply, testTimeZero_apply, ← conjSchwartz_apply, conjSchwartz_gEven,
        gEven_apply]
      have hreal : (bumpTimeZero t : ℂ) * (gEvenReal ((t - p.1) / p.2) : ℂ) *
          chirpFun (frftCot α) t * chirpFun (-frftCot α) p.1 =
          ((bumpTimeZero t * gEvenReal ((t - p.1) / p.2) : ℝ) : ℂ) *
            (chirpFun (frftCot α) t * chirpFun (-frftCot α) p.1) := by
        push_cast; ring
      rw [hreal, Complex.im_ofReal_mul, hcot, cexp_chirp_im_neg]; ring
    · simp [hp, H]
  have him_eq : (frwtDist α hsin (gEven : 𝓢(ℝ, ℂ)) (testTimeZero : 𝓢'(ℝ, ℂ)) phiPos).im =
      -∫ p : ℝ × ℝ, ∫ t : ℝ, H p t := by
    rw [frwtDist_coe_schwartz α hsin (gEven : 𝓢(ℝ, ℂ)) testTimeZero phiPos,
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm houter_cplx, ← integral_neg]
    congr 1; ext p
    rw [Complex.imCLM_apply, hH_im p, neg_neg]
  have houter_int : Integrable (fun p : ℝ × ℝ ↦ ∫ t : ℝ, H p t) volume := by
    have hfun : (fun p : ℝ × ℝ ↦ ∫ t : ℝ, H p t) = fun p : ℝ × ℝ ↦
        -(if 0 < p.2 then frwtFun α (gEven : 𝓢(ℝ, ℂ)) testTimeZero p.1 p.2 *
          (phiPos : 𝓢(ℝ × ℝ, ℂ)) p else 0).im := funext hH_im
    rw [hfun]
    exact (Complex.imCLM.integrable_comp houter_cplx).neg
  have hpos : 0 < ∫ p : ℝ × ℝ, ∫ t : ℝ, H p t := by
    refine double_integral_pos_of_nonneg hH_nonneg hinner_int houter_int
      (U := Metric.ball (1 : ℝ) (1 / 16) ×ˢ Metric.ball (1 : ℝ) (1 / 16))
      (V := Metric.ball (0 : ℝ) (1 / 16)) ?_
      (Metric.measure_ball_pos volume 0 (by norm_num)) fun p hp t ht ↦ ?_
    · rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod]
      exact ENNReal.mul_pos (Metric.measure_ball_pos volume 1 (by norm_num)).ne'
        (Metric.measure_ball_pos volume 1 (by norm_num)).ne'
    · have hb1 : bumpOne p.1 = 1 := bumpOne.one_of_mem_closedBall (Metric.ball_subset_closedBall
        (by simpa [bumpOne] using hp.1))
      have hb2 : bumpOne p.2 = 1 := bumpOne.one_of_mem_closedBall (Metric.ball_subset_closedBall
        (by simpa [bumpOne] using hp.2))
      have hbt : bumpTimeZero t = 1 := bumpTimeZero.one_of_mem_closedBall
        (Metric.ball_subset_closedBall (by simpa [bumpTimeZero] using ht))
      have hx_ball := hp.1
      have hy_ball := hp.2
      have ht_ball := ht
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hx_ball hy_ball
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht_ball
      have hp2 : 0 < p.2 := by linarith
      have hs_le : |(t - p.1) / p.2| ≤ 3 / 2 := by
        rw [abs_div, abs_of_pos hp2, div_le_iff₀ hp2]
        have hab : |t - p.1| ≤ 5 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      have hsin_pos := sin_half_sub_sq_pos (by rw [hb1]; exact one_ne_zero)
        (by rw [hbt]; exact one_ne_zero)
      simp only [H, hp2, ↓reduceIte, hb1, hb2, hbt, one_mul, mul_one]
      exact mul_pos (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hp2))
        (gEvenReal_pos_of_abs_le hs_le)) hsin_pos
  linarith

private lemma frwt_synth_im_pos_aux (α : ℝ) (hcot : frftCot α = 1) (F : ℝ → ℝ × ℝ → ℂ)
    (r : ℝ) (hF_eq : ∀ t : ℝ, F t = fun p : ℝ × ℝ ↦
      if 0 < p.2 then
        (phiPos : 𝓢(ℝ × ℝ, ℂ)) p * ((p.2 ^ r : ℝ) : ℂ) * (gEven : 𝓢(ℝ, ℂ)) ((t - p.1) / p.2) *
          chirpFun (-frftCot α) t * chirpFun (frftCot α) p.1 * ((p.2 ^ 2 : ℝ)⁻¹ : ℂ)
      else 0)
    (h_outer_int : Integrable (fun t : ℝ ↦
      ((((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ∫ p : ℝ × ℝ, F t p) * testTimeZero t) volume) :
    0 < (∫ t : ℝ, ((((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ∫ p : ℝ × ℝ, F t p) * testTimeZero t).im := by
  let H : ℝ → (ℝ × ℝ) → ℝ := fun t p ↦
    if 0 < p.2 then
      bumpTimeZero t * bumpOne p.1 * bumpOne p.2 * (p.2 ^ r) * (p.2 ^ 2)⁻¹ *
        gEvenReal ((t - p.1) / p.2) * Real.sin ((p.1 ^ 2 - t ^ 2) / 2)
    else 0
  have hH_nonneg : ∀ t p, 0 ≤ H t p := fun t p ↦ by
    by_cases hp2 : 0 < p.2
    · simp only [H, hp2, ↓reduceIte]
      by_cases hbt : bumpTimeZero t = 0
      · simp [hbt]
      by_cases hbx : bumpOne p.1 = 0
      · simp [hbx]
      by_cases hby : bumpOne p.2 = 0
      · simp [hby]
      have hxI := bumpOne_supp_subset hbx
      have hyI := bumpOne_supp_subset hby
      have htI := bumpTimeZero_supp_subset hbt
      have hs_le : |(t - p.1) / p.2| ≤ 3 / 2 := by
        rw [abs_div, abs_of_pos hp2, div_le_iff₀ hp2]
        have hab : |t - p.1| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [htI.1, hxI.2],
          by linarith [htI.2, hxI.1]⟩
        linarith [hyI.1]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (bumpTimeZero.nonneg' t) (bumpOne.nonneg' p.1)) (bumpOne.nonneg' p.2))
        (Real.rpow_nonneg hp2.le r)) (inv_nonneg.mpr (sq_nonneg p.2)))
        (gEvenReal_pos_of_abs_le hs_le).le) (sin_half_sub_sq_pos hbx hbt).le
    · simp [H, hp2]
  have hinner_cplx : ∀ t : ℝ, Integrable (F t) volume := fun t ↦ by
    rw [hF_eq t]
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        if 0 < p.2 then
          (phiPos : 𝓢(ℝ × ℝ, ℂ)) p * ((p.2 ^ r : ℝ) : ℂ) * (gEven : 𝓢(ℝ, ℂ)) ((t - p.1) / p.2) *
            chirpFun (-frftCot α) t * chirpFun (frftCot α) p.1 * ((p.2 ^ 2 : ℝ)⁻¹ : ℂ)
        else 0) volume := by
      have hopen : IsOpen ({p : ℝ × ℝ | 0 < p.2}) := isOpen_lt continuous_const continuous_snd
      have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
          (phiPos : 𝓢(ℝ × ℝ, ℂ)) p * ((p.2 ^ r : ℝ) : ℂ) * (gEven : 𝓢(ℝ, ℂ)) ((t - p.1) / p.2) *
            chirpFun (-frftCot α) t * chirpFun (frftCot α) p.1 * ((p.2 ^ 2 : ℝ)⁻¹ : ℂ))
          {p : ℝ × ℝ | 0 < p.2} := by
        intro p hp
        have hp_pos : 0 < p.2 := hp
        have hc1 : ContinuousAt (fun q : ℝ × ℝ ↦ (phiPos : 𝓢(ℝ × ℝ, ℂ)) q) p :=
          (phiPos : 𝓢(ℝ × ℝ, ℂ)).continuous.continuousAt
        have hc2 : ContinuousAt (fun q : ℝ × ℝ ↦ ((q.2 ^ r : ℝ) : ℂ)) p :=
          Complex.continuous_ofReal.continuousAt.comp
            (continuousAt_snd.rpow continuousAt_const (Or.inl hp_pos.ne'))
        have hc3 : ContinuousAt (fun q : ℝ × ℝ ↦ (gEven : 𝓢(ℝ, ℂ)) ((t - q.1) / q.2)) p :=
          (gEven : 𝓢(ℝ, ℂ)).continuous.continuousAt.comp
            ((continuousAt_const.sub continuousAt_fst).div continuousAt_snd hp_pos.ne')
        have hc4 : ContinuousAt (fun q : ℝ × ℝ ↦ chirpFun (frftCot α) q.1) p :=
          ((hasTemperateGrowth_chirpFun _).1.continuous.comp continuous_fst).continuousAt
        have hc5 : ContinuousAt (fun q : ℝ × ℝ ↦ ((q.2 ^ 2 : ℝ)⁻¹ : ℂ)) p :=
          (Complex.continuous_ofReal.comp (continuous_snd.pow 2)).continuousAt.inv₀
            (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hp_pos.ne'))
        exact (((((hc1.mul hc2).mul hc3).mul continuousAt_const).mul
          hc4).mul hc5).continuousWithinAt
      have hind : (fun p : ℝ × ℝ ↦ if 0 < p.2 then
            (phiPos : 𝓢(ℝ × ℝ, ℂ)) p * ((p.2 ^ r : ℝ) : ℂ) * (gEven : 𝓢(ℝ, ℂ)) ((t - p.1) / p.2) *
              chirpFun (-frftCot α) t * chirpFun (frftCot α) p.1 * ((p.2 ^ 2 : ℝ)⁻¹ : ℂ)
          else 0) = ({p : ℝ × ℝ | 0 < p.2}).indicator (fun p : ℝ × ℝ ↦
            (phiPos : 𝓢(ℝ × ℝ, ℂ)) p * ((p.2 ^ r : ℝ) : ℂ) * (gEven : 𝓢(ℝ, ℂ)) ((t - p.1) / p.2) *
              chirpFun (-frftCot α) t * chirpFun (frftCot α) p.1 * ((p.2 ^ 2 : ℝ)⁻¹ : ℂ)) := by
        ext p; by_cases hp : 0 < p.2 <;> simp [hp]
      rw [hind, aestronglyMeasurable_indicator_iff hopen.measurableSet]
      exact hcont.aestronglyMeasurable hopen.measurableSet
    have hsch : Integrable (fun p : ℝ × ℝ ↦ ‖phiPosSch p‖) volume :=
      prodBumpSchwartz_integrable_norm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        2 ⟨by norm_num, by norm_num⟩
    have hdom_int : Integrable (fun p : ℝ × ℝ ↦
        (max ((7 / 8 : ℝ) ^ r) ((9 / 8 : ℝ) ^ r) * (7 / 8 : ℝ) ^ (-2 : ℝ) *
          SchwartzMap.seminorm ℂ 0 0 (gEven : 𝓢(ℝ, ℂ))) * ‖phiPosSch p‖) volume :=
      hsch.const_mul _
    refine hdom_int.mono' hmeas (.of_forall fun p ↦ ?_)
    by_cases hp : 0 < p.2
    · by_cases hb : bumpOne p.2 = 0
      · have hp0 : phiPosSch p = 0 := by simp [phiPosSch_apply, hb]
        simp [hp, show (phiPos : 𝓢(ℝ × ℝ, ℂ)) p = 0 from hp0, hp0]
      · have hyI := bumpOne_supp_subset hb
        have hr_bd : p.2 ^ r ≤ max ((7 / 8 : ℝ) ^ r) ((9 / 8 : ℝ) ^ r) := by
          rcases le_total 0 r with hr0 | hr0
          · exact (Real.rpow_le_rpow hp.le hyI.2 hr0).trans (le_max_right _ _)
          · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hyI.1 hr0).trans (le_max_left _ _)
        have hp2_bd : (p.2 ^ 2)⁻¹ ≤ (7 / 8 : ℝ) ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
            Real.rpow_natCast]
          exact inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hyI.1 2)
        have hg_bd : ‖(gEven : 𝓢(ℝ, ℂ)) ((t - p.1) / p.2)‖ ≤
            SchwartzMap.seminorm ℂ 0 0 (gEven : 𝓢(ℝ, ℂ)) :=
          (gEven : 𝓢(ℝ, ℂ)).norm_le_seminorm ℂ _
        simp only [hp, ↓reduceIte, norm_mul, Complex.norm_real, norm_inv, norm_pow,
          Real.norm_of_nonneg (Real.rpow_nonneg hp.le r), Real.norm_of_nonneg hp.le,
          norm_chirpFun, mul_one]
        change ‖phiPosSch p‖ * p.2 ^ r * ‖(gEven : 𝓢(ℝ, ℂ)) ((t - p.1) / p.2)‖ * (p.2 ^ 2)⁻¹ ≤ _
        calc ‖phiPosSch p‖ * p.2 ^ r * ‖(gEven : 𝓢(ℝ, ℂ)) ((t - p.1) / p.2)‖ * (p.2 ^ 2)⁻¹
            ≤ ‖phiPosSch p‖ * max ((7 / 8 : ℝ) ^ r) ((9 / 8 : ℝ) ^ r) *
                SchwartzMap.seminorm ℂ 0 0 (gEven : 𝓢(ℝ, ℂ)) * (7 / 8 : ℝ) ^ (-2 : ℝ) := by
              gcongr
          _ = _ := by ring
    · simp only [hp, ↓reduceIte, norm_zero]; positivity
  have hH_pt (t : ℝ) (p : ℝ × ℝ) : H t p = bumpTimeZero t * (F t p).im := by
    rw [hF_eq t]
    by_cases hp : 0 < p.2
    · simp only [H, hp, ↓reduceIte]
      rw [phiPos_apply, gEven_apply]
      have hreal : ((bumpOne p.1 * bumpOne p.2 : ℝ) : ℂ) * ((p.2 ^ r : ℝ) : ℂ) *
          (gEvenReal ((t - p.1) / p.2) : ℂ) * chirpFun (-frftCot α) t *
          chirpFun (frftCot α) p.1 * ((p.2 ^ 2 : ℝ)⁻¹ : ℂ) =
          ((bumpOne p.1 * bumpOne p.2 * p.2 ^ r * (p.2 ^ 2)⁻¹ *
            gEvenReal ((t - p.1) / p.2) : ℝ) : ℂ) *
            (chirpFun (-frftCot α) t * chirpFun (frftCot α) p.1) := by
        push_cast; ring
      rw [hreal, Complex.im_ofReal_mul, hcot, cexp_chirp_im_pos]; ring
    · simp [H, hp]
  have hinner_int : ∀ t, Integrable (H t) volume := fun t ↦ by
    rw [show H t = fun p : ℝ × ℝ ↦ bumpTimeZero t * (F t p).im from funext (hH_pt t)]
    exact (Complex.imCLM.integrable_comp (hinner_cplx t)).const_mul _
  have h_im_t (t : ℝ) :
      (((((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ∫ p : ℝ × ℝ, F t p) * testTimeZero t).im =
        (2 * Real.pi)⁻¹ * ∫ p : ℝ × ℝ, H t p := by
    rw [testTimeZero_apply, mul_comm _ (bumpTimeZero t : ℂ), ← mul_assoc,
      ← Complex.ofReal_mul, Complex.im_ofReal_mul,
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (hinner_cplx t)]
    simp_rw [Complex.imCLM_apply]
    have hmul_eq : ∫ p : ℝ × ℝ, H t p = bumpTimeZero t * ∫ p : ℝ × ℝ, (F t p).im := by
      rw [show H t = fun p : ℝ × ℝ ↦ bumpTimeZero t * (F t p).im from funext (hH_pt t),
        integral_const_mul]
    rw [hmul_eq]; ring
  have him_eq : (∫ t : ℝ, ((((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ∫ p : ℝ × ℝ, F t p) *
      testTimeZero t).im = (2 * Real.pi)⁻¹ * ∫ t : ℝ, ∫ p : ℝ × ℝ, H t p := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm h_outer_int, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; rw [Complex.imCLM_apply, h_im_t t]
  have houter_int : Integrable (fun t : ℝ ↦ ∫ p : ℝ × ℝ, H t p) volume := by
    have hfun : (fun t : ℝ ↦ ∫ p : ℝ × ℝ, H t p) = fun t : ℝ ↦
        (2 * Real.pi) *
          (((((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ∫ p : ℝ × ℝ, F t p) * testTimeZero t).im := by
      ext t
      rw [h_im_t t, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [hfun]
    exact (Complex.imCLM.integrable_comp h_outer_int).const_mul _
  have hpos : 0 < ∫ t : ℝ, ∫ p : ℝ × ℝ, H t p := by
    refine double_integral_pos_of_nonneg hH_nonneg hinner_int houter_int
      (U := Metric.ball (0 : ℝ) (1 / 16))
      (V := Metric.ball (1 : ℝ) (1 / 16) ×ˢ Metric.ball (1 : ℝ) (1 / 16))
      (Metric.measure_ball_pos volume 0 (by norm_num)) ?_ fun t ht p hp ↦ ?_
    · rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod]
      exact ENNReal.mul_pos (Metric.measure_ball_pos volume 1 (by norm_num)).ne'
        (Metric.measure_ball_pos volume 1 (by norm_num)).ne'
    · have hb1 : bumpOne p.1 = 1 := bumpOne.one_of_mem_closedBall (Metric.ball_subset_closedBall
        (by simpa [bumpOne] using hp.1))
      have hb2 : bumpOne p.2 = 1 := bumpOne.one_of_mem_closedBall (Metric.ball_subset_closedBall
        (by simpa [bumpOne] using hp.2))
      have hbt : bumpTimeZero t = 1 := bumpTimeZero.one_of_mem_closedBall
        (Metric.ball_subset_closedBall (by simpa [bumpTimeZero] using ht))
      have hx_ball := hp.1
      have hy_ball := hp.2
      have ht_ball := ht
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hx_ball hy_ball
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht_ball
      have hp2 : 0 < p.2 := by linarith
      have hs_le : |(t - p.1) / p.2| ≤ 3 / 2 := by
        rw [abs_div, abs_of_pos hp2, div_le_iff₀ hp2]
        have hab : |t - p.1| ≤ 5 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      have hsin_pos := sin_half_sub_sq_pos (by rw [hb1]; exact one_ne_zero)
        (by rw [hbt]; exact one_ne_zero)
      simp only [H, hp2, ↓reduceIte, hb1, hb2, hbt, one_mul, mul_one]
      exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hp2 r)
        (inv_pos.mpr (sq_pos_of_pos hp2))) (gEvenReal_pos_of_abs_le hs_le)) hsin_pos
  rw [him_eq]
  exact mul_pos (inv_pos.mpr (by positivity)) hpos

private lemma frwt_synth_pi_div_four_im_pos {α : ℝ} (hsin : Real.sin α ≠ 0) (hcot : frftCot α = 1) :
    0 < (∫ t : ℝ, frwtSynthSchwartzCLM α hsin (gEven : 𝓢(ℝ, ℂ)) phiPos t * testTimeZero t).im ∧
      0 < (∫ t : ℝ,
        frwtHalfSynthRepairedCLM α hsin (gEven : 𝓢(ℝ, ℂ)) phiPos t * testTimeZero t).im := by
  have hint_sch (S : 𝓢(ℝ, ℂ)) : Integrable (fun t : ℝ ↦ S t * testTimeZero t) volume := by
    have hbd : ∀ t : ℝ, ‖S t * testTimeZero t‖ ≤
        SchwartzMap.seminorm ℂ 0 0 S * ‖testTimeZero t‖ := fun t ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (S.norm_le_seminorm ℂ _) (norm_nonneg _)
    exact (testTimeZero.integrable.norm.const_mul _).mono'
      (S.continuous.mul testTimeZero.continuous).aestronglyMeasurable (.of_forall hbd)
  refine ⟨?_, ?_⟩
  · let F : ℝ → ℝ × ℝ → ℂ := fun t p ↦ if 0 < p.2 then
      (phiPos : 𝓢(ℝ × ℝ, ℂ)) p * (((p.2 ^ (0 : ℝ) : ℝ) : ℂ)) * (gEven : 𝓢(ℝ, ℂ)) ((t - p.1) / p.2) *
        chirpFun (-frftCot α) t * chirpFun (frftCot α) p.1 * ((p.2 ^ 2 : ℝ)⁻¹ : ℂ) else 0
    have hF_eq : ∀ t : ℝ, F t = fun p : ℝ × ℝ ↦
        if 0 < p.2 then (phiPos : 𝓢(ℝ × ℝ, ℂ)) p * ((p.2 ^ (0 : ℝ) : ℝ) : ℂ) *
          (gEven : 𝓢(ℝ, ℂ)) ((t - p.1) / p.2) * chirpFun (-frftCot α) t *
          chirpFun (frftCot α) p.1 * ((p.2 ^ 2 : ℝ)⁻¹ : ℂ) else 0 := fun _ ↦ rfl
    have heq : (fun t : ℝ ↦ frwtSynthSchwartzCLM α hsin (gEven : 𝓢(ℝ, ℂ)) phiPos t *
        testTimeZero t) =
        fun t : ℝ ↦ ((((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ∫ p : ℝ × ℝ, F t p) * testTimeZero t := by
      ext t
      rw [frwtSynthSchwartzCLM_apply, frwtSynthFun_def]
      congr 2; refine integral_congr_ae (.of_forall fun p ↦ ?_)
      by_cases hp : 0 < p.2 <;> simp [F, hp]
    rw [heq]
    exact frwt_synth_im_pos_aux α hcot F 0 hF_eq
      ((hint_sch (frwtSynthSchwartzCLM α hsin (gEven : 𝓢(ℝ, ℂ)) phiPos)).congr
        (.of_forall fun t ↦ congrFun heq t))
  · let F : ℝ → ℝ × ℝ → ℂ := fun t p ↦ if 0 < p.2 then
      (phiPos : 𝓢(ℝ × ℝ, ℂ)) p * ((p.2 ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
        (gEven : 𝓢(ℝ, ℂ)) ((t - p.1) / p.2) * chirpFun (-frftCot α) t *
        chirpFun (frftCot α) p.1 * ((p.2 ^ 2 : ℝ)⁻¹ : ℂ) else 0
    have hF_eq : ∀ t : ℝ, F t = fun p : ℝ × ℝ ↦
        if 0 < p.2 then (phiPos : 𝓢(ℝ × ℝ, ℂ)) p * ((p.2 ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          (gEven : 𝓢(ℝ, ℂ)) ((t - p.1) / p.2) * chirpFun (-frftCot α) t *
          chirpFun (frftCot α) p.1 * ((p.2 ^ 2 : ℝ)⁻¹ : ℂ) else 0 := fun _ ↦ rfl
    have heq : (fun t : ℝ ↦ frwtHalfSynthRepairedCLM α hsin (gEven : 𝓢(ℝ, ℂ)) phiPos t *
        testTimeZero t) =
        fun t : ℝ ↦ ((((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ∫ p : ℝ × ℝ, F t p) * testTimeZero t := by
      ext t
      rw [frwtHalfSynthRepairedCLM_apply, frwtHalfSynthRepairedFun_def]
      congr 2; refine integral_congr_ae (.of_forall fun p ↦ ?_)
      by_cases hp : 0 < p.2
      · simp only [F, hp, ↓reduceIte]
        have hs : (Real.sqrt p.2)⁻¹ = p.2 ^ (-1 / 2 : ℝ) := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hp.le,
            ← Real.sqrt_eq_rpow]
        rw [← Complex.ofReal_inv, hs]
      · simp [F, hp]
    rw [heq]
    exact frwt_synth_im_pos_aux α hcot F (-1 / 2) hF_eq
      ((hint_sch (frwtHalfSynthRepairedCLM α hsin (gEven : 𝓢(ℝ, ℂ)) phiPos)).congr
        (.of_forall fun t ↦ congrFun heq t))

/-! ### 3. Public Counterexample 12 theorems -/

/-- **Counterexample 12a (Literal `\eqref{anpair}` fails, lines 384–385)**:
for `α = π / 4`, there exist `g ∈ SchwartzMap.lizorkinSubmodule ℝ`, `f : 𝓢(ℝ, ℂ)`, and
`Φ : schwartzYPlusSubmodule` such that the distributional analysis pairing
`frwtDist (π / 4) hsin g (f : 𝓢'(ℝ, ℂ)) Φ` disagrees with both the literal Eq. (4.2) synthesis
pairing `(f : 𝓢'(ℝ, ℂ)) (frwtSynthSchwartzCLM (π / 4) hsin (conjSchwartz g) Φ)` and the
`ξ^{-1/2}`-repaired unflipped synthesis pairing
`(f : 𝓢'(ℝ, ℂ)) (frwtHalfSynthRepairedCLM (π / 4) hsin (conjSchwartz g) Φ)` (reflecting both the
missing `-α` chirp sign flip and the missing `2π ξ²` weight). -/
theorem erratum_anpair_literal_fails :
    let α : ℝ := Real.pi / 4
    let hsin : Real.sin α ≠ 0 := by simp [α, Real.sin_pi_div_four]
    ∃ (g : 𝓢(ℝ, ℂ)) (f : 𝓢(ℝ, ℂ)) (Φ : schwartzYPlusSubmodule),
      g ∈ SchwartzMap.lizorkinSubmodule ℝ ∧ g ≠ 0 ∧
      frwtDist α hsin g (f : 𝓢'(ℝ, ℂ)) Φ ≠
        (f : 𝓢'(ℝ, ℂ)) (frwtSynthSchwartzCLM α hsin (conjSchwartz g) Φ) ∧
      frwtDist α hsin g (f : 𝓢'(ℝ, ℂ)) Φ ≠
        (f : 𝓢'(ℝ, ℂ)) (frwtHalfSynthRepairedCLM α hsin (conjSchwartz g) Φ) := by
  intro α hsin
  have hcot : frftCot α = 1 := by simp [α, frftCot_def, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have han := (frwt_anpair_im_neg hsin hcot).1
  have hsy := frwt_synth_pi_div_four_im_pos hsin hcot
  refine ⟨(gEven : 𝓢(ℝ, ℂ)), testTimeZero, phiPos, gEven.2, gEven_ne_zero, ?_, ?_⟩
  · intro heq
    have him := congrArg Complex.im heq
    have hcoe : ((testTimeZero : 𝓢'(ℝ, ℂ))
        (frwtSynthSchwartzCLM α hsin (conjSchwartz (gEven : 𝓢(ℝ, ℂ))) phiPos)).im =
        (∫ t : ℝ, frwtSynthSchwartzCLM α hsin (gEven : 𝓢(ℝ, ℂ)) phiPos t *
          testTimeZero t).im := by
      rw [SchwartzMap.coe_apply, conjSchwartz_gEven]
      simp only [smul_eq_mul]
    linarith [hsy.1]
  · intro heq
    have him := congrArg Complex.im heq
    have hcoe : ((testTimeZero : 𝓢'(ℝ, ℂ))
        (frwtHalfSynthRepairedCLM α hsin (conjSchwartz (gEven : 𝓢(ℝ, ℂ))) phiPos)).im =
        (∫ t : ℝ, frwtHalfSynthRepairedCLM α hsin (gEven : 𝓢(ℝ, ℂ)) phiPos t *
          testTimeZero t).im := by
      rw [SchwartzMap.coe_apply, conjSchwartz_gEven]
      simp only [smul_eq_mul]
    linarith [hsy.2]

private lemma frwt_sypair_pi_div_two_fails :
    let α : ℝ := Real.pi / 2
    let hsin : Real.sin α ≠ 0 := by simp [α, Real.sin_pi_div_two]
    ∃ (g : 𝓢(ℝ, ℂ)) (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ)
      (φ : chirpLizorkinSubmodule (-α)) (φ' : chirpLizorkinSubmodule α)
      (Φ : schwartzYPlusSubmodule),
      g ≠ 0 ∧ (φ : 𝓢(ℝ, ℂ)) = (φ' : 𝓢(ℝ, ℂ)) ∧
      frwtSynthDist α hsin hg (schwartzToYPlusDual (Φ : 𝓢(ℝ × ℝ, ℂ))) φ ≠
        schwartzToYPlusDual (Φ : 𝓢(ℝ × ℝ, ℂ))
          (frwtSchwartzCLM α hsin (conjSchwartz_mem_lizorkinSubmodule hg) φ') ∧
      frwtHalfSynthRepairedDist α hsin hg (schwartzToYPlusDual (Φ : 𝓢(ℝ × ℝ, ℂ))) φ ≠
        schwartzToYPlusDual (Φ : 𝓢(ℝ × ℝ, ℂ))
          (frwtSchwartzCLM α hsin (conjSchwartz_mem_lizorkinSubmodule hg) φ') := by
  intro α hsin
  have hcot2 : frftCot α = 0 := by simp [α, frftCot_def, Real.cos_pi_div_two]
  let φ : chirpLizorkinSubmodule (-α) := ⟨(gEven : 𝓢(ℝ, ℂ)), by
    rw [mem_chirpLizorkinSubmodule_iff, frftCot_neg, hcot2, neg_zero]
    convert gEven.2 using 1
    ext t; simp⟩
  let φ' : chirpLizorkinSubmodule α := ⟨(gEven : 𝓢(ℝ, ℂ)), by
    rw [mem_chirpLizorkinSubmodule_iff, hcot2]
    convert gEven.2 using 1
    ext t; simp⟩
  let W : schwartzYPlusSubmodule :=
    frwtSchwartzCLM α hsin (conjSchwartz_mem_lizorkinSubmodule gEven.2) φ'
  have hW_01 : (W : 𝓢(ℝ × ℝ, ℂ)) (0, 1) =
      ∫ t : ℝ, ((‖(gEven : 𝓢(ℝ, ℂ)) t‖ ^ 2 : ℝ) : ℂ) := by
    rw [frwtSchwartzCLM_apply_coe]
    simp only [zero_lt_one, ↓reduceIte, frwtFun_def, hcot2, neg_zero, Real.sqrt_one, inv_one,
      Complex.ofReal_one, one_mul, sub_zero, div_one, chirpFun_zero, mul_one, conjSchwartz_gEven]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    change (gEven : 𝓢(ℝ, ℂ)) t * star ((gEven : 𝓢(ℝ, ℂ)) t) = _
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hW_01_re : 0 < ((W : 𝓢(ℝ × ℝ, ℂ)) (0, 1)).re := by
    have hint_n : Integrable (fun t : ℝ ↦ ‖(gEven : 𝓢(ℝ, ℂ)) t‖ ^ 2) volume := by
      have hbd : ∀ t : ℝ, ‖‖(gEven : 𝓢(ℝ, ℂ)) t‖ ^ 2‖ ≤
          SchwartzMap.seminorm ℂ 0 0 (gEven : 𝓢(ℝ, ℂ)) * ‖(gEven : 𝓢(ℝ, ℂ)) t‖ := fun t ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), sq, mul_comm]
        exact mul_le_mul_of_nonneg_right ((gEven : 𝓢(ℝ, ℂ)).norm_le_seminorm ℂ _) (norm_nonneg _)
      exact ((gEven : 𝓢(ℝ, ℂ)).integrable.norm.const_mul _).mono'
        ((gEven : 𝓢(ℝ, ℂ)).continuous.norm.pow 2).aestronglyMeasurable (.of_forall hbd)
    have hre : ((W : 𝓢(ℝ × ℝ, ℂ)) (0, 1)).re = ∫ t : ℝ, ‖(gEven : 𝓢(ℝ, ℂ)) t‖ ^ 2 := by
      rw [hW_01]
      have hcomm := Complex.reCLM.integral_comp_comm
        ((Complex.ofRealCLM.integrable_comp hint_n).congr (.of_forall fun _ ↦ rfl))
      rw [show (fun t : ℝ ↦ ((‖(gEven : 𝓢(ℝ, ℂ)) t‖ ^ 2 : ℝ) : ℂ)) =
          fun t : ℝ ↦ Complex.ofRealCLM (‖(gEven : 𝓢(ℝ, ℂ)) t‖ ^ 2) from rfl,
        ← Complex.reCLM_apply, ← hcomm]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re]
    rw [hre, MeasureTheory.integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hint_n]
    have hpos0 : 0 < ‖(gEven : 𝓢(ℝ, ℂ)) 0‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr gEven_apply_zero_ne_zero)
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp
      (((gEven : 𝓢(ℝ, ℂ)).continuous.norm.pow 2).continuousAt (x := (0 : ℝ)))
      (‖(gEven : 𝓢(ℝ, ℂ)) 0‖ ^ 2 / 2) (by positivity)
    refine lt_of_lt_of_le (Metric.measure_ball_pos volume 0 hη_pos) (measure_mono fun t ht ↦ ?_)
    have h1 := hη (x := t) ht
    rw [Real.dist_eq, abs_lt] at h1
    dsimp only [Pi.pow_apply] at h1
    rw [Function.mem_support]
    linarith
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp
    ((Complex.continuous_re.comp (W : 𝓢(ℝ × ℝ, ℂ)).continuous).continuousAt (x := ((0, 1) : ℝ × ℝ)))
    (((W : 𝓢(ℝ × ℝ, ℂ)) (0, 1)).re / 2) (by positivity)
  let δ : ℝ := min (r / 2) (1 / 8)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  have hδ_le : δ ≤ 1 / 8 := min_le_right _ _
  let b0 : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ_pos, by linarith⟩
  let b1 : ContDiffBump (1 : ℝ) := ⟨δ / 2, δ, half_pos hδ_pos, by linarith⟩
  have hR_bd : |(0 : ℝ)| + δ ≤ 2 ∧ |(1 : ℝ)| + δ ≤ 2 :=
    ⟨by norm_num; linarith [hδ_le], by norm_num; linarith [hδ_le]⟩
  let Φ_sch : 𝓢(ℝ × ℝ, ℂ) := prodBumpSchwartz (a := 0) (b := 1) (r₁ := δ / 2) (r₂ := δ)
    (s₁ := δ / 2) (s₂ := δ) (half_pos hδ_pos) (by linarith) (half_pos hδ_pos) (by linarith)
    (2 : ℝ) hR_bd
  have hΦ_apply (p : ℝ × ℝ) : Φ_sch p = ((b0 p.1 * b1 p.2 : ℝ) : ℂ) := rfl
  have hΦ_norm_int : Integrable (fun p : ℝ × ℝ ↦ ‖Φ_sch p‖) volume :=
    prodBumpSchwartz_integrable_norm (half_pos hδ_pos) (by linarith) (half_pos hδ_pos)
      (by linarith) 2 hR_bd
  have hb1_supp {y : ℝ} (hy : b1 y ≠ 0) : y ∈ Icc (7 / 8 : ℝ) (9 / 8) := by
    have hmem : y ∈ Metric.closedBall (1 : ℝ) δ :=
      b1.tsupport_eq ▸ subset_closure (Function.mem_support.mpr hy)
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hmem
    exact ⟨by linarith, by linarith⟩
  have hΦ_mem : Φ_sch ∈ schwartzYPlusSubmodule := by
    rw [schwartzYPlusSubmodule_def]
    have hU : IsOpen {p : ℝ × ℝ | p.2 < (3 / 4 : ℝ)} := isOpen_lt continuous_snd continuous_const
    have hAU : {p : ℝ × ℝ | p.2 ≤ 0} ⊆ {p : ℝ × ℝ | p.2 < (3 / 4 : ℝ)} :=
      fun _ hp ↦ lt_of_le_of_lt hp (by norm_num : (0 : ℝ) < 3 / 4)
    refine SchwartzMap.mem_flatSubmodule_of_eq_zero_on_open_superset hU hAU
      fun p (hp : p.2 < 3 / 4) ↦ ?_
    have hb0' : b1 p.2 = 0 := by
      by_contra h
      have := (hb1_supp h).1
      linarith
    rw [hΦ_apply, hb0', mul_zero, Complex.ofReal_zero]
  let Φ : schwartzYPlusSubmodule := ⟨Φ_sch, hΦ_mem⟩
  have hW_ball : ∀ p : ℝ × ℝ, b0 p.1 * b1 p.2 ≠ 0 → 0 < ((W : 𝓢(ℝ × ℝ, ℂ)) p).re := fun p hp ↦ by
    have hp1 : b0 p.1 ≠ 0 := left_ne_zero_of_mul hp
    have hp2 : b1 p.2 ≠ 0 := right_ne_zero_of_mul hp
    have hx : p.1 ∈ Metric.closedBall (0 : ℝ) δ :=
      b0.tsupport_eq ▸ subset_closure (Function.mem_support.mpr hp1)
    have hy : p.2 ∈ Metric.closedBall (1 : ℝ) δ :=
      b1.tsupport_eq ▸ subset_closure (Function.mem_support.mpr hp2)
    rw [Metric.mem_closedBall] at hx hy
    have hdist : dist p (0, 1) < r := lt_of_le_of_lt (max_le hx hy) hδ_lt_r
    have hcl := hr (x := p) hdist
    rw [Real.dist_eq, abs_lt] at hcl
    dsimp only [Function.comp_apply] at hcl
    linarith
  have hint_prod (S : 𝓢(ℝ × ℝ, ℂ)) : Integrable (fun p : ℝ × ℝ ↦ Φ_sch p * S p) volume := by
    have hbd : ∀ p : ℝ × ℝ, ‖Φ_sch p * S p‖ ≤ SchwartzMap.seminorm ℂ 0 0 S * ‖Φ_sch p‖ :=
      fun p ↦ by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (S.norm_le_seminorm ℂ _) (norm_nonneg _)
    exact (hΦ_norm_int.const_mul _).mono'
      (Φ_sch.continuous.mul S.continuous).aestronglyMeasurable (.of_forall hbd)
  have hint_PW := hint_prod (W : 𝓢(ℝ × ℝ, ℂ))
  have hR_eq : (schwartzToYPlusDual Φ_sch W).re =
      ∫ p : ℝ × ℝ, b0 p.1 * b1 p.2 * ((W : 𝓢(ℝ × ℝ, ℂ)) p).re := by
    rw [schwartzToYPlusDual_apply, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hint_PW]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    change (Φ_sch p * (W : 𝓢(ℝ × ℝ, ℂ)) p).re = _
    rw [hΦ_apply, Complex.re_ofReal_mul]
  have hR_int : Integrable (fun p : ℝ × ℝ ↦ b0 p.1 * b1 p.2 * ((W : 𝓢(ℝ × ℝ, ℂ)) p).re) volume := by
    have hfun : (fun p : ℝ × ℝ ↦ b0 p.1 * b1 p.2 * ((W : 𝓢(ℝ × ℝ, ℂ)) p).re) = fun p : ℝ × ℝ ↦
        (Φ_sch p * (W : 𝓢(ℝ × ℝ, ℂ)) p).re := funext fun p ↦ by
      rw [hΦ_apply, Complex.re_ofReal_mul]
    rw [hfun]
    exact Complex.reCLM.integrable_comp hint_PW
  have hR_nonneg : ∀ p : ℝ × ℝ, 0 ≤ b0 p.1 * b1 p.2 * ((W : 𝓢(ℝ × ℝ, ℂ)) p).re := fun p ↦ by
    by_cases hp : b0 p.1 * b1 p.2 = 0
    · simp [hp]
    · exact mul_nonneg (mul_nonneg (b0.nonneg' _) (b1.nonneg' _)) (hW_ball p hp).le
  have hR_pos : 0 < (schwartzToYPlusDual Φ_sch W).re := by
    rw [hR_eq, MeasureTheory.integral_pos_iff_support_of_nonneg hR_nonneg hR_int]
    refine lt_of_lt_of_le ?_ (measure_mono (fun p (hp : p ∈ Metric.ball (0 : ℝ) (δ / 2) ×ˢ
        Metric.ball (1 : ℝ) (δ / 2)) ↦ ?_))
    · rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod]
      exact ENNReal.mul_pos (Metric.measure_ball_pos volume 0 (half_pos hδ_pos)).ne'
        (Metric.measure_ball_pos volume 1 (half_pos hδ_pos)).ne'
    · have hb01 : b0 p.1 = 1 := b0.one_of_mem_closedBall (Metric.ball_subset_closedBall hp.1)
      have hb11 : b1 p.2 = 1 := b1.one_of_mem_closedBall (Metric.ball_subset_closedBall hp.2)
      have hpos_p : b0 p.1 * b1 p.2 ≠ 0 := by rw [hb01, hb11]; norm_num
      rw [Function.mem_support]
      exact (mul_pos (mul_pos (by rw [hb01]; exact zero_lt_one) (by rw [hb11]; exact zero_lt_one))
        (hW_ball p hpos_p)).ne'
  have hL_adj_eq : ∀ p : ℝ × ℝ, 0 < p.2 →
      ((frwtAdjointCLM α hsin gEven.2 φ : schwartzYPlusSubmodule) : 𝓢(ℝ × ℝ, ℂ)) p =
        (((2 * Real.pi : ℝ)⁻¹ * (p.2 ^ (-2 : ℝ) : ℝ) : ℝ) : ℂ) * (W : 𝓢(ℝ × ℝ, ℂ)) p := by
    intro p hp
    simp only [W, frwtAdjointCLM_apply_coe, hp, ↓reduceIte, frwtSchwartzCLM_apply_coe,
      abs_of_pos hp, frwtFun_def, frftCot_neg, hcot2, neg_zero]
    have harg : (fun t : ℝ ↦ (φ : 𝓢(ℝ, ℂ)) t * star (conjSchwartz (gEven : 𝓢(ℝ, ℂ))
        ((t - p.1) / p.2)) * chirpFun 0 t * chirpFun 0 p.1) = fun t : ℝ ↦
        chirpFun 0 p.1 * (φ' : 𝓢(ℝ, ℂ)) t *
          star (conjSchwartz (gEven : 𝓢(ℝ, ℂ)) ((t - p.1) / p.2)) * chirpFun 0 t := by
      ext t; rw [show (φ : 𝓢(ℝ, ℂ)) t = (φ' : 𝓢(ℝ, ℂ)) t from rfl]; ring
    rw [harg]; push_cast; ring
  have hL_half_re :
      (frwtHalfSynthRepairedDist α hsin gEven.2 (schwartzToYPlusDual Φ_sch) φ).re ≤
        (1 / 2 : ℝ) * (schwartzToYPlusDual Φ_sch W).re := by
    rw [frwtHalfSynthRepairedDist_apply, schwartzToYPlusDual_apply]
    have hint_adj := hint_prod ((frwtAdjointCLM α hsin gEven.2 φ : schwartzYPlusSubmodule) :
      𝓢(ℝ × ℝ, ℂ))
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_adj, hR_eq,
      ← integral_const_mul]
    refine integral_mono (Complex.reCLM.integrable_comp hint_adj) (hR_int.const_mul _) fun p ↦ ?_
    change (Φ_sch p * ((frwtAdjointCLM α hsin gEven.2 φ : schwartzYPlusSubmodule) :
      𝓢(ℝ × ℝ, ℂ)) p).re ≤ _
    by_cases hp : b1 p.2 = 0
    · have hp0 : Φ_sch p = 0 := by simp [hΦ_apply, hp]
      simp [hp0, hp]
    · have hyI := hb1_supp hp
      have hp2 : 0 < p.2 := by linarith [hyI.1]
      rw [hL_adj_eq p hp2, ← mul_assoc, hΦ_apply, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
      have hwt_le : (2 * Real.pi)⁻¹ * p.2 ^ (-2 : ℝ) ≤ 1 / 2 := by
        have h2pi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have hp2_le : p.2 ^ (-2 : ℝ) ≤ (7 / 8 : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hyI.1 (by norm_num)
        have hinv_pi : (2 * Real.pi)⁻¹ ≤ (6 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2pi
        have hnum : (6 : ℝ)⁻¹ * (7 / 8 : ℝ) ^ (-2 : ℝ) ≤ 1 / 2 := by norm_num
        calc (2 * Real.pi)⁻¹ * p.2 ^ (-2 : ℝ)
            ≤ (6 : ℝ)⁻¹ * (7 / 8 : ℝ) ^ (-2 : ℝ) :=
              mul_le_mul hinv_pi hp2_le (Real.rpow_nonneg hp2.le _) (by positivity)
          _ ≤ 1 / 2 := hnum
      by_cases hb0 : b0 p.1 = 0
      · simp [hb0]
      · have hw_pos : 0 < ((W : 𝓢(ℝ × ℝ, ℂ)) p).re := hW_ball p (mul_ne_zero hb0 hp)
        calc b0 p.1 * b1 p.2 * ((2 * Real.pi)⁻¹ * p.2 ^ (-2 : ℝ)) * ((W : 𝓢(ℝ × ℝ, ℂ)) p).re
            = ((2 * Real.pi)⁻¹ * p.2 ^ (-2 : ℝ)) * (b0 p.1 * b1 p.2 * ((W : 𝓢(ℝ × ℝ, ℂ)) p).re) :=
              by ring
          _ ≤ (1 / 2 : ℝ) * (b0 p.1 * b1 p.2 * ((W : 𝓢(ℝ × ℝ, ℂ)) p).re) :=
              mul_le_mul_of_nonneg_right hwt_le (hR_nonneg p)
  have hL_orig_re :
      (frwtSynthDist α hsin gEven.2 (schwartzToYPlusDual Φ_sch) φ).re ≤
        (1 / 2 : ℝ) * (schwartzToYPlusDual Φ_sch W).re := by
    rw [frwtSynthDist_apply, schwartzToYPlusDual_apply]
    have hint_adj := hint_prod ((rpowMulYPlusCLM (1 / 2 : ℝ)
      (frwtAdjointCLM α hsin gEven.2 φ) : schwartzYPlusSubmodule) : 𝓢(ℝ × ℝ, ℂ))
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_adj, hR_eq,
      ← integral_const_mul]
    refine integral_mono (Complex.reCLM.integrable_comp hint_adj) (hR_int.const_mul _) fun p ↦ ?_
    change (Φ_sch p * ((rpowMulYPlusCLM (1 / 2 : ℝ)
      (frwtAdjointCLM α hsin gEven.2 φ) : schwartzYPlusSubmodule) : 𝓢(ℝ × ℝ, ℂ)) p).re ≤ _
    by_cases hp : b1 p.2 = 0
    · have hp0 : Φ_sch p = 0 := by simp [hΦ_apply, hp]
      simp [hp0, hp]
    · have hyI := hb1_supp hp
      have hp2 : 0 < p.2 := by linarith [hyI.1]
      rw [rpowMulYPlusCLM_apply_coe, hL_adj_eq p hp2, abs_of_pos hp2,
        ← mul_assoc ((p.2 ^ (1 / 2 : ℝ) : ℝ) : ℂ), ← Complex.ofReal_mul,
        ← mul_assoc (Φ_sch p), hΦ_apply, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
      have hwt_le : p.2 ^ (1 / 2 : ℝ) * ((2 * Real.pi)⁻¹ * p.2 ^ (-2 : ℝ)) ≤ 1 / 2 := by
        have h2pi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have hp2_le : p.2 ^ (-2 : ℝ) ≤ (7 / 8 : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hyI.1 (by norm_num)
        have hp_half : p.2 ^ (1 / 2 : ℝ) ≤ 9 / 8 := by
          have h1 : p.2 ^ (1 / 2 : ℝ) ≤ (9 / 8 : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hp2.le hyI.2 (by norm_num)
          have h2 : (9 / 8 : ℝ) ^ (1 / 2 : ℝ) ≤ (9 / 8 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          linarith [Real.rpow_one (9 / 8 : ℝ)]
        have hinv_pi : (2 * Real.pi)⁻¹ ≤ (6 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2pi
        have hnum : (9 / 8 : ℝ) * ((6 : ℝ)⁻¹ * (7 / 8 : ℝ) ^ (-2 : ℝ)) ≤ 1 / 2 := by norm_num
        calc p.2 ^ (1 / 2 : ℝ) * ((2 * Real.pi)⁻¹ * p.2 ^ (-2 : ℝ))
            ≤ (9 / 8 : ℝ) * ((6 : ℝ)⁻¹ * (7 / 8 : ℝ) ^ (-2 : ℝ)) :=
              mul_le_mul hp_half (mul_le_mul hinv_pi hp2_le (Real.rpow_nonneg hp2.le _)
                (by positivity)) (by positivity) (by positivity)
          _ ≤ 1 / 2 := hnum
      by_cases hb0 : b0 p.1 = 0
      · simp [hb0]
      · have hw_pos : 0 < ((W : 𝓢(ℝ × ℝ, ℂ)) p).re := hW_ball p (mul_ne_zero hb0 hp)
        calc b0 p.1 * b1 p.2 * (p.2 ^ (1 / 2 : ℝ) * ((2 * Real.pi)⁻¹ * p.2 ^ (-2 : ℝ))) *
              ((W : 𝓢(ℝ × ℝ, ℂ)) p).re
            = (p.2 ^ (1 / 2 : ℝ) * ((2 * Real.pi)⁻¹ * p.2 ^ (-2 : ℝ))) *
                (b0 p.1 * b1 p.2 * ((W : 𝓢(ℝ × ℝ, ℂ)) p).re) := by ring
          _ ≤ (1 / 2 : ℝ) * (b0 p.1 * b1 p.2 * ((W : 𝓢(ℝ × ℝ, ℂ)) p).re) :=
              mul_le_mul_of_nonneg_right hwt_le (hR_nonneg p)
  refine ⟨(gEven : 𝓢(ℝ, ℂ)), gEven.2, φ, φ', Φ, gEven_ne_zero, rfl, ?_, ?_⟩
  · intro heq; have hre := congrArg Complex.re heq
    change _ = (schwartzToYPlusDual Φ_sch W).re at hre
    linarith
  · intro heq; have hre := congrArg Complex.re heq
    change _ = (schwartzToYPlusDual Φ_sch W).re at hre
    linarith

/-- **Counterexample 12b (Literal `\eqref{sypair}` fails, lines 388–389)**:
1. At `α = π / 4`, for `g ∈ 𝓢₀(ℝ) \ {0}`, `φ : 𝓢(ℝ, ℂ)`, and `Φ : schwartzYPlusSubmodule`, the
   synthesis pairings against both Eq. (4.2) `frwtSynthSchwartzCLM` and `ξ^{-1/2}`-repaired
   `frwtHalfSynthRepairedCLM` have strictly positive imaginary part while the literal RHS
   `∫_{ℝ×ℝ⁺} Φ · W_{\overline{g}}^α φ` has strictly negative imaginary part (`-α` vs `α` chirp
   sign discrepancy).
2. At `α = π / 2` (where `cot α = 0`), directly on `φ : chirpLizorkinSubmodule (-α)` and
   `Φ : schwartzYPlusSubmodule`, both `frwtSynthDist` and `frwtHalfSynthRepairedDist` paired with
   `schwartzToYPlusDual Φ` disagree with `schwartzToYPlusDual Φ (frwtSchwartzCLM ... φ')` due to
   the missing `(2π)⁻¹ ξ⁻²` weight. -/
theorem erratum_sypair_literal_fails :
    (let α : ℝ := Real.pi / 4
     let hsin : Real.sin α ≠ 0 := by simp [α, Real.sin_pi_div_four]
     ∃ (g : 𝓢(ℝ, ℂ)) (φ : 𝓢(ℝ, ℂ)) (Φ : schwartzYPlusSubmodule),
       g ∈ SchwartzMap.lizorkinSubmodule ℝ ∧ g ≠ 0 ∧
       (∫ t : ℝ, frwtSynthSchwartzCLM α hsin g Φ t * φ t ≠
         ∫ p : ℝ × ℝ, if 0 < p.2 then
           (Φ : 𝓢(ℝ × ℝ, ℂ)) p * frwtFun α (conjSchwartz g) φ p.1 p.2 else 0) ∧
       (∫ t : ℝ, frwtHalfSynthRepairedCLM α hsin g Φ t * φ t ≠
         ∫ p : ℝ × ℝ, if 0 < p.2 then
           (Φ : 𝓢(ℝ × ℝ, ℂ)) p * frwtFun α (conjSchwartz g) φ p.1 p.2 else 0)) ∧
    (let α : ℝ := Real.pi / 2
     let hsin : Real.sin α ≠ 0 := by simp [α, Real.sin_pi_div_two]
     ∃ (g : 𝓢(ℝ, ℂ)) (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ)
       (φ : chirpLizorkinSubmodule (-α)) (φ' : chirpLizorkinSubmodule α)
       (Φ : schwartzYPlusSubmodule),
       g ≠ 0 ∧ (φ : 𝓢(ℝ, ℂ)) = (φ' : 𝓢(ℝ, ℂ)) ∧
       frwtSynthDist α hsin hg (schwartzToYPlusDual (Φ : 𝓢(ℝ × ℝ, ℂ))) φ ≠
         schwartzToYPlusDual (Φ : 𝓢(ℝ × ℝ, ℂ))
           (frwtSchwartzCLM α hsin (conjSchwartz_mem_lizorkinSubmodule hg) φ') ∧
       frwtHalfSynthRepairedDist α hsin hg (schwartzToYPlusDual (Φ : 𝓢(ℝ × ℝ, ℂ))) φ ≠
         schwartzToYPlusDual (Φ : 𝓢(ℝ × ℝ, ℂ))
           (frwtSchwartzCLM α hsin (conjSchwartz_mem_lizorkinSubmodule hg) φ')) := by
  refine ⟨?_, frwt_sypair_pi_div_two_fails⟩
  intro α hsin
  have hcot : frftCot α = 1 := by simp [α, frftCot_def, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have han := (frwt_anpair_im_neg hsin hcot).2
  have hsy := frwt_synth_pi_div_four_im_pos hsin hcot
  refine ⟨(gEven : 𝓢(ℝ, ℂ)), testTimeZero, phiPos, gEven.2, gEven_ne_zero, ?_, ?_⟩
  · intro heq; have him := congrArg Complex.im heq; linarith [hsy.1]
  · intro heq; have him := congrArg Complex.im heq; linarith [hsy.2]

/-- **Counterexample 12c (Double `2π` factor in Theorem 4.4 `\label{ivw}`, lines 395–402)**:
for every `Real.sin α ≠ 0`, there exist `g ∈ SchwartzMap.lizorkinSubmodule ℝ \ {0}` with even
Fourier norm `∀ w, ‖fourierSymm g (-w)‖ = ‖fourierSymm g w‖` and a nonzero distribution
`f : ChirpLizorkinDual (-α)` such that normalizing `frwtFullSynthDist ∘ frwtFullDist_lizorkin` or
`frwtHalfSynthRepairedDist ∘ frwtDist_lizorkin` by `(2 * Real.pi * waveletAdmissibilityConst g)⁻¹`
fails to recover `f` (yielding `(2π)⁻¹ • f` on the full plane and `(4π)⁻¹ • f` on the upper
half-plane). -/
theorem erratum_ivw_double_two_pi_fails {α : ℝ} (hsin : Real.sin α ≠ 0) :
    ∃ (g : 𝓢(ℝ, ℂ)) (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ)
      (f : ChirpLizorkinDual (-α)),
      g ≠ 0 ∧ (∀ w : ℝ, ‖fourierSymm g (-w)‖ = ‖fourierSymm g w‖) ∧
      f ≠ 0 ∧
      (((2 * Real.pi * waveletAdmissibilityConst g : ℝ)⁻¹ : ℂ) •
          frwtFullSynthDist α hsin hg (frwtFullDist_lizorkin α hsin hg f) ≠ f) ∧
      (((2 * Real.pi * waveletAdmissibilityConst g : ℝ)⁻¹ : ℂ) •
          frwtHalfSynthRepairedDist α hsin hg (frwtDist_lizorkin α hsin hg f) ≠ f) := by
  let g : 𝓢(ℝ, ℂ) := (gEven : 𝓢(ℝ, ℂ))
  have hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ := gEven.2
  have hmem_chirp : chirpCLM (frftCot α) g ∈ chirpLizorkinSubmodule (-α) := by
    rw [mem_chirpLizorkinSubmodule_iff, frftCot_neg]
    convert hg using 1
    ext t
    simp only [chirpCLM_apply]
    rw [← mul_assoc, mul_comm (chirpFun (-frftCot α) t), chirpFun_mul_chirpFun_neg, one_mul]
  let φ : chirpLizorkinSubmodule (-α) := ⟨chirpCLM (frftCot α) g, hmem_chirp⟩
  let f : ChirpLizorkinDual (-α) := toChirpLizorkin (-α) (TemperedDistribution.delta (0 : ℝ))
  have hfφ_ne : f φ ≠ 0 := by
    simp only [f, toChirpLizorkin_apply, TemperedDistribution.delta_apply, φ, chirpCLM_apply,
      chirpFun_apply, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_div, Complex.exp_zero, one_mul]
    exact gEven_apply_zero_ne_zero
  have hf_ne : f ≠ 0 := fun h0 ↦ hfφ_ne (by simp [h0])
  have hC_pos : 0 < waveletAdmissibilityConst g := waveletAdmissibilityConst_pos hg gEven_ne_zero
  have hC_ne : (waveletAdmissibilityConst g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC_pos.ne'
  have h2pi_ne_one : ((2 * Real.pi : ℝ) : ℂ)⁻¹ ≠ 1 := by
    intro h1
    have hinv : ((2 * Real.pi : ℝ) : ℂ) = 1 := inv_eq_one.mp h1
    have hr := congrArg Complex.re hinv
    simp only [Complex.ofReal_re, Complex.one_re] at hr
    linarith [Real.pi_gt_three]
  have h4pi_ne_one : ((4 * Real.pi : ℝ) : ℂ)⁻¹ ≠ 1 := by
    intro h1
    have hinv : ((4 * Real.pi : ℝ) : ℂ) = 1 := inv_eq_one.mp h1
    have hr := congrArg Complex.re hinv
    simp only [Complex.ofReal_re, Complex.one_re] at hr
    linarith [Real.pi_gt_three]
  refine ⟨g, hg, f, gEven_ne_zero, fourierSymm_gEven_even, hf_ne, ?_, ?_⟩
  · rw [frwtFull_dist_inversion α hsin hg f, smul_smul]
    intro heq
    have hφ := congrArg (fun L : ChirpLizorkinDual (-α) ↦ L φ) heq
    simp only [smul_apply, smul_eq_mul] at hφ
    have hc : (((2 * Real.pi * waveletAdmissibilityConst g : ℝ)⁻¹ : ℂ) *
        (waveletAdmissibilityConst g : ℂ)) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
      rw [Complex.ofReal_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hC_ne, mul_one]
    rw [hc] at hφ
    exact h2pi_ne_one (mul_right_cancel₀ hfφ_ne (hφ.trans (one_mul _).symm))
  · rw [frwt_dist_inversion_of_even_fourierNorm α hsin hg fourierSymm_gEven_even f, smul_smul]
    intro heq
    have hφ := congrArg (fun L : ChirpLizorkinDual (-α) ↦ L φ) heq
    simp only [smul_apply, smul_eq_mul] at hφ
    have hc : (((2 * Real.pi * waveletAdmissibilityConst g : ℝ)⁻¹ : ℂ) *
        ((waveletAdmissibilityConst g / 2 : ℝ) : ℂ)) = ((4 * Real.pi : ℝ) : ℂ)⁻¹ := by
      have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have h4pi_ne : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
      field_simp [hC_ne, h2pi_ne, h4pi_ne]
      push_cast; ring
    rw [hc] at hφ
    exact h4pi_ne_one (mul_right_cancel₀ hfφ_ne (hφ.trans (one_mul _).symm))

end Papers.arxiv_2509_17909

