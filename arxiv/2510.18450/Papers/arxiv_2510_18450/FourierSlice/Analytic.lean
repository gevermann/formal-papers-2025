module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sombuddha Bhattacharyya, Tuhin Mondal,
   Suman Kumar Sahoo, "The Momentum Light Ray Transform", arXiv:2510.18450v1,
   https://arxiv.org/abs/2510.18450v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18450.Defs
public import PaperLib.Analysis.RadonTransform.PaleyWiener
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Fourier.Inversion

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Inversion

/-!
# Unnormalized Fourier Transform Bridge and Multi-Dimensional Paley–Wiener Analyticity

This module proves the Fourier transform bridge, inversion formula, and $L^1$/continuous
injectivity for `unnormFourier`, together with multi-dimensional Paley–Wiener real-analyticity
(`analyticOnNhd_unnormFourier`), open-set analytic continuation uniqueness, and iterated Fréchet
moment derivative formulas for compactly supported integrable functions on finite-dimensional
real inner product spaces. All results use only standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18450

open MeasureTheory Set
open scoped InnerProductSpace FourierTransform Topology

section UnnormFourierBridge

private lemma norm_exp_neg_I_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x ζ : E) :
    ‖Complex.exp (-Complex.I * (⟪x, ζ⟫_ℝ : ℂ))‖ = 1 := by
  have h : -Complex.I * (⟪x, ζ⟫_ℝ : ℂ) = (-⟪x, ζ⟫_ℝ : ℝ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The unnormalized Fourier transform `unnormFourier f ζ` equals Mathlib's unitary
$2\pi$-normalized Fourier transform `𝓕 f ((1 / (2 * π)) • ζ)`. -/
theorem unnormFourier_eq_fourier {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (f : E → F) (ζ : E) :
    unnormFourier f ζ = 𝓕 f ((1 / (2 * Real.pi)) • ζ) := by
  rw [unnormFourier_apply, Real.fourier_eq']
  congr 1 with x
  congr 2
  rw [real_inner_smul_right]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  field_simp [h2pi]

/-- Mathlib's unitary Fourier transform `𝓕 f ξ` expressed via `unnormFourier`. -/
theorem fourier_eq_unnormFourier {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (f : E → F) (ξ : E) :
    𝓕 f ξ = unnormFourier f ((2 * Real.pi) • ξ) := by
  rw [unnormFourier_eq_fourier, smul_smul, one_div, inv_mul_cancel₀ Real.two_pi_pos.ne',
    one_smul]

/-- Bochner $L^1$ injectivity of `unnormFourier` on finite-dimensional real inner product spaces. -/
theorem ae_eq_zero_of_unnormFourier_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F}
    (hf : Integrable f volume) (h0 : ∀ ζ : E, unnormFourier f ζ = 0) :
    f =ᵐ[volume] 0 :=
  ae_eq_zero_of_integrable_of_fourier_eq_zero hf fun ξ ↦ by
    rw [fourier_eq_unnormFourier, h0]

/-- Pointwise injectivity of `unnormFourier` for continuous integrable functions on
finite-dimensional real inner product spaces. -/
theorem eq_zero_of_continuous_of_unnormFourier_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F}
    (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (h0 : ∀ ζ : E, unnormFourier f ζ = 0) (x : E) :
    f x = 0 := by
  have hF : 𝓕 f = 0 := funext fun ξ ↦ (fourier_eq_unnormFourier f ξ).trans (h0 _)
  exact congr_fun (hf_cont.eq_zero_of_fourier_eq_zero hf_int hF) x

/-- Fourier inversion formula reconstructing a continuous integrable function `f` from
`unnormFourier f` when `unnormFourier f` is integrable. -/
theorem fourierInv_unnormFourier_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hF_int : Integrable (unnormFourier f) volume) (x : E) :
    ((2 * Real.pi) ^ (Module.finrank ℝ E) : ℝ)⁻¹ •
        ∫ ζ : E, Complex.exp (Complex.I * (⟪x, ζ⟫_ℝ : ℂ)) • unnormFourier f ζ = f x := by
  have h𝓕_eq : 𝓕 f = fun ξ ↦ unnormFourier f ((2 * Real.pi) • ξ) :=
    funext (fourier_eq_unnormFourier f)
  have h𝓕_int : Integrable (𝓕 f) volume := by
    rw [h𝓕_eq]
    exact hF_int.comp_smul Real.two_pi_pos.ne'
  have hinv := congr_fun (hf_cont.fourierInv_fourier_eq hf_int h𝓕_int) x
  rw [Real.fourierInv_eq'] at hinv
  have hscale := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun ζ : E ↦ Complex.exp (Complex.I * (⟪x, ζ⟫_ℝ : ℂ)) • unnormFourier f ζ)
    (2 * Real.pi) (hR := Real.two_pi_pos.le)
  have heq : (fun ξ : E ↦ Complex.exp ((↑(2 * Real.pi * ⟪ξ, x⟫_ℝ)) * Complex.I) • 𝓕 f ξ) =
      fun ξ ↦ Complex.exp (Complex.I * (⟪x, (2 * Real.pi) • ξ⟫_ℝ : ℂ)) •
        unnormFourier f ((2 * Real.pi) • ξ) := by
    ext ξ
    rw [h𝓕_eq, real_inner_smul_right, real_inner_comm x ξ]
    congr 2
    push_cast
    ring
  rw [heq, hscale] at hinv
  exact hinv

/-- On `E = ℝ`, `unnormFourier` coincides with `MeasureTheory.angularVectorFourier1D`. -/
theorem unnormFourier_real_eq_angularVectorFourier1D {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (f : ℝ → F) (η : ℝ) :
    unnormFourier f η = angularVectorFourier1D f η := by
  rw [unnormFourier_apply, angularVectorFourier1D_apply]
  congr 1 with t
  rw [RCLike.inner_apply, conj_trivial]
  congr 2
  push_cast
  ring

/-- Paley–Wiener jet uniqueness for `unnormFourier` on `ℝ` via `angularVectorFourier1D`. -/
theorem unnormFourier_real_eq_zero_of_iteratedDeriv_zero_eq_zero {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {a b : ℝ} {f : ℝ → F}
    (hf : Integrable f volume) (hsupp : ∀ᵐ t ∂volume, t ∉ Set.Icc a b → f t = 0)
    (hjet : ∀ k : ℕ, iteratedDeriv k (unnormFourier f) 0 = 0) (η : ℝ) :
    unnormFourier f η = 0 := by
  have hfun : unnormFourier f = angularVectorFourier1D f :=
    funext (unnormFourier_real_eq_angularVectorFourier1D f)
  rw [hfun] at hjet ⊢
  exact angularVectorFourier1D_eq_zero_of_iteratedDeriv_zero_eq_zero hf hsupp hjet η

/-- Evaluating `unnormFourier` of a multilinear-map-valued function on a constant tuple commutes
with the Bochner integral. -/
theorem unnormFourier_eval_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] [OpensMeasurableSpace E] {m : ℕ} {f : E → (E [×m]→L[ℝ] ℂ)}
    (hf : Integrable f volume) (η w : E) :
    unnormFourier f η (fun _ ↦ w) = unnormFourier (fun x ↦ f x (fun _ ↦ w)) η := by
  rw [unnormFourier_apply, unnormFourier_apply]
  let L : (E [×m]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) ℂ (fun _ ↦ w)
  have hc : Continuous fun x : E ↦ Complex.exp (-Complex.I * (⟪x, η⟫_ℝ : ℂ)) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
  have hint : Integrable (fun x : E ↦ Complex.exp (-Complex.I * (⟪x, η⟫_ℝ : ℂ)) • f x) volume :=
    hf.norm.mono' (hc.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [norm_smul, norm_exp_neg_I_inner, one_mul])
  change L (∫ x : E, Complex.exp (-Complex.I * (⟪x, η⟫_ℝ : ℂ)) • f x) = _
  rw [← L.integral_comp_comm hint]
  congr 1 with x

end UnnormFourierBridge

section PaleyWienerMultiD

private noncomputable def innerProdMultilin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (k : ℕ) (x : E) : E [×k]→L[ℝ] ℝ :=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (1 : ℝ)).compContinuousLinearMap
    (fun _ ↦ innerSL ℝ x)

private lemma innerProdMultilin_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (k : ℕ) (x : E) (v : Fin k → E) :
    innerProdMultilin k x v = ∏ j : Fin k, ⟪x, v j⟫_ℝ := by
  simp [innerProdMultilin]

private lemma norm_innerProdMultilin_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (k : ℕ) (x : E) :
    ‖innerProdMultilin k x‖ ≤ ‖x‖ ^ k := by
  have hsl : ‖innerSL ℝ x‖ ≤ ‖x‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ by
      simpa [innerSL_apply_apply] using abs_real_inner_le_norm x y
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [ContinuousMultilinearMap.norm_mkPiRing, norm_one, one_mul, Finset.prod_const,
    Finset.card_fin]
  exact pow_le_pow_left₀ (norm_nonneg _) hsl k

private lemma continuous_innerProdMultilin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (k : ℕ) :
    Continuous (innerProdMultilin (E := E) k) := by
  have hfun : innerProdMultilin (E := E) k = fun x ↦
      ContinuousMultilinearMap.compContinuousLinearMapLRight
        (ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (1 : ℝ)) (fun _ ↦ innerSL ℝ x) := rfl
  rw [hfun]
  exact (ContinuousMultilinearMap.compContinuousLinearMapLRight _).cont.comp
    (continuous_pi fun _ ↦ (innerSL ℝ).continuous)

private noncomputable def fourierSeriesIntegrand {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E → F) (ζ₀ : E) (k : ℕ) (x : E) : E [×k]→L[ℝ] F :=
  ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin k ↦ E) F (innerProdMultilin k x)
    (((k.factorial : ℂ)⁻¹ * (-Complex.I) ^ k * Complex.exp (-Complex.I * (⟪x, ζ₀⟫_ℝ : ℂ))) •
      f x)

private lemma fourierSeriesIntegrand_apply {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E → F) (ζ₀ : E) (k : ℕ) (x : E) (v : Fin k → E) :
    fourierSeriesIntegrand f ζ₀ k x v =
      ((k.factorial : ℂ)⁻¹ * (-Complex.I) ^ k * (∏ j : Fin k, (⟪x, v j⟫_ℝ : ℂ)) *
        Complex.exp (-Complex.I * (⟪x, ζ₀⟫_ℝ : ℂ))) • f x := by
  simp only [fourierSeriesIntegrand, ContinuousMultilinearMap.smulRightL_apply,
    ContinuousMultilinearMap.smulRight_apply, innerProdMultilin_apply]
  rw [← smul_assoc, Complex.real_smul]
  congr 1
  push_cast
  ring

private lemma norm_fourierSeriesIntegrand_le {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {R : ℝ} (hR : tsupport f ⊆ Metric.closedBall 0 R) (ζ₀ : E) (k : ℕ) (x : E) :
    ‖fourierSeriesIntegrand f ζ₀ k x‖ ≤ (R ^ k / (k.factorial : ℝ)) * ‖f x‖ := by
  dsimp only [fourierSeriesIntegrand]
  rw [ContinuousMultilinearMap.smulRightL_apply, ContinuousMultilinearMap.norm_smulRight,
    norm_smul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_neg,
    Complex.norm_I, one_pow, mul_one, norm_exp_neg_I_inner, mul_one]
  by_cases hx : x ∈ tsupport f
  · have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    have hpow : ‖innerProdMultilin k x‖ ≤ R ^ k :=
      (norm_innerProdMultilin_le k x).trans (pow_le_pow_left₀ (norm_nonneg _) hxR k)
    calc ‖innerProdMultilin k x‖ * ((k.factorial : ℝ)⁻¹ * ‖f x‖)
        ≤ R ^ k * ((k.factorial : ℝ)⁻¹ * ‖f x‖) :=
          mul_le_mul_of_nonneg_right hpow (mul_nonneg (by positivity) (norm_nonneg (f x)))
      _ = (R ^ k / (k.factorial : ℝ)) * ‖f x‖ := by ring
  · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [hfx]

private lemma integrable_fourierSeriesIntegrand {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} (hf_int : Integrable f volume)
    (hf_cpt : HasCompactSupport f) (ζ₀ : E) (k : ℕ) :
    Integrable (fourierSeriesIntegrand f ζ₀ k) volume := by
  obtain ⟨R, hR⟩ := hf_cpt.isCompact.isBounded.subset_closedBall (0 : E)
  let g : E → F := fun x ↦
    ((k.factorial : ℂ)⁻¹ * (-Complex.I) ^ k * Complex.exp (-Complex.I * (⟪x, ζ₀⟫_ℝ : ℂ))) • f x
  have hg_cont : Continuous fun x : E ↦
      (k.factorial : ℂ)⁻¹ * (-Complex.I) ^ k * Complex.exp (-Complex.I * (⟪x, ζ₀⟫_ℝ : ℂ)) :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))))
  have hg_meas : AEStronglyMeasurable g volume :=
    hg_cont.aestronglyMeasurable.smul hf_int.aestronglyMeasurable
  have hbilin : Continuous (Function.uncurry fun (a : E [×k]→L[ℝ] ℝ) (b : F) ↦
      ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin k ↦ E) F a b) :=
    (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin k ↦ E) F).continuous₂
  have hmeas : AEStronglyMeasurable (fourierSeriesIntegrand f ζ₀ k) volume :=
    hbilin.comp_aestronglyMeasurable₂
      (continuous_innerProdMultilin k).aestronglyMeasurable hg_meas
  exact (hf_int.norm.const_mul (R ^ k / (k.factorial : ℝ))).mono' hmeas
    (Filter.Eventually.of_forall fun x ↦ norm_fourierSeriesIntegrand_le hR ζ₀ k x)

private noncomputable def fourierSeries {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasureSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E → F) (ζ₀ : E) : FormalMultilinearSeries ℝ E F :=
  fun k ↦ ∫ x : E, fourierSeriesIntegrand f ζ₀ k x

private lemma fourierSeries_apply {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F}
    (hf_int : Integrable f volume) (hf_cpt : HasCompactSupport f) (ζ₀ : E) (k : ℕ)
    (v : Fin k → E) :
    fourierSeries f ζ₀ k v =
      ∫ x : E, ((k.factorial : ℂ)⁻¹ * (-Complex.I) ^ k * (∏ j : Fin k, (⟪x, v j⟫_ℝ : ℂ)) *
        Complex.exp (-Complex.I * (⟪x, ζ₀⟫_ℝ : ℂ))) • f x := by
  let L : (E [×k]→L[ℝ] F) →L[ℝ] F :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) F v
  change L (∫ x : E, fourierSeriesIntegrand f ζ₀ k x) = _
  rw [← L.integral_comp_comm (integrable_fourierSeriesIntegrand hf_int hf_cpt ζ₀ k)]
  congr 1 with x
  exact fourierSeriesIntegrand_apply f ζ₀ k x v

private lemma hasFPowerSeriesOnBall_unnormFourier {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F}
    (hf_int : Integrable f volume) (hf_cpt : HasCompactSupport f) (ζ₀ : E) :
    HasFPowerSeriesOnBall (unnormFourier f) (fourierSeries f ζ₀) ζ₀ ⊤ := by
  obtain ⟨R₀, hR₀⟩ := hf_cpt.isCompact.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 0
  have hR : tsupport f ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have h_norm : ∀ k : ℕ, ‖fourierSeries f ζ₀ k‖ ≤ (R ^ k / (k.factorial : ℝ)) * ∫ x, ‖f x‖ := by
    intro k
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hf_int.norm.const_mul _)
      (Filter.Eventually.of_forall fun x ↦ norm_fourierSeriesIntegrand_le hR ζ₀ k x)
  have h_rad : (fourierSeries f ζ₀).radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (by positivity))
      (fun k ↦ mul_le_mul_of_nonneg_right (h_norm k) (by positivity)) ?_
    have hpow : (fun k : ℕ ↦ (R ^ k / (k.factorial : ℝ)) * (∫ x, ‖f x‖) * (r : ℝ) ^ k) =
        fun k ↦ (∫ x, ‖f x‖) * ((R * (r : ℝ)) ^ k / (k.factorial : ℝ)) := by
      ext k; rw [mul_pow]; ring
    rw [hpow]
    exact (Real.summable_pow_div_factorial (R * (r : ℝ))).mul_left _
  refine ⟨h_rad.ge, WithTop.top_pos, fun {h} _ ↦ ?_⟩
  simp_rw [fourierSeries_apply hf_int hf_cpt ζ₀]
  rw [unnormFourier_apply]
  let bound : ℕ → E → ℝ := fun k x ↦ ((‖h‖ * R) ^ k / (k.factorial : ℝ)) * ‖f x‖
  refine hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
  · intro k
    have hc : Continuous fun x : E ↦
        (k.factorial : ℂ)⁻¹ * (-Complex.I) ^ k * (∏ _ : Fin k, (⟪x, h⟫_ℝ : ℂ)) *
          Complex.exp (-Complex.I * (⟪x, ζ₀⟫_ℝ : ℂ)) := by fun_prop
    exact hc.aestronglyMeasurable.smul hf_int.aestronglyMeasurable
  · intro k
    refine Filter.Eventually.of_forall fun x ↦ ?_
    dsimp only [bound]
    by_cases hx : x ∈ tsupport f
    · have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
      rw [norm_smul, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
        norm_neg, Complex.norm_I, one_pow, mul_one, norm_exp_neg_I_inner, mul_one,
        Finset.prod_const, Finset.card_fin, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm x h).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hxR (norm_nonneg _))) k
    · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hfx]
  · exact Filter.Eventually.of_forall fun x ↦
      (Real.summable_pow_div_factorial (‖h‖ * R)).mul_right ‖f x‖
  · have hsum : (fun x : E ↦ ∑' k : ℕ, bound k x) =
        fun x : E ↦ Real.exp (‖h‖ * R) * ‖f x‖ := by
      ext x
      dsimp only [bound]
      rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [hsum]
    exact hf_int.norm.const_mul _
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    have hexp : HasSum (fun k : ℕ ↦ (-Complex.I * (⟪x, h⟫_ℝ : ℂ)) ^ k / (k.factorial : ℂ))
        (Complex.exp (-Complex.I * (⟪x, h⟫_ℝ : ℂ))) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    have hmul : HasSum (fun k : ℕ ↦
        (k.factorial : ℂ)⁻¹ * (-Complex.I) ^ k * (∏ _ : Fin k, (⟪x, h⟫_ℝ : ℂ)) *
          Complex.exp (-Complex.I * (⟪x, ζ₀⟫_ℝ : ℂ)))
        (Complex.exp (-Complex.I * (⟪x, ζ₀ + h⟫_ℝ : ℂ))) := by
      have hterm : (fun k : ℕ ↦
          (-Complex.I * (⟪x, h⟫_ℝ : ℂ)) ^ k / (k.factorial : ℂ) *
            Complex.exp (-Complex.I * (⟪x, ζ₀⟫_ℝ : ℂ))) =
          fun k : ℕ ↦
            (k.factorial : ℂ)⁻¹ * (-Complex.I) ^ k * (∏ _ : Fin k, (⟪x, h⟫_ℝ : ℂ)) *
              Complex.exp (-Complex.I * (⟪x, ζ₀⟫_ℝ : ℂ)) := by
        ext k
        rw [Finset.prod_const, Finset.card_fin, mul_pow, div_eq_inv_mul]
        ring
      rw [← hterm]
      convert hexp.mul_right (Complex.exp (-Complex.I * (⟪x, ζ₀⟫_ℝ : ℂ))) using 1
      rw [← Complex.exp_add, inner_add_right]
      congr 1
      push_cast
      ring
    exact (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (f x)).hasSum hmul

/-- Multi-dimensional Paley–Wiener real-analyticity: for a compactly supported integrable function
on a finite-dimensional real inner product space, `unnormFourier f` is real-analytic on all of
`E`. -/
theorem analyticOnNhd_unnormFourier {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} (hf_int : Integrable f volume)
    (hf_cpt : HasCompactSupport f) :
    AnalyticOnNhd ℝ (unnormFourier f) Set.univ :=
  fun ζ₀ _ ↦ (hasFPowerSeriesOnBall_unnormFourier hf_int hf_cpt ζ₀).analyticAt

/-- Smoothness of `unnormFourier f` for compactly supported integrable functions. -/
theorem contDiff_unnormFourier {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} (hf_int : Integrable f volume)
    (hf_cpt : HasCompactSupport f) {k : WithTop ℕ∞} :
    ContDiff ℝ k (unnormFourier f) :=
  (analyticOnNhd_unnormFourier hf_int hf_cpt).contDiff

/-- Analytic continuation uniqueness: if `f` is integrable and compactly supported and
`unnormFourier f` vanishes on a nonempty open set `U`, then `unnormFourier f` vanishes
everywhere. -/
theorem unnormFourier_eq_zero_of_eqOn_open {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F}
    (hf_int : Integrable f volume) (hf_cpt : HasCompactSupport f) {U : Set E}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hzero : ∀ ζ ∈ U, unnormFourier f ζ = 0)
    (ζ : E) :
    unnormFourier f ζ = 0 := by
  obtain ⟨ζ₀, hζ₀⟩ := hU_ne
  have hev : unnormFourier f =ᶠ[𝓝 ζ₀] (fun _ : E ↦ (0 : F)) :=
    Filter.eventually_of_mem (hU_open.mem_nhds hζ₀) hzero
  exact (analyticOnNhd_unnormFourier hf_int hf_cpt).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_univ (Set.mem_univ ζ₀) hev (Set.mem_univ ζ)

/-- Pointwise vanishing from open-set vanishing of `unnormFourier` for continuous compactly
supported functions. -/
theorem eq_zero_of_continuous_of_unnormFourier_eqOn_open {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F}
    (hf_cont : Continuous f) (hf_cpt : HasCompactSupport f) {U : Set E}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hzero : ∀ ζ ∈ U, unnormFourier f ζ = 0)
    (x : E) :
    f x = 0 :=
  eq_zero_of_continuous_of_unnormFourier_eq_zero hf_cont
    (hf_cont.integrable_of_hasCompactSupport hf_cpt)
    (unnormFourier_eq_zero_of_eqOn_open (hf_cont.integrable_of_hasCompactSupport hf_cpt)
      hf_cpt hU_open hU_ne hzero) x

/-- Iterated Fréchet derivative formula for `unnormFourier f` when `f` is integrable and
compactly supported. -/
theorem iteratedFDeriv_unnormFourier {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} (hf_int : Integrable f volume)
    (hf_cpt : HasCompactSupport f) (k : ℕ) (ζ : E) (v : Fin k → E) :
    iteratedFDeriv ℝ k (unnormFourier f) ζ v =
      ∫ x : E, ((-Complex.I) ^ k * ∏ j : Fin k, (⟪x, v j⟫_ℝ : ℂ)) •
        Complex.exp (-Complex.I * (⟪x, ζ⟫_ℝ : ℂ)) • f x := by
  have hps := hasFPowerSeriesOnBall_unnormFourier hf_int hf_cpt ζ
  rw [hps.iteratedFDeriv_eq_sum_of_completeSpace v]
  have hperm : ∀ σ : Equiv.Perm (Fin k),
      fourierSeries f ζ k (fun i ↦ v (σ i)) = fourierSeries f ζ k v := fun σ ↦ by
    simp only [fourierSeries_apply hf_int hf_cpt]
    congr 1 with x
    have hprod : (∏ j : Fin k, (⟪x, v (σ j)⟫_ℝ : ℂ)) = ∏ j : Fin k, (⟪x, v j⟫_ℝ : ℂ) :=
      Equiv.prod_comp σ fun j ↦ (⟪x, v j⟫_ℝ : ℂ)
    rw [hprod]
  simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    fourierSeries_apply hf_int hf_cpt, ← Nat.cast_smul_eq_nsmul ℂ, ← integral_smul]
  congr 1 with x
  rw [smul_smul, smul_smul]
  congr 1
  have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk]

/-- First Fréchet derivative of `unnormFourier f` for compactly supported integrable `f`. -/
theorem hasFDerivAt_unnormFourier {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} (hf_int : Integrable f volume)
    (hf_cpt : HasCompactSupport f) (ζ : E) :
    HasFDerivAt (unnormFourier f) (fderiv ℝ (unnormFourier f) ζ) ζ :=
  (analyticOnNhd_unnormFourier hf_int hf_cpt ζ
    (Set.mem_univ _)).differentiableAt.hasFDerivAt

/-- Directional derivative formula for `fderiv ℝ (unnormFourier f) ζ v` when `f` is integrable
and compactly supported. -/
theorem fderiv_unnormFourier {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} (hf_int : Integrable f volume)
    (hf_cpt : HasCompactSupport f) (ζ v : E) :
    fderiv ℝ (unnormFourier f) ζ v =
      ∫ x : E, (-Complex.I * (⟪x, v⟫_ℝ : ℂ)) •
        Complex.exp (-Complex.I * (⟪x, ζ⟫_ℝ : ℂ)) • f x := by
  have h1 := iteratedFDeriv_unnormFourier hf_int hf_cpt 1 ζ (fun _ ↦ v)
  rw [iteratedFDeriv_one_apply] at h1
  simpa using h1

/-- Global Taylor series representation of `unnormFourier f` around any base point `ζ₀ : E`
when `f` is integrable and compactly supported. -/
theorem unnormFourier_eq_tsum_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F}
    (hf_int : Integrable f volume) (hf_cpt : HasCompactSupport f) (ζ₀ ζ : E) :
    unnormFourier f ζ =
      ∑' k : ℕ, (k.factorial : ℂ)⁻¹ •
        iteratedFDeriv ℝ k (unnormFourier f) ζ₀ (fun _ ↦ ζ - ζ₀) := by
  have hps := hasFPowerSeriesOnBall_unnormFourier hf_int hf_cpt ζ₀
  have hmem : ζ ∈ Metric.eball ζ₀ ⊤ := by simp
  have hsum := hps.hasSum_sub hmem
  have hterm : (fun k : ℕ ↦ fourierSeries f ζ₀ k (fun _ ↦ ζ - ζ₀)) =
      fun k : ℕ ↦
        (k.factorial : ℂ)⁻¹ • iteratedFDeriv ℝ k (unnormFourier f) ζ₀ (fun _ ↦ ζ - ζ₀) := by
    ext k
    rw [hps.iteratedFDeriv_eq_sum_of_completeSpace (fun _ ↦ ζ - ζ₀)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hk, one_smul]
  rw [hterm] at hsum
  exact hsum.tsum_eq.symm

/-- Integrability of `unnormFourier f` when `f` is smooth (`ContDiff ℝ (⊤ : ℕ∞)`) and compactly
supported on a finite-dimensional real inner product space. -/
theorem integrable_unnormFourier {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {f : E → F} (hf_cont : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_cpt : HasCompactSupport f) :
    Integrable (unnormFourier f) volume := by
  let s : SchwartzMap E F := hf_cpt.toSchwartzMap hf_cont
  let fs : SchwartzMap E F := 𝓕 s
  have h𝓕_int : Integrable (𝓕 (s : E → F)) volume := by
    have hcoe : (fs : E → F) = 𝓕 (s : E → F) := SchwartzMap.fourier_coe s
    rw [← hcoe]
    exact fs.integrable
  have hs_coe : (s : E → F) = f := funext fun _ ↦ rfl
  rw [hs_coe] at h𝓕_int
  have hun : unnormFourier f = fun ζ ↦ 𝓕 f ((1 / (2 * Real.pi)) • ζ) :=
    funext (unnormFourier_eq_fourier f)
  rw [hun]
  exact h𝓕_int.comp_smul (one_div_ne_zero Real.two_pi_pos.ne')

end PaleyWienerMultiD

end Papers.arxiv_2510_18450
