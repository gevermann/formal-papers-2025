module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ji Li, Chao Wang, "Efficient Diffusion
   Posterior Sampling for Noisy Inverse Problems", arXiv:2503.10237 (v1),
   https://arxiv.org/abs/2503.10237. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.UnitarySVD
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import PaperLib.Probability.Filtering.BoltzmannGibbs
import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Total-Variation Upper Bound Between Two Multivariate Gaussians

This module formalizes scalar logarithmic-quadratic estimates, one-dimensional Gaussian marginal
variance lower bounds, positive-definiteness transfer for multivariate Gaussians under
`ProbabilityTheory.probTvDist ≤ 1 / 600`, and the multivariate Gaussian total-variation upper
bound under the `1 / 600` threshold, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_10237.real_sub_one_sub_log_le_two_mul_sq`: elementary logarithmic
  quadratic bound `x - 1 - Real.log x ≤ 2 * (x - 1) ^ 2` for `1 / 2 ≤ x`.
* `Papers.arxiv_2503_10237.gaussianReal_var_ge_half_of_probTvDist_le`: one-dimensional
  Gaussian variance lower bound `1 / 2 ≤ (v : ℝ)` when `probTvDist N(0, 1) N(m, v) ≤ 1 / 600`.
* `Papers.arxiv_2503_10237.posDef_right_of_probTvDist_multivariateGaussian_le`: covariance
  positive-definiteness transfer from `C₁.PosDef` and `C₂.PosSemidef` to `C₂.PosDef` when
  `probTvDist N(μ₁, C₁) N(μ₂, C₂) ≤ 1 / 600`.
* `Papers.arxiv_2503_10237.probTvDist_multivariateGaussian_le` and
  `Papers.arxiv_2503_10237.probTvDist_multivariateGaussian_le_of_lt`: multivariate Gaussian
  total-variation upper bound via whitening, spectral decomposition, and Pinsker's inequality.
* `Papers.arxiv_2503_10237.exists_probTvDist_lt_1_600_witness_fin2`: non-degenerate `Fin 2`
  witness with non-diagonal covariance and `0 < probTvDist < 1 / 600`.

## Source correspondence

* `score_cg_siam_acc.tex`, Section 4.4 (`arXiv:2503.10237v1`, lines 446–455): Lemma 4.4
  (`lem:2`, eqs. `(4.23)`–`(4.24)`), upper bound on the total-variation distance between two
  multivariate Gaussians.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2503_10237

/-! ### 1. Scalar Inequality and 1D Gaussian Marginals -/

section ScalarAndOneDim

/-- Quadratic upper bound on `x - 1 - Real.log x` for `1 / 2 ≤ x`. -/
theorem real_sub_one_sub_log_le_two_mul_sq {x : ℝ} (hx : 1 / 2 ≤ x) :
    x - 1 - Real.log x ≤ 2 * (x - 1) ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ 2 * (t - 1) ^ 2 - t + 1 + Real.log t
  let f' : ℝ → ℝ := fun t ↦ 4 * (t - 1) - 1 + t⁻¹
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt f (f' t) t := fun t ht ↦ by
    have hpow := (((hasDerivAt_id t).sub_const 1).fun_pow 2).const_mul 2
    have hlin := (hpow.fun_sub (hasDerivAt_id t)).add_const 1
    have hsum := hlin.fun_add (Real.hasDerivAt_log ht.ne')
    refine hsum.congr_deriv ?_
    dsimp [f']
    norm_num [pow_one]
    ring
  have hf1 : f 1 = 0 := by simp [f]
  suffices hnonneg : 0 ≤ f x by dsimp [f] at hnonneg; linarith
  rcases lt_trichotomy x 1 with hx_lt | rfl | hx_gt
  · have hcont : ContinuousOn f (Icc x 1) := fun t ht ↦
      (hderiv t (by linarith [ht.1, hx])).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Ioo x 1, HasDerivAt f (f' t) t := fun t ht ↦
      hderiv t (by linarith [ht.1, hx])
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hx_lt hcont hdiff
    have hc_pos : 0 < c := by linarith [hc.1, hx]
    have hfc_nonpos : f' c ≤ 0 := by
      have hnum : (4 * c - 1) * (c - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [hc.1, hx]) (by linarith [hc.2])
      have hdiv : (4 * c - 1) * (c - 1) / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum hc_pos.le
      have hfc_eq : f' c = (4 * c - 1) * (c - 1) / c := by
        dsimp [f']
        field_simp [hc_pos.ne']
        ring
      rwa [hfc_eq]
    have hnum_nonpos : f 1 - f x ≤ 0 := by
      rw [← mul_le_mul_iff_left₀ (sub_pos.mpr hx_lt)] at hfc_nonpos
      have hmul : f' c * (1 - x) = f 1 - f x := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hx_lt.ne')]
      simpa [hmul] using hfc_nonpos
    linarith
  · simp [f]
  · have hcont : ContinuousOn f (Icc 1 x) := fun t ht ↦
      (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Ioo 1 x, HasDerivAt f (f' t) t := fun t ht ↦
      hderiv t (by linarith [ht.1])
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hx_gt hcont hdiff
    have hc_pos : 0 < c := by linarith [hc.1]
    have hfc_nonneg : 0 ≤ f' c := by
      have hnum : 0 ≤ (4 * c - 1) * (c - 1) :=
        mul_nonneg (by linarith [hc.1]) (by linarith [hc.1])
      have hdiv : 0 ≤ (4 * c - 1) * (c - 1) / c := div_nonneg hnum hc_pos.le
      have hfc_eq : f' c = (4 * c - 1) * (c - 1) / c := by
        dsimp [f']
        field_simp [hc_pos.ne']
        ring
      rwa [hfc_eq]
    have hfx_nonneg : 0 ≤ f x - f 1 := by
      have hmul : f' c * (x - 1) = f x - f 1 := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hx_gt.ne')]
      simpa [hmul] using mul_nonneg hfc_nonneg (sub_nonneg.mpr hx_gt.le)
    linarith

private lemma gaussianReal_std_Icc_sub_le (m : ℝ) :
    (gaussianReal 0 1).real (Icc (m - 1 / 2) (m + 1 / 2)) ≤ (√(2 * π))⁻¹ := by
  let s : Set ℝ := Icc (m - 1 / 2) (m + 1 / 2)
  have hs_le : m - 1 / 2 ≤ m + 1 / 2 := by linarith
  have hvol : volume.real s = 1 := by
    rw [Real.volume_real_Icc_of_le hs_le]
    ring
  have happ : (gaussianReal 0 1).real s = ∫ x in s, gaussianPDFReal 0 1 x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero s,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
        gaussianPDFReal_nonneg 0 1 x)]
  rw [happ]
  have hle : ∀ x ∈ s, gaussianPDFReal 0 1 x ≤ (√(2 * π))⁻¹ := fun x _ ↦ by
    rw [gaussianPDFReal_def]
    have harg : -(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
    have hexp : rexp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 1 := Real.exp_le_one_iff.mpr harg
    simpa using mul_le_mul_of_nonneg_left hexp (by positivity)
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (√(2 * π))⁻¹) s volume :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  calc ∫ x in s, gaussianPDFReal 0 1 x
      ≤ ∫ _x in s, (√(2 * π))⁻¹ :=
        setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn hint_const
          measurableSet_Icc hle
    _ = (√(2 * π))⁻¹ := by simp [hvol]

private lemma gaussianReal_std_Icc_half_ge :
    √2 * rexp (-(1 / 4 : ℝ)) * (√(2 * π))⁻¹ ≤
      (gaussianReal 0 1).real (Icc (-(1 / √2)) (1 / √2)) := by
  let a : ℝ := 1 / √2
  let s : Set ℝ := Icc (-a) a
  have ha_pos : 0 < a := by positivity
  have hs_le : -a ≤ a := by linarith
  have hvol : volume.real s = √2 := by
    rw [Real.volume_real_Icc_of_le hs_le]
    dsimp only [a]
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith [hsq]
  have happ : (gaussianReal 0 1).real s = ∫ x in s, gaussianPDFReal 0 1 x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero s,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
        gaussianPDFReal_nonneg 0 1 x)]
  rw [happ]
  have hge : ∀ x ∈ s, (√(2 * π))⁻¹ * rexp (-(1 / 4 : ℝ)) ≤ gaussianPDFReal 0 1 x :=
    fun x hx ↦ by
      rw [gaussianPDFReal_def]
      have hx_abs : |x| ≤ a := abs_le.mpr hx
      have ha_sq : a ^ 2 = 1 / 2 := by
        dsimp only [a]
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have hx_sq : x ^ 2 ≤ 1 / 2 := by
        have h1 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        nlinarith [sq_nonneg (a - |x|), ha_sq, hx_abs, abs_nonneg x]
      have hexp : rexp (-(1 / 4 : ℝ)) ≤ rexp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) := by
        rw [Real.exp_le_exp]
        norm_num
        linarith
      simpa using mul_le_mul_of_nonneg_left hexp (by positivity)
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (√(2 * π))⁻¹ * rexp (-(1 / 4 : ℝ))) s volume :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  calc √2 * rexp (-(1 / 4 : ℝ)) * (√(2 * π))⁻¹
      = ∫ _x in s, (√(2 * π))⁻¹ * rexp (-(1 / 4 : ℝ)) := by
        simp only [setIntegral_const, hvol, smul_eq_mul]
        ring
    _ ≤ ∫ x in s, gaussianPDFReal 0 1 x :=
        setIntegral_mono_on hint_const (integrable_gaussianPDFReal 0 1).integrableOn
          measurableSet_Icc hge

private lemma numeric_gap_gt_one_div_600 :
    1 / 600 < (√2 * rexp (-(1 / 4 : ℝ)) - 1) * (√(2 * π))⁻¹ := by
  have hpi_sq : √(2 * π) < 3 := by
    have hlt : 2 * π < 3 ^ 2 := by linarith [Real.pi_lt_four]
    exact (Real.sqrt_lt' (by norm_num)).mpr hlt
  have hexp1 : rexp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hexp_inv : (2.72 : ℝ)⁻¹ < rexp (-1) := by
    rw [Real.exp_neg]
    exact inv_strictAnti₀ (Real.exp_pos 1) hexp1
  have hpow : ((201 / 200 : ℝ)) ^ 4 < (√2 * rexp (-(1 / 4 : ℝ))) ^ 4 := by
    have h2 : (√2 : ℝ) ^ 4 = 4 := by
      have : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (√2 : ℝ) ^ 4 = ((√2 : ℝ) ^ 2) ^ 2 := by ring
        _ = 4 := by rw [this]; norm_num
    have hexp4 : (rexp (-(1 / 4 : ℝ))) ^ 4 = rexp (-1) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [mul_pow, h2, hexp4]
    have hnum : ((201 / 200 : ℝ)) ^ 4 < 4 * (2.72 : ℝ)⁻¹ := by norm_num
    linarith [mul_lt_mul_of_pos_left hexp_inv (by norm_num : (0 : ℝ) < 4)]
  have hmain : (201 / 200 : ℝ) < √2 * rexp (-(1 / 4 : ℝ)) :=
    lt_of_pow_lt_pow_left₀ 4 (by positivity) hpow
  have hsqrt_pos : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  rw [lt_mul_inv_iff₀ hsqrt_pos]
  nlinarith

/-- If `probTvDist (gaussianReal 0 1) (gaussianReal m v) ≤ 1 / 600`, then the variance `v`
is at least `1 / 2`. -/
theorem gaussianReal_var_ge_half_of_probTvDist_le {m : ℝ} {v : ℝ≥0}
    (htv : probTvDist (gaussianReal 0 1) (gaussianReal m v) ≤ 1 / 600) :
    1 / 2 ≤ (v : ℝ) := by
  by_contra hv_lt
  push Not at hv_lt
  by_cases hv0 : v = 0
  · subst hv0
    have hdiff := abs_measureReal_sub_le_probTvDist (gaussianReal 0 1)
      (gaussianReal m 0) (measurableSet_singleton m)
    have h0 : (gaussianReal 0 1).real {m} = 0 := by
      have hnull := (nullSingletonClass_gaussianReal one_ne_zero (μ := 0)).measure_singleton m
      simp [measureReal_def, hnull]
    have h1 : (gaussianReal m 0).real {m} = 1 := by
      simp [gaussianReal_zero_var, measureReal_def]
    rw [h0, h1] at hdiff
    have hle1 : 1 ≤ probTvDist (gaussianReal 0 1) (gaussianReal m 0) := by
      simpa using hdiff
    linarith
  · have hv_pos : 0 < (v : ℝ) :=
      lt_of_le_of_ne v.coe_nonneg (Ne.symm (NNReal.coe_ne_zero.mpr hv0))
    let σ : ℝ := √(v : ℝ)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
    have hσ_sq : NNReal.mk (σ ^ 2) (sq_nonneg σ) * 1 = v := by
      ext
      simp [σ, Real.sq_sqrt hv_pos.le]
    have hmap : (gaussianReal 0 1).map (fun x ↦ m + σ * x) = gaussianReal m v := by
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero, hσ_sq]
    let s : Set ℝ := Icc (m - 1 / 2) (m + 1 / 2)
    have hs_meas : MeasurableSet s := measurableSet_Icc
    have hsub : Icc (-(1 / √2)) (1 / √2) ⊆ (fun x ↦ m + σ * x) ⁻¹' s := by
      intro x hx
      have hσ_lt : σ < 1 / √2 := by
        have h1 : (v : ℝ) < (1 / √2) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
          exact hv_lt
        exact (Real.sqrt_lt' (by positivity)).mpr h1
      have hx_abs : |x| ≤ 1 / √2 := abs_le.mpr hx
      have hprod : |σ * x| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hσ_pos]
        calc σ * |x| ≤ (1 / √2) * (1 / √2) :=
              mul_le_mul hσ_lt.le hx_abs (abs_nonneg x) (by positivity)
          _ = 1 / 2 := by
              rw [← pow_two, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have habs := abs_le.mp hprod
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    have hlower : (gaussianReal 0 1).real (Icc (-(1 / √2)) (1 / √2)) ≤
        (gaussianReal m v).real s := by
      rw [← hmap, map_measureReal_apply (by fun_prop) hs_meas]
      exact measureReal_mono hsub
    have hupper := gaussianReal_std_Icc_sub_le m
    have hgap := numeric_gap_gt_one_div_600
    have hdiff := abs_measureReal_sub_le_probTvDist (gaussianReal 0 1)
      (gaussianReal m v) hs_meas
    have hlower' : √2 * rexp (-(1 / 4 : ℝ)) * (√(2 * π))⁻¹ ≤ (gaussianReal m v).real s :=
      gaussianReal_std_Icc_half_ge.trans hlower
    have hcontr : 1 / 600 < (gaussianReal m v).real s - (gaussianReal 0 1).real s := by
      calc 1 / 600
          < (√2 * rexp (-(1 / 4 : ℝ)) - 1) * (√(2 * π))⁻¹ := hgap
        _ = √2 * rexp (-(1 / 4 : ℝ)) * (√(2 * π))⁻¹ - (√(2 * π))⁻¹ := by ring
        _ ≤ (gaussianReal m v).real s - (gaussianReal 0 1).real s := sub_le_sub hlower' hupper
    have hle_tv : (gaussianReal m v).real s - (gaussianReal 0 1).real s ≤
        probTvDist (gaussianReal 0 1) (gaussianReal m v) := by
      linarith [abs_le.mp hdiff]
    linarith

end ScalarAndOneDim

/-! ### 2. Multivariate Gaussian Total-Variation Bound -/

section MultivariateGaussianTV

private lemma probTvDist_whitened_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {C₁ C₂ : Matrix ι ι ℝ}
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosSemidef) :
    let W := Matrix.posSemidefRpow (-(1 / 2 : ℝ)) C₁
    probTvDist (multivariateGaussian μ₁ C₁) (multivariateGaussian μ₂ C₂) =
      probTvDist (multivariateGaussian (W.toEuclideanLin (μ₂ - μ₁)) (W * C₂ * W))
        (multivariateGaussian 0 1) := by
  intro W
  have hW_pd : W.PosDef := Matrix.posSemidefRpow_posDef hC₁ (-(1 / 2 : ℝ))
  have hW_symm : W.IsSymm := Matrix.isSymm_posSemidefRpow (-(1 / 2 : ℝ)) C₁
  have hW_det : W.det ≠ 0 := hW_pd.det_pos.ne'
  have hWC₁W : W * C₁ * W = 1 := by
    calc W * C₁ * W
        = Matrix.posSemidefRpow (-(1 / 2 : ℝ)) C₁ * Matrix.posSemidefRpow 1 C₁ *
            Matrix.posSemidefRpow (-(1 / 2 : ℝ)) C₁ := by
          rw [Matrix.posSemidefRpow_one hC₁.isHermitian]
      _ = Matrix.posSemidefRpow (-(1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ)) C₁ := by
          rw [Matrix.posSemidefRpow_mul_posSemidefRpow hC₁.posSemidef,
            Matrix.posSemidefRpow_mul_posSemidefRpow hC₁.posSemidef]
      _ = Matrix.posSemidefRpow 0 C₁ := by norm_num
      _ = 1 := Matrix.posSemidefRpow_zero_of_posDef hC₁
  let c : EuclideanSpace ℝ ι := -W.toEuclideanLin μ₁
  let e : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι :=
    ((W.toEuclideanCLE hW_det).toHomeomorph.trans (Homeomorph.addRight c)).toMeasurableEquiv
  have he_apply : (e : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
      fun x ↦ W.toEuclideanLin x + c := by
    ext x i; simp [e, Matrix.toEuclideanCLE_apply]
  have hmap1 : (multivariateGaussian μ₁ C₁).map e = multivariateGaussian 0 1 := by
    rw [he_apply, TauCeti.Probability.map_affine_multivariateGaussian μ₁ hC₁.posSemidef W c]
    simp only [c, add_neg_cancel, hW_symm.eq, hWC₁W]
  have hmap2 : (multivariateGaussian μ₂ C₂).map e =
      multivariateGaussian (W.toEuclideanLin (μ₂ - μ₁)) (W * C₂ * W) := by
    rw [he_apply, TauCeti.Probability.map_affine_multivariateGaussian μ₂ hC₂ W c]
    have hmean : W.toEuclideanLin μ₂ + c = W.toEuclideanLin (μ₂ - μ₁) := by
      simp [c, sub_eq_add_neg]
    rw [hmean, hW_symm.eq]
  rw [← probTvDist_map_eq_of_measurableEquiv e, hmap1, hmap2, probTvDist_comm]

/-- If `C₁` is positive definite, `C₂` is positive semidefinite, and the total-variation distance
between `multivariateGaussian μ₁ C₁` and `multivariateGaussian μ₂ C₂` is at most `1 / 600`, then
`C₂` is also positive definite. -/
theorem posDef_right_of_probTvDist_multivariateGaussian_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] (μ₁ μ₂ : EuclideanSpace ℝ ι) {C₁ C₂ : Matrix ι ι ℝ}
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosSemidef)
    (htv : probTvDist (multivariateGaussian μ₁ C₁)
      (multivariateGaussian μ₂ C₂) ≤ 1 / 600) :
    C₂.PosDef := by
  let W : Matrix ι ι ℝ := Matrix.posSemidefRpow (-(1 / 2 : ℝ)) C₁
  let S : Matrix ι ι ℝ := W * C₂ * W
  let m : EuclideanSpace ℝ ι := W.toEuclideanLin (μ₂ - μ₁)
  have hW_pd : W.PosDef := Matrix.posSemidefRpow_posDef hC₁ (-(1 / 2 : ℝ))
  have hW_symm : W.IsSymm := Matrix.isSymm_posSemidefRpow (-(1 / 2 : ℝ)) C₁
  have hW_unit : IsUnit W :=
    (Matrix.isUnit_iff_isUnit_det W).mpr (isUnit_iff_ne_zero.mpr hW_pd.det_pos.ne')
  have hW_star : star W = W := by simpa [Matrix.star_eq_conjTranspose] using hW_symm.eq
  have hS_psd : S.PosSemidef := by
    have hconj := (Matrix.IsUnit.posSemidef_star_right_conjugate_iff hW_unit (x := C₂)).mpr hC₂
    simpa [S, hW_star] using hconj
  rw [probTvDist_whitened_eq μ₁ μ₂ hC₁ hC₂] at htv
  have hS_pd : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hS_psd.isHermitian fun x hx ↦ ?_
    let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hv_ne : v ≠ 0 := fun h0 ↦ hx (by simpa [v] using congrArg WithLp.ofLp h0)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let q : EuclideanSpace ℝ ι := ‖v‖⁻¹ • v
    have hq_norm : ⟪q, (1 : Matrix ι ι ℝ).toEuclideanLin q⟫ = 1 := by
      rw [show (1 : Matrix ι ι ℝ).toEuclideanLin q = q by simp,
        real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
        inv_mul_cancel₀ hv_pos.ne', one_pow]
    have hmap0 : (multivariateGaussian 0 (1 : Matrix ι ι ℝ)).map (fun z ↦ ⟪q, z⟫) =
        gaussianReal 0 1 := by
      rw [TauCeti.Probability.map_inner_multivariateGaussian 0 q Matrix.PosDef.one.posSemidef,
        inner_zero_right, hq_norm, Real.toNNReal_one]
    have hmapS : (multivariateGaussian m S).map (fun z ↦ ⟪q, z⟫) =
        gaussianReal ⟪q, m⟫ (Real.toNNReal ⟪q, S.toEuclideanLin q⟫) :=
      TauCeti.Probability.map_inner_multivariateGaussian m q hS_psd
    have htv_1d : probTvDist (gaussianReal 0 1)
        (gaussianReal ⟪q, m⟫ (Real.toNNReal ⟪q, S.toEuclideanLin q⟫)) ≤ 1 / 600 := by
      rw [← hmap0, ← hmapS, probTvDist_comm]
      exact (probTvDist_map_le (by fun_prop) _ _).trans htv
    have hvar := gaussianReal_var_ge_half_of_probTvDist_le htv_1d
    rw [Real.coe_toNNReal'] at hvar
    have hq_pos : 0 < ⟪q, S.toEuclideanLin q⟫ := by
      by_contra hle
      push Not at hle
      rw [max_eq_right hle] at hvar
      linarith
    have hq_expand : ⟪q, S.toEuclideanLin q⟫ = (‖v‖⁻¹) ^ 2 * (star x ⬝ᵥ (S *ᵥ x)) := by
      dsimp only [q]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right,
        EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
      simp only [v, dotProduct_comm]
      ring
    rw [hq_expand] at hq_pos
    exact pos_of_mul_pos_right hq_pos (sq_nonneg _)
  have hS_conj : (W * C₂ * star W).PosDef := by simpa [S, hW_star] using hS_pd
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hW_unit (x := C₂)).mp hS_conj

section FrobeniusBound

open scoped Matrix.Norms.Frobenius

/-- Multivariate Gaussian total-variation upper bound in terms of whitened Frobenius covariance
deviation and Mahalanobis mean shift whenever `probTvDist ≤ 1 / 600`. -/
theorem probTvDist_multivariateGaussian_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {C₁ C₂ : Matrix ι ι ℝ}
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef)
    (htv : probTvDist (multivariateGaussian μ₁ C₁) (multivariateGaussian μ₂ C₂) ≤ 1 / 600) :
    probTvDist (multivariateGaussian μ₁ C₁) (multivariateGaussian μ₂ C₂) ≤
      (Real.sqrt 2)⁻¹ *
        (‖Matrix.posSemidefRpow (-(1 / 2 : ℝ)) C₁ * C₂ *
            Matrix.posSemidefRpow (-(1 / 2 : ℝ)) C₁ - 1‖ +
          ‖(Matrix.posSemidefRpow (-(1 / 2 : ℝ)) C₁).toEuclideanLin (μ₁ - μ₂)‖) := by
  let W : Matrix ι ι ℝ := Matrix.posSemidefRpow (-(1 / 2 : ℝ)) C₁
  let S : Matrix ι ι ℝ := W * C₂ * W
  let m : EuclideanSpace ℝ ι := W.toEuclideanLin (μ₂ - μ₁)
  have hW_pd : W.PosDef := Matrix.posSemidefRpow_posDef hC₁ (-(1 / 2 : ℝ))
  have hW_symm : W.IsSymm := Matrix.isSymm_posSemidefRpow (-(1 / 2 : ℝ)) C₁
  have hW_unit : IsUnit W :=
    (Matrix.isUnit_iff_isUnit_det W).mpr (isUnit_iff_ne_zero.mpr hW_pd.det_pos.ne')
  have hW_star : star W = W := by simpa [Matrix.star_eq_conjTranspose] using hW_symm.eq
  have hS_pd : S.PosDef := by
    have hconj := (Matrix.IsUnit.posDef_star_right_conjugate_iff hW_unit (x := C₂)).mpr hC₂
    simpa [S, hW_star] using hconj
  rw [probTvDist_whitened_eq μ₁ μ₂ hC₁ hC₂.posSemidef] at htv ⊢
  obtain ⟨Q, d, hd_pos, hS_eq⟩ := hS_pd.exists_unitary_mul_diagonal_mul_conjTranspose
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hS_eq
  have hQ_left : (Q : Matrix ι ι ℝ)ᴴ * (Q : Matrix ι ι ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp Q.property
  have hQ_right : (Q : Matrix ι ι ℝ) * (Q : Matrix ι ι ℝ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp Q.property
  have hd_half : ∀ i : ι, 1 / 2 ≤ d i := fun i ↦ by
    let eᵢ : EuclideanSpace ℝ ι := EuclideanSpace.single i (1 : ℝ)
    let q : EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) (Q : Matrix ι ι ℝ) eᵢ
    have hq_norm : ⟪q, (1 : Matrix ι ι ℝ).toEuclideanLin q⟫ = 1 := by
      have hunit := (Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM.mp Q.property) eᵢ eᵢ
      rw [show (1 : Matrix ι ι ℝ).toEuclideanLin q = q by simp]
      change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (Q : Matrix ι ι ℝ) eᵢ,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (Q : Matrix ι ι ℝ) eᵢ⟫ = 1
      rw [hunit, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      simp [eᵢ, EuclideanSpace.single]
    have hq_S : ⟪q, S.toEuclideanLin q⟫ = d i := by
      have hS_clm : S.toEuclideanLin q =
          Matrix.toEuclideanCLM (𝕜 := ℝ)
            ((Q : Matrix ι ι ℝ) * Matrix.diagonal d * (Q : Matrix ι ι ℝ)ᴴ) q := by
        rw [← hS_eq, Matrix.toEuclideanCLM_apply]
      have hQ_adj : Matrix.toEuclideanCLM (𝕜 := ℝ) (Q : Matrix ι ι ℝ)ᴴ q = eᵢ := by
        dsimp only [q]
        rw [← mul_apply_eq_comp, ← map_mul, hQ_left, map_one, one_apply_eq_self]
      rw [hS_clm, Matrix.inner_toEuclideanCLM_mul_mul_conjTranspose, hQ_adj,
        Matrix.toEuclideanCLM_apply]
      simpa [eᵢ, real_inner_comm, EuclideanSpace.single] using
        Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) d eᵢ
    have hmap0 : (multivariateGaussian 0 (1 : Matrix ι ι ℝ)).map (fun x ↦ ⟪q, x⟫) =
        gaussianReal 0 1 := by
      rw [TauCeti.Probability.map_inner_multivariateGaussian 0 q Matrix.PosDef.one.posSemidef,
        inner_zero_right, hq_norm, Real.toNNReal_one]
    have hmapS : (multivariateGaussian m S).map (fun x ↦ ⟪q, x⟫) =
        gaussianReal ⟪q, m⟫ ⟨d i, (hd_pos i).le⟩ := by
      rw [TauCeti.Probability.map_inner_multivariateGaussian m q hS_pd.posSemidef, hq_S]
      congr 1; ext; rw [Real.coe_toNNReal _ (hd_pos i).le]; rfl
    have htv_1d : probTvDist (gaussianReal 0 1) (gaussianReal ⟪q, m⟫ ⟨d i, (hd_pos i).le⟩) ≤
        1 / 600 := by
      rw [← hmap0, ← hmapS, probTvDist_comm]
      exact (probTvDist_map_le (by fun_prop) _ _).trans htv
    exact gaussianReal_var_ge_half_of_probTvDist_le htv_1d
  have hS_det : S.det = ∏ i, d i := by
    rw [hS_eq]; simpa using Matrix.det_unitary_mul_diagonal_mul_conjTranspose Q d
  have hS_tr : S.trace = ∑ i, d i := by
    rw [hS_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ_left, Matrix.one_mul,
      Matrix.trace_diagonal]
  have hkl_eq : (klDiv (multivariateGaussian m S) (multivariateGaussian 0 1)).toReal =
      2⁻¹ * (∑ i, (d i - 1 - Real.log (d i)) + ‖m‖ ^ 2) := by
    rw [toReal_klDiv_multivariateGaussian m 0 hS_pd Matrix.PosDef.one,
      Matrix.det_one, inv_one, Matrix.one_mul, hS_det, hS_tr]
    have hlog : Real.log (1 / ∏ i, d i) = - ∑ i, Real.log (d i) := by
      rw [one_div, Real.log_inv, Real.log_prod fun i _ ↦ (hd_pos i).ne']
    have hcard : (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by simp
    have hinner : ⟪0 - m, (1 : Matrix ι ι ℝ).toEuclideanLin (0 - m)⟫ = ‖m‖ ^ 2 := by simp
    rw [hlog, hcard, hinner]
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  have hfrob : ‖S - 1‖ ^ 2 = ∑ i, (d i - 1) ^ 2 := by
    have hdiff : S - 1 =
        (Q : Matrix ι ι ℝ) * Matrix.diagonal (fun i ↦ d i - 1) * (Q : Matrix ι ι ℝ)ᴴ := by
      calc S - 1
          = (Q : Matrix ι ι ℝ) * Matrix.diagonal d * (Q : Matrix ι ι ℝ)ᴴ -
              (Q : Matrix ι ι ℝ) * (1 : Matrix ι ι ℝ) * (Q : Matrix ι ι ℝ)ᴴ := by
            rw [hS_eq, Matrix.mul_one, hQ_right]
        _ = (Q : Matrix ι ι ℝ) * (Matrix.diagonal d - 1) * (Q : Matrix ι ι ℝ)ᴴ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = _ := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiff, Matrix.frobenius_norm_unitary_conj Q (Matrix.diagonal fun i ↦ d i - 1),
      Matrix.frobenius_norm_diagonal, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hkl_le : (klDiv (multivariateGaussian m S) (multivariateGaussian 0 1)).toReal ≤
      (‖S - 1‖ + ‖m‖) ^ 2 := by
    have hsum_le : ∑ i, (d i - 1 - Real.log (d i)) ≤ 2 * ∑ i, (d i - 1) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ real_sub_one_sub_log_le_two_mul_sq (hd_half i)
    rw [← hfrob] at hsum_le; rw [hkl_eq]
    nlinarith [norm_nonneg (S - 1), norm_nonneg m, sq_nonneg ‖m‖]
  have hpv := probTvDist_le_sqrt_half_klDiv
    (klDiv_multivariateGaussian_ne_top (m₁ := m) (m₂ := 0) hS_pd Matrix.PosDef.one)
  have hm_norm : ‖m‖ = ‖W.toEuclideanLin (μ₁ - μ₂)‖ := by
    rw [show m = -W.toEuclideanLin (μ₁ - μ₂) by simp [m, neg_sub], norm_neg]
  calc probTvDist (multivariateGaussian m S) (multivariateGaussian 0 1)
      ≤ √((klDiv (multivariateGaussian m S) (multivariateGaussian 0 1)).toReal / 2) := hpv
    _ ≤ √((‖S - 1‖ + ‖m‖) ^ 2 / 2) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hkl_le (by norm_num))
    _ = (Real.sqrt 2)⁻¹ * (‖S - 1‖ + ‖W.toEuclideanLin (μ₁ - μ₂)‖) := by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity), hm_norm,
          div_eq_inv_mul]

/-- Strict-threshold multivariate Gaussian total-variation upper bound under
`probTvDist < 1 / 600`. -/
theorem probTvDist_multivariateGaussian_le_of_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {C₁ C₂ : Matrix ι ι ℝ}
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef)
    (htv : probTvDist (multivariateGaussian μ₁ C₁) (multivariateGaussian μ₂ C₂) < 1 / 600) :
    probTvDist (multivariateGaussian μ₁ C₁) (multivariateGaussian μ₂ C₂) ≤
      (Real.sqrt 2)⁻¹ *
        (‖Matrix.posSemidefRpow (-(1 / 2 : ℝ)) C₁ * C₂ *
            Matrix.posSemidefRpow (-(1 / 2 : ℝ)) C₁ - 1‖ +
          ‖(Matrix.posSemidefRpow (-(1 / 2 : ℝ)) C₁).toEuclideanLin (μ₁ - μ₂)‖) :=
  probTvDist_multivariateGaussian_le μ₁ μ₂ hC₁ hC₂ htv.le

/-! ### 3. Non-Degenerate `Fin 2` Witness -/

/-- Non-degenerate two-dimensional witness with non-diagonal covariance `C₁ ≠ C₂`, distinct means
`μ₁ ≠ μ₂`, and `0 < probTvDist < 1 / 600`. -/
theorem exists_probTvDist_lt_1_600_witness_fin2 :
    ∃ (μ₁ μ₂ : EuclideanSpace ℝ (Fin 2)) (C₁ C₂ : Matrix (Fin 2) (Fin 2) ℝ),
      μ₁ ≠ μ₂ ∧ C₁ ≠ C₂ ∧ C₁ 0 1 ≠ 0 ∧ C₁.PosDef ∧ C₂.PosDef ∧
      0 < probTvDist (multivariateGaussian μ₁ C₁) (multivariateGaussian μ₂ C₂) ∧
      probTvDist (multivariateGaussian μ₁ C₁) (multivariateGaussian μ₂ C₂) < 1 / 600 ∧
      probTvDist (multivariateGaussian μ₁ C₁) (multivariateGaussian μ₂ C₂) ≤
        (Real.sqrt 2)⁻¹ *
          (‖Matrix.posSemidefRpow (-(1 / 2 : ℝ)) C₁ * C₂ *
              Matrix.posSemidefRpow (-(1 / 2 : ℝ)) C₁ - 1‖ +
            ‖(Matrix.posSemidefRpow (-(1 / 2 : ℝ)) C₁).toEuclideanLin (μ₁ - μ₂)‖) := by
  let ε : ℝ := 1 / 1000000
  let μ₁ : EuclideanSpace ℝ (Fin 2) := 0
  let μ₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 ε
  let C₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1 / 2], ![1 / 2, 2]]
  let C₂ : Matrix (Fin 2) (Fin 2) ℝ := C₁ + ε • 1
  have hμ_ne : μ₁ ≠ μ₂ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [μ₁, μ₂, ε] at h0
  have hC_ne : C₁ ≠ C₂ := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [C₁, C₂, ε] at h00
  have hC₁_herm : C₁.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [C₁]
  have hC₁_pd : C₁.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hC₁_herm fun x hx ↦ ?_
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    have hquad : x ⬝ᵥ (C₁ *ᵥ x) =
        (x 0 + x 1 / 2) ^ 2 + x 0 ^ 2 + (7 / 4 : ℝ) * x 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, C₁, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [star_trivial, hquad]
    rcases hx_ne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1 / 2), sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1 / 2), sq_nonneg (x 0)]
  have hC₂_pd : C₂.PosDef := hC₁_pd.add (Matrix.PosDef.one.smul (by norm_num [ε]))
  have htv_pos : 0 < probTvDist (multivariateGaussian μ₁ C₁) (multivariateGaussian μ₂ C₂) := by
    refine lt_of_le_of_ne (probTvDist_nonneg _ _) fun h0 ↦ hμ_ne ?_
    have heq := probTvDist_eq_zero_iff.mp h0.symm
    simpa [integral_id_multivariateGaussian] using congrArg (fun ν ↦ ∫ x, x ∂ν) heq
  let a : ℝ := 2 + ε
  let d₂ : ℝ := a ^ 2 - 1 / 4
  have hd₂_pos : 0 < d₂ := by norm_num [d₂, a, ε]
  have hC₂_det : C₂.det = d₂ := by simp [Matrix.det_fin_two, C₂, C₁, a, d₂, ε]; ring
  have hC₁_det : C₁.det = 15 / 4 := by simp [Matrix.det_fin_two, C₁]; norm_num
  let S₂inv : Matrix (Fin 2) (Fin 2) ℝ := d₂⁻¹ • Matrix.of ![![a, -(1 / 2)], ![-(1 / 2), a]]
  have hS₂inv : C₂⁻¹ = S₂inv := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C₂, C₁, S₂inv, a, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hd₂_pos.ne'] <;> norm_num [d₂, a, ε]
  have htr_lt : (C₂⁻¹ * C₁).trace < 2 := by
    rw [hS₂inv]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, C₁, S₂inv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [d₂, a, ε]
  have hmean_lt : ⟪μ₂ - μ₁, C₂⁻¹.toEuclideanLin (μ₂ - μ₁)⟫ < 1 / 10 ^ 11 := by
    rw [hS₂inv, show μ₂ - μ₁ = EuclideanSpace.single 0 ε by simp [μ₁, μ₂],
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, EuclideanSpace.single,
      PiLp.ofLp_single, Pi.single_apply, S₂inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [d₂, a, ε]
  have hlog_lt : Real.log (C₂.det / C₁.det) < 1 / 500000 := by
    have hpos_det : 0 < C₂.det / C₁.det := by positivity [hC₂_det, hC₁_det]
    have hle := Real.log_le_sub_one_of_pos hpos_det
    have hsub : C₂.det / C₁.det - 1 < 1 / 500000 := by
      rw [hC₂_det, hC₁_det]; norm_num [d₂, a, ε]
    linarith
  have hkl_lt : (klDiv (multivariateGaussian μ₁ C₁) (multivariateGaussian μ₂ C₂)).toReal <
      1 / 400000 := by
    rw [toReal_klDiv_multivariateGaussian μ₁ μ₂ hC₁_pd hC₂_pd, Fintype.card_fin]
    have hcard : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hcard]; linarith
  have htv_lt : probTvDist (multivariateGaussian μ₁ C₁) (multivariateGaussian μ₂ C₂) < 1 / 600 := by
    have hpv := probTvDist_le_sqrt_half_klDiv
      (klDiv_multivariateGaussian_ne_top (m₁ := μ₁) (m₂ := μ₂) hC₁_pd hC₂_pd)
    have hsqrt_lt :
        √((klDiv (multivariateGaussian μ₁ C₁) (multivariateGaussian μ₂ C₂)).toReal / 2) <
          1 / 600 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    exact hpv.trans_lt hsqrt_lt
  exact ⟨μ₁, μ₂, C₁, C₂, hμ_ne, hC_ne, by norm_num [C₁], hC₁_pd, hC₂_pd, htv_pos, htv_lt,
    probTvDist_multivariateGaussian_le_of_lt μ₁ μ₂ hC₁_pd hC₂_pd htv_lt⟩

end FrobeniusBound

end MultivariateGaussianTV

end Papers.arxiv_2503_10237
