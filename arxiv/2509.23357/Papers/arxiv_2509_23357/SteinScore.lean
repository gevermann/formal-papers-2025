module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, Zebang Shen, Riccardo de
   Santi, Niao He, Florian Doerfler, "Landing with the Score: Riemannian Optimization through
   Denoising", arXiv:2509.23357 (v2), https://arxiv.org/abs/2509.23357. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23357.Defs

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Stein–Tweedie Identities, Score-Matching Optimality, and Orthogonal Vector Bounds

Foundational analytical, probabilistic, and geometric identities for `arXiv:2509.23357v2` under
standard Lean axioms inside `namespace Papers.«arxiv-2509.23357»`.

## Main declarations

- `norm_sq_le_add_norm_sub_sq_of_inner_eq_zero`, `orthogonal_norm_le_of_dist_le`,
  `orthogonal_norm_le_of_dist_pair_le`: norm estimates for orthogonal vectors near a common target
  or nearby pair.
- `blurredDensity_pos`, `posteriorMeasure_isProbabilityMeasure`, `integral_posteriorMeasure_eq`,
  `hasGradientAt_blurredDensity`, `hasFDerivAt_gradient_blurredDensity`, `contDiff_blurredDensity`,
  `steinScore_eq`, `tweedieScore_eq_posteriorMean`, `hasGradientAt_linkFunction`,
  `gradient_linkFunction_eq_posteriorMean`, `tweedieScore_eq_gradient_linkFunction`,
  `hasGradientAt_half_norm_sq_add_log_blurredDensity`, `hasFDerivAt_steinScore`,
  `hasFDerivAt_gradient_linkFunction`, `fderiv_gradient_linkFunction_eq_scoreProjector`,
  `fderiv_gradient_linkFunction_eq_inv_sq_posteriorCov`, `approximateScoreProjection_repr`,
  `scoreProjector_eq_inv_sq_posteriorCov`, `fderiv_tweedieScore_eq_scoreProjector`,
  `posteriorCov_isSymmetric`, `scoreProjector_isSymmetric`, `scoreProjector_inner_nonneg`:
  positivity and $C^2$ regularity of $p_\sigma$, Stein score and Tweedie posterior-mean identities,
  link-potential gradients and Hessians, and posterior-covariance representation of $P_\sigma(x)$.
- `integrable_norm_steinScore_sq_mul_blurredDensity`, `csmLossScale_eq_smLossScale_add`,
  `csmLossScale_ge_steinScore`, `csmLossScale_minimizer_iff`, `csmLoss_ge_steinScore`: conditional
  score-matching decomposition and unique global minimizer characterization.
- `image_tubularNhbd_subset_of_projUniformApprox`, `norm_sub_lt_two_mul_of_projUniformApprox`,
  `mapsTo_tubularNhbd_of_projUniformApprox`: tubular mapping and displacement bounds under uniform
  projection approximation.

## Source correspondence

- Section 1 (`eq:linkFunction`, lines 256-259), Section 2.2 (`sec:scoreFunctionOnManifolds`,
  `eq:approximateScoreProjection`, lines 477-480), Section 3 (`eq:sigmaDistanceProjection`,
  lines 519-524), Appendix C (`sec:steinScore`, Lemma 14, lines 1186-1220), Appendix D
  (`sec:diffusionModels`, `eq:conditionalScoreMatchingLoss`, lines 1239-1245), Appendix E.5
  (`cor:uniformScoreProjectionJacobian`, lines 2077-2091), and Appendix G.3.1
  (`lem:orthogonalVectors`, lines 2618-2629) of `arXiv:2509.23357v2`
  (`iclr2026_conference_camera.tex`).
-/

public section

namespace Papers.arxiv_2509_23357

open Filter Function InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

noncomputable section

local notation "Euc" => EuclideanSpace ℝ

/-! ### 1. Norm Estimates for Orthogonal Vectors -/

section OrthogonalVectors
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_orth3 {u v w : E} (huv : ⟪u, v⟫ = 0) (huw : ⟪u, w⟫ = 0) (hvw : ⟪v, w⟫ = 0) :
    ‖u + v + w‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have huw' : ⟪u + v, w⟫ = 0 := by rw [inner_add_left, huw, hvw, add_zero]
  rw [norm_add_sq_real, huw', norm_add_sq_real, huv]; ring

/-- For orthogonal $x, y$ in a real inner product space, $\|z\|^2 \le \|x - z\|^2 + \|y - z\|^2$. -/
theorem norm_sq_le_add_norm_sub_sq_of_inner_eq_zero {x y z : E} (hxy : ⟪x, y⟫ = 0) :
    ‖z‖ ^ 2 ≤ ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2 := by
  by_cases hx : x = 0; · subst hx; simp
  by_cases hy : y = 0; · subst hy; simp
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx; have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set u : E := ‖x‖⁻¹ • x; set v : E := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hnx.ne']
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, hny.ne']
  have huv : ⟪u, v⟫ = 0 := by simp [u, v, inner_smul_left, inner_smul_right, hxy]
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
  set a : ℝ := ⟪z, u⟫; set b : ℝ := ⟪z, v⟫; set w : E := z - a • u - b • v
  have hzw : z = a • u + b • v + w := by simp [w]
  have huw : ⟪u, w⟫ = 0 := by
    rw [real_inner_comm]; simp [w, a, inner_sub_left, inner_smul_left, hu, hvu]
  have hvw : ⟪v, w⟫ = 0 := by
    rw [real_inner_comm]; simp [w, b, inner_sub_left, inner_smul_left, hv, huv]
  have horth : ∀ c₁ c₂ c₃ : ℝ,
      ‖c₁ • u + c₂ • v + c₃ • w‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 * ‖w‖ ^ 2 := fun c₁ c₂ c₃ ↦ by
    rw [norm_orth3 (by simp [inner_smul_left, inner_smul_right, huv])
      (by simp [inner_smul_left, inner_smul_right, huw])
      (by simp [inner_smul_left, inner_smul_right, hvw])]; simp [norm_smul, hu, hv, mul_pow]
  have hz_sq : ‖z‖ ^ 2 = a ^ 2 + b ^ 2 + ‖w‖ ^ 2 := by
    rw [show z = a • u + b • v + (1 : ℝ) • w by rw [one_smul, ← hzw], horth]; ring
  have hxz_sq : ‖x - z‖ ^ 2 = (‖x‖ - a) ^ 2 + b ^ 2 + ‖w‖ ^ 2 := by
    have hxu : x = ‖x‖ • u := by simp [u, smul_smul, hnx.ne']
    rw [show x - z = (‖x‖ - a) • u + (-b) • v + (-1 : ℝ) • w by
      nth_rw 1 [hxu]; rw [hzw]; module, horth]
    ring
  have hyz_sq : ‖y - z‖ ^ 2 = a ^ 2 + (‖y‖ - b) ^ 2 + ‖w‖ ^ 2 := by
    have hyv : y = ‖y‖ • v := by simp [v, smul_smul, hny.ne']
    rw [show y - z = (-a) • u + (‖y‖ - b) • v + (-1 : ℝ) • w by
      nth_rw 1 [hyv]; rw [hzw]; module, horth]
    ring
  nlinarith [sq_nonneg (‖x‖ - a), sq_nonneg (‖y‖ - b), sq_nonneg ‖w‖]

/-- If orthogonal $x, y$ lie within $\epsilon \ge 0$ of $z$, then $\|x\|, \|y\| \le 2\epsilon$ and
$\|z\| \le \sqrt{2}\,\epsilon$. -/
theorem orthogonal_norm_le_of_dist_le {x y z : E} {ε : ℝ}
    (hxy : ⟪x, y⟫ = 0) (hε : 0 ≤ ε) (hxz : ‖x - z‖ ≤ ε) (hyz : ‖y - z‖ ≤ ε) :
    ‖x‖ ≤ 2 * ε ∧ ‖y‖ ≤ 2 * ε ∧ ‖z‖ ≤ Real.sqrt 2 * ε := by
  have hxy_norm : ‖x - y‖ ≤ 2 * ε := by
    rw [show x - y = (x - z) - (y - z) by abel]; linarith [norm_sub_le (x - z) (y - z)]
  have hpyth : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖x - y‖ ^ 2 := by rw [norm_sub_sq_real, hxy]; ring
  have hxy_sq : ‖x - y‖ ^ 2 ≤ (2 * ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxy_norm 2
  refine ⟨(abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖y‖]) (by positivity)).2,
    (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖x‖]) (by positivity)).2, ?_⟩
  have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt 2 * ε) ^ 2 :=
    calc ‖z‖ ^ 2 ≤ ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2 := norm_sq_le_add_norm_sub_sq_of_inner_eq_zero hxy
      _ ≤ ε ^ 2 + ε ^ 2 := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hxz 2)
            (pow_le_pow_left₀ (norm_nonneg _) hyz 2)
      _ = (Real.sqrt 2 * ε) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Pairwise orthogonal-vector norm bound for $\|x - z_1\| \le \epsilon$,
$\|y - z_2\| \le \epsilon$, and $\|z_1 - z_2\| \le \delta$. -/
theorem orthogonal_norm_le_of_dist_pair_le {x y z₁ z₂ : E} {ε δ : ℝ}
    (hxy : ⟪x, y⟫ = 0) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hxz₁ : ‖x - z₁‖ ≤ ε) (hyz₂ : ‖y - z₂‖ ≤ ε) (hz₁₂ : ‖z₁ - z₂‖ ≤ δ) :
    ‖x‖ ≤ 2 * ε + δ ∧ ‖y‖ ≤ 2 * ε + δ ∧
      ‖(1 / 2 : ℝ) • (z₁ + z₂)‖ ≤ Real.sqrt 2 * ε + δ / Real.sqrt 2 := by
  set z : E := (1 / 2 : ℝ) • (z₁ + z₂)
  have hxz : ‖x - z‖ ≤ ε + δ / 2 := by
    rw [show x - z = (x - z₁) + (1 / 2 : ℝ) • (z₁ - z₂) by simp [z]; module]
    refine (norm_add_le _ _).trans ?_; rw [norm_smul]; norm_num; linarith
  have hyz : ‖y - z‖ ≤ ε + δ / 2 := by
    rw [show y - z = (y - z₂) - (1 / 2 : ℝ) • (z₁ - z₂) by simp [z]; module]
    refine (norm_sub_le _ _).trans ?_; rw [norm_smul]; norm_num; linarith
  obtain ⟨hx_le, hy_le, hz_le⟩ := orthogonal_norm_le_of_dist_le hxy (by positivity) hxz hyz
  have hsqrt : Real.sqrt 2 * (ε + δ / 2) = Real.sqrt 2 * ε + δ / Real.sqrt 2 := by
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨by linarith, by linarith, by linarith⟩

end OrthogonalVectors

/-! ### 2. Hilbert-Space Helpers and Gaussian Kernel Bounds -/

private lemma real_integral_smul_const {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : X → ℝ} (hf : Integrable f μ) (c : F) : ∫ x, f x • c ∂μ = (∫ x, f x ∂μ) • c :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight c).integral_comp_comm hf

private lemma norm_add_sq_le_two {F : Type*} [SeminormedAddCommGroup F] (u v : F) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg (u + v)) (norm_add_le u v) 2, sq_nonneg (‖u‖ - ‖v‖)]

private lemma norm_sub_sq_le_two {F : Type*} [SeminormedAddCommGroup F] (u v : F) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  simpa [sub_eq_add_neg] using norm_add_sq_le_two u (-v)

private lemma exp_neg_div_two_sq_le_one_gen {F : Type*} [SeminormedAddCommGroup F]
    (σ : ℝ) (u : F) : Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

private lemma norm_sq_mul_exp_neg_le_gen {F : Type*} [SeminormedAddCommGroup F]
    {σ : ℝ} (hσ : 0 < σ) (u : F) : ‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) ≤ 2 * σ ^ 2 := by
  set t : ℝ := ‖u‖ ^ 2 / (2 * σ ^ 2)
  have ht : t * (Real.exp t)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (Real.exp_pos t)]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp t)
  rw [show Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) = (Real.exp t)⁻¹ by
      rw [← Real.exp_neg]; congr 1; simp [t]; ring,
    show ‖u‖ ^ 2 = (2 * σ ^ 2) * t by simp [t]; field_simp [hσ.ne'], mul_assoc]
  exact mul_le_of_le_one_right (by positivity) ht

private lemma norm_mul_exp_neg_le_gen {F : Type*} [SeminormedAddCommGroup F]
    {σ : ℝ} (hσ : 0 < σ) (u : F) : ‖u‖ * Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) ≤ 1 + 2 * σ ^ 2 := by
  have hle : ‖u‖ ≤ 1 + ‖u‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - 1)]
  linarith [mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (-‖u‖ ^ 2 / (2 * σ ^ 2))),
    exp_neg_div_two_sq_le_one_gen σ u, norm_sq_mul_exp_neg_le_gen hσ u]

section HilbertHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma toDual_eq_innerSL (v : E) : InnerProductSpace.toDual ℝ E v = innerSL ℝ v := by
  ext w; simp [InnerProductSpace.toDual_apply_apply]

private lemma norm_smulRight_innerSL (u : E) : ‖(innerSL ℝ u).smulRight u‖ = ‖u‖ ^ 2 := by
  rw [ContinuousLinearMap.norm_smulRight_apply, ← toDual_eq_innerSL,
    LinearIsometryEquiv.norm_map, sq]

omit [CompleteSpace E] in
private def evalInnerCLM (v w : E) : (E →L[ℝ] E) →L[ℝ] ℝ :=
  (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ E w)

private lemma integral_operator_inner {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Φ : X → E →L[ℝ] E} (hΦ : Integrable Φ μ) (v w : E) :
    ⟪v, (∫ y, Φ y ∂μ) w⟫ = ∫ y, ⟪v, Φ y w⟫ ∂μ :=
  ((evalInnerCLM v w).integral_comp_comm hΦ).symm

omit [CompleteSpace E] in
private lemma continuous_innerSL_smulRight :
    Continuous (fun u : E ↦ (innerSL ℝ u).smulRight u) := by
  rw [show (fun u : E ↦ (innerSL ℝ u).smulRight u) =
      fun u ↦ ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ u) u by ext u v; simp]
  exact ((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp
    (innerSL ℝ).continuous).clm_apply continuous_id

omit [CompleteSpace E] in
private lemma outer_sub_comm (x y : E) :
    (innerSL ℝ (x - y)).smulRight (x - y) = (innerSL ℝ (y - x)).smulRight (y - x) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_sub_left]; module

private lemma hasGradientAt_congr {f g : E → ℝ} {f' g' x : E}
    (h : HasGradientAt f f' x) (hf : ∀ z, g z = f z) (hg : f' = g') : HasGradientAt g g' x := by
  rwa [show g = f from funext hf, ← hg]

private lemma hasGradientAt_const_mul {f : E → ℝ} {f' x : E} (c : ℝ) (h : HasGradientAt f f' x) :
    HasGradientAt (fun z ↦ c * f z) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at h ⊢
  exact ((h.const_smul c).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (map_smul (toDual ℝ E) c f').symm

private lemma hasGradientAt_add_fn {f₁ f₂ : E → ℝ} {f₁' f₂' x : E}
    (h₁ : HasGradientAt f₁ f₁' x) (h₂ : HasGradientAt f₂ f₂' x) :
    HasGradientAt (fun z ↦ f₁ z + f₂ z) (f₁' + f₂') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at h₁ h₂ ⊢
  exact ((h₁.add h₂).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (map_add (toDual ℝ E) f₁' f₂').symm

private lemma hasGradientAt_exp_sub_gen {σ : ℝ} (hσ : 0 < σ) (c : ℝ) (x y : E) :
    HasGradientAt (fun z ↦ c * Real.exp (-‖z - y‖ ^ 2 / (2 * σ ^ 2)))
      (-(1 / σ ^ 2) • ((c * Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))) • (x - y))) x := by
  have hexp := ((Real.hasDerivAt_exp _).comp (‖x - y‖ ^ 2)
    ((hasDerivAt_neg (‖x - y‖ ^ 2)).div_const (2 * σ ^ 2))).const_mul c
  refine hasGradientAt_congr (HasDerivAt.comp_hasGradientAt (g := fun z ↦ ‖z - y‖ ^ 2) hexp
    (TauCeti.hasGradientAt_norm_sq_sub y x)) (fun _ ↦ rfl) ?_
  rw [smul_smul, smul_smul]; congr 1; field_simp [hσ.ne']
end HilbertHelpers

private lemma continuous_gaussianKernel (d : ℕ) (σ : ℝ) : Continuous (gaussianKernel d σ) := by
  rw [funext (gaussianKernel_def d σ)]; fun_prop
private lemma gaussianKernel_nonneg {d : ℕ} (σ : ℝ) (u : Euc (Fin d)) :
    0 ≤ gaussianKernel d σ u := by
  rw [gaussianKernel_def, gaussianNormConst_def]
  exact mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _)) (Real.exp_nonneg _)
private lemma gaussianKernel_le_inv_normConst {d : ℕ} (σ : ℝ) (u : Euc (Fin d)) :
    gaussianKernel d σ u ≤ (gaussianNormConst d σ)⁻¹ := by
  rw [gaussianKernel_def, gaussianNormConst_def]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _))
    (exp_neg_div_two_sq_le_one_gen σ u)
private lemma norm_mul_gaussianKernel_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (u : Euc (Fin d)) :
    ‖u‖ * gaussianKernel d σ u ≤ (gaussianNormConst d σ)⁻¹ * (1 + 2 * σ ^ 2) := by
  rw [gaussianKernel_def, mul_left_comm]; exact mul_le_mul_of_nonneg_left
    (norm_mul_exp_neg_le_gen hσ u) (inv_nonneg.mpr (gaussianNormConst_pos d hσ.ne').le)
private lemma norm_sq_mul_gaussianKernel_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (u : Euc (Fin d)) :
    ‖u‖ ^ 2 * gaussianKernel d σ u ≤ (gaussianNormConst d σ)⁻¹ * (2 * σ ^ 2) := by
  rw [gaussianKernel_def, mul_left_comm]; exact mul_le_mul_of_nonneg_left
    (norm_sq_mul_exp_neg_le_gen hσ u) (inv_nonneg.mpr (gaussianNormConst_pos d hσ.ne').le)
private lemma norm_kernel_outer_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (u : Euc (Fin d)) :
    ‖gaussianKernel d σ u • (innerSL ℝ u).smulRight u‖ ≤
      (gaussianNormConst d σ)⁻¹ * (2 * σ ^ 2) := by
  rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg σ u), norm_smulRight_innerSL, mul_comm]
  exact norm_sq_mul_gaussianKernel_le hσ u
private lemma blurredDensity_eq_inv_mul_integral_exp {d : ℕ}
    (μ : Measure (Euc (Fin d))) (σ : ℝ) (x : Euc (Fin d)) :
    blurredDensity μ σ x =
      (gaussianNormConst d σ)⁻¹ * ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ := by
  rw [blurredDensity_def]; simp_rw [gaussianKernel_def]; exact integral_const_mul _ _

/-! ### 3. Stein Score, Tweedie's Formula, and Posterior Covariance (Section 2.2, Appendix C) -/

section SteinTweedie
variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]

private lemma integrable_tiltExp {σ : ℝ} (x : Euc (Fin d)) :
    Integrable (fun y ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))) μ :=
  Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun y ↦ by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact exp_neg_div_two_sq_le_one_gen σ (x - y))
private lemma integrable_gaussianKernel_sub {σ : ℝ} (x : Euc (Fin d)) :
    Integrable (fun y ↦ gaussianKernel d σ (x - y)) μ := by
  simp_rw [gaussianKernel_def]; exact (integrable_tiltExp x).const_mul _
private lemma integrable_kernel_smul_sub {σ : ℝ} (hσ : 0 < σ) (x : Euc (Fin d)) :
    Integrable (fun y ↦ gaussianKernel d σ (x - y) • (x - y)) μ := by
  have hc : Continuous (fun y : Euc (Fin d) ↦ gaussianKernel d σ (x - y) • (x - y)) :=
    ((continuous_gaussianKernel d σ).comp (continuous_const.sub continuous_id)).smul
      (continuous_const.sub continuous_id)
  refine Integrable.of_bound hc.aestronglyMeasurable ((gaussianNormConst d σ)⁻¹ * (1 + 2 * σ ^ 2))
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg σ (x - y)), mul_comm]
  exact norm_mul_gaussianKernel_le hσ (x - y)
private lemma integrable_kernel_outer_sub {σ : ℝ} (hσ : 0 < σ) (x : Euc (Fin d)) :
    Integrable (fun y ↦ gaussianKernel d σ (x - y) • (innerSL ℝ (x - y)).smulRight (x - y)) μ := by
  have hc : Continuous (fun y : Euc (Fin d) ↦
      gaussianKernel d σ (x - y) • (innerSL ℝ (x - y)).smulRight (x - y)) :=
    ((continuous_gaussianKernel d σ).comp (continuous_const.sub continuous_id)).smul
      (continuous_innerSL_smulRight.comp (continuous_const.sub continuous_id))
  exact Integrable.of_bound hc.aestronglyMeasurable ((gaussianNormConst d σ)⁻¹ * (2 * σ ^ 2))
    (Filter.Eventually.of_forall fun y ↦ norm_kernel_outer_le hσ (x - y))

/-- For any Borel probability measure $\mu$ and $\sigma > 0$, $p_\sigma(x) > 0$. -/
theorem blurredDensity_pos {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < blurredDensity μ σ x := by
  rw [blurredDensity_eq_inv_mul_integral_exp]
  exact mul_pos (inv_pos.mpr (gaussianNormConst_pos d hσ.ne'))
    (MeasureTheory.integral_exp_pos (integrable_tiltExp x))

/-- For any Borel probability measure $\mu$, $\nu_{x,\sigma}$ is a probability measure. -/
theorem posteriorMeasure_isProbabilityMeasure {σ : ℝ} (x : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (posteriorMeasure μ σ x) := by
  rw [posteriorMeasure_def]; exact MeasureTheory.isProbabilityMeasure_tilted (integrable_tiltExp x)

omit [IsProbabilityMeasure μ] in
/-- Expectation under $\nu_{x,\sigma}$ equals reweighted integration against
$\phi_\sigma / p_\sigma$. -/
theorem integral_posteriorMeasure_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → F) :
    ∫ y, g y ∂(posteriorMeasure μ σ x) =
      (blurredDensity μ σ x)⁻¹ • ∫ y, gaussianKernel d σ (x - y) • g y ∂μ := by
  rw [posteriorMeasure_def, MeasureTheory.integral_tilted]
  set Z : ℝ := (gaussianNormConst d σ)⁻¹
  set I : ℝ := ∫ z, Real.exp (-‖x - z‖ ^ 2 / (2 * σ ^ 2)) ∂μ
  have hZ : Z ≠ 0 := inv_ne_zero (gaussianNormConst_pos d hσ.ne').ne'
  have hscale : ∀ y : Euc (Fin d), Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) / I =
      (blurredDensity μ σ x)⁻¹ * gaussianKernel d σ (x - y) := fun y ↦ by
    set E := Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))
    rw [blurredDensity_eq_inv_mul_integral_exp, gaussianKernel_def, div_eq_inv_mul, mul_inv]
    calc I⁻¹ * E = (Z⁻¹ * Z) * (I⁻¹ * E) := by rw [inv_mul_cancel₀ hZ, one_mul]
      _ = (Z⁻¹ * I⁻¹) * (Z * E) := by ring
  simp_rw [hscale, mul_smul]; rw [MeasureTheory.integral_smul]

private lemma integrable_posteriorMeasure_of_kernel_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {σ : ℝ} (hσ : 0 < σ) (x : Euc (Fin d)) {g : Euc (Fin d) → F}
    (hg_meas : AEStronglyMeasurable g μ) {C : ℝ}
    (hg_bound : ∀ y, ‖gaussianKernel d σ (x - y) • g y‖ ≤ C) :
    Integrable g (posteriorMeasure μ σ x) := by
  rw [posteriorMeasure_def, MeasureTheory.integrable_tilted_iff (integrable_tiltExp x)]
  have hZ : 0 < gaussianNormConst d σ := gaussianNormConst_pos d hσ.ne'
  have hexp_c : Continuous (fun y : Euc (Fin d) ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))) := by
    fun_prop
  refine Integrable.of_bound (hexp_c.aestronglyMeasurable.smul hg_meas)
    (gaussianNormConst d σ * max C 0) (Filter.Eventually.of_forall fun y ↦ ?_)
  have h1 : ‖Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) • g y‖ =
      gaussianNormConst d σ * ‖gaussianKernel d σ (x - y) • g y‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (gaussianKernel_nonneg σ (x - y)), gaussianKernel_def]
    field_simp [hZ.ne']
  rw [h1]; exact mul_le_mul_of_nonneg_left ((hg_bound y).trans (le_max_left C 0)) hZ.le

private lemma integrable_id_posteriorMeasure {σ : ℝ} (hσ : 0 < σ) (x : Euc (Fin d)) :
    Integrable (fun y ↦ y) (posteriorMeasure μ σ x) := by
  refine integrable_posteriorMeasure_of_kernel_bound hσ x measurable_id.aestronglyMeasurable
    (C := (gaussianNormConst d σ)⁻¹ * (‖x‖ + 1 + 2 * σ ^ 2)) fun y ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg σ (x - y))]
  have hy : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by simpa using norm_sub_le x (x - y)
  linarith [mul_le_mul_of_nonneg_left hy (gaussianKernel_nonneg σ (x - y)),
    mul_le_mul_of_nonneg_right (gaussianKernel_le_inv_normConst σ (x - y)) (norm_nonneg x),
    norm_mul_gaussianKernel_le hσ (x - y)]

private lemma integrable_norm_sub_sq_posteriorMeasure {σ : ℝ} (hσ : 0 < σ) (x z : Euc (Fin d)) :
    Integrable (fun y ↦ ‖y - z‖ ^ 2) (posteriorMeasure μ σ x) := by
  refine integrable_posteriorMeasure_of_kernel_bound hσ x (by fun_prop)
    (C := (gaussianNormConst d σ)⁻¹ * (4 * σ ^ 2 + 2 * ‖x - z‖ ^ 2)) fun y ↦ ?_
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (gaussianKernel_nonneg σ (x - y)) (sq_nonneg _))]
  have hsq : ‖y - z‖ ^ 2 ≤ 2 * ‖x - z‖ ^ 2 + 2 * ‖x - y‖ ^ 2 := by
    simpa [show (x - z) - (x - y) = y - z by abel] using norm_sub_sq_le_two (x - z) (x - y)
  nlinarith [mul_le_mul_of_nonneg_left hsq (gaussianKernel_nonneg σ (x - y)),
    norm_sq_mul_gaussianKernel_le hσ (x - y), gaussianKernel_le_inv_normConst σ (x - y),
    sq_nonneg ‖x - z‖]

private lemma integrable_outer_sub_posteriorMeasure {σ : ℝ} (hσ : 0 < σ) (x z : Euc (Fin d)) :
    Integrable (fun y ↦ (innerSL ℝ (y - z)).smulRight (y - z)) (posteriorMeasure μ σ x) :=
  (integrable_norm_sub_sq_posteriorMeasure (μ := μ) hσ x z).mono'
    (continuous_innerSL_smulRight.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ (norm_smulRight_innerSL (y - z)).le)

private lemma inner_integral_outer_posteriorMeasure {σ : ℝ} (hσ : 0 < σ) (x z v w : Euc (Fin d)) :
    ⟪v, (∫ y, (innerSL ℝ (y - z)).smulRight (y - z) ∂(posteriorMeasure μ σ x)) w⟫ =
      ∫ y, ⟪y - z, v⟫ * ⟪y - z, w⟫ ∂(posteriorMeasure μ σ x) := by
  rw [integral_operator_inner (integrable_outer_sub_posteriorMeasure hσ x z) v w]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right,
    real_inner_comm v]; ring

private lemma hasFDerivAt_gaussianKernel_sub {σ : ℝ} (hσ : 0 < σ) (x y : Euc (Fin d)) :
    HasFDerivAt (fun z ↦ gaussianKernel d σ (z - y))
      (innerSL ℝ (-(1 / σ ^ 2) • gaussianKernel d σ (x - y) • (x - y))) x := by
  rw [← toDual_eq_innerSL]
  exact (show HasGradientAt (fun z ↦ gaussianKernel d σ (z - y))
      (-(1 / σ ^ 2) • gaussianKernel d σ (x - y) • (x - y)) x by
    simpa only [← gaussianKernel_def] using
      hasGradientAt_exp_sub_gen hσ (gaussianNormConst d σ)⁻¹ x y).hasFDerivAt

/-- Differentiation under the integral sign for $p_\sigma$. -/
theorem hasGradientAt_blurredDensity {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (blurredDensity μ σ)
      (-(1 / σ ^ 2) • ∫ y, gaussianKernel d σ (x - y) • (x - y) ∂μ) x := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
  set C : ℝ := (1 / σ ^ 2) * ((gaussianNormConst d σ)⁻¹ * (1 + 2 * σ ^ 2))
  let g : Euc (Fin d) → Euc (Fin d) → Euc (Fin d) :=
    fun z y ↦ -(1 / σ ^ 2) • gaussianKernel d σ (z - y) • (z - y)
  have hK_sub : ∀ z, Continuous (fun y ↦ gaussianKernel d σ (z - y)) :=
    fun z ↦ (continuous_gaussianKernel d σ).comp (continuous_const.sub continuous_id)
  have hg_cont : Continuous (g x) :=
    ((hK_sub x).smul (continuous_const.sub continuous_id)).const_smul (-(1 / σ ^ 2))
  have hg_bound : ∀ z y, ‖g z y‖ ≤ C := fun z y ↦ by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / σ ^ 2),
      Real.norm_of_nonneg (gaussianKernel_nonneg σ (z - y)),
      mul_comm (gaussianKernel d σ (z - y))]
    exact mul_le_mul_of_nonneg_left (norm_mul_gaussianKernel_le hσ (z - y)) (by positivity)
  have hg_int : Integrable (g x) μ := (integrable_kernel_smul_sub hσ x).smul (-(1 / σ ^ 2))
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (s := Set.univ)
    (F := fun z y ↦ gaussianKernel d σ (z - y)) (F' := fun z y ↦ innerSL ℝ (g z y))
    univ_mem (Filter.Eventually.of_forall fun z ↦ (hK_sub z).aestronglyMeasurable)
    (integrable_gaussianKernel_sub x) ((innerSL ℝ).continuous.comp hg_cont).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y z _ ↦ by
      rw [← toDual_eq_innerSL, LinearIsometryEquiv.norm_map]; exact hg_bound z y)
    (integrable_const C)
    (Filter.Eventually.of_forall fun y z _ ↦ hasFDerivAt_gaussianKernel_sub hσ z y)
  exact hderiv.congr_fderiv (by rw [(innerSL ℝ).integral_comp_comm hg_int, integral_smul])

/-- Explicit integral formula for $\nabla p_\sigma(x)$. -/
theorem gradient_blurredDensity {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (blurredDensity μ σ) x = -(1 / σ ^ 2) • ∫ y, gaussianKernel d σ (x - y) • (x - y) ∂μ :=
  (hasGradientAt_blurredDensity hσ x).gradient

private lemma hasFDerivAt_kernel_mul_inner {σ : ℝ} (hσ : 0 < σ) (u x y : Euc (Fin d)) :
    HasFDerivAt (fun z ↦ gaussianKernel d σ (z - y) * ⟪u, z - y⟫)
      (innerSL ℝ (gaussianKernel d σ (x - y) • u -
        (1 / σ ^ 2) • (gaussianKernel d σ (x - y) * ⟪u, x - y⟫) • (x - y))) x := by
  have hl : HasFDerivAt (fun z ↦ ⟪u, z - y⟫) (innerSL ℝ u) x :=
    ((innerSL ℝ u).hasFDerivAt.sub_const ⟪u, y⟫).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ inner_sub_right u z y)
  refine (((hasFDerivAt_gaussianKernel_sub hσ x y).mul hl).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, innerSL_apply_apply, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul]; ring

private lemma hasFDerivAt_integral_kernel_mul_inner {σ : ℝ} (hσ : 0 < σ) (u x : Euc (Fin d)) :
    HasFDerivAt (fun z ↦ ∫ y, gaussianKernel d σ (z - y) * ⟪u, z - y⟫ ∂μ)
      (innerSL ℝ (blurredDensity μ σ x • u - (1 / σ ^ 2) •
        (∫ y, gaussianKernel d σ (x - y) • (innerSL ℝ (x - y)).smulRight (x - y) ∂μ) u)) x := by
  set C : ℝ := 3 * (gaussianNormConst d σ)⁻¹ * ‖u‖
  have hK_sub : ∀ z, Continuous (fun y ↦ gaussianKernel d σ (z - y)) :=
    fun z ↦ (continuous_gaussianKernel d σ).comp (continuous_const.sub continuous_id)
  have hF_cont : ∀ z, Continuous (fun y ↦ gaussianKernel d σ (z - y) * ⟪u, z - y⟫) :=
    fun z ↦ (hK_sub z).mul ((innerSL ℝ u).continuous.comp (continuous_const.sub continuous_id))
  have hF_int : Integrable (fun y ↦ gaussianKernel d σ (x - y) * ⟪u, x - y⟫) μ :=
    ((innerSL ℝ u).integrable_comp (integrable_kernel_smul_sub (μ := μ) hσ x)).congr
      (Filter.Eventually.of_forall fun y ↦ by simp)
  let g : Euc (Fin d) → Euc (Fin d) → Euc (Fin d) := fun z y ↦
    gaussianKernel d σ (z - y) • u -
      (1 / σ ^ 2) • (gaussianKernel d σ (z - y) * ⟪u, z - y⟫) • (z - y)
  have hg_cont : Continuous (g x) := ((hK_sub x).smul continuous_const).sub
    (((hF_cont x).smul (continuous_const.sub continuous_id)).const_smul (1 / σ ^ 2))
  have hg_bd : ∀ z y, ‖g z y‖ ≤ C := fun z y ↦ by
    set w := z - y; set k := gaussianKernel d σ w
    have hk0 : 0 ≤ k := gaussianKernel_nonneg σ w
    have h1 : ‖k • u‖ ≤ (gaussianNormConst d σ)⁻¹ * ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg hk0]
      exact mul_le_mul_of_nonneg_right (gaussianKernel_le_inv_normConst σ w) (norm_nonneg u)
    have h2 : ‖(1 / σ ^ 2) • (k * ⟪u, w⟫) • w‖ ≤ 2 * (gaussianNormConst d σ)⁻¹ * ‖u‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / σ ^ 2),
        Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
      calc (1 / σ ^ 2) * (k * |⟪u, w⟫| * ‖w‖)
          ≤ (1 / σ ^ 2) * (k * (‖u‖ * ‖w‖) * ‖w‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u w) hk0) (norm_nonneg w))
              (by positivity)
        _ = (1 / σ ^ 2) * (‖w‖ ^ 2 * k) * ‖u‖ := by ring
        _ ≤ (1 / σ ^ 2) * ((gaussianNormConst d σ)⁻¹ * (2 * σ ^ 2)) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (norm_sq_mul_gaussianKernel_le hσ w) (by positivity)) (norm_nonneg u)
        _ = 2 * (gaussianNormConst d σ)⁻¹ * ‖u‖ := by field_simp [hσ.ne']
    linarith [(norm_sub_le _ _).trans (add_le_add h1 h2)]
  have hg_int : Integrable (g x) μ :=
    Integrable.of_bound hg_cont.aestronglyMeasurable C (Filter.Eventually.of_forall (hg_bd x))
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (s := Set.univ)
    (F := fun z y ↦ gaussianKernel d σ (z - y) * ⟪u, z - y⟫) (F' := fun z y ↦ innerSL ℝ (g z y))
    univ_mem (Filter.Eventually.of_forall fun z ↦ (hF_cont z).aestronglyMeasurable) hF_int
    ((innerSL ℝ).continuous.comp hg_cont).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y z _ ↦ by
      rw [← toDual_eq_innerSL, LinearIsometryEquiv.norm_map]; exact hg_bd z y)
    (integrable_const C)
    (Filter.Eventually.of_forall fun y z _ ↦ hasFDerivAt_kernel_mul_inner hσ u z y)
  refine hderiv.congr_fderiv ?_
  let Φ : Euc (Fin d) → Euc (Fin d) →L[ℝ] Euc (Fin d) :=
    fun y ↦ gaussianKernel d σ (x - y) • (innerSL ℝ (x - y)).smulRight (x - y)
  have hΦ_int : Integrable Φ μ := integrable_kernel_outer_sub hσ x
  rw [(innerSL ℝ).integral_comp_comm hg_int]; congr 1; refine ext_inner_left ℝ fun v ↦ ?_
  rw [← innerSL_apply_apply, ← (innerSL ℝ v).integral_comp_comm hg_int, inner_sub_right,
    inner_smul_right, inner_smul_right, integral_operator_inner hΦ_int]
  have hs1 : Integrable (fun y ↦ gaussianKernel d σ (x - y) * ⟪v, u⟫) μ :=
    (integrable_gaussianKernel_sub x).mul_const _
  have hs2 : Integrable (fun y ↦ (1 / σ ^ 2) * ⟪v, Φ y u⟫) μ :=
    ((evalInnerCLM v u).integrable_comp hΦ_int).const_mul _
  have hpt : (fun y ↦ (innerSL ℝ v) (g x y)) =
      fun y ↦ gaussianKernel d σ (x - y) * ⟪v, u⟫ - (1 / σ ^ 2) * ⟪v, Φ y u⟫ := by
    ext y; simp only [g, Φ, innerSL_apply_apply, inner_sub_right, inner_smul_right,
      ContinuousLinearMap.smulRight_apply, smul_apply, real_inner_comm u]; ring
  rw [hpt, integral_sub hs1 hs2, integral_mul_const, ← blurredDensity_def, integral_const_mul]

/-- Second-derivative formula for the Gaussian-blurred density $p_\sigma$. -/
theorem hasFDerivAt_gradient_blurredDensity {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (∇ (blurredDensity μ σ))
      (-(1 / σ ^ 2) •
        (blurredDensity μ σ x • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
          (1 / σ ^ 2) • ∫ y, gaussianKernel d σ (x - y) •
            (innerSL ℝ (x - y)).smulRight (x - y) ∂μ)) x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let M_op : Euc (Fin d) →L[ℝ] Euc (Fin d) :=
    ∫ y, gaussianKernel d σ (x - y) • (innerSL ℝ (x - y)).smulRight (x - y) ∂μ
  let L : Euc (Fin d) →L[ℝ] Euc (Fin d) :=
    blurredDensity μ σ x • ContinuousLinearMap.id ℝ (Euc (Fin d)) - (1 / σ ^ 2) • M_op
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
    (hasFDerivAt_integral_kernel_mul_inner (μ := μ) hσ (b i) x).smul_const (b i)
  have hfn_eq : ∀ z : Euc (Fin d), ∫ y, gaussianKernel d σ (z - y) • (z - y) ∂μ =
      (∑ i ∈ Finset.univ, fun z' ↦
        (∫ y, gaussianKernel d σ (z' - y) * ⟪b i, z' - y⟫ ∂μ) • b i) z := fun z ↦ by
    rw [Finset.sum_apply, ← b.sum_repr' (∫ y, gaussianKernel d σ (z - y) • (z - y) ∂μ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomm := (innerSL ℝ (b i)).integral_comp_comm (integrable_kernel_smul_sub (μ := μ) hσ z)
    simp only [innerSL_apply_apply, inner_smul_right] at hcomm; rw [← hcomm]
  have hM_sym : ∀ u v : Euc (Fin d), ⟪M_op u, v⟫ = ⟪u, M_op v⟫ := fun u v ↦ by
    rw [real_inner_comm v (M_op u),
      integral_operator_inner (integrable_kernel_outer_sub hσ x) v u,
      integral_operator_inner (integrable_kernel_outer_sub hσ x) u v]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_smul_right]
    rw [real_inner_comm (x - y) v, real_inner_comm (x - y) u]; ring
  have hL_sym : ∀ u v : Euc (Fin d), ⟪L u, v⟫ = ⟪u, L v⟫ := fun u v ↦ by
    simp only [L, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hM_sym u v]
  have hfderiv_eq : (∑ i ∈ Finset.univ, (innerSL ℝ (L (b i))).smulRight (b i)) = L := by
    refine ContinuousLinearMap.ext fun v ↦ ?_; rw [sum_apply]
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hL_sym _ v]
    exact b.sum_repr' (L v)
  have hG : HasFDerivAt (fun z ↦ ∫ y, gaussianKernel d σ (z - y) • (z - y) ∂μ) L x :=
    (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall hfn_eq)).congr_fderiv hfderiv_eq
  exact (hG.const_smul (-(1 / σ ^ 2))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ gradient_blurredDensity (μ := μ) hσ z)

/-- For $\sigma > 0$, the Gaussian-blurred density $p_\sigma$ is $C^2$ on $\mathbb{R}^d$. -/
theorem contDiff_blurredDensity {σ : ℝ} (hσ : 0 < σ) : ContDiff ℝ 2 (blurredDensity μ σ) := by
  have hdiff_p : Differentiable ℝ (blurredDensity μ σ) :=
    fun x ↦ (hasGradientAt_blurredDensity hσ x).differentiableAt
  have hdiff_grad : Differentiable ℝ (∇ (blurredDensity μ σ)) :=
    fun x ↦ (hasFDerivAt_gradient_blurredDensity hσ x).differentiableAt
  let M_fn : Euc (Fin d) → Euc (Fin d) →L[ℝ] Euc (Fin d) :=
    fun x ↦ ∫ y, gaussianKernel d σ (x - y) • (innerSL ℝ (x - y)).smulRight (x - y) ∂μ
  have hcont_int2 : Continuous M_fn := MeasureTheory.continuous_of_dominated
    (fun x ↦ (integrable_kernel_outer_sub hσ x).aestronglyMeasurable)
    (fun x ↦ Filter.Eventually.of_forall fun y ↦ norm_kernel_outer_le hσ (x - y))
    (integrable_const ((gaussianNormConst d σ)⁻¹ * (2 * σ ^ 2)))
    (Filter.Eventually.of_forall fun y ↦
      ((continuous_gaussianKernel d σ).comp (continuous_id.sub continuous_const)).smul
        (continuous_innerSL_smulRight.comp (continuous_id.sub continuous_const)))
  let id_fn : Euc (Fin d) → Euc (Fin d) →L[ℝ] Euc (Fin d) :=
    fun _ ↦ ContinuousLinearMap.id ℝ (Euc (Fin d))
  have hc0 := ((hdiff_p.continuous.smul (continuous_const : Continuous id_fn)).sub
    (hcont_int2.const_smul (1 / σ ^ 2))).const_smul (-(1 / σ ^ 2))
  have hfderiv_grad_eq : fderiv ℝ (∇ (blurredDensity μ σ)) =
      (-(1 / σ ^ 2) • ((blurredDensity μ σ • id_fn) - (1 / σ ^ 2) • M_fn)) :=
    funext fun x ↦ (hasFDerivAt_gradient_blurredDensity hσ x).fderiv
  have hcd1_grad : ContDiff ℝ 1 (∇ (blurredDensity μ σ)) :=
    contDiff_one_iff_fderiv.mpr ⟨hdiff_grad, hfderiv_grad_eq ▸ hc0⟩
  have hfderiv_p_eq : fderiv ℝ (blurredDensity μ σ) =
      (innerSL ℝ : Euc (Fin d) →L[ℝ] StrongDual ℝ (Euc (Fin d))) ∘ ∇ (blurredDensity μ σ) := by
    ext x v; simp [← toDual_eq_innerSL]
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_fderiv]
  exact ⟨hdiff_p, by simp, hfderiv_p_eq ▸
    (innerSL ℝ : Euc (Fin d) →L[ℝ] StrongDual ℝ (Euc (Fin d))).contDiff.comp hcd1_grad⟩

/-- For $\sigma > 0$, $x \mapsto \log p_\sigma(x)$ is $C^2$ on $\mathbb{R}^d$. -/
theorem contDiff_log_blurredDensity {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ 2 (fun x ↦ Real.log (blurredDensity μ σ x)) :=
  (contDiff_blurredDensity hσ).log fun x ↦ (blurredDensity_pos hσ x).ne'

/-- For $\sigma > 0$, the Stein score $\nabla \log p_\sigma$ is differentiable on $\mathbb{R}^d$. -/
theorem differentiable_steinScore {σ : ℝ} (hσ : 0 < σ) : Differentiable ℝ (steinScore μ σ) :=
  ((contDiff_log_blurredDensity hσ).gradient_right (m := 1) (by norm_num)).differentiable
    one_ne_zero

/-- Gradient of $\log p_\sigma$ in terms of the denoising posterior mean. -/
theorem hasGradientAt_log_blurredDensity {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z ↦ Real.log (blurredDensity μ σ z))
      (-(1 / σ ^ 2) • (x - posteriorMean μ σ x)) x := by
  have hlog := HasDerivAt.comp_hasGradientAt (g := blurredDensity μ σ)
    (Real.hasDerivAt_log (blurredDensity_pos (μ := μ) hσ x).ne')
    (hasGradientAt_blurredDensity (μ := μ) hσ x)
  have hprob : IsProbabilityMeasure (posteriorMeasure μ σ x) :=
    posteriorMeasure_isProbabilityMeasure x
  have hrew := integral_posteriorMeasure_eq (μ := μ) hσ x (fun y ↦ x - y)
  rw [integral_sub (integrable_const x) (integrable_id_posteriorMeasure hσ x),
    integral_const, probReal_univ, one_smul, ← posteriorMean_def] at hrew
  exact hasGradientAt_congr hlog (fun _ ↦ rfl) (by rw [smul_comm, ← hrew])

/-- Stein score representation $\nabla \log p_\sigma(x) =
-\frac{1}{\sigma^2}(x - \mathbb{E}\nu_{x,\sigma})$. -/
theorem steinScore_eq {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    steinScore μ σ x = -(1 / σ ^ 2) • (x - posteriorMean μ σ x) :=
  (hasGradientAt_log_blurredDensity hσ x).gradient

private lemma steinScore_eq_inv_smul_gradient {σ : ℝ} (hσ : 0 < σ) (x : Euc (Fin d)) :
    steinScore μ σ x = (blurredDensity μ σ x)⁻¹ • ∇ (blurredDensity μ σ) x := by
  have hg : HasGradientAt (blurredDensity μ σ) (∇ (blurredDensity μ σ) x) x :=
    (gradient_blurredDensity (μ := μ) hσ x).symm ▸ hasGradientAt_blurredDensity (μ := μ) hσ x
  exact (HasDerivAt.comp_hasGradientAt (g := blurredDensity μ σ)
    (Real.hasDerivAt_log (blurredDensity_pos hσ x).ne') hg).gradient

/-- Tweedie's formula: $\pi_\sigma(x) = x + \sigma^2 \nabla \log p_\sigma(x) =
\mathbb{E}\nu_{x,\sigma}$. -/
theorem tweedieScore_eq_posteriorMean {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    tweedieScore μ σ x = posteriorMean μ σ x := by
  change x + σ ^ 2 • steinScore μ σ x = _
  rw [steinScore_eq hσ x, smul_smul, show σ ^ 2 * -(1 / σ ^ 2) = -1 by field_simp [hσ.ne'],
    neg_one_smul]; abel

private lemma hasGradientAt_sq_mul_log_blurredDensity {σ : ℝ} (hσ : 0 < σ) (x : Euc (Fin d)) :
    HasGradientAt (fun z ↦ σ ^ 2 * Real.log (blurredDensity μ σ z))
      (-(x - posteriorMean μ σ x)) x :=
  hasGradientAt_congr (hasGradientAt_const_mul (σ ^ 2) (hasGradientAt_log_blurredDensity hσ x))
    (fun _ ↦ rfl)
    (by rw [smul_smul, show σ ^ 2 * -(1 / σ ^ 2) = -1 by field_simp [hσ.ne'], neg_one_smul])

/-- Exact gradient of `linkFunction` $\ell_\sigma(x) = \frac{1}{2}\|x\|^2 +
\sigma^2 \log p_\sigma(x)$: $\nabla \ell_\sigma(x) = \mathbb{E}\nu_{x,\sigma}$. -/
theorem hasGradientAt_linkFunction {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (linkFunction μ σ) (posteriorMean μ σ x) x := by
  have hnorm : HasGradientAt (fun z : Euc (Fin d) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
    simpa using TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 x
  exact hasGradientAt_congr
    (hasGradientAt_add_fn hnorm (hasGradientAt_sq_mul_log_blurredDensity (μ := μ) hσ x))
    (fun z ↦ linkFunction_def μ σ z) (by abel)

/-- Gradient formula $\nabla \ell_\sigma(x) = \mathbb{E}\nu_{x,\sigma}$. -/
theorem gradient_linkFunction_eq_posteriorMean {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (linkFunction μ σ) x = posteriorMean μ σ x :=
  (hasGradientAt_linkFunction hσ x).gradient

/-- Tweedie score equals the link-function gradient: $\pi_\sigma(x) = \nabla \ell_\sigma(x)$. -/
theorem tweedieScore_eq_gradient_linkFunction {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tweedieScore μ σ x = ∇ (linkFunction μ σ) x := by
  rw [tweedieScore_eq_posteriorMean hσ x, gradient_linkFunction_eq_posteriorMean hσ x]

/-- Gradient of the Moreau/Brenier link potential $\frac{1}{2}\|x\|^2 +
\sigma^2 \log p_\sigma(x)$ equals $\mathbb{E}\nu_{x,\sigma}$. -/
theorem hasGradientAt_half_norm_sq_add_log_blurredDensity {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + σ ^ 2 * Real.log (blurredDensity μ σ z))
      (posteriorMean μ σ x) x :=
  (hasGradientAt_linkFunction hσ x).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ (linkFunction_def μ σ z).symm)

private lemma posteriorCov_decomp {σ : ℝ} (hσ : 0 < σ) (x : Euc (Fin d)) :
    ∫ y, (innerSL ℝ (x - y)).smulRight (x - y) ∂(posteriorMeasure μ σ x) -
        (innerSL ℝ (x - posteriorMean μ σ x)).smulRight (x - posteriorMean μ σ x) =
      posteriorCov μ σ x := by
  refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℝ fun v ↦ ?_
  set ν := posteriorMeasure μ σ x; set m := posteriorMean μ σ x
  have hprob : IsProbabilityMeasure ν := posteriorMeasure_isProbabilityMeasure x
  have hint_comm : ∫ y, (innerSL ℝ (x - y)).smulRight (x - y) ∂ν =
      ∫ y, (innerSL ℝ (y - x)).smulRight (y - x) ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ outer_sub_comm x y)
  rw [sub_apply, hint_comm, inner_sub_right, inner_integral_outer_posteriorMeasure hσ x x v w,
    posteriorCov_def, inner_integral_outer_posteriorMeasure hσ x m v w]
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right]
  have h_int_ym : Integrable (fun y ↦ y - m) ν :=
    (integrable_id_posteriorMeasure hσ x).sub (integrable_const m)
  have hzero_vec : ∫ y, (y - m) ∂ν = 0 := by
    rw [integral_sub (integrable_id_posteriorMeasure hσ x) (integrable_const m),
      integral_const, probReal_univ, one_smul, ← posteriorMean_def, sub_self]
  have hint_lin : ∀ u : Euc (Fin d), Integrable (fun y ↦ ⟪y - m, u⟫) ν := fun u ↦ by
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ u).integrable_comp h_int_ym
  have hzero_lin : ∀ u : Euc (Fin d), ∫ y, ⟪y - m, u⟫ ∂ν = 0 := fun u ↦ by
    simpa [real_inner_comm, hzero_vec] using (innerSL ℝ u).integral_comp_comm h_int_ym
  set a := ⟪x - m, v⟫; set b := ⟪x - m, w⟫
  let fy : Euc (Fin d) → ℝ := fun y ↦ ⟪y - m, v⟫; let gy : Euc (Fin d) → ℝ := fun y ↦ ⟪y - m, w⟫
  have hi4 : Integrable (fun y ↦ fy y * gy y) ν :=
    ((evalInnerCLM v w).integrable_comp
      (integrable_outer_sub_posteriorMeasure (μ := μ) hσ x m)).congr
      (Filter.Eventually.of_forall fun y ↦ by
        simp only [fy, gy, evalInnerCLM, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          inner_smul_right, real_inner_comm v]; ring)
  have hexp : (fun y : Euc (Fin d) ↦ ⟪y - x, v⟫ * ⟪y - x, w⟫) =
      fun y ↦ ((a * b - a * gy y) - b * fy y) + fy y * gy y := by
    ext y; simp only [a, b, fy, gy]; rw [show y - x = (y - m) - (x - m) by abel,
      inner_sub_left (y - m) (x - m) v, inner_sub_left (y - m) (x - m) w]; ring
  have hi12 : Integrable (fun y ↦ a * b - a * gy y) ν :=
    ((integrable_const _).sub ((hint_lin w).const_mul _)).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hi123 : Integrable (fun y ↦ (a * b - a * gy y) - b * fy y) ν :=
    (hi12.sub ((hint_lin v).const_mul _)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hexp, integral_add hi123 hi4, integral_sub hi12 ((hint_lin v).const_mul _),
    integral_sub (integrable_const _) ((hint_lin w).const_mul _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul, integral_const_mul, hzero_lin w, hzero_lin v]
  simp only [a, b]; rw [real_inner_comm v (x - m)]; ring

/-- Second-derivative formula $\nabla^2 \log p_\sigma(x) = -\frac{1}{\sigma^2} I +
\frac{1}{\sigma^4}\mathrm{Cov}(\nu_{x,\sigma})$. -/
theorem hasFDerivAt_steinScore {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (steinScore μ σ)
      (-(1 / σ ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        (1 / σ ^ 4) • posteriorCov μ σ x) x := by
  set p := blurredDensity μ σ; set dm := x - posteriorMean μ σ x
  have hp_pos : 0 < p x := blurredDensity_pos hσ x
  have hp_grad : HasGradientAt p (∇ p x) x :=
    (gradient_blurredDensity (μ := μ) hσ x).symm ▸ hasGradientAt_blurredDensity (μ := μ) hσ x
  have hp_fderiv : HasFDerivAt p (innerSL ℝ (∇ p x)) x := by
    rw [← toDual_eq_innerSL]; exact hp_grad.hasFDerivAt
  have hinv_fderiv : HasFDerivAt (fun z ↦ (p z)⁻¹) (-((p x) ^ 2)⁻¹ • innerSL ℝ (∇ p x)) x :=
    ((hasDerivAt_inv hp_pos.ne').comp_hasFDerivAt x hp_fderiv).congr_fderiv (by ext v; simp)
  refine ((hinv_fderiv.smul
    (hasFDerivAt_gradient_blurredDensity (μ := μ) hσ x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦
      steinScore_eq_inv_smul_gradient (μ := μ) hσ z)).congr_fderiv ?_
  have hrew := integral_posteriorMeasure_eq (μ := μ) hσ x
    (fun y ↦ (innerSL ℝ (x - y)).smulRight (x - y))
  have hgrad_p : ∇ p x = (-(p x / σ ^ 2)) • dm := by
    have hr : (p x)⁻¹ • ∇ p x = -(1 / σ ^ 2) • dm := by
      rw [← steinScore_eq_inv_smul_gradient hσ x, steinScore_eq hσ x]
    rw [← one_smul ℝ (∇ p x), ← mul_inv_cancel₀ hp_pos.ne', mul_smul, hr, smul_smul]; congr 1; ring
  have hterm2 : (-((p x) ^ 2)⁻¹ • innerSL ℝ (∇ p x)).smulRight (∇ p x) =
      -(1 / σ ^ 4) • (innerSL ℝ dm).smulRight dm := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [hgrad_p, inner_smul_left, RCLike.conj_to_real, smul_smul, smul_smul]
    congr 1; field_simp [hp_pos.ne', hσ.ne']
  have hterm1 : (p x)⁻¹ • (-(1 / σ ^ 2) • (p x • ContinuousLinearMap.id ℝ (Euc (Fin d)) -
        (1 / σ ^ 2) • ∫ y, gaussianKernel d σ (x - y) •
          (innerSL ℝ (x - y)).smulRight (x - y) ∂μ)) =
      -(1 / σ ^ 2) • ContinuousLinearMap.id ℝ (Euc (Fin d)) +
        (1 / σ ^ 4) • ∫ y, (innerSL ℝ (x - y)).smulRight (x - y) ∂(posteriorMeasure μ σ x) := by
    rw [smul_comm (p x)⁻¹, smul_sub, smul_smul, inv_mul_cancel₀ hp_pos.ne', one_smul,
      smul_comm (p x)⁻¹, ← hrew, smul_sub, smul_smul,
      show -(1 / σ ^ 2) * (1 / σ ^ 2) = -(1 / σ ^ 4) by ring]
    exact ContinuousLinearMap.ext fun v ↦ by simp only [sub_apply, add_apply, smul_apply]; module
  rw [hterm1, hterm2, ← posteriorCov_decomp hσ x]
  exact ContinuousLinearMap.ext fun v ↦ by simp only [sub_apply, add_apply, smul_apply]; module

/-- Posterior covariance formula $P_\sigma(x) = \frac{1}{\sigma^2}\mathrm{Cov}(\nu_{x,\sigma})$. -/
theorem scoreProjector_eq_inv_sq_posteriorCov {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    scoreProjector μ σ x = (1 / σ ^ 2) • posteriorCov μ σ x := by
  change ContinuousLinearMap.id ℝ (Euc (Fin d)) + σ ^ 2 • fderiv ℝ (steinScore μ σ) x = _
  rw [(hasFDerivAt_steinScore hσ x).fderiv, smul_add, smul_smul, smul_smul,
    show σ ^ 2 * -(1 / σ ^ 2) = -1 by field_simp [hσ.ne'],
    show σ ^ 2 * (1 / σ ^ 4) = 1 / σ ^ 2 by field_simp [hσ.ne'], neg_one_smul]; abel

/-- The Fréchet derivative of the Tweedie score $\pi_\sigma$ at $x$ is $P_\sigma(x)$. -/
theorem hasFDerivAt_tweedieScore {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (tweedieScore μ σ) (scoreProjector μ σ x) x := by
  have h := (hasFDerivAt_id x).add ((hasFDerivAt_steinScore (μ := μ) hσ x).const_smul (σ ^ 2))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  rw [scoreProjector_eq_inv_sq_posteriorCov hσ x, smul_add, smul_smul, smul_smul,
    show σ ^ 2 * -(1 / σ ^ 2) = -1 by field_simp [hσ.ne'],
    show σ ^ 2 * (1 / σ ^ 4) = 1 / σ ^ 2 by field_simp [hσ.ne'], neg_one_smul]; abel

/-- Pointwise Jacobian identity $\pi_\sigma'(x) = P_\sigma(x)$. -/
theorem fderiv_tweedieScore_eq_scoreProjector {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (tweedieScore μ σ) x = scoreProjector μ σ x :=
  (hasFDerivAt_tweedieScore hσ x).fderiv

/-- Hessian of $\frac{1}{2}\|x\|^2 + \sigma^2 \log p_\sigma(x)$ equals $P_\sigma(x)$. -/
theorem hasFDerivAt_gradient_half_norm_sq_add_log_blurredDensity {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt
      (∇ (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + σ ^ 2 * Real.log (blurredDensity μ σ z)))
      (scoreProjector μ σ x) x := by
  have heq : ∇ (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + σ ^ 2 * Real.log (blurredDensity μ σ z)) =
      tweedieScore μ σ := funext fun z ↦ by
    rw [(hasGradientAt_half_norm_sq_add_log_blurredDensity hσ z).gradient,
      tweedieScore_eq_posteriorMean hσ z]
  rw [heq]; exact hasFDerivAt_tweedieScore hσ x

/-- Fréchet derivative of $\nabla \ell_\sigma$ at $x$ equals $P_\sigma(x)$. -/
theorem hasFDerivAt_gradient_linkFunction {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (∇ (linkFunction μ σ)) (scoreProjector μ σ x) x := by
  have heq : ∇ (linkFunction μ σ) = tweedieScore μ σ :=
    funext fun z ↦ (tweedieScore_eq_gradient_linkFunction (μ := μ) hσ z).symm
  rw [heq]; exact hasFDerivAt_tweedieScore hσ x

/-- Pointwise Hessian identity $\nabla^2 \ell_\sigma(x) = P_\sigma(x)$. -/
theorem fderiv_gradient_linkFunction_eq_scoreProjector {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (∇ (linkFunction μ σ)) x = scoreProjector μ σ x :=
  (hasFDerivAt_gradient_linkFunction hσ x).fderiv

/-- Posterior covariance representation of the link-function Hessian:
$\nabla^2 \ell_\sigma(x) = \frac{1}{\sigma^2}\mathrm{Cov}(\nu_{x,\sigma})$. -/
theorem fderiv_gradient_linkFunction_eq_inv_sq_posteriorCov {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (∇ (linkFunction μ σ)) x = (1 / σ ^ 2) • posteriorCov μ σ x := by
  rw [fderiv_gradient_linkFunction_eq_scoreProjector hσ x,
    scoreProjector_eq_inv_sq_posteriorCov hσ x]

/-- Stein score and link-function representation identities (Section 2.2
`eq:approximateScoreProjection`, Appendix C Lemma 14):
$x + \sigma^2 \nabla \log p_\sigma(x) = \nabla \ell_\sigma(x) = \mathbb{E}\nu_{x,\sigma}$ and
$I + \sigma^2 \nabla^2 \log p_\sigma(x) = \nabla^2 \ell_\sigma(x) =
\frac{1}{\sigma^2}\mathrm{Cov}(\nu_{x,\sigma})$. -/
theorem approximateScoreProjection_repr {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    x + σ ^ 2 • steinScore μ σ x = ∇ (linkFunction μ σ) x ∧
      ∇ (linkFunction μ σ) x = posteriorMean μ σ x ∧
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
          σ ^ 2 • fderiv ℝ (steinScore μ σ) x =
        fderiv ℝ (∇ (linkFunction μ σ)) x ∧
      fderiv ℝ (∇ (linkFunction μ σ)) x = (1 / σ ^ 2) • posteriorCov μ σ x :=
  ⟨(tweedieScore_def μ σ x).symm.trans (tweedieScore_eq_gradient_linkFunction hσ x),
    gradient_linkFunction_eq_posteriorMean hσ x,
    (scoreProjector_def μ σ x).symm.trans
      (fderiv_gradient_linkFunction_eq_scoreProjector hσ x).symm,
    fderiv_gradient_linkFunction_eq_inv_sq_posteriorCov hσ x⟩

private lemma inner_posteriorCov_apply {σ : ℝ} (hσ : 0 < σ) (x v w : Euc (Fin d)) :
    ⟪v, posteriorCov μ σ x w⟫ = ∫ y, ⟪y - posteriorMean μ σ x, v⟫ * ⟪y - posteriorMean μ σ x, w⟫
      ∂(posteriorMeasure μ σ x) := by
  rw [posteriorCov_def]; exact inner_integral_outer_posteriorMeasure hσ x _ v w

/-- The posterior covariance operator $\mathrm{Cov}(\nu_{x,\sigma})$ is symmetric. -/
theorem posteriorCov_isSymmetric {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    (posteriorCov μ σ x :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric := fun v w ↦ by
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm, inner_posteriorCov_apply hσ x w v, inner_posteriorCov_apply hσ x v w]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- The posterior covariance operator $\mathrm{Cov}(\nu_{x,\sigma})$ is self-adjoint. -/
@[simp] theorem posteriorCov_adjoint {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    (posteriorCov μ σ x).adjoint = posteriorCov μ σ x :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (posteriorCov_isSymmetric hσ x))

/-- The score projector $P_\sigma(x)$ is symmetric. -/
theorem scoreProjector_isSymmetric {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    (scoreProjector μ σ x :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric := fun v w ↦ by
  simp only [ContinuousLinearMap.coe_coe]
  have hsym : ⟪posteriorCov μ σ x v, w⟫ = ⟪v, posteriorCov μ σ x w⟫ :=
    posteriorCov_isSymmetric hσ x v w
  rw [scoreProjector_eq_inv_sq_posteriorCov hσ x, smul_apply, smul_apply,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, hsym]

/-- The score projector $P_\sigma(x)$ is self-adjoint. -/
@[simp] theorem scoreProjector_adjoint {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    (scoreProjector μ σ x).adjoint = scoreProjector μ σ x :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (scoreProjector_isSymmetric hσ x))

/-- The score projector $P_\sigma(x)$ is positive semidefinite. -/
theorem scoreProjector_inner_nonneg {σ : ℝ} (hσ : 0 < σ) (x v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪v, scoreProjector μ σ x v⟫ := by
  rw [scoreProjector_eq_inv_sq_posteriorCov hσ x, smul_apply, inner_smul_right,
    inner_posteriorCov_apply hσ x v v]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ mul_self_nonneg _)

end SteinTweedie

/-! ### 4. Conditional Score-Matching Loss and Unique Minimizer (Appendix D) -/

section ScoreMatching
variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]

private lemma integrable_gaussianKernel_volume {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun u : Euc (Fin d) ↦ gaussianKernel d σ u) volume := by
  set c : ℝ := 1 / (2 * σ ^ 2)
  have hc : 0 < c := by positivity
  refine (((TauCeti.integrable_exp_neg_mul_norm volume hc).const_mul
    (Real.exp c)).const_mul (gaussianNormConst d σ)⁻¹).mono'
    (continuous_gaussianKernel d σ).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (gaussianKernel_nonneg σ u), gaussianKernel_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (gaussianNormConst_pos d hσ.ne').le)
  rw [← Real.exp_add, Real.exp_le_exp,
    show -‖u‖ ^ 2 / (2 * σ ^ 2) = -(c * ‖u‖ ^ 2) by simp [c]; ring]
  nlinarith [mul_nonneg hc.le (sq_nonneg (‖u‖ - 1 / 2))]

private lemma integrable_norm_sq_mul_gaussianKernel_volume {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun u : Euc (Fin d) ↦ ‖u‖ ^ 2 * gaussianKernel d σ u) volume := by
  set τ : ℝ := Real.sqrt 2 * σ; have hτ : 0 < τ := by positivity
  have h2sq : 2 * τ ^ 2 = 4 * σ ^ 2 := by
    simp only [τ]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  set C : ℝ := 4 * σ ^ 2 * (gaussianNormConst d τ / gaussianNormConst d σ)
  refine ((integrable_gaussianKernel_volume (d := d) hτ).const_mul C).mono'
    ((continuous_norm.pow 2).mul (continuous_gaussianKernel d σ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianKernel_nonneg σ u))]
  set Eτ := Real.exp (-‖u‖ ^ 2 / (2 * τ ^ 2))
  have hsplit : Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) = Eτ * Eτ := by
    rw [← Real.exp_add]; congr 1; rw [h2sq]; ring
  have hbd : ‖u‖ ^ 2 * Eτ ≤ 4 * σ ^ 2 := by simpa [Eτ, h2sq] using norm_sq_mul_exp_neg_le_gen hτ u
  have hZτ : 0 < gaussianNormConst d τ := gaussianNormConst_pos d hτ.ne'
  rw [gaussianKernel_def, hsplit]
  calc ‖u‖ ^ 2 * ((gaussianNormConst d σ)⁻¹ * (Eτ * Eτ))
      = (gaussianNormConst d σ)⁻¹ * (‖u‖ ^ 2 * Eτ) * Eτ := by ring
    _ ≤ (gaussianNormConst d σ)⁻¹ * (4 * σ ^ 2) * Eτ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (gaussianNormConst_pos d hσ.ne').le))
          (Real.exp_nonneg _)
    _ = C * gaussianKernel d τ u := by simp only [C, Eτ, gaussianKernel_def]; field_simp [hZτ.ne']

private lemma integrable_prod_norm_sub_sq_mul_gaussianKernel {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun p : Euc (Fin d) × Euc (Fin d) ↦
      ‖p.2 - p.1‖ ^ 2 * gaussianKernel d σ (p.2 - p.1)) (μ.prod volume) := by
  have hcont : Continuous (fun p : Euc (Fin d) × Euc (Fin d) ↦
      ‖p.2 - p.1‖ ^ 2 * gaussianKernel d σ (p.2 - p.1)) :=
    ((continuous_snd.sub continuous_fst).norm.pow 2).mul
      ((continuous_gaussianKernel d σ).comp (continuous_snd.sub continuous_fst))
  rw [MeasureTheory.integrable_prod_iff hcont.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun x₀ ↦
      (integrable_norm_sq_mul_gaussianKernel_volume hσ).comp_sub_right x₀, ?_⟩
  have hconst : (fun x₀ : Euc (Fin d) ↦
      ∫ x, ‖(fun p : Euc (Fin d) × Euc (Fin d) ↦
        ‖p.2 - p.1‖ ^ 2 * gaussianKernel d σ (p.2 - p.1)) (x₀, x)‖) =
      fun _ ↦ ∫ u : Euc (Fin d), ‖‖u‖ ^ 2 * gaussianKernel d σ u‖ := by
    ext x₀
    exact MeasureTheory.integral_sub_right_eq_self
      (fun u : Euc (Fin d) ↦ ‖‖u‖ ^ 2 * gaussianKernel d σ u‖) x₀
  rw [hconst]
  exact integrable_const _

private lemma integrable_prod_sq_norm {σ : ℝ} {v : Euc (Fin d) → Euc (Fin d)}
    (hv_m : AEStronglyMeasurable v volume)
    (hv_i : Integrable (fun x ↦ ‖v x‖ ^ 2 * blurredDensity μ σ x) volume) :
    Integrable (fun p : Euc (Fin d) × Euc (Fin d) ↦
      σ ^ 2 * ‖v p.2‖ ^ 2 * gaussianKernel d σ (p.2 - p.1)) (μ.prod volume) := by
  let g : Euc (Fin d) → ℝ := fun x ↦ σ ^ 2 * ‖v x‖ ^ 2
  have hg_m : AEStronglyMeasurable g volume :=
    (aestronglyMeasurable_const.mul (hv_m.norm.pow 2)).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hm : AEStronglyMeasurable (fun p : Euc (Fin d) × Euc (Fin d) ↦
      g p.2 * gaussianKernel d σ (p.2 - p.1)) (μ.prod volume) :=
    (hg_m.comp_snd).mul (((continuous_gaussianKernel d σ).comp
      (continuous_snd.sub continuous_fst)).aestronglyMeasurable)
  rw [MeasureTheory.integrable_prod_iff' hm]
  refine ⟨Filter.Eventually.of_forall fun x ↦
    (integrable_gaussianKernel_sub (μ := μ) (σ := σ) x).const_mul (g x), ?_⟩
  have hnorm_eq : (fun x ↦ ∫ x₀, ‖g x * gaussianKernel d σ (x - x₀)‖ ∂μ) =
      fun x ↦ σ ^ 2 * (‖v x‖ ^ 2 * blurredDensity μ σ x) := by
    ext x; dsimp only [g]
    simp_rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg σ) (sq_nonneg _))
      (gaussianKernel_nonneg σ (x - _)))]
    rw [integral_const_mul, ← blurredDensity_def]; ring
  rw [hnorm_eq]; exact hv_i.const_mul (σ ^ 2)

/-- For every Borel probability measure $\mu$ and $\sigma > 0$,
$\|\nabla \log p_\sigma(x)\|^2 p_\sigma(x)$ is Lebesgue-integrable on $\mathbb{R}^d$. -/
theorem integrable_norm_steinScore_sq_mul_blurredDensity {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun x ↦ ‖steinScore μ σ x‖ ^ 2 * blurredDensity μ σ x) volume := by
  refine (((integrable_prod_norm_sub_sq_mul_gaussianKernel (μ := μ) hσ).integral_prod_right
    ).const_mul (1 / σ ^ 4)).mono' (((differentiable_steinScore hσ).continuous.norm.pow 2 |>.mul
      (contDiff_blurredDensity hσ).continuous).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hp_pos : 0 < blurredDensity μ σ x := blurredDensity_pos hσ x
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hp_pos.le)]
  set ν := posteriorMeasure μ σ x; let r : Euc (Fin d) → ℝ := fun x₀ ↦ ‖x - x₀‖
  have hprob : IsProbabilityMeasure ν := posteriorMeasure_isProbabilityMeasure x
  have hpost_sub : x - posteriorMean μ σ x = ∫ x₀, (x - x₀) ∂ν := by
    rw [integral_sub (integrable_const x) (integrable_id_posteriorMeasure hσ x),
      integral_const, probReal_univ, one_smul, ← posteriorMean_def]
  have hint_r : Integrable r ν := integrable_posteriorMeasure_of_kernel_bound hσ x (by fun_prop)
    (C := (gaussianNormConst d σ)⁻¹ * (1 + 2 * σ ^ 2)) fun x₀ ↦ by
      rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (gaussianKernel_nonneg σ (x - x₀))
        (norm_nonneg _)), mul_comm]; exact norm_mul_gaussianKernel_le hσ (x - x₀)
  have hint_sq : Integrable (fun x₀ ↦ r x₀ ^ 2) ν := by
    simpa [r, norm_sub_rev] using integrable_norm_sub_sq_posteriorMeasure (μ := μ) hσ x x
  set mr : ℝ := ∫ x₀, r x₀ ∂ν
  have hjensen : mr ^ 2 ≤ ∫ x₀, r x₀ ^ 2 ∂ν := by
    have hnonneg : 0 ≤ ∫ x₀, (r x₀ - mr) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
    have hi_sub : Integrable (fun x₀ ↦ r x₀ ^ 2 - 2 * mr * r x₀) ν :=
      (hint_sq.sub (hint_r.const_mul _)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hsplit : ∫ x₀, (r x₀ - mr) ^ 2 ∂ν = (∫ x₀, r x₀ ^ 2 ∂ν) - 2 * mr * mr + mr ^ 2 := by
      rw [show (fun x₀ ↦ (r x₀ - mr) ^ 2) = fun x₀ ↦ (r x₀ ^ 2 - 2 * mr * r x₀) + mr ^ 2 by
          ext x₀; ring,
        integral_add hi_sub (integrable_const _), integral_sub hint_sq (hint_r.const_mul _),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    nlinarith [hsplit]
  have hnorm_mean : ‖x - posteriorMean μ σ x‖ ^ 2 ≤ ∫ x₀, r x₀ ^ 2 ∂ν :=
    (pow_le_pow_left₀ (norm_nonneg _)
      (hpost_sub ▸ norm_integral_le_integral_norm _) 2).trans hjensen
  have hrew := integral_posteriorMeasure_eq (μ := μ) hσ x (fun x₀ ↦ r x₀ ^ 2)
  simp only [smul_eq_mul] at hrew
  rw [steinScore_eq hσ x, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / σ ^ 2), mul_pow,
    show (1 / σ ^ 2) ^ 2 = 1 / σ ^ 4 by ring]
  calc (1 / σ ^ 4) * ‖x - posteriorMean μ σ x‖ ^ 2 * blurredDensity μ σ x
      ≤ (1 / σ ^ 4) * (∫ x₀, r x₀ ^ 2 ∂ν) * blurredDensity μ σ x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_mean (by positivity)) hp_pos.le
    _ = (1 / σ ^ 4) * ∫ x₀, ‖x - x₀‖ ^ 2 * gaussianKernel d σ (x - x₀) ∂μ := by
        rw [hrew]; simp_rw [r, mul_comm (gaussianKernel d σ (x - _))]; field_simp [hp_pos.ne']

/-- The marginal score-matching loss $L_{\mathrm{SM},\sigma}(\hat{s})$ is always nonnegative. -/
theorem smLossScale_nonneg {σ : ℝ} (hσ : 0 < σ)
    (sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : 0 ≤ smLossScale μ σ sHat :=
  integral_nonneg fun x ↦
    mul_nonneg (mul_nonneg (sq_nonneg σ) (sq_nonneg _)) (blurredDensity_pos hσ x).le

private lemma integrable_diff_sq_mul_blurredDensity {σ : ℝ} (hσ : 0 < σ)
    {sHat : Euc (Fin d) → Euc (Fin d)} (hs_meas : AEStronglyMeasurable sHat volume)
    (hs_int : Integrable (fun x ↦ ‖sHat x‖ ^ 2 * blurredDensity μ σ x) volume) :
    Integrable (fun x ↦ ‖sHat x - steinScore μ σ x‖ ^ 2 * blurredDensity μ σ x) volume := by
  have hs₀_cont : Continuous (steinScore μ σ) := (differentiable_steinScore hσ).continuous
  have hs₀_int := integrable_norm_steinScore_sq_mul_blurredDensity (μ := μ) hσ
  have hd_m : AEStronglyMeasurable (fun x ↦ sHat x - steinScore μ σ x) volume :=
    hs_meas.sub hs₀_cont.aestronglyMeasurable
  refine ((hs_int.const_mul 2).add (hs₀_int.const_mul 2)).mono'
    ((hd_m.norm.pow 2).mul (contDiff_blurredDensity hσ).continuous.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply]; have hp : 0 ≤ blurredDensity μ σ x := (blurredDensity_pos hσ x).le
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hp)]
  calc ‖sHat x - steinScore μ σ x‖ ^ 2 * blurredDensity μ σ x
      ≤ (2 * ‖sHat x‖ ^ 2 + 2 * ‖steinScore μ σ x‖ ^ 2) * blurredDensity μ σ x :=
        mul_le_mul_of_nonneg_right (norm_sub_sq_le_two _ _) hp
    _ = 2 * (‖sHat x‖ ^ 2 * blurredDensity μ σ x) +
          2 * (‖steinScore μ σ x‖ ^ 2 * blurredDensity μ σ x) := by ring

/-- Fixed-scale conditional score-matching identity:
$L_{\mathrm{CSM},\sigma}(\hat{s}) = L_{\mathrm{SM},\sigma}(\hat{s}) +
L_{\mathrm{CSM},\sigma}(\nabla \log p_\sigma)$. -/
theorem csmLossScale_eq_smLossScale_add {σ : ℝ} (hσ : 0 < σ)
    {sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs_meas : AEStronglyMeasurable sHat volume)
    (hs_int : Integrable (fun x ↦ ‖sHat x‖ ^ 2 * blurredDensity μ σ x) volume) :
    csmLossScale μ σ sHat = smLossScale μ σ sHat + csmLossScale μ σ (steinScore μ σ) := by
  let s₀ : Euc (Fin d) → Euc (Fin d) := steinScore μ σ
  have hs₀_cont : Continuous s₀ := (differentiable_steinScore hσ).continuous
  have hs₀_int : Integrable (fun x ↦ ‖s₀ x‖ ^ 2 * blurredDensity μ σ x) volume :=
    integrable_norm_steinScore_sq_mul_blurredDensity hσ
  have hv_int_fn : ∀ x, Integrable
      (fun x₀ ↦ gaussianKernel d σ (x - x₀) • (s₀ x + (1 / σ ^ 2) • (x - x₀))) μ := fun x ↦
    (((integrable_gaussianKernel_sub x).smul_const (s₀ x)).add
      (((integrable_kernel_smul_sub hσ x).smul (1 / σ ^ 2)).congr
        (Filter.Eventually.of_forall fun x₀ ↦ smul_comm _ _ _))).congr
      (Filter.Eventually.of_forall fun x₀ ↦ (smul_add _ _ _).symm)
  have hs₀_orth : ∀ x,
      ∫ x₀, gaussianKernel d σ (x - x₀) • (s₀ x + (1 / σ ^ 2) • (x - x₀)) ∂μ = 0 := fun x ↦ by
    have h1 : Integrable (fun x₀ ↦ gaussianKernel d σ (x - x₀) • s₀ x) μ :=
      (integrable_gaussianKernel_sub x).smul_const _
    have h2 : Integrable (fun x₀ ↦ gaussianKernel d σ (x - x₀) • ((1 / σ ^ 2) • (x - x₀))) μ :=
      ((integrable_kernel_smul_sub hσ x).smul (1 / σ ^ 2)).congr
        (Filter.Eventually.of_forall fun x₀ ↦ smul_comm _ _ _)
    simp_rw [smul_add]
    rw [integral_add h1 h2, real_integral_smul_const (integrable_gaussianKernel_sub x),
      ← blurredDensity_def]
    simp_rw [smul_comm (gaussianKernel d σ _) (1 / σ ^ 2)]
    rw [MeasureTheory.integral_smul, show s₀ x = (blurredDensity μ σ x)⁻¹ • ∇ (blurredDensity μ σ) x
        from steinScore_eq_inv_smul_gradient hσ x,
      gradient_blurredDensity hσ x, smul_smul, mul_inv_cancel₀ (blurredDensity_pos hσ x).ne',
      one_smul]; module
  let A : Euc (Fin d) → Euc (Fin d) := fun x ↦ sHat x - s₀ x
  let B : Euc (Fin d) × Euc (Fin d) → Euc (Fin d) := fun p ↦ s₀ p.2 + (1 / σ ^ 2) • (p.2 - p.1)
  let K : Euc (Fin d) × Euc (Fin d) → ℝ := fun p ↦ gaussianKernel d σ (p.2 - p.1)
  let f1 : Euc (Fin d) × Euc (Fin d) → ℝ := fun p ↦ σ ^ 2 * ‖A p.2‖ ^ 2 * K p
  let f2 : Euc (Fin d) × Euc (Fin d) → ℝ := fun p ↦ σ ^ 2 * ‖B p‖ ^ 2 * K p
  let fc : Euc (Fin d) × Euc (Fin d) → ℝ := fun p ↦ 2 * σ ^ 2 * ⟪A p.2, B p⟫ * K p
  have hA_meas : AEStronglyMeasurable A volume := hs_meas.sub hs₀_cont.aestronglyMeasurable
  have hf1_int : Integrable f1 (μ.prod volume) :=
    integrable_prod_sq_norm hA_meas (integrable_diff_sq_mul_blurredDensity hσ hs_meas hs_int)
  have hs₀_prod : Integrable (fun p : Euc (Fin d) × Euc (Fin d) ↦ σ ^ 2 * ‖s₀ p.2‖ ^ 2 * K p)
      (μ.prod volume) := integrable_prod_sq_norm hs₀_cont.aestronglyMeasurable hs₀_int
  have hK_cont : Continuous K :=
    (continuous_gaussianKernel d σ).comp (continuous_snd.sub continuous_fst)
  have hB_cont : Continuous B :=
    (hs₀_cont.comp continuous_snd).add ((continuous_snd.sub continuous_fst).const_smul (1 / σ ^ 2))
  have hf2_int : Integrable f2 (μ.prod volume) := by
    have hσ2 : σ ^ 2 * (1 / σ ^ 2) ^ 2 = 1 / σ ^ 2 := by field_simp [hσ.ne']
    refine ((hs₀_prod.const_mul 2).add
        ((integrable_prod_norm_sub_sq_mul_gaussianKernel (μ := μ) hσ).const_mul (2 / σ ^ 2))).mono'
      (((continuous_const.mul (hB_cont.norm.pow 2)).mul hK_cont).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Pi.add_apply]; have hK0 : 0 ≤ K p := gaussianKernel_nonneg σ (p.2 - p.1)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg σ) (sq_nonneg _)) hK0)]
    have hsq : ‖B p‖ ^ 2 ≤ 2 * ‖s₀ p.2‖ ^ 2 + 2 * ((1 / σ ^ 2) * ‖p.2 - p.1‖) ^ 2 := by
      have h := norm_add_sq_le_two (s₀ p.2) ((1 / σ ^ 2) • (p.2 - p.1))
      rwa [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / σ ^ 2)] at h
    calc σ ^ 2 * ‖B p‖ ^ 2 * K p
        ≤ σ ^ 2 * (2 * ‖s₀ p.2‖ ^ 2 + 2 * ((1 / σ ^ 2) * ‖p.2 - p.1‖) ^ 2) * K p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (sq_nonneg σ)) hK0
      _ = 2 * (σ ^ 2 * ‖s₀ p.2‖ ^ 2 * K p) + 2 / σ ^ 2 * (‖p.2 - p.1‖ ^ 2 * K p) := by
          linear_combination 2 * ‖p.2 - p.1‖ ^ 2 * K p * hσ2
  have hfc_int : Integrable fc (μ.prod volume) := by
    refine (hf1_int.add hf2_int).mono'
      ((aestronglyMeasurable_const.mul ((hA_meas.comp_snd).inner hB_cont.aestronglyMeasurable)).mul
        hK_cont.aestronglyMeasurable) (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Pi.add_apply]; have hK0 : 0 ≤ K p := gaussianKernel_nonneg σ (p.2 - p.1)
    have hcs := abs_real_inner_le_norm (A p.2) (B p)
    have h2ab : 2 * |⟪A p.2, B p⟫| ≤ ‖A p.2‖ ^ 2 + ‖B p‖ ^ 2 := by
      nlinarith [sq_nonneg (‖A p.2‖ - ‖B p‖)]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg σ), abs_of_nonneg hK0]
    nlinarith [mul_nonneg (sq_nonneg σ) hK0]
  have hf12_int : Integrable (fun p ↦ f1 p + f2 p) (μ.prod volume) :=
    (hf1_int.add hf2_int).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hpw : ∀ x₀ x : Euc (Fin d),
      σ ^ 2 * ‖sHat x + (1 / σ ^ 2) • (x - x₀)‖ ^ 2 * gaussianKernel d σ (x - x₀) =
        (f1 (x₀, x) + f2 (x₀, x)) + fc (x₀, x) := fun x₀ x ↦ by
    simp only [f1, f2, fc, A, B, K]
    rw [show sHat x + (1 / σ ^ 2) • (x - x₀) =
      (sHat x - s₀ x) + (s₀ x + (1 / σ ^ 2) • (x - x₀)) by abel, norm_add_sq_real]; ring
  change ∫ x₀, (∫ x, σ ^ 2 * ‖sHat x + (1 / σ ^ 2) • (x - x₀)‖ ^ 2 *
      gaussianKernel d σ (x - x₀)) ∂μ = _
  simp_rw [hpw]
  rw [MeasureTheory.integral_integral_add hf12_int hfc_int,
    MeasureTheory.integral_integral_add hf1_int hf2_int]
  have hterm1 : (∫ x₀, (∫ x, f1 (x₀, x)) ∂μ) = smLossScale μ σ sHat := by
    rw [MeasureTheory.integral_integral_swap hf1_int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only [f1, K]; rw [integral_const_mul, ← blurredDensity_def])
  have hcross : (∫ x₀, (∫ x, fc (x₀, x)) ∂μ) = 0 := by
    rw [MeasureTheory.integral_integral_swap hfc_int]
    have hx0 : ∀ x : Euc (Fin d), ∫ x₀, fc (x₀, x) ∂μ = 0 := fun x ↦ by
      have hfn : (fun x₀ ↦ fc (x₀, x)) = fun x₀ ↦ 2 * σ ^ 2 *
          (innerSL ℝ (A x)) (gaussianKernel d σ (x - x₀) • (s₀ x + (1 / σ ^ 2) • (x - x₀))) := by
        ext x₀; simp only [fc, B, K, innerSL_apply_apply, inner_smul_right]; ring
      rw [hfn, integral_const_mul, (innerSL ℝ (A x)).integral_comp_comm (hv_int_fn x),
        hs₀_orth x, map_zero, mul_zero]
    simp_rw [hx0]; exact integral_zero _ _
  rw [hterm1, hcross, add_zero]; rfl

/-- At noise scale $\sigma > 0$, $\nabla \log p_\sigma$ minimizes $L_{\mathrm{CSM},\sigma}$. -/
theorem csmLossScale_ge_steinScore {σ : ℝ} (hσ : 0 < σ)
    {sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs_meas : AEStronglyMeasurable sHat volume)
    (hs_int : Integrable (fun x ↦ ‖sHat x‖ ^ 2 * blurredDensity μ σ x) volume) :
    csmLossScale μ σ (steinScore μ σ) ≤ csmLossScale μ σ sHat := by
  rw [csmLossScale_eq_smLossScale_add hσ hs_meas hs_int]
  linarith [smLossScale_nonneg (μ := μ) hσ sHat]

/-- Among continuous square-$p_\sigma$-integrable score fields, $\nabla \log p_\sigma$ is the
unique global minimizer of $L_{\mathrm{CSM},\sigma}$. -/
theorem csmLossScale_minimizer_iff {σ : ℝ} (hσ : 0 < σ)
    {sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hs_cont : Continuous sHat)
    (hs_int : Integrable (fun x ↦ ‖sHat x‖ ^ 2 * blurredDensity μ σ x) volume) :
    csmLossScale μ σ sHat = csmLossScale μ σ (steinScore μ σ) ↔ sHat = steinScore μ σ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hdecomp := csmLossScale_eq_smLossScale_add hσ hs_cont.aestronglyMeasurable hs_int
  have hsm_zero : smLossScale μ σ sHat = 0 := by linarith
  let g : Euc (Fin d) → ℝ := fun x ↦ σ ^ 2 * ‖sHat x - steinScore μ σ x‖ ^ 2 * blurredDensity μ σ x
  have hg_nonneg : 0 ≤ g := fun x ↦
    mul_nonneg (mul_nonneg (sq_nonneg σ) (sq_nonneg _)) (blurredDensity_pos hσ x).le
  have hg_cont : Continuous g :=
    (continuous_const.mul ((hs_cont.sub (differentiable_steinScore hσ).continuous).norm.pow 2)).mul
      (contDiff_blurredDensity hσ).continuous
  have hg_int : Integrable g volume :=
    ((integrable_diff_sq_mul_blurredDensity hσ hs_cont.aestronglyMeasurable hs_int).const_mul
      (σ ^ 2)).congr (Filter.Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)
  have hg_eq : g = 0 := (hg_cont.ae_eq_iff_eq volume continuous_zero).mp
    ((MeasureTheory.integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hsm_zero)
  ext x i; have hx0 : g x = 0 := congrFun hg_eq x
  simp only [g, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero] at hx0
  rcases hx0 with (hσ0 | hsub) | hp0
  · exact absurd hσ0 hσ.ne'
  · rw [sub_eq_zero.mp hsub]
  · exact absurd hp0 (blurredDensity_pos hσ x).ne'

private lemma csmLossScale_zero_eq {σ : ℝ} (hσ : 0 < σ) :
    csmLossScale μ σ 0 = ∫ z : Euc (Fin d), ‖z‖ ^ 2 * gaussianKernel d 1 z := by
  let zf : Euc (Fin d) → Euc (Fin d) := 0
  change ∫ x₀, (∫ x, σ ^ 2 * ‖zf x + (1 / σ ^ 2) • (x - x₀)‖ ^ 2 *
      gaussianKernel d σ (x - x₀)) ∂μ = _
  have hinner : ∀ x₀ : Euc (Fin d),
      (∫ x, σ ^ 2 * ‖zf x + (1 / σ ^ 2) • (x - x₀)‖ ^ 2 * gaussianKernel d σ (x - x₀)) =
        ∫ z : Euc (Fin d), ‖z‖ ^ 2 * gaussianKernel d 1 z := fun x₀ ↦ by
    have hsimp : (fun x : Euc (Fin d) ↦
        σ ^ 2 * ‖zf x + (1 / σ ^ 2) • (x - x₀)‖ ^ 2 * gaussianKernel d σ (x - x₀)) =
        fun x ↦ (1 / σ ^ 2) * ‖x - x₀‖ ^ 2 * gaussianKernel d σ (x - x₀) := by
      ext x; simp only [zf, Pi.zero_apply, zero_add, norm_smul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / σ ^ 2)]; field_simp [hσ.ne']
    rw [hsimp, MeasureTheory.integral_sub_right_eq_self
      (fun u : Euc (Fin d) ↦ (1 / σ ^ 2) * ‖u‖ ^ 2 * gaussianKernel d σ u) x₀]
    let f1 : Euc (Fin d) → ℝ := fun z ↦ ‖z‖ ^ 2 * gaussianKernel d 1 z
    have hscale := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume) f1 σ⁻¹
      (hR := inv_nonneg.mpr hσ.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul, inv_pow, inv_inv] at hscale
    have hcomp : ∀ u : Euc (Fin d),
        f1 (σ⁻¹ • u) = σ ^ d * ((1 / σ ^ 2) * ‖u‖ ^ 2 * gaussianKernel d σ u) := fun u ↦ by
      simp only [f1, gaussianKernel_def, gaussianNormConst_def, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]
      have hpow : (2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2) =
          (2 * Real.pi * 1 ^ 2) ^ ((d : ℝ) / 2) * σ ^ d := by
        rw [one_pow, mul_one, Real.mul_rpow (by positivity) (sq_nonneg σ),
          ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le, Nat.cast_ofNat,
          show (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring, Real.rpow_natCast]
      rw [hpow, show -(σ⁻¹ * ‖u‖) ^ 2 / (2 * 1 ^ 2) = -‖u‖ ^ 2 / (2 * σ ^ 2) by
        field_simp [hσ.ne']]
      have hd_pos : 0 < σ ^ d := pow_pos hσ d
      have hpi_pos : 0 < (2 * Real.pi * 1 ^ 2) ^ ((d : ℝ) / 2) :=
        Real.rpow_pos_of_pos (by positivity) _
      field_simp [hσ.ne', hd_pos.ne', hpi_pos.ne']
    simp_rw [hcomp] at hscale; rw [integral_const_mul] at hscale
    exact mul_left_cancel₀ (pow_pos hσ d).ne' hscale
  simp_rw [hinner]; rw [integral_const, probReal_univ, one_smul]

private lemma integrableOn_csmLossScale_steinScore {T : ℝ} :
    IntegrableOn (fun t ↦ csmLossScale μ t (steinScore μ t)) (Ioc 0 T) volume := by
  let hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (by simp)
  have hK_meas : Measurable (fun q : (ℝ × Euc (Fin d)) × Euc (Fin d) ↦
      gaussianKernel d q.1.1 (q.1.2 - q.2)) := by
    simp_rw [gaussianKernel_def, gaussianNormConst_def]; fun_prop
  have hp_meas : Measurable (fun p : ℝ × Euc (Fin d) ↦ blurredDensity μ p.1 p.2) :=
    (MeasureTheory.StronglyMeasurable.integral_prod_right hK_meas.stronglyMeasurable).measurable
  have hg_meas : Measurable (fun p : ℝ × Euc (Fin d) ↦
      ∫ y, gaussianKernel d p.1 (p.2 - y) • (p.2 - y) ∂μ) :=
    (MeasureTheory.StronglyMeasurable.integral_prod_right (hK_meas.stronglyMeasurable.smul
      ((measurable_snd.comp measurable_fst).sub measurable_snd).stronglyMeasurable)).measurable
  let sExp : ℝ → Euc (Fin d) → Euc (Fin d) := fun t x ↦
    (blurredDensity μ t x)⁻¹ • (-(1 / t ^ 2) • ∫ y, gaussianKernel d t (x - y) • (x - y) ∂μ)
  have hsExp_meas : Measurable (fun p : ℝ × Euc (Fin d) ↦ sExp p.1 p.2) :=
    hp_meas.inv.smul ((measurable_const.div (measurable_fst.pow_const 2)).neg.smul hg_meas)
  let π₁ : (ℝ × Euc (Fin d)) × Euc (Fin d) → ℝ := Prod.fst ∘ Prod.fst
  let π₂ : (ℝ × Euc (Fin d)) × Euc (Fin d) → Euc (Fin d) := Prod.snd ∘ Prod.fst
  have hm₁ : Measurable π₁ := measurable_fst.comp measurable_fst
  have hm₂ : Measurable π₂ := measurable_snd.comp measurable_fst
  have hinner_meas : Measurable (fun r : (ℝ × Euc (Fin d)) × Euc (Fin d) ↦
      r.1.1 ^ 2 * ‖sExp r.1.1 r.2 + (1 / r.1.1 ^ 2) • (r.2 - r.1.2)‖ ^ 2 *
        gaussianKernel d r.1.1 (r.2 - r.1.2)) :=
    ((hm₁.pow_const 2).mul (((hsExp_meas.comp (hm₁.prodMk measurable_snd)).add
      ((measurable_const.div (hm₁.pow_const 2)).smul (measurable_snd.sub hm₂))).norm.pow_const
        2)).mul (hK_meas.comp ((hm₁.prodMk measurable_snd).prodMk hm₂))
  have hcsm_sm : StronglyMeasurable (fun t : ℝ ↦ csmLossScale μ t (sExp t)) :=
    MeasureTheory.StronglyMeasurable.integral_prod_right
      (MeasureTheory.StronglyMeasurable.integral_prod_right (ν := volume)
        hinner_meas.stronglyMeasurable)
  have heq_on : Set.EqOn (fun t ↦ csmLossScale μ t (sExp t))
      (fun t ↦ csmLossScale μ t (steinScore μ t)) (Ioc 0 T) := fun t ht ↦ by
    have hs_eq : sExp t = steinScore μ t := funext fun x ↦ by
      rw [steinScore_eq_inv_smul_gradient ht.1 x, gradient_blurredDensity ht.1 x]
    simp only [hs_eq]
  refine Integrable.of_bound (hcsm_sm.aestronglyMeasurable.congr
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall heq_on)))
    (∫ z : Euc (Fin d), ‖z‖ ^ 2 * gaussianKernel d 1 z)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_))
  have hnonneg : 0 ≤ csmLossScale μ t (steinScore μ t) :=
    integral_nonneg fun x₀ ↦ integral_nonneg fun x ↦
      mul_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg _)) (gaussianKernel_nonneg t (x - x₀))
  rw [Real.norm_of_nonneg hnonneg, ← csmLossScale_zero_eq (μ := μ) ht.1]
  exact csmLossScale_ge_steinScore ht.1 aestronglyMeasurable_const (by simp)

/-- Time-averaged variance-exploding conditional score-matching optimality on $(0, T]$ ($T > 0$):
$L_{\mathrm{CSM}}(\nabla \log p) \le L_{\mathrm{CSM}}(\hat{s})$. -/
theorem csmLoss_ge_steinScore {T : ℝ} (hT : 0 < T)
    {sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs_meas : ∀ t ∈ Ioc 0 T, AEStronglyMeasurable (sHat t) volume)
    (hs_scale_int : ∀ t ∈ Ioc 0 T,
      Integrable (fun x ↦ ‖sHat t x‖ ^ 2 * blurredDensity μ t x) volume)
    (hs_time_int : IntegrableOn (fun t ↦ csmLossScale μ t (sHat t)) (Ioc 0 T) volume) :
    csmLoss μ T (fun t ↦ steinScore μ t) ≤ csmLoss μ T sHat := by
  change T⁻¹ * ∫ t in Ioc 0 T, csmLossScale μ t (steinScore μ t) ≤
    T⁻¹ * ∫ t in Ioc 0 T, csmLossScale μ t (sHat t)
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_on integrableOn_csmLossScale_steinScore hs_time_int measurableSet_Ioc
      fun t ht ↦ csmLossScale_ge_steinScore ht.1 (hs_meas t ht) (hs_scale_int t ht))
    (inv_nonneg.mpr hT.le)

end ScoreMatching

/-! ### 5. Tubular Neighborhood Mapping and Displacement Bounds (Appendix E.5 Corollary 19) -/

section TubularApprox
variable {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}

private lemma metricProjSet_nonempty_of_closed (hM_ne : M.Nonempty) (hM_closed : IsClosed M)
    (x : Euc (Fin d)) : (Metric.metricProjSet M x).Nonempty := by
  obtain ⟨p, hpM, hxp⟩ := hM_closed.exists_infDist_eq_dist hM_ne x
  exact ⟨p, Metric.mem_metricProjSet_iff_dist_eq_infDist.mpr ⟨hpM, hxp.symm⟩⟩

private lemma norm_nearestPointProj_sub_lt (hM_ne : M.Nonempty) (hM_closed : IsClosed M)
    {r : ℝ} {x : Euc (Fin d)} (hx : x ∈ tubularNhbd M r) :
    ‖Metric.nearestPointProj M x - x‖ < r := by
  rw [← dist_eq_norm, dist_comm,
    Metric.dist_nearestPointProj (metricProjSet_nonempty_of_closed hM_ne hM_closed x)]
  exact (mem_tubularNhbd_iff_infDist_lt hM_ne).mp hx

/-- If $\|s(x) - \pi(x)\| < \epsilon$ on $\mathcal{T}(\tau)$ for a nonempty closed set
$\mathcal{M}$, then $s(\mathcal{T}(\tau)) \subseteq \mathcal{T}(\epsilon)$. -/
theorem image_tubularNhbd_subset_of_projUniformApprox (hM_ne : M.Nonempty) (hM_closed : IsClosed M)
    {τ ε : ℝ} {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ∀ x ∈ tubularNhbd M τ, ‖s x - Metric.nearestPointProj M x‖ < ε) :
    s '' tubularNhbd M τ ⊆ tubularNhbd M ε := by
  rintro _ ⟨x, hx, rfl⟩; rw [mem_tubularNhbd_iff_infDist_lt hM_ne]
  have hpM := Metric.nearestPointProj_mem (metricProjSet_nonempty_of_closed hM_ne hM_closed x)
  exact (Metric.infDist_le_dist_of_mem hpM).trans_lt (by rw [dist_eq_norm]; exact hs x hx)

/-- Strict displacement bounds under $\|s(x) - \pi(x)\| < \epsilon$ on $\mathcal{T}(\tau)$ with
$\epsilon \le \tau$. -/
theorem norm_sub_lt_two_mul_of_projUniformApprox (hM_ne : M.Nonempty) (hM_closed : IsClosed M)
    {τ ε : ℝ} (hετ : ε ≤ τ) {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ∀ x ∈ tubularNhbd M τ, ‖s x - Metric.nearestPointProj M x‖ < ε) :
    (∀ x ∈ tubularNhbd M ε, ‖s x - x‖ < 2 * ε) ∧
      (∀ x ∈ tubularNhbd M τ, ‖s x - x‖ < 2 * τ) :=
  ⟨fun x hx ↦ by
    linarith [sub_add_sub_cancel (s x) (Metric.nearestPointProj M x) x ▸
        norm_add_le (s x - Metric.nearestPointProj M x) (Metric.nearestPointProj M x - x),
      hs x (tubularNhbd_mono M hετ hx), norm_nearestPointProj_sub_lt hM_ne hM_closed hx],
  fun x hx ↦ by
    linarith [sub_add_sub_cancel (s x) (Metric.nearestPointProj M x) x ▸
        norm_add_le (s x - Metric.nearestPointProj M x) (Metric.nearestPointProj M x - x),
      hs x hx, norm_nearestPointProj_sub_lt hM_ne hM_closed hx]⟩

/-- If $\|s(x) - \pi(x)\| < \epsilon$ on $\mathcal{T}(\tau)$ with $\epsilon \le \tau$ for a
nonempty closed set $\mathcal{M}$, then $s(\mathcal{T}(\tau)) \subseteq \mathcal{T}(\epsilon)$ and
$\|s(x) - x\| \le 2\epsilon$ on $\mathcal{T}(\epsilon)$ and $\le 2\tau$ on
$\mathcal{T}(\tau)$. -/
theorem mapsTo_tubularNhbd_of_projUniformApprox (hM_ne : M.Nonempty) (hM_closed : IsClosed M)
    {τ ε : ℝ} (hετ : ε ≤ τ) {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ∀ x ∈ tubularNhbd M τ, ‖s x - Metric.nearestPointProj M x‖ < ε) :
    MapsTo s (tubularNhbd M τ) (tubularNhbd M ε) ∧
      (∀ x ∈ tubularNhbd M ε, ‖s x - x‖ ≤ 2 * ε) ∧
      (∀ x ∈ tubularNhbd M τ, ‖s x - x‖ ≤ 2 * τ) := by
  have himg := image_tubularNhbd_subset_of_projUniformApprox hM_ne hM_closed hs
  obtain ⟨h1, h2⟩ := norm_sub_lt_two_mul_of_projUniformApprox hM_ne hM_closed hετ hs
  exact ⟨fun x hx ↦ himg ⟨x, hx, rfl⟩, fun x hx ↦ (h1 x hx).le, fun x hx ↦ (h2 x hx).le⟩

/-- Under `ProjUniformApproxStrict M τ ε s`, `s` maps `tubularNhbd M τ` into `tubularNhbd M ε`. -/
theorem ProjUniformApproxStrict.mapsTo_tubularNhbd {τ ε : ℝ}
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ProjUniformApproxStrict M τ ε s) (hM_ne : M.Nonempty) (hM_closed : IsClosed M) :
    MapsTo s (tubularNhbd M τ) (tubularNhbd M ε) :=
  fun x hx ↦ image_tubularNhbd_subset_of_projUniformApprox hM_ne hM_closed
    (fun y hy ↦ (hs y hy).1) ⟨x, hx, rfl⟩

/-- Under nonstrict `ProjUniformApprox M τ ε s` with $\epsilon \le \tau$,
$\|s(x) - x\| \le 2\epsilon$ on $\mathcal{T}(\epsilon)$ and $\le 2\tau$ on $\mathcal{T}(\tau)$. -/
theorem ProjUniformApprox.norm_sub_le_two_mul {τ ε : ℝ}
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ProjUniformApprox M τ ε s) (hM_ne : M.Nonempty) (hM_closed : IsClosed M)
    (hετ : ε ≤ τ) :
    (∀ x ∈ tubularNhbd M ε, ‖s x - x‖ ≤ 2 * ε) ∧
      (∀ x ∈ tubularNhbd M τ, ‖s x - x‖ ≤ 2 * τ) :=
  ⟨fun x hx ↦ by
    linarith [sub_add_sub_cancel (s x) (Metric.nearestPointProj M x) x ▸
        norm_add_le (s x - Metric.nearestPointProj M x) (Metric.nearestPointProj M x - x),
      (hs x (tubularNhbd_mono M hετ hx)).1, (norm_nearestPointProj_sub_lt hM_ne hM_closed hx).le],
  fun x hx ↦ by
    linarith [sub_add_sub_cancel (s x) (Metric.nearestPointProj M x) x ▸
        norm_add_le (s x - Metric.nearestPointProj M x) (Metric.nearestPointProj M x - x),
      (hs x hx).1, (norm_nearestPointProj_sub_lt hM_ne hM_closed hx).le]⟩

end TubularApprox
end
end Papers.arxiv_2509_23357
