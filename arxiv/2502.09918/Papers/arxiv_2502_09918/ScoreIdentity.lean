module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Knaup, Jovin D'sa, Behdad Chalaki,
   Hossein Nourkhiz Mahjoub, Ehsan Moradi-Pari, Panagiotis Tsiotras, "Dual Control for
   Interactive Autonomous Merging with Model Predictive Diffusion", arXiv:2502.09918 (v1),
   https://arxiv.org/abs/2502.09918. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2502_09918.ForwardDiffusion
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Density

/-!
# Analytical Score Function and Importance Sampling Covariance Refutation

This module formalizes the analytical score identity (`prop:score_function`, `eq:score_function`,
`main.tex:602-646`) and its control-sequence specialization (`thm:score_function`,
`eq:score_function_control`, `main.tex:711-732`) on `EuclideanSpace ℝ ι` using
`TauCeti.Probability.multivariateGaussianPDFReal` and `gradient`, proves the exact Gaussian
change-of-variables importance sampling repair with covariance `Ā⁻¹ Σ Ā⁻¹ᵀ`, and proves formal
standard-Lean-axioms disproofs of the paper's IS proposal covariance `Āᵀ Σ⁻¹ Ā`
(`eq:is_score_function` and `eq:importance_sampling`).

## Main declarations

* `Papers.«arxiv-2502.09918».noisyMarginalDensity`,
  `Papers.«arxiv-2502.09918».noisyPosteriorFirstMoment`: noisy marginal density `q^τ(y)` and
  unnormalized posterior conditional mean `∫ Ā y₀ N(y | Ā y₀, Σ) q⁰(y₀) dy₀`.
* `Papers.«arxiv-2502.09918».prop_score_function`,
  `Papers.«arxiv-2502.09918».thm_score_function`: exact analytical gradient score identity
  `∇_y log q^τ(y) = -Σ⁻¹ y + Σ⁻¹ E[Ā y₀ | y]` on `EuclideanSpace ℝ ι` for any positive-definite
  `Σ` and nonnegative integrable `q⁰`.
* `Papers.«arxiv-2502.09918».reparamCov`,
  `Papers.«arxiv-2502.09918».multivariateGaussianPDFReal_reparam`,
  `Papers.«arxiv-2502.09918».score_repaired_is_exact`: exact Gaussian reparameterization
  `N(y | Ā y₀, Σ) = |det Ā|⁻¹ N(y₀ | Ā⁻¹ y, Ā⁻¹ Σ Ā⁻¹ᵀ)` and repaired IS expectation ratio.
* `Papers.«arxiv-2502.09918».proposedISCov`,
  `Papers.«arxiv-2502.09918».prop_score_function_is_refuted`,
  `Papers.«arxiv-2502.09918».thm_score_function_is_refuted`: standard-Lean-axioms disproofs of the
  paper's IS proposal covariance `Āᵀ Σ⁻¹ Ā` (`eq:is_score_function`, `eq:importance_sampling`) and
  its distorted score limit.

## Source correspondence

* `main.tex:602-646` (`prop:score_function`, `eq:score_function`, `eq:is_score_function`):
  `prop_score_function`, `score_repaired_is_exact`, `prop_score_function_is_refuted`.
* `main.tex:711-732` (`thm:score_function`, `eq:score_function_control`,
  `eq:is_score_function_control`, `eq:importance_sampling`):
  `thm_score_function`, `thm_score_function_is_refuted`.
-/

public section

namespace Papers.arxiv_2502_09918

open MeasureTheory ProbabilityTheory Real InnerProductSpace TauCeti.Probability
open scoped Gradient RealInnerProductSpace NNReal

section ScoreIdentity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_symm {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪M.toEuclideanLin u, v⟫_ℝ := by
  have hT : M.conjTranspose = M := hM.eq
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hT]

private lemma posDef_quadratic_coercive {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : EuclideanSpace ℝ ι, c * ‖z‖ ^ 2 ≤ ⟪z, M.toEuclideanLin z⟫_ℝ := by
  by_cases hne : Nonempty ι
  · have h_nonempty : (Metric.sphere (0 : EuclideanSpace ℝ ι) 1).Nonempty := by
      let v : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ => (1 : ℝ)
      have hv0 : v ≠ 0 := by
        intro hv
        have h0 := congrArg (fun x => x (Classical.arbitrary ι)) hv
        simp [v] at h0
      have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
      refine ⟨‖v‖⁻¹ • v, ?_⟩
      simp [norm_smul, inv_mul_cancel₀ hnv]
    have hcont : Continuous fun z : EuclideanSpace ℝ ι => ⟪z, M.toEuclideanLin z⟫_ℝ :=
      continuous_id.inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.congr fun z => by
        simp [Matrix.toEuclideanCLM_apply])
    obtain ⟨z_min, hz_mem, hz_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMinOn h_nonempty hcont.continuousOn
    have hz_norm : ‖z_min‖ = 1 := by simpa [Metric.mem_sphere] using hz_mem
    have hz_ne : z_min.ofLp ≠ 0 := by
      intro hz0
      have hz0' : z_min = 0 := WithLp.ofLp_injective 2 hz0
      simp [hz0'] at hz_norm
    have hdot_eq : ∀ w : EuclideanSpace ℝ ι,
        ⟪w, M.toEuclideanLin w⟫_ℝ = dotProduct w.ofLp (M.mulVec w.ofLp) := by
      intro w
      simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, Matrix.mulVec, mul_comm]
    have hc_pos : 0 < ⟪z_min, M.toEuclideanLin z_min⟫_ℝ := by
      rw [hdot_eq]
      simpa using hM.dotProduct_mulVec_pos hz_ne
    refine ⟨⟪z_min, M.toEuclideanLin z_min⟫_ℝ, hc_pos, fun z => ?_⟩
    by_cases hz : z = 0
    · simp [hz]
    · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      let w : EuclideanSpace ℝ ι := ‖z‖⁻¹ • z
      have hw_mem : w ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by
        simp [w, norm_smul, inv_mul_cancel₀ hnz]
      have hmin_w : ⟪z_min, M.toEuclideanLin z_min⟫_ℝ ≤ ⟪w, M.toEuclideanLin w⟫_ℝ := hz_min hw_mem
      have hw_quad : ⟪w, M.toEuclideanLin w⟫_ℝ = (‖z‖ ^ 2)⁻¹ * ⟪z, M.toEuclideanLin z⟫_ℝ := by
        simp only [w, map_smul, real_inner_smul_left, real_inner_smul_right]
        ring
      rw [hw_quad] at hmin_w
      have hsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
      have hmul := mul_le_mul_of_nonneg_right hmin_w hsq_pos.le
      rw [mul_assoc, mul_comm ⟪z, M.toEuclideanLin z⟫_ℝ (‖z‖ ^ 2), ← mul_assoc,
        inv_mul_cancel₀ hsq_pos.ne', one_mul] at hmul
      exact hmul
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨1, one_pos, fun z => ?_⟩
    have hz : z = 0 := Subsingleton.elim z 0
    simp [hz]

private lemma exp_norm_mul_le {c : ℝ} (hc : 0 < c) (r : ℝ) (hr : 0 ≤ r) :
    r * Real.exp (-c * r ^ 2) ≤ max 1 c⁻¹ := by
  by_cases hr1 : r ≤ 1
  · have hexp : Real.exp (-c * r ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg r]
    calc r * Real.exp (-c * r ^ 2) ≤ 1 * 1 := mul_le_mul hr1 hexp (Real.exp_nonneg _) zero_le_one
      _ ≤ max 1 c⁻¹ := by simp
  · have hr1' : 1 ≤ r := le_of_not_ge hr1
    have hrr : r ≤ r ^ 2 := by nlinarith
    have hexp_bound : c * r ^ 2 * Real.exp (-c * r ^ 2) ≤ 1 := by
      set u : ℝ := c * r ^ 2
      have hexp_ge : u ≤ Real.exp u := le_trans (by linarith) (Real.add_one_le_exp u)
      calc c * r ^ 2 * Real.exp (-c * r ^ 2) = u * Real.exp (-u) := by rw [← neg_mul]
        _ = u / Real.exp u := by rw [Real.exp_neg, div_eq_mul_inv]
        _ ≤ 1 := (div_le_one (Real.exp_pos u)).mpr hexp_ge
    have h1 : r * Real.exp (-c * r ^ 2) ≤ c⁻¹ * (c * r ^ 2 * Real.exp (-c * r ^ 2)) := by
      have hle : r ≤ c⁻¹ * (c * r ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
        exact hrr
      exact (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)).trans_eq (by ring)
    calc r * Real.exp (-c * r ^ 2) ≤ c⁻¹ * 1 :=
        h1.trans (mul_le_mul_of_nonneg_left hexp_bound (inv_nonneg.mpr hc.le))
      _ ≤ max 1 c⁻¹ := by simp

/-- Gradient of the multivariate Gaussian PDF wrt `y`:
`∇_y N(y | m, S) = - N(y | m, S) • S⁻¹ (y - m)` for positive-definite `S`. -/
theorem hasGradientAt_multivariateGaussianPDFReal {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m y : EuclideanSpace ℝ ι) :
    HasGradientAt (multivariateGaussianPDFReal m S)
      (-(multivariateGaussianPDFReal m S y • S⁻¹.toEuclideanLin (y - m))) y := by
  let Sinv := Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
  have hSinv : S⁻¹.PosDef := hS.inv
  have hsymm :
      ∀ u v : EuclideanSpace ℝ ι, ⟪S⁻¹.toEuclideanLin u, v⟫_ℝ = ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ :=
    fun u v => (inner_toEuclideanLin_symm hSinv.isHermitian u v).symm
  have hf_sub : HasFDerivAt (fun z : EuclideanSpace ℝ ι => z - m)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) y :=
    (hasFDerivAt_id y).sub_const m
  have hf_lin : HasFDerivAt (fun z : EuclideanSpace ℝ ι => S⁻¹.toEuclideanLin (z - m)) Sinv y := by
    convert Sinv.hasFDerivAt.comp y hf_sub using 1
    · ext z; simp [Sinv, Matrix.toEuclideanCLM_apply]
    · simp
  have hf_quad :
      HasFDerivAt (fun z : EuclideanSpace ℝ ι => ⟪z - m, S⁻¹.toEuclideanLin (z - m)⟫_ℝ)
        (toDual ℝ (EuclideanSpace ℝ ι) ((2 : ℝ) • S⁻¹.toEuclideanLin (y - m))) y := by
    have hinner := hf_sub.inner ℝ hf_lin
    convert hinner using 1
    ext h
    simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply]
    have hS_h : ⟪y - m, Sinv h⟫_ℝ = ⟪S⁻¹.toEuclideanLin (y - m), h⟫_ℝ := by
      simpa [Sinv, Matrix.toEuclideanCLM_apply] using (hsymm (y - m) h).symm
    rw [real_inner_smul_left, hS_h, real_inner_comm h (S⁻¹.toEuclideanLin (y - m))]
    linarith
  have hgrad_quad :
      HasGradientAt (fun z : EuclideanSpace ℝ ι => -⟪z - m, S⁻¹.toEuclideanLin (z - m)⟫_ℝ / 2)
        (-S⁻¹.toEuclideanLin (y - m)) y := by
    have hsmul := hf_quad.const_mul (-(1 / 2 : ℝ))
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfun :
        (fun z : EuclideanSpace ℝ ι => -⟪z - m, S⁻¹.toEuclideanLin (z - m)⟫_ℝ / 2) =
          fun z => -(1 / 2 : ℝ) * ⟪z - m, S⁻¹.toEuclideanLin (z - m)⟫_ℝ := by
      ext z; ring
    have hder :
        toDual ℝ (EuclideanSpace ℝ ι) (-S⁻¹.toEuclideanLin (y - m)) =
          (-(1 / 2 : ℝ)) •
            toDual ℝ (EuclideanSpace ℝ ι) ((2 : ℝ) • S⁻¹.toEuclideanLin (y - m)) := by
      ext h
      simp only [toDual_apply_apply, smul_apply, smul_eq_mul,
        real_inner_smul_left, inner_neg_left]
      ring
    rw [hfun, hder]
    exact hsmul
  have hgrad_exp := (Real.hasDerivAt_exp _).comp_hasGradientAt hgrad_quad
  have hgrad_pdf := (hasGradientAt_iff_hasFDerivAt.mp hgrad_exp).const_mul
    ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun :
      multivariateGaussianPDFReal m S =
        fun z => ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
          (Real.exp ∘ fun w => -⟪w - m, S⁻¹.toEuclideanLin (w - m)⟫_ℝ / 2) z := by
    ext z
    simp [multivariateGaussianPDFReal_def, Function.comp_apply, mul_assoc]
  have hder :
      toDual ℝ (EuclideanSpace ℝ ι)
          (-(multivariateGaussianPDFReal m S y • S⁻¹.toEuclideanLin (y - m))) =
        ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) •
          toDual ℝ (EuclideanSpace ℝ ι)
            (Real.exp (-⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫_ℝ / 2) •
              -S⁻¹.toEuclideanLin (y - m)) := by
    ext h
    simp only [toDual_apply_apply, smul_apply, smul_eq_mul,
      real_inner_smul_left, inner_neg_left, multivariateGaussianPDFReal_def]
    ring
  rw [hder, hfun]
  exact hgrad_pdf

/-- Forward-noised marginal density `q^τ(y) = ∫ N(y | Ā y₀, S) q⁰(y₀) dy₀` (`main.tex:622`). -/
noncomputable def noisyMarginalDensity (q0 : EuclideanSpace ℝ ι → ℝ)
    (Abar S : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  ∫ y₀ : EuclideanSpace ℝ ι,
    multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y * q0 y₀

lemma noisyMarginalDensity_def (q0 : EuclideanSpace ℝ ι → ℝ)
    (Abar S : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    noisyMarginalDensity q0 Abar S y =
      ∫ y₀ : EuclideanSpace ℝ ι,
        multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y * q0 y₀ :=
  (rfl)

/-- Unnormalized conditional expectation `∫ (Ā y₀) N(y | Ā y₀, S) q⁰(y₀) dy₀` in the numerator
of `eq:score_function` and `eq:score_function_control` (`main.tex:606`, `716`). -/
noncomputable def noisyPosteriorFirstMoment (q0 : EuclideanSpace ℝ ι → ℝ)
    (Abar S : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∫ y₀ : EuclideanSpace ℝ ι,
    (multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y * q0 y₀) •
      Abar.toEuclideanLin y₀

lemma noisyPosteriorFirstMoment_def (q0 : EuclideanSpace ℝ ι → ℝ)
    (Abar S : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    noisyPosteriorFirstMoment q0 Abar S y =
      ∫ y₀ : EuclideanSpace ℝ ι,
        (multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y * q0 y₀) •
          Abar.toEuclideanLin y₀ :=
  (rfl)

private lemma continuous_multivariateGaussianPDFReal_param (Abar S : Matrix ι ι ℝ)
    (z : EuclideanSpace ℝ ι) :
    Continuous fun y₀ : EuclideanSpace ℝ ι =>
      multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S z := by
  simp only [multivariateGaussianPDFReal_def]
  refine continuous_const.mul (Real.continuous_exp.comp ?_)
  refine Continuous.div_const (Continuous.neg ?_) 2
  have hdiff : Continuous fun y₀ : EuclideanSpace ℝ ι => z - Abar.toEuclideanLin y₀ :=
    continuous_const.sub ((Matrix.toEuclideanCLM (𝕜 := ℝ) Abar).continuous.congr fun y₀ => by
      simp [Matrix.toEuclideanCLM_apply])
  exact hdiff.inner (((Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).continuous.congr fun w => by
    simp [Matrix.toEuclideanCLM_apply]).comp hdiff)

/-- `noisyMarginalDensity` is strictly positive whenever `q0 ≥ 0` has positive integral and `S`
is positive definite. -/
theorem noisyMarginalDensity_pos {q0 : EuclideanSpace ℝ ι → ℝ} {Abar S : Matrix ι ι ℝ}
    (hS : S.PosDef) (hq_nn : ∀ y₀, 0 ≤ q0 y₀) (hq_int : Integrable q0)
    (hq_pos : 0 < ∫ y₀, q0 y₀) (y : EuclideanSpace ℝ ι) :
    0 < noisyMarginalDensity q0 Abar S y := by
  obtain ⟨c, hc, hc_quad⟩ := posDef_quadratic_coercive hS.inv
  have hSdet : 0 < S.det := hS.det_pos
  have hbound : ∀ y₀,
      multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y * q0 y₀ ≤
        ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) * q0 y₀ := by
    intro y₀
    refine mul_le_mul_of_nonneg_right ?_ (hq_nn y₀)
    have hquad_nn :
        0 ≤ ⟪y - Abar.toEuclideanLin y₀, S⁻¹.toEuclideanLin (y - Abar.toEuclideanLin y₀)⟫_ℝ :=
      le_trans (mul_nonneg hc.le (sq_nonneg _)) (hc_quad _)
    rw [multivariateGaussianPDFReal_def]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))
  have hint :
      Integrable fun y₀ => multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y * q0 y₀ := by
    refine (hq_int.const_mul
      ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))).mono'
      ((continuous_multivariateGaussianPDFReal_param Abar S y).aestronglyMeasurable.mul
        hq_int.aestronglyMeasurable)
      (ae_of_all _ fun y₀ => ?_)
    have hnn : 0 ≤ multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y * q0 y₀ :=
      mul_nonneg (multivariateGaussianPDFReal_nonneg _ _ _) (hq_nn y₀)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hbound y₀
  rw [noisyMarginalDensity, integral_pos_iff_support_of_nonneg (fun y₀ =>
    mul_nonneg (multivariateGaussianPDFReal_nonneg _ _ _) (hq_nn y₀)) hint]
  have hsupp_q : 0 < volume (Function.support q0) :=
    (integral_pos_iff_support_of_nonneg hq_nn hq_int).mp hq_pos
  have hsupp_eq :
      Function.support (fun y₀ =>
        multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y * q0 y₀) =
          Function.support q0 := by
    ext y₀
    have hpos_g :
        0 < multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y :=
      multivariateGaussianPDFReal_pos hS.det_pos _ _
    simp [Function.mem_support, hpos_g.ne']
  rwa [hsupp_eq]

/-- Differentiability under the integral sign for `noisyMarginalDensity` and
`noisyPosteriorFirstMoment` integrability, yielding the exact analytical score identity
(`prop:score_function`, `eq:score_function`, `main.tex:605`). -/
theorem prop_score_function {q0 : EuclideanSpace ℝ ι → ℝ} {Abar S : Matrix ι ι ℝ}
    (hS : S.PosDef) (hq_nn : ∀ y₀, 0 ≤ q0 y₀) (hq_int : Integrable q0)
    (hq_pos : 0 < ∫ y₀, q0 y₀) (y : EuclideanSpace ℝ ι) :
    HasGradientAt (fun z => Real.log (noisyMarginalDensity q0 Abar S z))
      (-S⁻¹.toEuclideanLin y +
        S⁻¹.toEuclideanLin ((noisyMarginalDensity q0 Abar S y)⁻¹ •
          noisyPosteriorFirstMoment q0 Abar S y)) y ∧
    ∇ (fun z => Real.log (noisyMarginalDensity q0 Abar S z)) y =
      -S⁻¹.toEuclideanLin y +
        S⁻¹.toEuclideanLin ((noisyMarginalDensity q0 Abar S y)⁻¹ •
          noisyPosteriorFirstMoment q0 Abar S y) := by
  obtain ⟨c, hc, hc_quad⟩ := posDef_quadratic_coercive hS.inv
  let Sinv := Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
  let C_S : ℝ := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  let M : ℝ := max 1 (c / 2)⁻¹
  let K : ℝ := C_S * ‖Sinv‖ * M
  let F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ :=
    fun z y₀ => multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S z * q0 y₀
  let v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun z y₀ => -(F z y₀) • S⁻¹.toEuclideanLin (z - Abar.toEuclideanLin y₀)
  let F' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    fun z y₀ => toDual ℝ (EuclideanSpace ℝ ι) (v z y₀)
  have hSdet : 0 < S.det := hS.det_pos
  have hC_nn : 0 ≤ C_S := by positivity
  have hc2 : 0 < c / 2 := half_pos hc
  have hpdf_z_bound :
      ∀ (z y₀ : EuclideanSpace ℝ ι),
        multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S z *
            ‖S⁻¹.toEuclideanLin (z - Abar.toEuclideanLin y₀)‖ ≤
          K := by
    intro z y₀
    let d : EuclideanSpace ℝ ι := z - Abar.toEuclideanLin y₀
    have hnorm_Sinv : ‖S⁻¹.toEuclideanLin d‖ ≤ ‖Sinv‖ * ‖d‖ := by
      simpa [Sinv, Matrix.toEuclideanCLM_apply] using Sinv.le_opNorm d
    have hquad_le : (c / 2) * ‖d‖ ^ 2 ≤ ⟪d, S⁻¹.toEuclideanLin d⟫_ℝ / 2 := by
      have := div_le_div_of_nonneg_right (hc_quad d) (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have hexp_le : Real.exp (-⟪d, S⁻¹.toEuclideanLin d⟫_ℝ / 2) ≤ Real.exp (-(c / 2) * ‖d‖ ^ 2) := by
      rw [Real.exp_le_exp]
      linarith
    have hpdf_le : multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S z ≤
        C_S * Real.exp (-(c / 2) * ‖d‖ ^ 2) := by
      rw [multivariateGaussianPDFReal_def]
      exact mul_le_mul_of_nonneg_left hexp_le hC_nn
    have h1 :
        multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S z * ‖S⁻¹.toEuclideanLin d‖ ≤
          C_S * ‖Sinv‖ * (‖d‖ * Real.exp (-(c / 2) * ‖d‖ ^ 2)) := by
      calc multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S z * ‖S⁻¹.toEuclideanLin d‖
          ≤ (C_S * Real.exp (-(c / 2) * ‖d‖ ^ 2)) * (‖Sinv‖ * ‖d‖) :=
            mul_le_mul hpdf_le hnorm_Sinv (norm_nonneg _) (by positivity)
        _ = C_S * ‖Sinv‖ * (‖d‖ * Real.exp (-(c / 2) * ‖d‖ ^ 2)) := by ring
    exact h1.trans
      (mul_le_mul_of_nonneg_left (exp_norm_mul_le hc2 ‖d‖ (norm_nonneg d)) (by positivity))
  have hpdf_const_bound :
      ∀ (z y₀ : EuclideanSpace ℝ ι),
        multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S z ≤ C_S := by
    intro z y₀
    have hquad_nn :
        0 ≤ ⟪z - Abar.toEuclideanLin y₀, S⁻¹.toEuclideanLin (z - Abar.toEuclideanLin y₀)⟫_ℝ :=
      le_trans (mul_nonneg hc.le (sq_nonneg _)) (hc_quad _)
    rw [multivariateGaussianPDFReal_def]
    exact mul_le_of_le_one_right hC_nn (Real.exp_le_one_iff.mpr (by linarith))
  have hF_meas_all : ∀ z : EuclideanSpace ℝ ι, AEStronglyMeasurable (F z) volume := fun z =>
    (continuous_multivariateGaussianPDFReal_param Abar S z).aestronglyMeasurable.mul
      hq_int.aestronglyMeasurable
  have hF_int : Integrable (F y) volume := by
    refine (hq_int.const_mul C_S).mono' (hF_meas_all y) (ae_of_all _ fun y₀ => ?_)
    have hnn : 0 ≤ F y y₀ := mul_nonneg (multivariateGaussianPDFReal_nonneg _ _ _) (hq_nn y₀)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (hpdf_const_bound y y₀) (hq_nn y₀)
  have hv_meas : AEStronglyMeasurable (v y) volume := by
    have hcont : Continuous fun y₀ : EuclideanSpace ℝ ι =>
        -(multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y) •
          S⁻¹.toEuclideanLin (y - Abar.toEuclideanLin y₀) := by
      refine (continuous_multivariateGaussianPDFReal_param Abar S y).neg.smul ?_
      have hdiff : Continuous fun y₀ : EuclideanSpace ℝ ι => y - Abar.toEuclideanLin y₀ :=
        continuous_const.sub ((Matrix.toEuclideanCLM (𝕜 := ℝ) Abar).continuous.congr fun y₀ => by
          simp [Matrix.toEuclideanCLM_apply])
      exact (Sinv.continuous.congr fun w => by simp [Sinv, Matrix.toEuclideanCLM_apply]).comp hdiff
    have hrew : v y = fun y₀ =>
        q0 y₀ • (-(multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y) •
          S⁻¹.toEuclideanLin (y - Abar.toEuclideanLin y₀)) := by
      ext y₀
      simp [v, F, neg_smul, smul_smul, mul_comm]
    rw [hrew]
    exact hq_int.aestronglyMeasurable.smul hcont.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' y) volume :=
    (toDual ℝ (EuclideanSpace ℝ ι)).continuous.comp_aestronglyMeasurable hv_meas
  have hbound_norm : ∀ z y₀, ‖F' z y₀‖ ≤ K * q0 y₀ := by
    intro z y₀
    simp only [F', LinearIsometryEquiv.norm_map, v, norm_smul, norm_neg, F, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (multivariateGaussianPDFReal_nonneg _ _ _) (hq_nn y₀))]
    calc multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S z * q0 y₀ *
          ‖S⁻¹.toEuclideanLin (z - Abar.toEuclideanLin y₀)‖
        = (multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S z *
            ‖S⁻¹.toEuclideanLin (z - Abar.toEuclideanLin y₀)‖) * q0 y₀ := by ring
      _ ≤ K * q0 y₀ := mul_le_mul_of_nonneg_right (hpdf_z_bound z y₀) (hq_nn y₀)
  have hv_int : Integrable (v y) volume := by
    refine (hq_int.const_mul K).mono' hv_meas (ae_of_all _ fun y₀ => ?_)
    have hnorm := hbound_norm y y₀
    simpa [F', LinearIsometryEquiv.norm_map] using hnorm
  have hdiff :
      ∀ᵐ y₀, ∀ z ∈ Metric.ball y 1, HasFDerivAt (F · y₀) (F' z y₀) z := by
    refine ae_of_all _ fun y₀ z _ => ?_
    have hg := hasGradientAt_multivariateGaussianPDFReal hS (Abar.toEuclideanLin y₀) z
    have hmul := (hasGradientAt_iff_hasFDerivAt.mp hg).mul_const (q0 y₀)
    have hder :
        F' z y₀ =
          q0 y₀ • toDual ℝ (EuclideanSpace ℝ ι)
            (-(multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S z •
              S⁻¹.toEuclideanLin (z - Abar.toEuclideanLin y₀))) := by
      ext w
      simp only [F', v, F, toDual_apply_apply, smul_apply, smul_eq_mul,
        real_inner_smul_left, inner_neg_left]
      ring
    rw [hder]
    exact hmul
  have hfderiv_int :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds y one_pos)
      (Filter.Eventually.of_forall hF_meas_all) hF_int hF'_meas
      (ae_of_all _ fun y₀ z _ => hbound_norm z y₀) (hq_int.const_mul K) hdiff
  have hpull_dual :
      (∫ y₀, F' y y₀) = toDual ℝ (EuclideanSpace ℝ ι) (∫ y₀, v y y₀) := by
    let T : EuclideanSpace ℝ ι →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ ι) :=
      { toFun := fun x => toDual ℝ (EuclideanSpace ℝ ι) x
        map_add' := fun x₁ x₂ => map_add (toDual ℝ (EuclideanSpace ℝ ι)) x₁ x₂
        map_smul' := fun r x => by simp
        cont := (toDual ℝ (EuclideanSpace ℝ ι)).continuous }
    change (∫ y₀, T (v y y₀)) = T (∫ y₀, v y y₀)
    exact T.integral_comp_comm hv_int
  have hgrad_marg : HasGradientAt (noisyMarginalDensity q0 Abar S) (∫ y₀, v y y₀) y := by
    rw [hasGradientAt_iff_hasFDerivAt, ← hpull_dual]
    exact hfderiv_int
  have hAbar_int :
      Integrable (fun y₀ => (F y y₀) • Abar.toEuclideanLin y₀) volume := by
    have hcont_lin : Continuous fun y₀ : EuclideanSpace ℝ ι =>
        multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y • Abar.toEuclideanLin y₀ :=
      (continuous_multivariateGaussianPDFReal_param Abar S y).smul
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) Abar).continuous.congr fun y₀ => by
          simp [Matrix.toEuclideanCLM_apply])
    have hmeas_mom : AEStronglyMeasurable (fun y₀ => (F y y₀) • Abar.toEuclideanLin y₀) volume := by
      have hrew : (fun y₀ => (F y y₀) • Abar.toEuclideanLin y₀) =
          fun y₀ => q0 y₀ • (multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y •
            Abar.toEuclideanLin y₀) := by
        ext y₀; simp [F, smul_smul, mul_comm]
      rw [hrew]
      exact hq_int.aestronglyMeasurable.smul hcont_lin.aestronglyMeasurable
    have hM_mom : ∃ C_mom : ℝ, ∀ y₀,
        multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y * ‖Abar.toEuclideanLin y₀‖ ≤
          C_mom := by
      obtain ⟨c₀, hc₀, hc₀_quad⟩ := posDef_quadratic_coercive hS.inv
      let M₀ : ℝ := max 1 (c₀ / 2)⁻¹
      refine ⟨C_S * ‖y‖ + C_S * M₀, fun y₀ => ?_⟩
      have htri : ‖Abar.toEuclideanLin y₀‖ ≤ ‖y‖ + ‖y - Abar.toEuclideanLin y₀‖ := by
        calc ‖Abar.toEuclideanLin y₀‖ = ‖y - (y - Abar.toEuclideanLin y₀)‖ := by abel_nf
          _ ≤ ‖y‖ + ‖y - Abar.toEuclideanLin y₀‖ := norm_sub_le _ _
      have hdiff_bound :
          multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y *
              ‖y - Abar.toEuclideanLin y₀‖ ≤
            C_S * M₀ := by
        have hquad_le :
            (c₀ / 2) * ‖y - Abar.toEuclideanLin y₀‖ ^ 2 ≤
              ⟪y - Abar.toEuclideanLin y₀,
                S⁻¹.toEuclideanLin (y - Abar.toEuclideanLin y₀)⟫_ℝ / 2 := by
          have := div_le_div_of_nonneg_right
            (hc₀_quad (y - Abar.toEuclideanLin y₀)) (by norm_num : (0 : ℝ) ≤ 2)
          linarith
        have hexp_le :
            Real.exp (-⟪y - Abar.toEuclideanLin y₀,
                S⁻¹.toEuclideanLin (y - Abar.toEuclideanLin y₀)⟫_ℝ / 2) ≤
              Real.exp (-(c₀ / 2) * ‖y - Abar.toEuclideanLin y₀‖ ^ 2) := by
          rw [Real.exp_le_exp]; linarith
        have hpdf_le : multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y ≤
            C_S * Real.exp (-(c₀ / 2) * ‖y - Abar.toEuclideanLin y₀‖ ^ 2) := by
          rw [multivariateGaussianPDFReal_def]
          exact mul_le_mul_of_nonneg_left hexp_le hC_nn
        calc multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y *
              ‖y - Abar.toEuclideanLin y₀‖
            ≤ (C_S * Real.exp (-(c₀ / 2) * ‖y - Abar.toEuclideanLin y₀‖ ^ 2)) *
                ‖y - Abar.toEuclideanLin y₀‖ :=
              mul_le_mul_of_nonneg_right hpdf_le (norm_nonneg _)
          _ = C_S * (‖y - Abar.toEuclideanLin y₀‖ *
                Real.exp (-(c₀ / 2) * ‖y - Abar.toEuclideanLin y₀‖ ^ 2)) := by ring
          _ ≤ C_S * M₀ :=
              mul_le_mul_of_nonneg_left (exp_norm_mul_le (half_pos hc₀) _ (norm_nonneg _)) hC_nn
      calc multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y * ‖Abar.toEuclideanLin y₀‖
          ≤ multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y *
              (‖y‖ + ‖y - Abar.toEuclideanLin y₀‖) :=
            mul_le_mul_of_nonneg_left htri (multivariateGaussianPDFReal_nonneg _ _ _)
        _ = multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y * ‖y‖ +
              multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y *
                ‖y - Abar.toEuclideanLin y₀‖ := by ring
        _ ≤ C_S * ‖y‖ + C_S * M₀ :=
            add_le_add (mul_le_mul_of_nonneg_right (hpdf_const_bound y y₀) (norm_nonneg y))
              hdiff_bound
    obtain ⟨C_mom, hC_mom⟩ := hM_mom
    refine (hq_int.const_mul C_mom).mono' hmeas_mom (ae_of_all _ fun y₀ => ?_)
    simp only [norm_smul, F, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (multivariateGaussianPDFReal_nonneg _ _ _) (hq_nn y₀))]
    calc multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y * q0 y₀ *
          ‖Abar.toEuclideanLin y₀‖
        = (multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y *
            ‖Abar.toEuclideanLin y₀‖) * q0 y₀ := by ring
      _ ≤ C_mom * q0 y₀ := mul_le_mul_of_nonneg_right (hC_mom y₀) (hq_nn y₀)
  have hv_split :
      (∫ y₀, v y y₀) =
        -(noisyMarginalDensity q0 Abar S y) • S⁻¹.toEuclideanLin y +
          S⁻¹.toEuclideanLin (noisyPosteriorFirstMoment q0 Abar S y) := by
    have h1 :
        (fun y₀ => v y y₀) =
          fun y₀ => -(F y y₀) • S⁻¹.toEuclideanLin y +
            Sinv ((F y y₀) • Abar.toEuclideanLin y₀) := by
      ext y₀
      simp only [v, Sinv, Matrix.toEuclideanCLM_apply, map_sub, smul_sub, map_smul, neg_smul]
      abel_nf
    have hint₁ : Integrable (fun y₀ => -(F y y₀) • S⁻¹.toEuclideanLin y) volume :=
      (hF_int.neg).smul_const _
    have hint₂ : Integrable (fun y₀ => Sinv ((F y y₀) • Abar.toEuclideanLin y₀)) volume :=
      Sinv.integrable_comp hAbar_int
    rw [h1, integral_add hint₁ hint₂, integral_smul_const]
    congr 1
    · simp only [F, integral_neg, neg_smul, noisyMarginalDensity]
    · rw [Sinv.integral_comp_comm hAbar_int]
      rfl
  have hm_pos : 0 < noisyMarginalDensity q0 Abar S y :=
    noisyMarginalDensity_pos hS hq_nn hq_int hq_pos y
  have hlog :
      HasGradientAt (fun z => Real.log (noisyMarginalDensity q0 Abar S z))
        ((noisyMarginalDensity q0 Abar S y)⁻¹ • ∫ y₀, v y y₀) y :=
    (Real.hasDerivAt_log hm_pos.ne').comp_hasGradientAt hgrad_marg
  have hsimp_vec :
      (noisyMarginalDensity q0 Abar S y)⁻¹ • ∫ y₀, v y y₀ =
        -S⁻¹.toEuclideanLin y +
          S⁻¹.toEuclideanLin ((noisyMarginalDensity q0 Abar S y)⁻¹ •
            noisyPosteriorFirstMoment q0 Abar S y) := by
    rw [hv_split, smul_add, smul_smul, mul_neg, inv_mul_cancel₀ hm_pos.ne', neg_smul, one_smul,
      map_smul]
  rw [hsimp_vec] at hlog
  exact ⟨hlog, hlog.gradient⟩

/-- Control-sequence score identity (`thm:score_function`, `eq:score_function_control`,
`main.tex:711-717`): specialization of the exact score formula to control sequence densities
`s⁰` under the receding-horizon forward diffusion operator `Ā = cumForwardMat Ã τ`. -/
theorem thm_score_function {s0 : EuclideanSpace ℝ ι → ℝ} {Abar S : Matrix ι ι ℝ}
    (hS : S.PosDef) (hs_nn : ∀ u₀, 0 ≤ s0 u₀) (hs_int : Integrable s0)
    (hs_pos : 0 < ∫ u₀, s0 u₀) (u : EuclideanSpace ℝ ι) :
    ∇ (fun z => Real.log (noisyMarginalDensity s0 Abar S z)) u =
      -S⁻¹.toEuclideanLin u +
        S⁻¹.toEuclideanLin ((noisyMarginalDensity s0 Abar S u)⁻¹ •
          noisyPosteriorFirstMoment s0 Abar S u) :=
  (prop_score_function hS hs_nn hs_int hs_pos u).2

end ScoreIdentity

section ImportanceSamplingRepairAndRefutation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Repaired importance-sampling proposal covariance `Ā⁻¹ Σ Ā⁻¹ᵀ` induced by the Gaussian
reparameterization `Ā y₀ ~ y` (`main.tex:643`). -/
noncomputable def reparamCov (Abar S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Abar⁻¹ * S * Abar⁻¹.transpose

lemma reparamCov_def (Abar S : Matrix ι ι ℝ) :
    reparamCov Abar S = Abar⁻¹ * S * Abar⁻¹.transpose :=
  (rfl)

/-- Erroneous importance-sampling proposal covariance `Āᵀ Σ⁻¹ Ā` stated in `eq:is_score_function`
(`main.tex:613`) and `eq:importance_sampling` (`main.tex:725`), which uses the precision matrix
rather than its inverse. -/
noncomputable def proposedISCov (Abar S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Abar.transpose * S⁻¹ * Abar

lemma proposedISCov_def (Abar S : Matrix ι ι ℝ) :
    proposedISCov Abar S = Abar.transpose * S⁻¹ * Abar :=
  (rfl)

/-- `reparamCov Abar S` is positive definite whenever `S.PosDef` and `det Abar ≠ 0`. -/
lemma reparamCov_posDef {Abar S : Matrix ι ι ℝ} (hS : S.PosDef) (hA : Abar.det ≠ 0) :
    (reparamCov Abar S).PosDef := by
  have hAu : IsUnit Abar.det := isUnit_iff_ne_zero.mpr hA
  let uAinv : (Matrix ι ι ℝ)ˣ :=
    ⟨Abar⁻¹, Abar, Matrix.nonsing_inv_mul Abar hAu, Matrix.mul_nonsing_inv Abar hAu⟩
  have hinj : Function.Injective Abar⁻¹.vecMul :=
    Matrix.vecMul_injective_iff_isUnit.mpr ⟨uAinv, rfl⟩
  simpa [reparamCov, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same hinj

/-- Exact multivariate Gaussian change-of-variables identity:
`N(y | Ā y₀, S) = |det Ā|⁻¹ N(y₀ | Ā⁻¹ y, Ā⁻¹ S Ā⁻¹ᵀ)`. -/
theorem multivariateGaussianPDFReal_reparam {Abar S : Matrix ι ι ℝ}
    (hS : S.PosDef) (hA : Abar.det ≠ 0) (y y₀ : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y =
      |Abar.det|⁻¹ *
        multivariateGaussianPDFReal (Abar⁻¹.toEuclideanLin y) (reparamCov Abar S) y₀ := by
  have hA_unit : IsUnit Abar.det := isUnit_iff_ne_zero.mpr hA
  have hR_inv : (reparamCov Abar S)⁻¹ = Abar.transpose * S⁻¹ * Abar := by
    rw [reparamCov, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
      Matrix.nonsing_inv_nonsing_inv _ hA_unit, Matrix.mul_assoc]
  have hR_det : (reparamCov Abar S).det = (Abar.det ^ 2)⁻¹ * S.det := by
    rw [reparamCov, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv]
    ring
  have hdet_rpow :
      (reparamCov Abar S).det ^ (-(1 : ℝ) / 2) = |Abar.det| * S.det ^ (-(1 : ℝ) / 2) := by
    rw [hR_det, Real.mul_rpow (inv_nonneg.mpr (sq_nonneg _)) hS.det_pos.le]
    have hsq_nn : 0 ≤ Abar.det ^ 2 := sq_nonneg _
    have h1 : ((Abar.det ^ 2)⁻¹) ^ (-(1 : ℝ) / 2) = |Abar.det| := by
      rw [Real.inv_rpow hsq_nn, neg_div, Real.rpow_neg hsq_nn, inv_inv, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq_eq_abs]
    rw [h1]
  have h_quad :
      ⟪y - Abar.toEuclideanLin y₀, S⁻¹.toEuclideanLin (y - Abar.toEuclideanLin y₀)⟫_ℝ =
        ⟪y₀ - Abar⁻¹.toEuclideanLin y,
          (Abar.transpose * S⁻¹ * Abar).toEuclideanLin (y₀ - Abar⁻¹.toEuclideanLin y)⟫_ℝ := by
    set w : EuclideanSpace ℝ ι := Abar⁻¹.toEuclideanLin y - y₀
    have hAy : Abar.toEuclideanLin (Abar⁻¹.toEuclideanLin y) = y := by
      simpa [Matrix.toEuclideanCLM_apply] using
        Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hA y
    have hdiff : y - Abar.toEuclideanLin y₀ = Abar.toEuclideanLin w := by
      simp only [w, map_sub, hAy]
    have hneg : y₀ - Abar⁻¹.toEuclideanLin y = -w := by
      simp [w]
    have hquad_pos :
        ⟪Abar.toEuclideanLin w, S⁻¹.toEuclideanLin (Abar.toEuclideanLin w)⟫_ℝ =
          ⟪w, (Abar.transpose * S⁻¹ * Abar).toEuclideanLin w⟫_ℝ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.inner_toEuclideanLin_toEuclideanLin Abar S⁻¹ w
    rw [hdiff, hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg, hquad_pos]
  have h_abs : |Abar.det| ≠ 0 := abs_ne_zero.mpr hA
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
  dsimp only
  rw [hdet_rpow, hR_inv, h_quad]
  calc (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪y₀ - Abar⁻¹.toEuclideanLin y,
            (Abar.transpose * S⁻¹ * Abar).toEuclideanLin (y₀ - Abar⁻¹.toEuclideanLin y)⟫_ℝ / 2)
      = |Abar.det|⁻¹ * |Abar.det| *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪y₀ - Abar⁻¹.toEuclideanLin y,
              (Abar.transpose * S⁻¹ * Abar).toEuclideanLin
                (y₀ - Abar⁻¹.toEuclideanLin y)⟫_ℝ / 2)) := by
        rw [inv_mul_cancel₀ h_abs, one_mul]
    _ = |Abar.det|⁻¹ *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (|Abar.det| * S.det ^ (-(1 : ℝ) / 2)) *
            Real.exp (-⟪y₀ - Abar⁻¹.toEuclideanLin y,
              (Abar.transpose * S⁻¹ * Abar).toEuclideanLin
                (y₀ - Abar⁻¹.toEuclideanLin y)⟫_ℝ / 2)) := by ring

/-- Exact importance-sampling representation of `noisyMarginalDensity` under proposal covariance
`reparamCov Abar S = Ā⁻¹ S Ā⁻¹ᵀ`. -/
lemma noisyMarginalDensity_eq_reparam_integral {q0 : EuclideanSpace ℝ ι → ℝ}
    {Abar S : Matrix ι ι ℝ} (hS : S.PosDef) (hA : Abar.det ≠ 0) (y : EuclideanSpace ℝ ι) :
    noisyMarginalDensity q0 Abar S y =
      |Abar.det|⁻¹ *
        ∫ y₀, q0 y₀ ∂(multivariateGaussian (Abar⁻¹.toEuclideanLin y) (reparamCov Abar S)) := by
  have hR_pd : (reparamCov Abar S).PosDef := reparamCov_posDef hS hA
  rw [multivariateGaussian_eq_withDensity hR_pd (Abar⁻¹.toEuclideanLin y)]
  have hpdf_eq :
      multivariateGaussianPDF (Abar⁻¹.toEuclideanLin y) (reparamCov Abar S) =
        fun y₀ =>
          ENNReal.ofReal
            (multivariateGaussianPDFReal (Abar⁻¹.toEuclideanLin y) (reparamCov Abar S) y₀) := by
    ext y₀
    rw [multivariateGaussianPDF_def]
  rw [hpdf_eq, integral_withDensity_ofReal
    (measurable_multivariateGaussianPDFReal _ _).aemeasurable
    (ae_of_all _ (multivariateGaussianPDFReal_nonneg _ _))]
  rw [← integral_const_mul, noisyMarginalDensity]
  refine integral_congr_ae (ae_of_all _ fun y₀ => ?_)
  dsimp only
  rw [smul_eq_mul, multivariateGaussianPDFReal_reparam hS hA y y₀, mul_assoc]

/-- Exact importance-sampling representation of `noisyPosteriorFirstMoment` under proposal
covariance `reparamCov Abar S = Ā⁻¹ S Ā⁻¹ᵀ`. -/
lemma noisyPosteriorFirstMoment_eq_reparam_integral {q0 : EuclideanSpace ℝ ι → ℝ}
    {Abar S : Matrix ι ι ℝ} (hS : S.PosDef) (hA : Abar.det ≠ 0) (y : EuclideanSpace ℝ ι) :
    noisyPosteriorFirstMoment q0 Abar S y =
      |Abar.det|⁻¹ •
        ∫ y₀, q0 y₀ • Abar.toEuclideanLin y₀
          ∂(multivariateGaussian (Abar⁻¹.toEuclideanLin y) (reparamCov Abar S)) := by
  have hR_pd : (reparamCov Abar S).PosDef := reparamCov_posDef hS hA
  rw [multivariateGaussian_eq_withDensity hR_pd (Abar⁻¹.toEuclideanLin y)]
  have hpdf_eq :
      multivariateGaussianPDF (Abar⁻¹.toEuclideanLin y) (reparamCov Abar S) =
        fun y₀ =>
          ENNReal.ofReal
            (multivariateGaussianPDFReal (Abar⁻¹.toEuclideanLin y) (reparamCov Abar S) y₀) := by
    ext y₀
    rw [multivariateGaussianPDF_def]
  rw [hpdf_eq, integral_withDensity_ofReal
    (measurable_multivariateGaussianPDFReal _ _).aemeasurable
    (ae_of_all _ (multivariateGaussianPDFReal_nonneg _ _))]
  rw [← integral_smul, noisyPosteriorFirstMoment]
  refine integral_congr_ae (ae_of_all _ fun y₀ => ?_)
  dsimp only
  rw [smul_smul, smul_smul, multivariateGaussianPDFReal_reparam hS hA y y₀, mul_assoc]

/-- Repaired exact importance-sampling score identity: under proposal
`μ_rep = N(Ā⁻¹ y, Ā⁻¹ Σ Ā⁻¹ᵀ)` (`reparamCov Abar S`), the Jacobian factor `|det Ā|⁻¹` cancels
between numerator and denominator, yielding the exact analytical gradient score. -/
theorem score_repaired_is_exact {q0 : EuclideanSpace ℝ ι → ℝ} {Abar S : Matrix ι ι ℝ}
    (hS : S.PosDef) (hA : Abar.det ≠ 0) (hq_nn : ∀ y₀, 0 ≤ q0 y₀) (hq_int : Integrable q0)
    (hq_pos : 0 < ∫ y₀, q0 y₀) (y : EuclideanSpace ℝ ι) :
    ∇ (fun z => Real.log (noisyMarginalDensity q0 Abar S z)) y =
      -S⁻¹.toEuclideanLin y +
        S⁻¹.toEuclideanLin
          ((∫ y₀, q0 y₀ ∂(multivariateGaussian (Abar⁻¹.toEuclideanLin y) (reparamCov Abar S)))⁻¹ •
            ∫ y₀, q0 y₀ • Abar.toEuclideanLin y₀
              ∂(multivariateGaussian (Abar⁻¹.toEuclideanLin y) (reparamCov Abar S))) := by
  rw [(prop_score_function hS hq_nn hq_int hq_pos y).2]
  rw [noisyMarginalDensity_eq_reparam_integral hS hA y,
    noisyPosteriorFirstMoment_eq_reparam_integral hS hA y]
  have h_abs_inv : |Abar.det|⁻¹ ≠ 0 := inv_ne_zero (abs_ne_zero.mpr hA)
  congr 2
  rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ h_abs_inv, mul_one]

/-- Large-sample expectation limit of the paper's importance-sampling score estimator
(`eq:is_score_function`, `main.tex:611-613`; `eq:is_score_function_control`, `main.tex:721-726`)
drawn from the proposed covariance `proposedISCov Abar S = Āᵀ Σ⁻¹ Ā`. -/
noncomputable def proposedISScore (q0 : EuclideanSpace ℝ ι → ℝ)
    (Abar S : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  -S⁻¹.toEuclideanLin y +
    S⁻¹.toEuclideanLin
      ((∫ y₀, q0 y₀ ∂(multivariateGaussian (Abar⁻¹.toEuclideanLin y)
          (proposedISCov Abar S)))⁻¹ •
        ∫ y₀, q0 y₀ • Abar.toEuclideanLin y₀
          ∂(multivariateGaussian (Abar⁻¹.toEuclideanLin y) (proposedISCov Abar S)))

lemma proposedISScore_def (q0 : EuclideanSpace ℝ ι → ℝ)
    (Abar S : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    proposedISScore q0 Abar S y =
      -S⁻¹.toEuclideanLin y +
        S⁻¹.toEuclideanLin
          ((∫ y₀, q0 y₀ ∂(multivariateGaussian (Abar⁻¹.toEuclideanLin y)
              (proposedISCov Abar S)))⁻¹ •
            ∫ y₀, q0 y₀ • Abar.toEuclideanLin y₀
              ∂(multivariateGaussian (Abar⁻¹.toEuclideanLin y) (proposedISCov Abar S))) :=
  (rfl)

/-- Inverse of a nonzero scalar multiple of the identity matrix. -/
lemma inv_smul_one {a : ℝ} (ha : a ≠ 0) :
    (a • (1 : Matrix ι ι ℝ))⁻¹ = a⁻¹ • (1 : Matrix ι ι ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ ha, one_smul]

private lemma inner_smul_one_toEuclideanLin (r : ℝ) (z : EuclideanSpace ℝ ι) :
    ⟪z, (r • (1 : Matrix ι ι ℝ)).toEuclideanLin z⟫_ℝ = r * ‖z‖ ^ 2 := by
  simp only [map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
    real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- Symmetry in `(m, x)` of an isotropic multivariate Gaussian PDF. -/
lemma multivariateGaussianPDFReal_symm_smul_one (b : ℝ)
    (m x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m (b • 1) x = multivariateGaussianPDFReal x (b • 1) m := by
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
  dsimp only
  have hquad :
      ⟪x - m, (b • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - m)⟫_ℝ =
        ⟪m - x, (b • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (m - x)⟫_ℝ := by
    have hneg : x - m = -(m - x) := by abel
    rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [hquad]

private lemma scalar_quad_complete_square {a b nx n₁ n₂ ix₁ ix₂ i₁₂ : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    a⁻¹ * (nx - 2 * ix₁ + n₁) + b⁻¹ * (nx - 2 * ix₂ + n₂) =
      (a + b)⁻¹ * (n₂ - 2 * i₁₂ + n₁) +
        (a⁻¹ + b⁻¹) *
          (nx - 2 * ((a * b / (a + b)) * (a⁻¹ * ix₁ + b⁻¹ * ix₂)) +
            (a * b / (a + b)) ^ 2 *
              (a⁻¹ ^ 2 * n₁ + 2 * (a⁻¹ * b⁻¹) * i₁₂ + b⁻¹ ^ 2 * n₂)) := by
  set c : ℝ := a * b / (a + b)
  have h1 : (a⁻¹ + b⁻¹) * c = 1 := by simp only [c]; field_simp [ha, hb, hab]; ring
  have h2 : (a + b)⁻¹ + c * a⁻¹ ^ 2 = a⁻¹ := by simp only [c]; field_simp [ha, hb, hab]
  have h3 : (a + b)⁻¹ + c * b⁻¹ ^ 2 = b⁻¹ := by simp only [c]; field_simp [ha, hb, hab]; ring
  have h4 : (a + b)⁻¹ - c * (a⁻¹ * b⁻¹) = 0 := by simp only [c]; field_simp [ha, hb, hab]; ring
  calc a⁻¹ * (nx - 2 * ix₁ + n₁) + b⁻¹ * (nx - 2 * ix₂ + n₂)
      = (a⁻¹ + b⁻¹) * nx - 2 * (a⁻¹ * ix₁ + b⁻¹ * ix₂) + a⁻¹ * n₁ + b⁻¹ * n₂ := by ring
    _ = (a⁻¹ + b⁻¹) * nx - 2 * ((a⁻¹ + b⁻¹) * c) * (a⁻¹ * ix₁ + b⁻¹ * ix₂) +
          ((a + b)⁻¹ + c * a⁻¹ ^ 2) * n₁ + ((a + b)⁻¹ + c * b⁻¹ ^ 2) * n₂ -
          2 * ((a + b)⁻¹ - c * (a⁻¹ * b⁻¹)) * i₁₂ := by rw [h1, h2, h3, h4]; ring
    _ = (a + b)⁻¹ * (n₂ - 2 * i₁₂ + n₁) +
          (a⁻¹ + b⁻¹) *
            (nx - 2 * (c * (a⁻¹ * ix₁ + b⁻¹ * ix₂)) +
              c ^ 2 * (a⁻¹ ^ 2 * n₁ + 2 * (a⁻¹ * b⁻¹) * i₁₂ + b⁻¹ ^ 2 * n₂)) := by
        calc _ = (a⁻¹ + b⁻¹) * nx - 2 * ((a⁻¹ + b⁻¹) * c) * (a⁻¹ * ix₁ + b⁻¹ * ix₂) +
              ((a + b)⁻¹ + ((a⁻¹ + b⁻¹) * c) * c * a⁻¹ ^ 2) * n₁ +
              ((a + b)⁻¹ + ((a⁻¹ + b⁻¹) * c) * c * b⁻¹ ^ 2) * n₂ -
              2 * ((a + b)⁻¹ - ((a⁻¹ + b⁻¹) * c) * c * (a⁻¹ * b⁻¹)) * i₁₂ := by
              rw [h1]
              ring
          _ = _ := by ring

private lemma multivariateGaussianPDFReal_mul_smul_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (m₁ m₂ x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m₁ (a • 1) x * multivariateGaussianPDFReal m₂ (b • 1) x =
      multivariateGaussianPDFReal m₁ ((a + b) • 1) m₂ *
        multivariateGaussianPDFReal (((a⁻¹ + b⁻¹)⁻¹) • (a⁻¹ • m₁ + b⁻¹ • m₂))
          (((a⁻¹ + b⁻¹)⁻¹) • 1) x := by
  let c : ℝ := (a⁻¹ + b⁻¹)⁻¹
  let mp : EuclideanSpace ℝ ι := c • (a⁻¹ • m₁ + b⁻¹ • m₂)
  have hc_pos : 0 < c := by positivity
  have hab_pos : 0 < a + b := add_pos ha hb
  have hc_eq : c = (a * b) / (a + b) := by
    simp only [c]
    field_simp [ha.ne', hb.ne', hab_pos.ne']
    ring
  have hc_mul : (a + b) * c = a * b := by
    rw [hc_eq]
    field_simp [hab_pos.ne']
  have hdet_eq :
      ((a • (1 : Matrix ι ι ℝ)).det ^ (-(1 : ℝ) / 2)) *
          ((b • (1 : Matrix ι ι ℝ)).det ^ (-(1 : ℝ) / 2)) =
        (((a + b) • (1 : Matrix ι ι ℝ)).det ^ (-(1 : ℝ) / 2)) *
          ((c • (1 : Matrix ι ι ℝ)).det ^ (-(1 : ℝ) / 2)) := by
    simp only [Matrix.det_smul, Matrix.det_one, mul_one]
    rw [← Real.mul_rpow (pow_nonneg ha.le _) (pow_nonneg hb.le _),
      ← Real.mul_rpow (pow_nonneg hab_pos.le _) (pow_nonneg hc_pos.le _)]
    congr 1
    rw [← mul_pow, ← mul_pow, hc_mul]
  have hquad_eq :
      ⟪x - m₁, (a • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - m₁)⟫_ℝ +
          ⟪x - m₂, (b • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - m₂)⟫_ℝ =
        ⟪m₂ - m₁, ((a + b) • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (m₂ - m₁)⟫_ℝ +
          ⟪x - mp, (c • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - mp)⟫_ℝ := by
    rw [inv_smul_one ha.ne', inv_smul_one hb.ne', inv_smul_one hab_pos.ne',
      inv_smul_one hc_pos.ne']
    simp only [inner_smul_one_toEuclideanLin, norm_sub_sq_real]
    have hnorm_mp : ‖mp‖ ^ 2 = c ^ 2 * (a⁻¹ ^ 2 * ‖m₁‖ ^ 2 +
        2 * (a⁻¹ * b⁻¹) * ⟪m₁, m₂⟫_ℝ + b⁻¹ ^ 2 * ‖m₂‖ ^ 2) := by
      simp only [mp, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow, norm_add_sq_real]
      simp only [Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
        Real.norm_of_nonneg (inv_nonneg.mpr hb.le), real_inner_smul_left, real_inner_smul_right]
      ring
    have hinner_xmp : ⟪x, mp⟫_ℝ = c * (a⁻¹ * ⟪x, m₁⟫_ℝ + b⁻¹ * ⟪x, m₂⟫_ℝ) := by
      simp only [mp, inner_smul_right, inner_add_right]
    have hcomm : ⟪m₂, m₁⟫_ℝ = ⟪m₁, m₂⟫_ℝ := real_inner_comm m₁ m₂
    have hc_inv : c⁻¹ = a⁻¹ + b⁻¹ := inv_inv (a⁻¹ + b⁻¹)
    rw [hnorm_mp, hinner_xmp, hcomm, hc_inv, hc_eq]
    exact scalar_quad_complete_square ha.ne' hb.ne' hab_pos.ne'
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def,
    multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
  dsimp only
  calc ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (a • (1 : Matrix ι ι ℝ)).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪x - m₁, (a • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - m₁)⟫_ℝ / 2)) *
        ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (b • (1 : Matrix ι ι ℝ)).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪x - m₂, (b • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - m₂)⟫_ℝ / 2))
      = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
          (((a • (1 : Matrix ι ι ℝ)).det ^ (-(1 : ℝ) / 2)) *
            ((b • (1 : Matrix ι ι ℝ)).det ^ (-(1 : ℝ) / 2))) *
          Real.exp (-(⟪x - m₁, (a • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - m₁)⟫_ℝ +
            ⟪x - m₂, (b • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - m₂)⟫_ℝ) / 2) := by
        have hexp_lhs :
            Real.exp (-⟪x - m₁, (a • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - m₁)⟫_ℝ / 2) *
              Real.exp (-⟪x - m₂, (b • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - m₂)⟫_ℝ / 2) =
              Real.exp (-(⟪x - m₁, (a • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - m₁)⟫_ℝ +
                ⟪x - m₂, (b • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - m₂)⟫_ℝ) / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [← hexp_lhs]
        ring
    _ = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
          ((((a + b) • (1 : Matrix ι ι ℝ)).det ^ (-(1 : ℝ) / 2)) *
            ((c • (1 : Matrix ι ι ℝ)).det ^ (-(1 : ℝ) / 2))) *
          Real.exp (-(⟪m₂ - m₁, ((a + b) • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (m₂ - m₁)⟫_ℝ +
            ⟪x - mp, (c • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - mp)⟫_ℝ) / 2) := by
        rw [hdet_eq, hquad_eq]
    _ = ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
          ((a + b) • (1 : Matrix ι ι ℝ)).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪m₂ - m₁,
            ((a + b) • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (m₂ - m₁)⟫_ℝ / 2)) *
        ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (c • (1 : Matrix ι ι ℝ)).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪x - mp, (c • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - mp)⟫_ℝ / 2)) := by
        have hexp_split :
            Real.exp (-(⟪m₂ - m₁,
                ((a + b) • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (m₂ - m₁)⟫_ℝ +
              ⟪x - mp, (c • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - mp)⟫_ℝ) / 2) =
              Real.exp (-⟪m₂ - m₁,
                ((a + b) • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (m₂ - m₁)⟫_ℝ / 2) *
              Real.exp (-⟪x - mp,
                (c • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - mp)⟫_ℝ / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp_split]
        ring

/-- Normalized Gaussian PDF integrates to `1` over `EuclideanSpace ℝ ι`. -/
lemma integral_multivariateGaussianPDFReal_eq_one {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m : EuclideanSpace ℝ ι) :
    ∫ x : EuclideanSpace ℝ ι, multivariateGaussianPDFReal m S x = 1 := by
  have h_eq : (∫ x : EuclideanSpace ℝ ι, multivariateGaussianPDFReal m S x) =
      ∫ _x : EuclideanSpace ℝ ι, (1 : ℝ) ∂(multivariateGaussian m S) := by
    rw [multivariateGaussian_eq_withDensity hS m]
    have hpdf : multivariateGaussianPDF m S =
        fun x => ENNReal.ofReal (multivariateGaussianPDFReal m S x) := by
      ext x; rw [multivariateGaussianPDF_def]
    rw [hpdf, integral_withDensity_ofReal
      (measurable_multivariateGaussianPDFReal _ _).aemeasurable
      (ae_of_all _ (multivariateGaussianPDFReal_nonneg _ _))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp
  rw [h_eq, integral_const, smul_eq_mul, mul_one]
  simp [Measure.real, measure_univ]

/-- First moment of a multivariate Gaussian PDF equals its mean `m`. -/
lemma integral_multivariateGaussianPDFReal_smul_id {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m : EuclideanSpace ℝ ι) :
    ∫ x : EuclideanSpace ℝ ι, multivariateGaussianPDFReal m S x • x = m := by
  have h_eq : (∫ x : EuclideanSpace ℝ ι, multivariateGaussianPDFReal m S x • x) =
      ∫ x : EuclideanSpace ℝ ι, x ∂(multivariateGaussian m S) := by
    rw [multivariateGaussian_eq_withDensity hS m]
    have hpdf : multivariateGaussianPDF m S =
        fun x => ENNReal.ofReal (multivariateGaussianPDFReal m S x) := by
      ext x; rw [multivariateGaussianPDF_def]
    rw [hpdf, integral_withDensity_ofReal
      (measurable_multivariateGaussianPDFReal _ _).aemeasurable
      (ae_of_all _ (multivariateGaussianPDFReal_nonneg _ _))]
  rw [h_eq, integral_id_multivariateGaussian]

/-- Product integral of two isotropic multivariate Gaussian PDFs. -/
lemma integral_multivariateGaussianPDFReal_smul_one_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (m₁ m₂ : EuclideanSpace ℝ ι) :
    (∫ x : EuclideanSpace ℝ ι,
        multivariateGaussianPDFReal m₁ (a • 1) x * multivariateGaussianPDFReal m₂ (b • 1) x) =
      multivariateGaussianPDFReal m₁ ((a + b) • 1) m₂ := by
  let c : ℝ := (a⁻¹ + b⁻¹)⁻¹
  let mp : EuclideanSpace ℝ ι := c • (a⁻¹ • m₁ + b⁻¹ • m₂)
  have hc_pd : (c • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul (by positivity)
  have hfun :
      (fun x : EuclideanSpace ℝ ι =>
        multivariateGaussianPDFReal m₁ (a • 1) x * multivariateGaussianPDFReal m₂ (b • 1) x) =
      fun x =>
        multivariateGaussianPDFReal m₁ ((a + b) • 1) m₂ *
          multivariateGaussianPDFReal mp (c • 1) x := by
    ext x
    exact multivariateGaussianPDFReal_mul_smul_one ha hb m₁ m₂ x
  rw [hfun, integral_const_mul, integral_multivariateGaussianPDFReal_eq_one hc_pd mp, mul_one]

/-- First-moment product integral of two isotropic multivariate Gaussian PDFs. -/
lemma integral_multivariateGaussianPDFReal_smul_one_mul_smul {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (m₁ m₂ : EuclideanSpace ℝ ι) :
    (∫ x : EuclideanSpace ℝ ι,
        (multivariateGaussianPDFReal m₁ (a • 1) x * multivariateGaussianPDFReal m₂ (b • 1) x) • x) =
      multivariateGaussianPDFReal m₁ ((a + b) • 1) m₂ •
        (((a⁻¹ + b⁻¹)⁻¹) • (a⁻¹ • m₁ + b⁻¹ • m₂)) := by
  let c : ℝ := (a⁻¹ + b⁻¹)⁻¹
  let mp : EuclideanSpace ℝ ι := c • (a⁻¹ • m₁ + b⁻¹ • m₂)
  have hc_pd : (c • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul (by positivity)
  have hfun :
      (fun x : EuclideanSpace ℝ ι =>
        (multivariateGaussianPDFReal m₁ (a • 1) x * multivariateGaussianPDFReal m₂ (b • 1) x) •
          x) =
      fun x =>
        multivariateGaussianPDFReal m₁ ((a + b) • 1) m₂ •
          (multivariateGaussianPDFReal mp (c • 1) x • x) := by
    ext x
    rw [smul_smul, multivariateGaussianPDFReal_mul_smul_one ha hb m₁ m₂ x]
  rw [hfun, integral_smul, integral_multivariateGaussianPDFReal_smul_id hc_pd mp]

end ImportanceSamplingRepairAndRefutation

section ScoreCounterexample

/-- Formal disproof of the importance-sampling proposal covariance and score approximation in
`prop:score_function` (`eq:is_score_function`, `main.tex:609-613`, `643`): on
`EuclideanSpace ℝ (Fin 1)` with `Ā = I`, `S = 2 I`, `q⁰ = N(0, I)`, and `y = (1)` (satisfying
every hypothesis of `prop_score_function` and `det Ā ≠ 0`), (1) the paper's IS proposal covariance
`proposedISCov Ā S = (1/2) I` disagrees with `reparamCov Ā S = 2 I` and induces a distinct
Gaussian proposal measure, and (2) the IS estimator limit `proposedISScore q⁰ Ā S y = (-1/6) y`
disagrees with the true gradient score `(-1/3) y`. -/
theorem prop_score_function_is_refuted :
    let Abar : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let q0 : EuclideanSpace ℝ (Fin 1) → ℝ := multivariateGaussianPDFReal 0 1
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    S.PosDef ∧ Abar.det ≠ 0 ∧
    (∀ y₀, 0 ≤ q0 y₀) ∧ Integrable q0 ∧ (0 < ∫ y₀, q0 y₀) ∧
    proposedISCov Abar S ≠ reparamCov Abar S ∧
    multivariateGaussian (Abar⁻¹.toEuclideanLin y) (proposedISCov Abar S) ≠
      multivariateGaussian (Abar⁻¹.toEuclideanLin y) (reparamCov Abar S) ∧
    proposedISScore q0 Abar S y ≠
      ∇ (fun z => Real.log (noisyMarginalDensity q0 Abar S z)) y := by
  let Abar : Matrix (Fin 1) (Fin 1) ℝ := 1
  let S : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  let q0 : EuclideanSpace ℝ (Fin 1) → ℝ := multivariateGaussianPDFReal 0 1
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have hS_pd : S.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hA_det : Abar.det ≠ 0 := by simp [Abar]
  have hq_nn : ∀ y₀, 0 ≤ q0 y₀ := multivariateGaussianPDFReal_nonneg 0 1
  have hq_int : Integrable q0 := by
    have h1_pd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
    have h_meas :=
      TauCeti.Probability.integrable_of_eq_withDensity
        (ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1)
        (μ := volume) (ρ := q0)
        (by
          rw [multivariateGaussian_eq_withDensity h1_pd 0]
          congr 1
          ext x
          rw [multivariateGaussianPDF_def])
        (measurable_multivariateGaussianPDFReal 0 1).aemeasurable
        (ae_of_all _ hq_nn)
    exact h_meas
  have hq_int_one : ∫ y₀, q0 y₀ = 1 :=
    integral_multivariateGaussianPDFReal_eq_one Matrix.PosDef.one 0
  have hq_pos : 0 < ∫ y₀, q0 y₀ := by rw [hq_int_one]; exact one_pos
  have hprop_cov : proposedISCov Abar S = ((1 / 2 : ℝ) • 1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [proposedISCov]
    simp only [Abar, S, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rw [inv_smul_one (by norm_num)]
    norm_num
  have hrep_cov : reparamCov Abar S = ((2 : ℝ) • 1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [reparamCov]
    simp [Abar, S]
  have hcov_ne : proposedISCov Abar S ≠ reparamCov Abar S := by
    rw [hprop_cov, hrep_cov]
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    norm_num at h00
  have hmeas_ne :
      multivariateGaussian (Abar⁻¹.toEuclideanLin y) (proposedISCov Abar S) ≠
        multivariateGaussian (Abar⁻¹.toEuclideanLin y) (reparamCov Abar S) := by
    intro heq
    have hbil := congrArg (fun ν => covarianceBilin ν y y) heq
    have hprop_psd : (proposedISCov Abar S).PosSemidef := by
      rw [hprop_cov]
      exact (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)).posSemidef
    have hrep_psd : (reparamCov Abar S).PosSemidef := (reparamCov_posDef hS_pd hA_det).posSemidef
    rw [covarianceBilin_multivariateGaussian hprop_psd,
      covarianceBilin_multivariateGaussian hrep_psd, hprop_cov, hrep_cov] at hbil
    have h0 :
        dotProduct y.ofLp (((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec y.ofLp) =
          1 / 2 := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
      simp [y, dotProduct]
    have h1 :
        dotProduct y.ofLp (((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec y.ofLp) = 2 := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
      simp [y, dotProduct]
    change dotProduct y.ofLp _ = dotProduct y.ofLp _ at hbil
    linarith
  have h_true_score :
      ∇ (fun z => Real.log (noisyMarginalDensity q0 Abar S z)) y = (-(1 / 3 : ℝ)) • y := by
    rw [(prop_score_function hS_pd hq_nn hq_int hq_pos y).2]
    have h_marg : noisyMarginalDensity q0 Abar S y =
        multivariateGaussianPDFReal 0 ((3 : ℝ) • 1) y := by
      rw [noisyMarginalDensity]
      have hfun :
          (fun y₀ : EuclideanSpace ℝ (Fin 1) =>
            multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y * q0 y₀) =
          fun y₀ =>
            multivariateGaussianPDFReal 0 ((1 : ℝ) • 1) y₀ *
              multivariateGaussianPDFReal y ((2 : ℝ) • 1) y₀ := by
        ext y₀
        simp only [Abar, S, q0, Matrix.toLpLin_one, LinearMap.id_coe, id_eq, one_smul]
        rw [multivariateGaussianPDFReal_symm_smul_one 2 y₀ y, mul_comm]
      rw [hfun, integral_multivariateGaussianPDFReal_smul_one_mul one_pos (by norm_num) 0 y]
      norm_num
    have h_mom : noisyPosteriorFirstMoment q0 Abar S y =
        multivariateGaussianPDFReal 0 ((3 : ℝ) • 1) y • ((1 / 3 : ℝ) • y) := by
      rw [noisyPosteriorFirstMoment]
      have hfun :
          (fun y₀ : EuclideanSpace ℝ (Fin 1) =>
            (multivariateGaussianPDFReal (Abar.toEuclideanLin y₀) S y * q0 y₀) •
              Abar.toEuclideanLin y₀) =
          fun y₀ =>
            (multivariateGaussianPDFReal 0 ((1 : ℝ) • 1) y₀ *
              multivariateGaussianPDFReal y ((2 : ℝ) • 1) y₀) • y₀ := by
        ext y₀
        simp only [Abar, S, q0, Matrix.toLpLin_one, LinearMap.id_coe, id_eq, one_smul]
        rw [multivariateGaussianPDFReal_symm_smul_one 2 y₀ y, mul_comm]
      rw [hfun,
        integral_multivariateGaussianPDFReal_smul_one_mul_smul one_pos (by norm_num) 0 y]
      simp only [smul_smul, smul_zero, zero_add]
      rw [show (1 : ℝ) + 2 = 3 by norm_num]
      congr 2
      norm_num
    rw [h_marg, h_mom]
    have hZ_ne : multivariateGaussianPDFReal 0 ((3 : ℝ) • 1) y ≠ 0 :=
      (multivariateGaussianPDFReal_pos
        (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 3)).det_pos 0 y).ne'
    rw [smul_smul, inv_mul_cancel₀ hZ_ne, one_smul]
    simp only [S, inv_smul_one (by norm_num : (2 : ℝ) ≠ 0), map_smul, Matrix.toLpLin_one,
      LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_smul, ← neg_smul, ← add_smul]
    congr 1
    norm_num
  have h_prop_score : proposedISScore q0 Abar S y = (-(1 / 6 : ℝ)) • y := by
    rw [proposedISScore, hprop_cov]
    have hAy : Abar⁻¹.toEuclideanLin y = y := by
      simp [Abar]
    rw [hAy]
    have hprop_pd : (((1 / 2 : ℝ) • 1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (by norm_num)
    have hwith :
        multivariateGaussian y ((1 / 2 : ℝ) • 1 : Matrix (Fin 1) (Fin 1) ℝ) =
          volume.withDensity (fun y₀ =>
            ENNReal.ofReal (multivariateGaussianPDFReal y ((1 / 2 : ℝ) • 1) y₀)) := by
      rw [multivariateGaussian_eq_withDensity hprop_pd y]
      congr 1
      ext y₀
      rw [multivariateGaussianPDF_def]
    rw [hwith]
    have hden :
        (∫ y₀, q0 y₀ ∂(volume.withDensity fun y₀ =>
            ENNReal.ofReal (multivariateGaussianPDFReal y ((1 / 2 : ℝ) • 1) y₀))) =
          multivariateGaussianPDFReal 0 ((3 / 2 : ℝ) • 1) y := by
      rw [integral_withDensity_ofReal
        (measurable_multivariateGaussianPDFReal _ _).aemeasurable
        (ae_of_all _ (multivariateGaussianPDFReal_nonneg _ _))]
      have hfun :
          (fun y₀ : EuclideanSpace ℝ (Fin 1) =>
            multivariateGaussianPDFReal y ((1 / 2 : ℝ) • 1) y₀ • q0 y₀) =
          fun y₀ =>
            multivariateGaussianPDFReal 0 ((1 : ℝ) • 1) y₀ *
              multivariateGaussianPDFReal y ((1 / 2 : ℝ) • 1) y₀ := by
        ext y₀
        simp only [q0, one_smul, smul_eq_mul, mul_comm]
      rw [hfun, integral_multivariateGaussianPDFReal_smul_one_mul one_pos (by norm_num) 0 y]
      norm_num
    have hnum :
        (∫ y₀, q0 y₀ • Abar.toEuclideanLin y₀ ∂(volume.withDensity fun y₀ =>
            ENNReal.ofReal (multivariateGaussianPDFReal y ((1 / 2 : ℝ) • 1) y₀))) =
          multivariateGaussianPDFReal 0 ((3 / 2 : ℝ) • 1) y • ((2 / 3 : ℝ) • y) := by
      rw [integral_withDensity_ofReal
        (measurable_multivariateGaussianPDFReal _ _).aemeasurable
        (ae_of_all _ (multivariateGaussianPDFReal_nonneg _ _))]
      have hfun :
          (fun y₀ : EuclideanSpace ℝ (Fin 1) =>
            multivariateGaussianPDFReal y ((1 / 2 : ℝ) • 1) y₀ • (q0 y₀ • Abar.toEuclideanLin y₀)) =
          fun y₀ =>
            (multivariateGaussianPDFReal 0 ((1 : ℝ) • 1) y₀ *
              multivariateGaussianPDFReal y ((1 / 2 : ℝ) • 1) y₀) • y₀ := by
        ext y₀
        simp only [q0, Abar, Matrix.toLpLin_one, LinearMap.id_coe, id_eq, one_smul, smul_smul,
          mul_comm]
      rw [hfun,
        integral_multivariateGaussianPDFReal_smul_one_mul_smul one_pos (by norm_num) 0 y]
      simp only [smul_smul, smul_zero, zero_add]
      rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
      congr 2
      norm_num
    rw [hden, hnum]
    have hZ_ne : multivariateGaussianPDFReal 0 ((3 / 2 : ℝ) • 1) y ≠ 0 :=
      (multivariateGaussianPDFReal_pos
        (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 3 / 2)).det_pos 0 y).ne'
    rw [smul_smul, inv_mul_cancel₀ hZ_ne, one_smul]
    simp only [S, inv_smul_one (by norm_num : (2 : ℝ) ≠ 0), map_smul, Matrix.toLpLin_one,
      LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_smul, ← neg_smul, ← add_smul]
    congr 1
    norm_num
  have hscore_ne :
      proposedISScore q0 Abar S y ≠
        ∇ (fun z => Real.log (noisyMarginalDensity q0 Abar S z)) y := by
    rw [h_true_score, h_prop_score]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) heq
    simp [y] at h0
  exact ⟨hS_pd, hA_det, hq_nn, hq_int, hq_pos, hcov_ne, hmeas_ne, hscore_ne⟩

/-- Formal disproof of the importance-sampling proposal covariance and score approximation in
`thm:score_function` (`eq:is_score_function_control`, `eq:importance_sampling`,
`main.tex:720-726`): instantiating the receding-horizon forward chain (`ForwardDiffusion`) at
`τ = 1`, `Ã = 0`, `B = √2 I` gives `Ā = cumForwardMat Ã 1 = I` and
`S = forwardCov Ã B 1 = 2 I`, where `proposedISCov Ā S ≠ reparamCov Ā S` and `proposedISScore`
disagrees with the true gradient score of `s^τ`. -/
theorem thm_score_function_is_refuted :
    let A_tilde : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 0
    let B : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => √2 • 1
    let Abar : Matrix (Fin 1) (Fin 1) ℝ := cumForwardMat A_tilde 1
    let S : Matrix (Fin 1) (Fin 1) ℝ := forwardCov A_tilde B 1
    let s0 : EuclideanSpace ℝ (Fin 1) → ℝ := multivariateGaussianPDFReal 0 1
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    S.PosDef ∧ Abar.det ≠ 0 ∧
    proposedISCov Abar S ≠ reparamCov Abar S ∧
    proposedISScore s0 Abar S u ≠
      ∇ (fun z => Real.log (noisyMarginalDensity s0 Abar S z)) u := by
  have hA_eq : cumForwardMat (fun _ : ℕ => (0 : Matrix (Fin 1) (Fin 1) ℝ)) 1 = 1 := by
    simp [cumForwardMat_succ, cumForwardMat_zero]
  have hB_sq : (√2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
      (√2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)).transpose = (2 : ℝ) • 1 := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, Real.mul_self_sqrt (by norm_num)]
  have hS_eq : forwardCov (fun _ : ℕ => (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : ℕ => √2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 = (2 : ℝ) • 1 := by
    rw [forwardCov_succ, forwardCov_zero, hB_sq]
    simp
  obtain ⟨hS_pd, hA_det, _, _, _, hcov_ne, _, hscore_ne⟩ := prop_score_function_is_refuted
  dsimp only
  rw [hA_eq, hS_eq]
  exact ⟨hS_pd, hA_det, hcov_ne, hscore_ne⟩

end ScoreCounterexample

end Papers.arxiv_2502_09918
