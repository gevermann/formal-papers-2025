module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alen Alexanderian, Hugo Díaz, Vishwas Rao,
   Arvind K. Saibaba, "Optimal sensor placement under model uncertainty in the weak-constraint
   4D-Var framework", arXiv:2502.00150, https://arxiv.org/abs/2502.00150. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Papers.arxiv_2502_00150.AssimilationSetup

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Expected Information Gain and Alternative Formulations for WC4D-Var

This module formalizes Section 3.1 and Section 3.2 of Alexanderian, Díaz, Rao, and Saibaba
(`arXiv:2502.00150`):

- Exact closed-form Gaussian Expected Information Gain (EIG) as the marginal-data expectation of
  the Kullback–Leibler divergence from the forecast prior to the Bayesian posterior, together
  with the scaled
  D-optimality criterion `\phi_{\mathrm{EIG}} = 2\,\mathrm{EIG} = \log\det(\Gamma_{\mathrm{pr}}
  \Gamma_{\mathrm{post}}^{-1})`.
- Preconditioned formulation: `\phi_{\mathrm{EIG}} = \log\det(I + A A^\top) = \log\det(I +
  A^\top A)` for
  `A = \Gamma_{\mathrm{mod}}^{1/2} L^{-\top} H^\top \Gamma_R^{-1/2}`.
- Unpreconditioned formulation:
  `\phi_{\mathrm{EIG}} = \log\det(\Gamma_{\mathrm{post}}^{-1}) + C_U` with
  `C_U = \log\det(\Gamma_{\mathrm{pr}})`.
- Saddle-Point Formulation I: `3 × 3` block matrix `W_I`, explicit block
  `LDL^\top` congruence factorization, determinant identity
  `|det W_I| = det(\Gamma_{\mathrm{mod}}) det(\Gamma_R) det(\Gamma_{\mathrm{post}}^{-1})`, and
  corrected EIG identity `\phi_{\mathrm{EIG}} = \log|det W_I| - C_I` with
  `C_I = \log\det(\Gamma_R)`.
- Saddle-Point Formulation II: `2 × 2` block matrix `W_{II}`, explicit block
  `LDL^\top` congruence factorization, determinant identity
  `|det W_{II}| = det(\Gamma_{\mathrm{mod}}) det(\Gamma_{\mathrm{post}}^{-1})`, and exact equality
  `\phi_{\mathrm{EIG}} = \log|det W_{II}|`.

## Source correspondence

- `3eig.tex`:
  - `\label{eqn:eig}`, `\label{eq:D_optimal}`:
    `marginalDataCov`, `wcExpectedInfoGain`, `wcExpectedInfoGain_eq_neg_half_log_det`.
  - `\label{eqn:criterion}`: `wcCriterion`, `wcCriterion_eq_two_mul_eig`.
  - `\label{eq:Stable_D-optimality}`, `\label{def:A}`: `precondObsMatrix`,
    `wcCriterion_eq_precond_log_det`, `wcCriterion_eq_log_det_one_add_mul_transpose`,
    `wcCriterion_eq_log_det_one_add_transpose_mul`.
  - `\label{eqn:unprec}`: `unprecondConst`, `wcCriterion_eq_unprecond`.
  - `\label{eq:Saddle1}`: `saddleMatrixI`, `saddleMatrixI_congruence`, `abs_det_saddleMatrixI`,
    `saddleConstI`, `wcCriterion_eq_saddleI`.
  - `\label{eq:Saddle2}`: `saddleMatrixII`, `saddleMatrixII_congruence`,
    `abs_det_saddleMatrixII`, `wcCriterion_eq_saddleII`.

## Formalization Notes

In `3eig.tex` line 148 (and `4eval.tex` line 21), the paper writes
`\phi_{\mathrm{EIG}} = \log|\det W_I| + C_I` with `C_I = \log\det(\Gamma_R)`. Because
`|\det W_I| = \det(\Gamma_{\mathrm{mod}}) \det(\Gamma_R) \det(\Gamma_{\mathrm{post}}^{-1})` and
`\phi_{\mathrm{EIG}} = \log(\det(\Gamma_{\mathrm{mod}}) \det(\Gamma_{\mathrm{post}}^{-1}))`, the
exact identity is `\phi_{\mathrm{EIG}} = \log|\det W_I| - C_I` (`wcCriterion_eq_saddleI`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2502_00150

section LinearGaussianEIG

private lemma linearGaussian_postPrecision_posDef
    {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
    (Γpr : Matrix d d ℝ) (hΓpr : Γpr.PosDef)
    (H : Matrix m d ℝ) (ΓR : Matrix m m ℝ) (hΓR : ΓR.PosDef) :
    (Hᵀ * ΓR⁻¹ * H + Γpr⁻¹).PosDef := by
  have hobs : (Hᵀ * ΓR⁻¹ * H).PosSemidef := by
    have h := hΓR.inv.posSemidef.conjTranspose_mul_mul_same H
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  rw [add_comm]
  exact hΓpr.inv.add_posSemidef hobs

private lemma linearGaussian_postMean_sub_priorMean
    {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
    (μpr : d → ℝ) (Γpr : Matrix d d ℝ) (hΓpr : Γpr.PosDef)
    (H : Matrix m d ℝ) (ΓR : Matrix m m ℝ) (hΓR : ΓR.PosDef) (y : m → ℝ) :
    let Ppost := Hᵀ * ΓR⁻¹ * H + Γpr⁻¹
    let Γpost := Ppost⁻¹
    let μpost := Γpost *ᵥ (Hᵀ *ᵥ (ΓR⁻¹ *ᵥ y) + Γpr⁻¹ *ᵥ μpr)
    let μY := H *ᵥ μpr
    μpost - μpr = (Γpost * Hᵀ * ΓR⁻¹) *ᵥ (y - μY) := by
  intro Ppost Γpost μpost μY
  have hPpost : Ppost.PosDef := linearGaussian_postPrecision_posDef Γpr hΓpr H ΓR hΓR
  have hprec : Γpost * Γpr⁻¹ = 1 - Γpost * Hᵀ * ΓR⁻¹ * H := by
    have h1 : Γpost * Ppost = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPpost.det_pos.ne')
    dsimp only [Ppost] at h1
    rw [Matrix.mul_add] at h1
    calc Γpost * Γpr⁻¹
        = (Γpost * (Hᵀ * ΓR⁻¹ * H) + Γpost * Γpr⁻¹) - Γpost * (Hᵀ * ΓR⁻¹ * H) := by abel
      _ = 1 - Γpost * Hᵀ * ΓR⁻¹ * H := by
          rw [h1]
          simp only [Matrix.mul_assoc]
  calc μpost - μpr
      = (Γpost * Hᵀ * ΓR⁻¹) *ᵥ y + (Γpost * Γpr⁻¹) *ᵥ μpr - μpr := by
        dsimp only [μpost]
        simp only [Matrix.mulVec_add, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (Γpost * Hᵀ * ΓR⁻¹) *ᵥ y + (1 - Γpost * Hᵀ * ΓR⁻¹ * H) *ᵥ μpr - μpr := by
        rw [hprec]
    _ = (Γpost * Hᵀ * ΓR⁻¹) *ᵥ (y - μY) := by
        simp only [μY, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
          ← Matrix.mulVec_mulVec]
        abel

private lemma linearGaussian_gain_quad_matrix_eq
    {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
    (Γpr : Matrix d d ℝ) (hΓpr : Γpr.PosDef)
    (H : Matrix m d ℝ) (ΓR : Matrix m m ℝ) (hΓR : ΓR.PosDef) :
    let Ppost := Hᵀ * ΓR⁻¹ * H + Γpr⁻¹
    let Γpost := Ppost⁻¹
    let K := Γpost * Hᵀ * ΓR⁻¹
    let ΓY := H * Γpr * Hᵀ + ΓR
    (Kᵀ * Γpr⁻¹ * K * ΓY).trace + (Γpr⁻¹ * Γpost).trace = (Fintype.card d : ℝ) := by
  intro Ppost Γpost K ΓY
  have hPpost : Ppost.PosDef := linearGaussian_postPrecision_posDef Γpr hΓpr H ΓR hΓR
  have hΓpost : Γpost.PosDef := hPpost.inv
  have hsym_post : Γpostᵀ = Γpost := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hΓpost.isHermitian.eq
  have hsym_meas : ΓR⁻¹ᵀ = ΓR⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hΓR.inv.isHermitian.eq
  have hKt : Kᵀ = ΓR⁻¹ * H * Γpost := by
    simp only [K, Matrix.transpose_mul, Matrix.transpose_transpose, hsym_post, hsym_meas,
      Matrix.mul_assoc]
  have hK_marginal : K * ΓY = Γpr * Hᵀ := by
    have h1 : Ppost * (Γpr * Hᵀ) = Hᵀ * ΓR⁻¹ * ΓY := by
      calc Ppost * (Γpr * Hᵀ)
          = Hᵀ * ΓR⁻¹ * (H * Γpr * Hᵀ) + (Γpr⁻¹ * Γpr) * Hᵀ := by
            dsimp only [Ppost]
            rw [Matrix.add_mul]
            simp only [Matrix.mul_assoc]
        _ = Hᵀ * ΓR⁻¹ * (H * Γpr * Hᵀ) + Hᵀ * (ΓR⁻¹ * ΓR) := by
            rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hΓpr.det_pos.ne'),
              Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hΓR.det_pos.ne'),
              Matrix.one_mul, Matrix.mul_one]
        _ = Hᵀ * ΓR⁻¹ * ΓY := by
            simp only [ΓY, Matrix.mul_add, Matrix.mul_assoc]
    calc K * ΓY
        = Γpost * (Hᵀ * ΓR⁻¹ * ΓY) := by simp only [K, Matrix.mul_assoc]
      _ = (Γpost * Ppost) * (Γpr * Hᵀ) := by rw [← h1, Matrix.mul_assoc]
      _ = Γpr * Hᵀ := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPpost.det_pos.ne'), Matrix.one_mul]
  have hprod : Kᵀ * Γpr⁻¹ * K * ΓY = ΓR⁻¹ * H * Γpost * Hᵀ := by
    calc Kᵀ * Γpr⁻¹ * K * ΓY
        = Kᵀ * Γpr⁻¹ * (K * ΓY) := by simp only [Matrix.mul_assoc]
      _ = Kᵀ * (Γpr⁻¹ * Γpr) * Hᵀ := by
          rw [hK_marginal]
          simp only [Matrix.mul_assoc]
      _ = ΓR⁻¹ * H * Γpost * Hᵀ := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hΓpr.det_pos.ne'),
            Matrix.mul_one, hKt]
  have htr : (Kᵀ * Γpr⁻¹ * K * ΓY).trace = ((Hᵀ * ΓR⁻¹ * H) * Γpost).trace := by
    rw [hprod]
    calc (ΓR⁻¹ * H * Γpost * Hᵀ).trace
        = ((ΓR⁻¹ * H * Γpost) * Hᵀ).trace := rfl
      _ = (Hᵀ * (ΓR⁻¹ * H * Γpost)).trace := Matrix.trace_mul_comm _ _
      _ = ((Hᵀ * ΓR⁻¹ * H) * Γpost).trace := by simp only [Matrix.mul_assoc]
  rw [htr, ← Matrix.trace_add, ← Matrix.add_mul]
  have hinv : Ppost * Γpost = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hPpost.det_pos.ne')
  change (Ppost * Γpost).trace = _
  rw [hinv, Matrix.trace_one]

/-- Exact Gaussian Expected Information Gain as marginal KL expectation for any finite-dimensional
linear-Gaussian inverse problem `x ~ \mathcal{N}(\mu_{\mathrm{pr}}, \Gamma_{\mathrm{pr}})`,
`y | x ~ \mathcal{N}(H x, \Gamma_R)`. -/
theorem linearGaussian_eig_eq_neg_half_log_det
    {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
    (μpr : d → ℝ) (Γpr : Matrix d d ℝ) (hΓpr : Γpr.PosDef)
    (H : Matrix m d ℝ) (ΓR : Matrix m m ℝ) (hΓR : ΓR.PosDef) :
    let Ppost := Hᵀ * ΓR⁻¹ * H + Γpr⁻¹
    let Γpost := Ppost⁻¹
    let μpost := fun y : m → ℝ ↦ Γpost *ᵥ (Hᵀ *ᵥ (ΓR⁻¹ *ᵥ y) + Γpr⁻¹ *ᵥ μpr)
    let μY := H *ᵥ μpr
    let ΓY := H * Γpr * Hᵀ + ΓR
    (∫ y : EuclideanSpace ℝ m,
        (klDiv (multivariateGaussian (WithLp.toLp 2 (μpost y.ofLp)) Γpost)
          (multivariateGaussian (WithLp.toLp 2 μpr) Γpr)).toReal
        ∂multivariateGaussian (WithLp.toLp 2 μY) ΓY) =
      -(1 / 2 : ℝ) * Real.log (Γpost * Γpr⁻¹).det := by
  intro Ppost Γpost μpost μY ΓY
  have hPpost : Ppost.PosDef := linearGaussian_postPrecision_posDef Γpr hΓpr H ΓR hΓR
  have hΓpost : Γpost.PosDef := hPpost.inv
  have hΓY : ΓY.PosDef := by
    have h1 : (H * Γpr * Hᵀ).PosSemidef := by
      have h := hΓpr.posSemidef.mul_mul_conjTranspose_same H
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
    dsimp only [ΓY]
    rw [add_comm]
    exact hΓR.add_posSemidef h1
  set K := Γpost * Hᵀ * ΓR⁻¹
  set Qy : Matrix m m ℝ := Kᵀ * Γpr⁻¹ * K
  have hQy_herm : Qy.IsHermitian := by
    have h := hΓpr.inv.posSemidef.conjTranspose_mul_mul_same K
    simpa [Qy, Matrix.conjTranspose_eq_transpose_of_trivial] using h.isHermitian
  have hpointwise : ∀ y : EuclideanSpace ℝ m,
      (klDiv (multivariateGaussian (WithLp.toLp 2 (μpost y.ofLp)) Γpost)
          (multivariateGaussian (WithLp.toLp 2 μpr) Γpr)).toReal =
        2⁻¹ * (Real.log (Γpr.det / Γpost.det) - (Fintype.card d : ℝ) +
          (Γpr⁻¹ * Γpost).trace +
          ⟪y - WithLp.toLp 2 μY, Qy.toEuclideanLin (y - WithLp.toLp 2 μY)⟫) := by
    intro y
    rw [toReal_klDiv_multivariateGaussian _ _ hΓpost hΓpr]
    congr 2
    have hdiff : WithLp.toLp 2 μpr - WithLp.toLp 2 (μpost y.ofLp) =
        -(K.toEuclideanLin (y - WithLp.toLp 2 μY)) := by
      ext p
      have hsub := congrFun
        (linearGaussian_postMean_sub_priorMean μpr Γpr hΓpr H ΓR hΓR y.ofLp) p
      simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_neg, Pi.neg_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply] at *
      dsimp only [K, μpost, μY, Γpost, Ppost] at *
      linarith
    rw [hdiff, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    simp only [Qy, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_sub]
    calc (Γpr⁻¹ *ᵥ (K *ᵥ (y.ofLp - μY))) ⬝ᵥ (K *ᵥ (y.ofLp - μY))
        = (Γpr⁻¹ *ᵥ (K *ᵥ (y.ofLp - μY))) ᵥ* K ⬝ᵥ (y.ofLp - μY) :=
          Matrix.dotProduct_mulVec _ _ _
      _ = (Kᵀ *ᵥ (Γpr⁻¹ *ᵥ (K *ᵥ (y.ofLp - μY)))) ⬝ᵥ (y.ofLp - μY) := by
          rw [Matrix.mulVec_transpose]
      _ = ((Kᵀ * Γpr⁻¹ * K) *ᵥ (y.ofLp - μY)) ⬝ᵥ (y.ofLp - μY) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp_rw [hpointwise]
  have hint_const : Integrable
      (fun _ : EuclideanSpace ℝ m ↦
        Real.log (Γpr.det / Γpost.det) - (Fintype.card d : ℝ) + (Γpr⁻¹ * Γpost).trace)
      (multivariateGaussian (WithLp.toLp 2 μY) ΓY) :=
    integrable_const _
  have hint_quad : Integrable
      (fun y : EuclideanSpace ℝ m ↦
        ⟪y - WithLp.toLp 2 μY, Qy.toEuclideanLin (y - WithLp.toLp 2 μY)⟫)
      (multivariateGaussian (WithLp.toLp 2 μY) ΓY) :=
    integrable_inner_toEuclideanLin_sub_of_memLp_two IsGaussian.memLp_two_id Qy _
  rw [integral_const_mul, integral_add hint_const hint_quad, integral_const, probReal_univ,
    one_smul, integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id hQy_herm,
    integral_id_multivariateGaussian, sub_self, map_zero, inner_zero_right, add_zero,
    TauCeti.Probability.covMatrix_multivariateGaussian _ hΓY.posSemidef]
  have htrace_cancel :
      Real.log (Γpr.det / Γpost.det) - (Fintype.card d : ℝ) + (Γpr⁻¹ * Γpost).trace +
        (Qy * ΓY).trace = Real.log (Γpr.det / Γpost.det) := by
    have htr := linearGaussian_gain_quad_matrix_eq Γpr hΓpr H ΓR hΓR
    dsimp only at htr
    linarith
  rw [htrace_cancel]
  have hdet_ratio :
      Real.log (Γpost * Γpr⁻¹).det = -Real.log (Γpr.det / Γpost.det) := by
    have hpos_post : 0 < Γpost.det := hΓpost.det_pos
    have hpos_prior : 0 < Γpr.det := hΓpr.det_pos
    have hinv_det : Γpr⁻¹.det = (Γpr.det)⁻¹ := by
      symm
      apply inv_eq_of_mul_eq_one_right
      rw [← Matrix.det_mul,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hpos_prior.ne'), Matrix.det_one]
    rw [Matrix.det_mul, hinv_det, ← div_eq_mul_inv,
      Real.log_div hpos_post.ne' hpos_prior.ne',
      Real.log_div hpos_prior.ne' hpos_post.ne']
    ring
  rw [hdet_ratio]
  ring

end LinearGaussianEIG

namespace LinearGaussianAssimilation

variable {nT dS ns : ℕ} (M : LinearGaussianAssimilation nT dS ns)

/-! ### Marginal Data Distribution and Expected Information Gain (Section 3.1) -/

/-- Marginal observation mean `H u_{\mathrm{pr}}` under `u ~ \mathcal{N}(u_{\mathrm{pr}},
\Gamma_{\mathrm{pr}})` and `y | u ~ \mathcal{N}(H u, \Gamma_R)`. -/
def marginalDataMean : Fin (nT + 1) × Fin ns → ℝ :=
  M.obsOp *ᵥ M.priorMean

/-- Marginal observation covariance `\Gamma_Y = H \Gamma_{\mathrm{pr}} H^\top + \Gamma_R`. -/
def marginalDataCov : Matrix (Fin (nT + 1) × Fin ns) (Fin (nT + 1) × Fin ns) ℝ :=
  M.obsOp * M.priorCov * M.obsOpᵀ + M.measCov

theorem posDef_marginalDataCov : M.marginalDataCov.PosDef := by
  have h1 : (M.obsOp * M.priorCov * M.obsOpᵀ).PosSemidef := by
    have h := M.posDef_priorCov.posSemidef.mul_mul_conjTranspose_same M.obsOp
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  rw [marginalDataCov, add_comm (M.obsOp * M.priorCov * M.obsOpᵀ) M.measCov]
  exact M.posDef_measCov.add_posSemidef h1

/-- Forecast prior Gaussian measure `\mu_{\mathrm{pr}} = \mathcal{N}(u_{\mathrm{pr}},
\Gamma_{\mathrm{pr}})`. -/
def wcPriorMeasure : Measure (EuclideanSpace ℝ (Fin (nT + 1) × Fin dS)) :=
  multivariateGaussian (WithLp.toLp 2 M.priorMean) M.priorCov

/-- WC4D-Var posterior Gaussian measure `\mu_{\mathrm{post}}(y) = \mathcal{N}(u_{\mathrm{post}}(y),
\Gamma_{\mathrm{post}})`. -/
def wcPosteriorMeasure (y : EuclideanSpace ℝ (Fin (nT + 1) × Fin ns)) :
    Measure (EuclideanSpace ℝ (Fin (nT + 1) × Fin dS)) :=
  multivariateGaussian (WithLp.toLp 2 (M.wcPostMean y.ofLp)) M.wcPostCov

/-- Marginal data Gaussian measure `\mu_Y = \mathcal{N}(H u_{\mathrm{pr}}, H \Gamma_{\mathrm{pr}}
H^\top + \Gamma_R)`. -/
def marginalDataMeasure : Measure (EuclideanSpace ℝ (Fin (nT + 1) × Fin ns)) :=
  multivariateGaussian (WithLp.toLp 2 M.marginalDataMean) M.marginalDataCov

/-- Expected Information Gain `\mathrm{EIG}(\mu_{\mathrm{post}} \Vert \mu_{\mathrm{pr}})` defined
as the expectation of `D_{\mathrm{KL}}(\mu_{\mathrm{post}}(y) \Vert \mu_{\mathrm{pr}})` over the
marginal Gaussian data distribution `y ~ \mu_Y`. -/
def wcExpectedInfoGain : ℝ :=
  ∫ y, (klDiv (M.wcPosteriorMeasure y) M.wcPriorMeasure).toReal ∂M.marginalDataMeasure

/-- **Proposition 3.1**: under the linear-Gaussian
WC4D-Var assumptions, the Expected Information Gain equals
`- (1 / 2) * Real.log (M.wcPostCov * M.priorCov⁻¹).det`. -/
theorem wcExpectedInfoGain_eq_neg_half_log_det :
    M.wcExpectedInfoGain = -(1 / 2 : ℝ) * Real.log (M.wcPostCov * M.priorCov⁻¹).det := by
  have heig := linearGaussian_eig_eq_neg_half_log_det
    M.priorMean M.priorCov M.posDef_priorCov M.obsOp M.measCov M.posDef_measCov
  dsimp only at heig
  have hcov : (M.obsOpᵀ * M.measCov⁻¹ * M.obsOp + M.priorCov⁻¹)⁻¹ = M.wcPostCov := by
    rw [← M.wcPostPrecision_def, ← M.wcPostCov_def]
  have hmean : ∀ y : Fin (nT + 1) × Fin ns → ℝ,
      M.wcPostCov *ᵥ (M.obsOpᵀ *ᵥ (M.measCov⁻¹ *ᵥ y) + M.priorCov⁻¹ *ᵥ M.priorMean) =
        M.wcPostMean y :=
    fun y ↦ (M.wcPostMean_def y).symm
  simp_rw [hcov, hmean] at heig
  exact heig


/-- Scaled D-optimality EIG criterion `\phi_{\mathrm{EIG}} := \log\det(\Gamma_{\mathrm{pr}}
\Gamma_{\mathrm{post}}^{-1})`. -/
def wcCriterion : ℝ :=
  Real.log (M.priorCov * M.wcPostPrecision).det

theorem wcCriterion_def : M.wcCriterion = Real.log (M.priorCov * M.wcPostPrecision).det := by rfl

/-- Relation `\phi_{\mathrm{EIG}} = 2\,\mathrm{EIG}`. -/
theorem wcCriterion_eq_two_mul_eig :
    M.wcCriterion = 2 * M.wcExpectedInfoGain := by
  have hpos_post : 0 < M.wcPostCov.det := M.posDef_wcPostCov.det_pos
  have hpos_prec : 0 < M.wcPostPrecision.det := M.posDef_wcPostPrecision.det_pos
  have hpos_prior : 0 < M.priorCov.det := M.posDef_priorCov.det_pos
  have hinv_post : M.wcPostCov.det = (M.wcPostPrecision.det)⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_left
    rw [← Matrix.det_mul, M.wcPostCov_def,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpos_prec.ne'), Matrix.det_one]
  have hinv_prior : M.priorCov⁻¹.det = (M.priorCov.det)⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [← Matrix.det_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hpos_prior.ne'), Matrix.det_one]
  rw [wcCriterion, M.wcExpectedInfoGain_eq_neg_half_log_det, Matrix.det_mul, Matrix.det_mul,
    hinv_post, hinv_prior, Real.log_mul hpos_prior.ne' hpos_prec.ne',
    Real.log_mul (inv_ne_zero hpos_prec.ne') (inv_ne_zero hpos_prior.ne'),
    Real.log_inv, Real.log_inv]
  ring

/-! ### Preconditioned and Unpreconditioned Formulations (Section 3.2.1) -/

/-- Preconditioned observation operator `A := \Gamma_{\mathrm{mod}}^{1/2} L^{-\top} H^\top
\Gamma_R^{-1/2}`. -/
def precondObsMatrix :
    Matrix (Fin (nT + 1) × Fin dS) (Fin (nT + 1) × Fin ns) ℝ :=
  CFC.sqrt M.modCov * M.trajectoryPropagatorOpᵀ * M.obsOpᵀ * M.posDef_measCov.invSqrt

theorem precondObsMatrix_def :
    M.precondObsMatrix =
      CFC.sqrt M.modCov * M.trajectoryPropagatorOpᵀ * M.obsOpᵀ * M.posDef_measCov.invSqrt := by
  rfl

/-- Preconditioned EIG identity:
`\phi_{\mathrm{EIG}} = \log\det(I + \Gamma_{\mathrm{mod}}^{1/2} L^{-\top} H^\top \Gamma_R^{-1} H
L^{-1} \Gamma_{\mathrm{mod}}^{1/2})`. -/
theorem wcCriterion_eq_precond_log_det :
    M.wcCriterion =
      Real.log
        (1 + CFC.sqrt M.modCov * M.trajectoryPropagatorOpᵀ * M.obsOpᵀ * M.measCov⁻¹ *
          M.obsOp * M.trajectoryPropagatorOp * CFC.sqrt M.modCov).det := by
  have hsqrt_mul : CFC.sqrt M.modCov * CFC.sqrt M.modCov = M.modCov :=
    CFC.sqrt_mul_sqrt_self M.modCov M.posDef_modCov.posSemidef.nonneg
  have hdet_eq :
      (M.priorCov * M.wcPostPrecision).det =
        (1 + CFC.sqrt M.modCov * M.trajectoryPropagatorOpᵀ * M.obsOpᵀ * M.measCov⁻¹ *
          M.obsOp * M.trajectoryPropagatorOp * CFC.sqrt M.modCov).det := by
    have hprior_inv : M.priorCov * M.priorCov⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr M.posDef_priorCov.det_pos.ne')
    have h1 :
        (M.priorCov * M.wcPostPrecision).det =
          (1 + (M.trajectoryPropagatorOp * CFC.sqrt M.modCov) *
            (CFC.sqrt M.modCov * M.trajectoryPropagatorOpᵀ *
              (M.obsOpᵀ * M.measCov⁻¹ * M.obsOp))).det := by
      rw [M.wcPostPrecision_def, Matrix.mul_add, hprior_inv,
        add_comm (M.priorCov * (M.obsOpᵀ * M.measCov⁻¹ * M.obsOp)) 1,
        M.priorCov_def]
      conv_lhs => rw [← hsqrt_mul]
      exact congrArg Matrix.det (congrArg (1 + ·) (by simp only [Matrix.mul_assoc]))
    have h2 :
        (1 + (M.trajectoryPropagatorOp * CFC.sqrt M.modCov) *
            (CFC.sqrt M.modCov * M.trajectoryPropagatorOpᵀ *
              (M.obsOpᵀ * M.measCov⁻¹ * M.obsOp))).det =
          (1 + (CFC.sqrt M.modCov * M.trajectoryPropagatorOpᵀ *
            (M.obsOpᵀ * M.measCov⁻¹ * M.obsOp)) *
            (M.trajectoryPropagatorOp * CFC.sqrt M.modCov)).det :=
      Matrix.det_one_add_mul_comm
        (M.trajectoryPropagatorOp * CFC.sqrt M.modCov)
        (CFC.sqrt M.modCov * M.trajectoryPropagatorOpᵀ * (M.obsOpᵀ * M.measCov⁻¹ * M.obsOp))
    have h3 :
        (1 + (CFC.sqrt M.modCov * M.trajectoryPropagatorOpᵀ *
            (M.obsOpᵀ * M.measCov⁻¹ * M.obsOp)) *
            (M.trajectoryPropagatorOp * CFC.sqrt M.modCov)).det =
          (1 + CFC.sqrt M.modCov * M.trajectoryPropagatorOpᵀ * M.obsOpᵀ * M.measCov⁻¹ *
            M.obsOp * M.trajectoryPropagatorOp * CFC.sqrt M.modCov).det :=
      congrArg Matrix.det (congrArg (1 + ·) (by simp only [Matrix.mul_assoc]))
    exact h1.trans (h2.trans h3)
  rw [wcCriterion, hdet_eq]

/-- Factorization `A A^\top = \Gamma_{\mathrm{mod}}^{1/2} L^{-\top} H^\top \Gamma_R^{-1} H L^{-1}
\Gamma_{\mathrm{mod}}^{1/2}`. -/
theorem precondObsMatrix_mul_transpose :
    M.precondObsMatrix * M.precondObsMatrixᵀ =
      CFC.sqrt M.modCov * M.trajectoryPropagatorOpᵀ * M.obsOpᵀ * M.measCov⁻¹ *
        M.obsOp * M.trajectoryPropagatorOp * CFC.sqrt M.modCov := by
  have hsqrt_symm : (CFC.sqrt M.modCov)ᵀ = CFC.sqrt M.modCov := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M.modCov)).isHermitian.eq
  have hinv_symm : M.posDef_measCov.invSqrtᵀ = M.posDef_measCov.invSqrt :=
    M.posDef_measCov.isSymm_invSqrt.eq
  calc M.precondObsMatrix * M.precondObsMatrixᵀ
      = CFC.sqrt M.modCov * M.trajectoryPropagatorOpᵀ * M.obsOpᵀ *
          (M.posDef_measCov.invSqrt * M.posDef_measCov.invSqrt) *
          M.obsOp * M.trajectoryPropagatorOp * CFC.sqrt M.modCov := by
        simp only [precondObsMatrix, Matrix.transpose_mul, Matrix.transpose_transpose,
          hsqrt_symm, hinv_symm, Matrix.mul_assoc]
    _ = CFC.sqrt M.modCov * M.trajectoryPropagatorOpᵀ * M.obsOpᵀ * M.measCov⁻¹ *
          M.obsOp * M.trajectoryPropagatorOp * CFC.sqrt M.modCov := by
        rw [M.posDef_measCov.invSqrt_mul_invSqrt]

/-- Preconditioned EIG identity `\phi_{\mathrm{EIG}} = \log\det(I + A A^\top)`. -/
theorem wcCriterion_eq_log_det_one_add_mul_transpose :
    M.wcCriterion = Real.log (1 + M.precondObsMatrix * M.precondObsMatrixᵀ).det := by
  rw [M.wcCriterion_eq_precond_log_det, M.precondObsMatrix_mul_transpose]

/-- Weinstein–Aronszajn dual preconditioned EIG identity
`\phi_{\mathrm{EIG}} = \log\det(I + A^\top A)`. -/
theorem wcCriterion_eq_log_det_one_add_transpose_mul :
    M.wcCriterion = Real.log (1 + M.precondObsMatrixᵀ * M.precondObsMatrix).det := by
  rw [M.wcCriterion_eq_log_det_one_add_mul_transpose, Matrix.det_one_add_mul_comm]

/-- Data-independent constant `C_U := \log\det(\Gamma_{\mathrm{pr}})` in the unpreconditioned
formulation. -/
def unprecondConst : ℝ :=
  Real.log M.priorCov.det

theorem unprecondConst_def : M.unprecondConst = Real.log M.priorCov.det := by rfl

/-- Unpreconditioned EIG identity `\phi_{\mathrm{EIG}} = \log\det(\Gamma_{\mathrm{post}}^{-1}) +
C_U = \log\det(H^\top \Gamma_R^{-1} H + L^\top \Gamma_{\mathrm{mod}}^{-1} L) + C_U`. -/
theorem wcCriterion_eq_unprecond :
    M.wcCriterion =
      Real.log (M.obsOpᵀ * M.measCov⁻¹ * M.obsOp +
          M.trajectoryDiffOpᵀ * M.modCov⁻¹ * M.trajectoryDiffOp).det +
        M.unprecondConst := by
  have hprec : M.wcPostPrecision =
      M.obsOpᵀ * M.measCov⁻¹ * M.obsOp +
        M.trajectoryDiffOpᵀ * M.modCov⁻¹ * M.trajectoryDiffOp := by
    rw [M.wcPostPrecision_def, M.inv_priorCov]
  rw [wcCriterion, Matrix.det_mul,
    Real.log_mul M.posDef_priorCov.det_pos.ne' M.posDef_wcPostPrecision.det_pos.ne',
    unprecondConst, ← hprec, add_comm]

/-! ### Saddle-Point Formulation I (Section 3.2.2) -/

/-- `3 × 3` saddle-point matrix `W_I`. -/
def saddleMatrixI :
    Matrix
      (((Fin (nT + 1) × Fin dS) ⊕ (Fin (nT + 1) × Fin ns)) ⊕ (Fin (nT + 1) × Fin dS))
      (((Fin (nT + 1) × Fin dS) ⊕ (Fin (nT + 1) × Fin ns)) ⊕ (Fin (nT + 1) × Fin dS)) ℝ :=
  Matrix.fromBlocks3
    M.modCov 0 M.trajectoryDiffOp
    0 M.measCov M.obsOp
    M.trajectoryDiffOpᵀ M.obsOpᵀ 0

theorem saddleMatrixI_def :
    M.saddleMatrixI =
      Matrix.fromBlocks3
        M.modCov 0 M.trajectoryDiffOp
        0 M.measCov M.obsOp
        M.trajectoryDiffOpᵀ M.obsOpᵀ 0 := by rfl

theorem isHermitian_saddleMatrixI : M.saddleMatrixI.IsHermitian := by
  rw [Matrix.IsHermitian, saddleMatrixI, Matrix.fromBlocks3_conjTranspose]
  simp only [M.posDef_modCov.isHermitian.eq, M.posDef_measCov.isHermitian.eq,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_zero, Matrix.transpose_transpose]

/-- Lower-triangular congruence factor `L_I` for `W_I`. -/
def saddleFactorI :
    Matrix
      (((Fin (nT + 1) × Fin dS) ⊕ (Fin (nT + 1) × Fin ns)) ⊕ (Fin (nT + 1) × Fin dS))
      (((Fin (nT + 1) × Fin dS) ⊕ (Fin (nT + 1) × Fin ns)) ⊕ (Fin (nT + 1) × Fin dS)) ℝ :=
  Matrix.fromBlocks3
    1 0 0
    0 1 0
    (M.trajectoryDiffOpᵀ * M.modCov⁻¹) (M.obsOpᵀ * M.measCov⁻¹) 1

theorem saddleFactorI_def :
    M.saddleFactorI =
      Matrix.fromBlocks3
        1 0 0
        0 1 0
        (M.trajectoryDiffOpᵀ * M.modCov⁻¹) (M.obsOpᵀ * M.measCov⁻¹) 1 := by rfl

/-- Block `LDL^\top` congruence factorization of `W_I`. -/
theorem saddleMatrixI_congruence :
    M.saddleMatrixI =
      M.saddleFactorI *
        Matrix.fromBlocks3 M.modCov 0 0 0 M.measCov 0 0 0 (-M.wcPostPrecision) *
        M.saddleFactorIᵀ := by
  have hsym_mod : M.modCov⁻¹ᵀ = M.modCov⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact M.posDef_modCov.inv.isHermitian.eq
  have hsym_meas : M.measCov⁻¹ᵀ = M.measCov⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact M.posDef_measCov.inv.isHermitian.eq
  have hinv_mod : M.modCov * M.modCov⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr M.posDef_modCov.det_pos.ne')
  have hinv_mod_left : M.modCov⁻¹ * M.modCov = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr M.posDef_modCov.det_pos.ne')
  have hinv_meas : M.measCov * M.measCov⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr M.posDef_measCov.det_pos.ne')
  have hinv_meas_left : M.measCov⁻¹ * M.measCov = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr M.posDef_measCov.det_pos.ne')
  have hprec : M.wcPostPrecision =
      M.obsOpᵀ * M.measCov⁻¹ * M.obsOp +
        M.trajectoryDiffOpᵀ * M.modCov⁻¹ * M.trajectoryDiffOp := by
    rw [M.wcPostPrecision_def, M.inv_priorCov]
  rw [saddleFactorI, Matrix.fromBlocks3_transpose, Matrix.fromBlocks3_mul, Matrix.fromBlocks3_mul]
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_mul,
    Matrix.transpose_transpose, hsym_mod, hsym_meas, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
  rw [saddleMatrixI, Matrix.fromBlocks3_ext_iff]
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · calc M.trajectoryDiffOp = (M.modCov * M.modCov⁻¹) * M.trajectoryDiffOp := by
          rw [hinv_mod, Matrix.one_mul]
      _ = M.modCov * (M.modCov⁻¹ * M.trajectoryDiffOp) := by rw [Matrix.mul_assoc]
  · calc M.obsOp = (M.measCov * M.measCov⁻¹) * M.obsOp := by
          rw [hinv_meas, Matrix.one_mul]
      _ = M.measCov * (M.measCov⁻¹ * M.obsOp) := by rw [Matrix.mul_assoc]
  · calc M.trajectoryDiffOpᵀ
        = M.trajectoryDiffOpᵀ * (M.modCov⁻¹ * M.modCov) := by rw [hinv_mod_left, Matrix.mul_one]
      _ = M.trajectoryDiffOpᵀ * M.modCov⁻¹ * M.modCov := by rw [Matrix.mul_assoc]
  · calc M.obsOpᵀ
        = M.obsOpᵀ * (M.measCov⁻¹ * M.measCov) := by rw [hinv_meas_left, Matrix.mul_one]
      _ = M.obsOpᵀ * M.measCov⁻¹ * M.measCov := by rw [Matrix.mul_assoc]
  · have hmod_term :
        M.trajectoryDiffOpᵀ * M.modCov⁻¹ * M.modCov * (M.modCov⁻¹ * M.trajectoryDiffOp) =
          M.trajectoryDiffOpᵀ * M.modCov⁻¹ * M.trajectoryDiffOp := by
      calc M.trajectoryDiffOpᵀ * M.modCov⁻¹ * M.modCov * (M.modCov⁻¹ * M.trajectoryDiffOp)
          = M.trajectoryDiffOpᵀ * M.modCov⁻¹ * (M.modCov * M.modCov⁻¹) *
              M.trajectoryDiffOp := by simp only [Matrix.mul_assoc]
        _ = M.trajectoryDiffOpᵀ * M.modCov⁻¹ * M.trajectoryDiffOp := by
            rw [hinv_mod, Matrix.mul_one]
    have hmeas_term :
        M.obsOpᵀ * M.measCov⁻¹ * M.measCov * (M.measCov⁻¹ * M.obsOp) =
          M.obsOpᵀ * M.measCov⁻¹ * M.obsOp := by
      calc M.obsOpᵀ * M.measCov⁻¹ * M.measCov * (M.measCov⁻¹ * M.obsOp)
          = M.obsOpᵀ * M.measCov⁻¹ * (M.measCov * M.measCov⁻¹) * M.obsOp := by
            simp only [Matrix.mul_assoc]
        _ = M.obsOpᵀ * M.measCov⁻¹ * M.obsOp := by rw [hinv_meas, Matrix.mul_one]
    rw [hmod_term, hmeas_term, hprec]
    abel

/-- Determinant magnitude of `W_I`. -/
theorem abs_det_saddleMatrixI :
    |M.saddleMatrixI.det| =
      M.modCov.det * M.measCov.det * M.wcPostPrecision.det := by
  have hdet_factor : M.saddleFactorI.det = 1 := by
    rw [saddleFactorI, Matrix.det_fromBlocks3_lowerTriangular]
    simp
  have hdet_eq :
      M.saddleMatrixI.det =
        M.modCov.det * M.measCov.det * (-M.wcPostPrecision).det := by
    rw [M.saddleMatrixI_congruence, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      hdet_factor, one_mul, mul_one, Matrix.det_fromBlocks3_diagonal]
  have habs_neg : |(-M.wcPostPrecision).det| = M.wcPostPrecision.det := by
    rw [Matrix.det_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos M.posDef_wcPostPrecision.det_pos]
  rw [hdet_eq, abs_mul, abs_mul, abs_of_pos M.posDef_modCov.det_pos,
    abs_of_pos M.posDef_measCov.det_pos, habs_neg]

/-- Data-independent additive constant `C_I := \log\det(\Gamma_R)` in Saddle-Point Formulation I. -/
def saddleConstI : ℝ :=
  Real.log M.measCov.det

theorem saddleConstI_def : M.saddleConstI = Real.log M.measCov.det := by rfl

/-- Corrected SP-I EIG identity `\phi_{\mathrm{EIG}} = \log|\det W_I| - C_I`. -/
theorem wcCriterion_eq_saddleI :
    M.wcCriterion = Real.log |M.saddleMatrixI.det| - M.saddleConstI := by
  have hpos_mod : 0 < M.modCov.det := M.posDef_modCov.det_pos
  have hpos_meas : 0 < M.measCov.det := M.posDef_measCov.det_pos
  have hpos_prec : 0 < M.wcPostPrecision.det := M.posDef_wcPostPrecision.det_pos
  rw [wcCriterion, Matrix.det_mul, M.det_priorCov, M.abs_det_saddleMatrixI, saddleConstI,
    Real.log_mul (mul_pos hpos_mod hpos_meas).ne' hpos_prec.ne',
    Real.log_mul hpos_mod.ne' hpos_meas.ne', Real.log_mul hpos_mod.ne' hpos_prec.ne']
  ring

/-! ### Saddle-Point Formulation II (Section 3.2.3) -/

/-- `2 × 2` saddle-point matrix `W_{II}`. -/
def saddleMatrixII :
    Matrix
      ((Fin (nT + 1) × Fin dS) ⊕ (Fin (nT + 1) × Fin dS))
      ((Fin (nT + 1) × Fin dS) ⊕ (Fin (nT + 1) × Fin dS)) ℝ :=
  Matrix.fromBlocks
    M.modCov M.trajectoryDiffOp
    M.trajectoryDiffOpᵀ (-(M.obsOpᵀ * M.measCov⁻¹ * M.obsOp))

theorem saddleMatrixII_def :
    M.saddleMatrixII =
      Matrix.fromBlocks
        M.modCov M.trajectoryDiffOp
        M.trajectoryDiffOpᵀ (-(M.obsOpᵀ * M.measCov⁻¹ * M.obsOp)) := by rfl

theorem isHermitian_saddleMatrixII : M.saddleMatrixII.IsHermitian := by
  have hobs_symm : (M.obsOpᵀ * M.measCov⁻¹ * M.obsOp)ᵀ = M.obsOpᵀ * M.measCov⁻¹ * M.obsOp := by
    have h := M.posDef_measCov.inv.posSemidef.conjTranspose_mul_mul_same M.obsOp
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
  rw [Matrix.IsHermitian, saddleMatrixII, Matrix.fromBlocks_conjTranspose]
  simp only [M.posDef_modCov.isHermitian.eq, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_neg, hobs_symm, Matrix.transpose_transpose]

/-- Lower-triangular congruence factor `L_{II}` for `W_{II}`. -/
def saddleFactorII :
    Matrix
      ((Fin (nT + 1) × Fin dS) ⊕ (Fin (nT + 1) × Fin dS))
      ((Fin (nT + 1) × Fin dS) ⊕ (Fin (nT + 1) × Fin dS)) ℝ :=
  Matrix.fromBlocks 1 0 (M.trajectoryDiffOpᵀ * M.modCov⁻¹) 1

theorem saddleFactorII_def :
    M.saddleFactorII = Matrix.fromBlocks 1 0 (M.trajectoryDiffOpᵀ * M.modCov⁻¹) 1 := by rfl

/-- Block `LDL^\top` congruence factorization of `W_{II}`. -/
theorem saddleMatrixII_congruence :
    M.saddleMatrixII =
      M.saddleFactorII *
        Matrix.fromBlocks M.modCov 0 0 (-M.wcPostPrecision) *
        M.saddleFactorIIᵀ := by
  have hsym_mod : M.modCov⁻¹ᵀ = M.modCov⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact M.posDef_modCov.inv.isHermitian.eq
  have hinv_mod : M.modCov * M.modCov⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr M.posDef_modCov.det_pos.ne')
  have hinv_mod_left : M.modCov⁻¹ * M.modCov = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr M.posDef_modCov.det_pos.ne')
  have hprec : M.wcPostPrecision =
      M.obsOpᵀ * M.measCov⁻¹ * M.obsOp +
        M.trajectoryDiffOpᵀ * M.modCov⁻¹ * M.trajectoryDiffOp := by
    rw [M.wcPostPrecision_def, M.inv_priorCov]
  rw [saddleFactorII, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_mul,
    Matrix.transpose_transpose, hsym_mod, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
  rw [saddleMatrixII]
  have h12 : M.trajectoryDiffOp = M.modCov * (M.modCov⁻¹ * M.trajectoryDiffOp) := by
    calc M.trajectoryDiffOp = (M.modCov * M.modCov⁻¹) * M.trajectoryDiffOp := by
          rw [hinv_mod, Matrix.one_mul]
      _ = M.modCov * (M.modCov⁻¹ * M.trajectoryDiffOp) := by rw [Matrix.mul_assoc]
  have h21 : M.trajectoryDiffOpᵀ = M.trajectoryDiffOpᵀ * M.modCov⁻¹ * M.modCov := by
    calc M.trajectoryDiffOpᵀ
        = M.trajectoryDiffOpᵀ * (M.modCov⁻¹ * M.modCov) := by rw [hinv_mod_left, Matrix.mul_one]
      _ = M.trajectoryDiffOpᵀ * M.modCov⁻¹ * M.modCov := by rw [Matrix.mul_assoc]
  have h22 :
      -(M.obsOpᵀ * M.measCov⁻¹ * M.obsOp) =
        M.trajectoryDiffOpᵀ * M.modCov⁻¹ * M.modCov * (M.modCov⁻¹ * M.trajectoryDiffOp) +
          (-M.wcPostPrecision) := by
    have hmod_term :
        M.trajectoryDiffOpᵀ * M.modCov⁻¹ * M.modCov * (M.modCov⁻¹ * M.trajectoryDiffOp) =
          M.trajectoryDiffOpᵀ * M.modCov⁻¹ * M.trajectoryDiffOp := by
      calc M.trajectoryDiffOpᵀ * M.modCov⁻¹ * M.modCov * (M.modCov⁻¹ * M.trajectoryDiffOp)
          = M.trajectoryDiffOpᵀ * M.modCov⁻¹ * (M.modCov * M.modCov⁻¹) *
              M.trajectoryDiffOp := by simp only [Matrix.mul_assoc]
        _ = M.trajectoryDiffOpᵀ * M.modCov⁻¹ * M.trajectoryDiffOp := by
            rw [hinv_mod, Matrix.mul_one]
    rw [hmod_term, hprec]
    abel
  rw [← h22, ← h12, ← h21]

/-- Determinant magnitude of `W_{II}`. -/
theorem abs_det_saddleMatrixII :
    |M.saddleMatrixII.det| = M.modCov.det * M.wcPostPrecision.det := by
  have hdet_factor : M.saddleFactorII.det = 1 := by
    rw [saddleFactorII, Matrix.det_fromBlocks_zero₁₂]
    simp
  have hdet_eq :
      M.saddleMatrixII.det = M.modCov.det * (-M.wcPostPrecision).det := by
    rw [M.saddleMatrixII_congruence, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      hdet_factor, one_mul, mul_one, Matrix.det_fromBlocks_zero₁₂]
  have habs_neg : |(-M.wcPostPrecision).det| = M.wcPostPrecision.det := by
    rw [Matrix.det_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos M.posDef_wcPostPrecision.det_pos]
  rw [hdet_eq, abs_mul, abs_of_pos M.posDef_modCov.det_pos, habs_neg]

/-- Exact SP-II EIG identity `\phi_{\mathrm{EIG}} = \log|\det W_{II}|`. -/
theorem wcCriterion_eq_saddleII :
    M.wcCriterion = Real.log |M.saddleMatrixII.det| := by
  rw [wcCriterion, Matrix.det_mul, M.det_priorCov, M.abs_det_saddleMatrixII]

end LinearGaussianAssimilation

end Papers.arxiv_2502_00150
