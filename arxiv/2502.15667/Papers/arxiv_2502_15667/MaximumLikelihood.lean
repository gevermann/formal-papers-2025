module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diyou Liu, Mohammad Khosravi,
   "Probabilistic Formulations for System Identification of Linear Dynamics with Bilinear
   Observation Models", arXiv:2502.15667 (v1), https://arxiv.org/abs/2502.15667. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15667.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1

/-!
# Marginal Likelihood Closed Form, Cost Minimization, and Bayes Factorization (`arXiv:2502.15667v1`)

Complete formalization under standard Lean axioms of the maximum likelihood formulation and proof
identities (Section 4.1 and Appendix B) together with the complete-data Bayes density factorization
and marginalization bridge for Diyou Liu and Mohammad Khosravi, *"Probabilistic Formulations for
System Identification of Linear Dynamics with Bilinear Observation Models"* (`arXiv:2502.15667v1`).

## Main declarations

- **Posterior & innovation intermediate objects**: `mlSq`, `mlVecQ`, `mlVecZ`, `mlMatF`,
  `mlSq_posDef`, `mlMatF_posDef`, `mlSq_inv_eq_postPrecisionX`.
- **Completion of squares, Woodbury & determinant identities**: `ml_quad_norm_y_eq`,
  `ml_quad_completion_of_squares`, `marginalLikelihood_eq_integrated`, `mlMatF_inv_eq`,
  `mlSq_eq_sub`, `mlMatF_inv_mul_obsBlockDiag`, `ml_exponent_eq_three_terms`,
  `ml_exponent_simplified`, `postPrecisionX_det_mul_eq_marginalCovY_det`.
- **Closed-form marginal likelihood & log-likelihood**: `marginalLikelihood_eq_exp_mlCost`,
  `marginalLikelihood_eq_marginalOutputPDF`, `marginalLikelihood_pos`, `log_marginalLikelihood_eq`,
  `log_marginalLikelihood_appendix_sign_discrepancy`.
- **Maximum likelihood optimization equivalence**: `marginalLikelihood_le_iff_mlCost_le`,
  `isMaxOn_marginalLikelihood_iff_isMinOn_mlCost`,
  `argmax_marginalLikelihood_eq_argmin_mlCost`,
  `isMinOn_mlCost_iff_isMinOn_mlCostEReal_univ`,
  `isMaxOn_marginalLikelihood_iff_isMinOn_mlCostEReal_univ`,
  `argmax_marginalLikelihood_eq_argmin_mlCostEReal_univ`.
- **Complete-data Bayes rule & marginalization**: `completeDataPDF_eq_posteriorStatePDF_mul`,
  `integral_completeDataPDF_eq_marginalLikelihood`.

## Source correspondence

- `sec_04_ML.tex` (`\label{sec:ML formulation}`, `\label{eq: likelihoog int}`,
  `\label{Pro:loglikelihood}`, `\label{eq:cost function ML}`, `\label{eqn:min_J}`):
  `marginalLikelihood_eq_exp_mlCost`, `marginalLikelihood_eq_marginalOutputPDF`,
  `log_marginalLikelihood_eq`, `isMaxOn_marginalLikelihood_iff_isMinOn_mlCost`,
  `argmax_marginalLikelihood_eq_argmin_mlCost`,
  `isMaxOn_marginalLikelihood_iff_isMinOn_mlCostEReal_univ`.
- `sec_99_appendix.tex` (`\label{app:proof 1}`, `\label{eqn:Sq}`, `\label{eq:q function}`,
  `\label{eq: S_q Gaussian}`, `\label{eq:likelihood integrated}`, `\label{eqn:z_theta}`,
  `\label{eq:F-1}`, `\label{eq:Sq-1}`, `\label{eq:exponent}`, `\label{eq: simlified exp}`):
  `mlSq`, `mlVecQ`, `mlVecZ`, `mlMatF`, `ml_quad_completion_of_squares`,
  `marginalLikelihood_eq_integrated`, `mlMatF_inv_eq`, `mlSq_eq_sub`,
  `mlMatF_inv_mul_obsBlockDiag`, `ml_exponent_eq_three_terms`, `ml_exponent_simplified`,
  `postPrecisionX_det_mul_eq_marginalCovY_det`, `log_marginalLikelihood_appendix_sign_discrepancy`.
- `sec_05_EM.tex` (`\label{eqn:Q_theta_theta_k}`, complete-data marginalization & Bayes identity):
  `completeDataPDF_eq_posteriorStatePDF_mul`, `integral_completeDataPDF_eq_marginalLikelihood`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2502_15667

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker Matrix.Norms.Elementwise RealInnerProductSpace

/-! ### 1. Intermediate Posterior Covariance, Mean Shift, and Innovation Objects -/

section BasicMLDefs

/-- Feedthrough-adjusted output residual vector
$z(\theta) = \mathbf{D}(\theta)\mathbf{u} - \mathbf{y}$. -/
def mlVecZ {nx nu ny : Type*} [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) : Fin nD × ny → ℝ :=
  feedthroughBlockDiag θ nD *ᵥ stackVec u - stackVec y

theorem mlVecZ_def {nx nu ny : Type*} [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    mlVecZ θ u y = feedthroughBlockDiag θ nD *ᵥ stackVec u - stackVec y := rfl

/-- Marginal output covariance matrix
$F(\theta) = \Xi(\theta) S^{(\mathbf{x})}(\theta) \Xi(\theta)^\top + S^{(\mathbf{y})}(\theta)$. -/
def mlMatF {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] {nD : ℕ}
    (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) : Matrix (Fin nD × ny) (Fin nD × ny) ℝ :=
  marginalCovY θ u

theorem mlMatF_def {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] {nD : ℕ}
    (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) : mlMatF θ u = marginalCovY θ u := rfl

@[simp, grind =] theorem mlMatF_eq_marginalCovY {nx nu ny : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    mlMatF θ u = marginalCovY θ u := rfl

/-- Positive definiteness of `mlMatF θ u` on $\Theta$. -/
theorem mlMatF_posDef {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Finite ny]
    {nD : ℕ} {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) :
    (mlMatF θ u).PosDef :=
  marginalCovY_posDef hθ u

@[grind =] theorem mlMatF_transpose {nx nu ny : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    (mlMatF θ u)ᵀ = mlMatF θ u :=
  marginalCovY_transpose θ u

/-- Nonemptiness of the feasible parameter cone $\Theta$, witnessed by identity noise covariances.
-/
theorem feasibleParams_nonempty {nx nu ny : Type*} [Finite nx] [Finite ny] :
    (FeasibleParams nx nu ny).Nonempty := by
  classical
  cases nonempty_fintype nx; cases nonempty_fintype ny
  have hsaX : IsSelfAdjoint (1 : Matrix nx nx ℝ) := by simp [IsSelfAdjoint]
  have hsaY : IsSelfAdjoint (1 : Matrix ny ny ℝ) := by simp [IsSelfAdjoint]
  refine ⟨ParamSpace.mk' 0 0 0 0 0 0 ⟨1, hsaX⟩ ⟨1, hsaX⟩ ⟨1, hsaY⟩, ?_⟩
  simp [Matrix.PosDef.one]

end BasicMLDefs

section MLFormulation

variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]

/-- Posterior state covariance matrix
$S_{\mathbf{q}}(\theta) = (\Xi(\theta)^\top S^{(\mathbf{y})}(\theta)^{-1} \Xi(\theta) +
S^{(\mathbf{x})}(\theta)^{-1})^{-1}$. -/
def mlSq {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    Matrix (Fin nD × nx) (Fin nD × nx) ℝ :=
  (postPrecisionX θ u)⁻¹

/-- Posterior state mode vector
$\mathbf{q}(\theta) = -S_{\mathbf{q}}(\theta)\left[\Xi(\theta)^\top S^{(\mathbf{y})}(\theta)^{-1}
(\mathbf{D}(\theta)\mathbf{u} - \mathbf{y}) -
S^{(\mathbf{x})}(\theta)^{-1} \mu^{(\mathbf{x})}(\theta)\right]$. -/
def mlVecQ {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    Fin nD × nx → ℝ :=
  -(mlSq θ u *ᵥ
    (((obsBlockDiag θ u)ᵀ * (trajCovY θ nD)⁻¹) *ᵥ
      (feedthroughBlockDiag θ nD *ᵥ stackVec u - stackVec y) -
        (trajCovX θ nD)⁻¹ *ᵥ trajMeanX θ u))

theorem mlSq_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    mlSq θ u = (postPrecisionX θ u)⁻¹ := rfl

@[simp, grind =] theorem mlSq_eq_postCovX {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) : mlSq θ u = postCovX θ u := by
  rw [mlSq_def, postCovX_def]

theorem mlVecQ_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : mlVecQ θ u y = -(mlSq θ u *ᵥ
      (((obsBlockDiag θ u)ᵀ * (trajCovY θ nD)⁻¹) *ᵥ
        (feedthroughBlockDiag θ nD *ᵥ stackVec u - stackVec y) -
          (trajCovX θ nD)⁻¹ *ᵥ trajMeanX θ u)) := rfl

/-- Positive definiteness of `mlSq θ u` on $\Theta$. -/
theorem mlSq_posDef {nD : ℕ} {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) : (mlSq θ u).PosDef := by
  rw [mlSq_eq_postCovX]; exact postCovX_posDef hθ u

@[grind =] theorem mlSq_transpose {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    (mlSq θ u)ᵀ = mlSq θ u := by
  rw [mlSq_eq_postCovX, postCovX_transpose]

/-- Inverse of `mlSq θ u` recovers `postPrecisionX θ u` for $\theta \in \Theta$. -/
theorem mlSq_inv_eq_postPrecisionX {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) :
    (mlSq θ u)⁻¹ = postPrecisionX θ u :=
  Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (postPrecisionX_posDef hθ u).isUnit)

/-! ### 2. Quadratic Completion of Squares, Woodbury Identities, and Gaussian Integration -/

private lemma dotProduct_symm_mulVec {α : Type*} [Fintype α] {M : Matrix α α ℝ} (hM : Mᵀ = M)
    (u v : α → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]

private lemma quad_symm_add {α : Type*} [Fintype α] {M : Matrix α α ℝ} (hM : Mᵀ = M)
    (u v : α → ℝ) :
    (u + v) ⬝ᵥ (M *ᵥ (u + v)) = u ⬝ᵥ (M *ᵥ u) + 2 * (u ⬝ᵥ (M *ᵥ v)) + v ⬝ᵥ (M *ᵥ v) := by
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_symm_mulVec hM v u]
  ring

private lemma quad_symm_sub {α : Type*} [Fintype α] {M : Matrix α α ℝ} (hM : Mᵀ = M)
    (u v : α → ℝ) :
    (u - v) ⬝ᵥ (M *ᵥ (u - v)) = u ⬝ᵥ (M *ᵥ u) - 2 * (u ⬝ᵥ (M *ᵥ v)) + v ⬝ᵥ (M *ᵥ v) := by
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_symm_mulVec hM v u]
  ring

private lemma inner_toEuclideanLin_eq_dot {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (v : EuclideanSpace ℝ α) :
    ⟪v, A.toEuclideanLin v⟫ = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  have happly : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v
  rw [PiLp.inner_apply]
  change ∑ i : α, (A.toEuclideanLin v).ofLp i * v.ofLp i = _
  rw [happly]; exact dotProduct_comm (A *ᵥ v.ofLp) v.ofLp

private lemma integral_gaussianPDFReal_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (m : EuclideanSpace ℝ α) {S : Matrix α α ℝ} (hS : S.PosDef) :
    ∫ x : EuclideanSpace ℝ α, TauCeti.Probability.multivariateGaussianPDFReal m S x = 1 := by
  have hmeas : AEStronglyMeasurable (TauCeti.Probability.multivariateGaussianPDFReal m S) volume :=
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume] TauCeti.Probability.multivariateGaussianPDFReal m S :=
    Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S)
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
  have hl : (∫⁻ x, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x)) = 1 := by
    calc (∫⁻ x, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x))
        = (∫⁻ x, TauCeti.Probability.multivariateGaussianPDF m S x) := by
            simp_rw [TauCeti.Probability.multivariateGaussianPDF_def]
      _ = (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF m S)) Set.univ := by
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = (multivariateGaussian m S) Set.univ := by
            rw [← TauCeti.Probability.multivariateGaussian_eq_withDensity hS m]
      _ = 1 := measure_univ
  rw [hl, ENNReal.toReal_one]

private lemma integral_exp_quad_eq {α : Type*} [Fintype α] [DecidableEq α]
    (μ : α → ℝ) {S : Matrix α α ℝ} (hS : S.PosDef) :
    (∫ x : EuclideanSpace ℝ α,
      Real.exp (-(1 / 2) * ((x.ofLp - μ) ⬝ᵥ (S⁻¹ *ᵥ (x.ofLp - μ))))) =
        (2 * Real.pi) ^ ((Fintype.card α : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2) := by
  let m : EuclideanSpace ℝ α := toEuc μ
  let c : ℝ := (2 * Real.pi) ^ ((Fintype.card α : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2)
  have hpt : ∀ x : EuclideanSpace ℝ α,
      Real.exp (-(1 / 2) * ((x.ofLp - μ) ⬝ᵥ (S⁻¹ *ᵥ (x.ofLp - μ)))) =
        c * TauCeti.Probability.multivariateGaussianPDFReal m S x := by
    intro x
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hdet : 0 < S.det := hS.det_pos
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    rw [inner_toEuclideanLin_eq_dot]
    have hxm : (x - m).ofLp = x.ofLp - μ := rfl
    rw [hxm, show -(Fintype.card α : ℝ) / 2 = -((Fintype.card α : ℝ) / 2) by ring,
      show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg h2pi.le, Real.rpow_neg hdet.le,
      show -((x.ofLp - μ) ⬝ᵥ (S⁻¹ *ᵥ (x.ofLp - μ))) / 2 =
        -(1 / 2) * ((x.ofLp - μ) ⬝ᵥ (S⁻¹ *ᵥ (x.ofLp - μ))) by ring]
    dsimp only [c]
    have hc1 : (2 * Real.pi) ^ ((Fintype.card α : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h2pi _).ne'
    have hc2 : S.det ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdet _).ne'
    field_simp [hc1, hc2]
  simp_rw [hpt]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one m hS, mul_one]

omit [DecidableEq nx] in
/-- Output residual norm identity rewriting $\mathbf{y} - \mu^{(\mathbf{y})}(\theta, \mathbf{x})$ as
$-(\Xi(\theta)\mathbf{x} + z(\theta))$. -/
theorem ml_quad_norm_y_eq {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) (x : Fin nD × nx → ℝ) :
    (stackVec y - trajMeanY θ u x) ⬝ᵥ ((trajCovY θ nD)⁻¹ *ᵥ (stackVec y - trajMeanY θ u x)) =
      (obsBlockDiag θ u *ᵥ x + mlVecZ θ u y) ⬝ᵥ
        ((trajCovY θ nD)⁻¹ *ᵥ (obsBlockDiag θ u *ᵥ x + mlVecZ θ u y)) := by
  have hsub : stackVec y - trajMeanY θ u x = -(obsBlockDiag θ u *ᵥ x + mlVecZ θ u y) := by
    rw [trajMeanY_def, mlVecZ_def]; abel
  rw [hsub, Matrix.mulVec_neg, neg_dotProduct_neg]

/-- Completion of squares in the joint state-output Gaussian exponent with respect to
$\mathbf{x} \in \mathbb{R}^{n_D n_x}$ around `mlVecQ θ u y` and covariance `mlSq θ u`. -/
theorem ml_quad_completion_of_squares {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (x : Fin nD × nx → ℝ) :
    (stackVec y - trajMeanY θ u x) ⬝ᵥ ((trajCovY θ nD)⁻¹ *ᵥ (stackVec y - trajMeanY θ u x)) +
      (x - trajMeanX θ u) ⬝ᵥ ((trajCovX θ nD)⁻¹ *ᵥ (x - trajMeanX θ u)) =
      (x - mlVecQ θ u y) ⬝ᵥ ((mlSq θ u)⁻¹ *ᵥ (x - mlVecQ θ u y)) -
        mlVecQ θ u y ⬝ᵥ ((mlSq θ u)⁻¹ *ᵥ mlVecQ θ u y) +
        mlVecZ θ u y ⬝ᵥ ((trajCovY θ nD)⁻¹ *ᵥ mlVecZ θ u y) +
        trajMeanX θ u ⬝ᵥ ((trajCovX θ nD)⁻¹ *ᵥ trajMeanX θ u) := by
  rw [ml_quad_norm_y_eq, mlSq_inv_eq_postPrecisionX hθ u]
  set Ξ := obsBlockDiag θ u
  set Sy := trajCovY θ nD
  set Sx := trajCovX θ nD
  set P := postPrecisionX θ u
  set z := mlVecZ θ u y
  set mux := trajMeanX θ u
  set b := (Ξᵀ * Sy⁻¹) *ᵥ z - Sx⁻¹ *ᵥ mux
  have hSy : Sy⁻¹ᵀ = Sy⁻¹ := by rw [Matrix.transpose_nonsing_inv, trajCovY_transpose]
  have hSx : Sx⁻¹ᵀ = Sx⁻¹ := by rw [Matrix.transpose_nonsing_inv, trajCovX_transpose]
  have hP : Pᵀ = P := postPrecisionX_transpose θ u
  have hPq : P *ᵥ mlVecQ θ u y = -b := by
    rw [mlVecQ_def, ← mlVecZ_def, mlSq_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp
        (postPrecisionX_posDef hθ u).isUnit), Matrix.one_mulVec]
  rw [quad_symm_add hSy (Ξ *ᵥ x) z, quad_symm_sub hSx x mux,
    quad_symm_sub hP x (mlVecQ θ u y), hPq, dotProduct_neg]
  have hquad_x : (Ξ *ᵥ x) ⬝ᵥ (Sy⁻¹ *ᵥ (Ξ *ᵥ x)) + x ⬝ᵥ (Sx⁻¹ *ᵥ x) = x ⬝ᵥ (P *ᵥ x) := by
    dsimp only [P]
    rw [postPrecisionX_def, Matrix.add_mulVec, dotProduct_add]
    congr 1
    rw [dotProduct_comm (Ξ *ᵥ x), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_comm]
    simp only [Ξ, Sy, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hcross_z : (Ξ *ᵥ x) ⬝ᵥ (Sy⁻¹ *ᵥ z) = x ⬝ᵥ ((Ξᵀ * Sy⁻¹) *ᵥ z) := by
    rw [dotProduct_comm (Ξ *ᵥ x), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, dotProduct_comm]
  have hxb : x ⬝ᵥ b = x ⬝ᵥ ((Ξᵀ * Sy⁻¹) *ᵥ z) - x ⬝ᵥ (Sx⁻¹ *ᵥ mux) := by
    dsimp only [b]; rw [dotProduct_sub]
  linarith

/-- Closed-form intermediate marginal likelihood expression obtained after integrating out the state
trajectory $\mathbf{x}$ via the multidimensional Gaussian integral formula. -/
theorem marginalLikelihood_eq_integrated {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    marginalLikelihood θ u y =
      (2 * Real.pi) ^ (-(Fintype.card (Fin nD × ny) : ℝ) / 2) *
        ((mlSq θ u).det ^ ((1 : ℝ) / 2) /
          ((trajCovX θ nD).det ^ ((1 : ℝ) / 2) * (trajCovY θ nD).det ^ ((1 : ℝ) / 2))) *
        Real.exp ((1 / 2) *
          (mlVecQ θ u y ⬝ᵥ ((mlSq θ u)⁻¹ *ᵥ mlVecQ θ u y) -
            mlVecZ θ u y ⬝ᵥ ((trajCovY θ nD)⁻¹ *ᵥ mlVecZ θ u y) -
            trajMeanX θ u ⬝ᵥ ((trajCovX θ nD)⁻¹ *ᵥ trajMeanX θ u))) := by
  rw [marginalLikelihood_def]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdetX : 0 < (trajCovX θ nD).det := (trajCovX_posDef hθ nD).det_pos
  have hdetY : 0 < (trajCovY θ nD).det := (trajCovY_posDef hθ nD).det_pos
  let c₀ : ℝ :=
    (2 * Real.pi) ^ (-(Fintype.card (Fin nD × ny) : ℝ) / 2) *
      (2 * Real.pi) ^ (-(Fintype.card (Fin nD × nx) : ℝ) / 2) *
      ((trajCovY θ nD).det ^ (-(1 : ℝ) / 2) * (trajCovX θ nD).det ^ (-(1 : ℝ) / 2))
  let Econst : ℝ := Real.exp ((1 / 2) *
    (mlVecQ θ u y ⬝ᵥ ((mlSq θ u)⁻¹ *ᵥ mlVecQ θ u y) -
      mlVecZ θ u y ⬝ᵥ ((trajCovY θ nD)⁻¹ *ᵥ mlVecZ θ u y) -
      trajMeanX θ u ⬝ᵥ ((trajCovX θ nD)⁻¹ *ᵥ trajMeanX θ u)))
  have hintegrand : ∀ x : EuclideanSpace ℝ (Fin nD × nx),
      outputCondPDF θ u x (stackEuc y) * statePriorPDF θ u x =
        (c₀ * Econst) * Real.exp (-(1 / 2) *
          ((x.ofLp - mlVecQ θ u y) ⬝ᵥ ((mlSq θ u)⁻¹ *ᵥ (x.ofLp - mlVecQ θ u y)))) := by
    intro x
    rw [outputCondPDF_def, statePriorPDF_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    rw [inner_toEuclideanLin_eq_dot, inner_toEuclideanLin_eq_dot]
    have hy_lp : (stackEuc y - toEuc (trajMeanY θ u x.ofLp)).ofLp =
        stackVec y - trajMeanY θ u x.ofLp := rfl
    have hx_lp : (x - toEuc (trajMeanX θ u)).ofLp = x.ofLp - trajMeanX θ u := rfl
    rw [hy_lp, hx_lp]
    let qy := (stackVec y - trajMeanY θ u x.ofLp) ⬝ᵥ
      ((trajCovY θ nD)⁻¹ *ᵥ (stackVec y - trajMeanY θ u x.ofLp))
    let qx := (x.ofLp - trajMeanX θ u) ⬝ᵥ
      ((trajCovX θ nD)⁻¹ *ᵥ (x.ofLp - trajMeanX θ u))
    have hmul_exp :
        ((2 * Real.pi) ^ (-(Fintype.card (Fin nD × ny) : ℝ) / 2) *
          (trajCovY θ nD).det ^ (-(1 : ℝ) / 2) * Real.exp (-qy / 2)) *
        ((2 * Real.pi) ^ (-(Fintype.card (Fin nD × nx) : ℝ) / 2) *
          (trajCovX θ nD).det ^ (-(1 : ℝ) / 2) * Real.exp (-qx / 2)) =
        c₀ * Real.exp (-(1 / 2) * (qy + qx)) := by
      rw [show (2 * Real.pi) ^ (-(Fintype.card (Fin nD × ny) : ℝ) / 2) *
            (trajCovY θ nD).det ^ (-(1 : ℝ) / 2) * Real.exp (-qy / 2) *
            ((2 * Real.pi) ^ (-(Fintype.card (Fin nD × nx) : ℝ) / 2) *
              (trajCovX θ nD).det ^ (-(1 : ℝ) / 2) * Real.exp (-qx / 2)) =
          c₀ * (Real.exp (-qy / 2) * Real.exp (-qx / 2)) by dsimp only [c₀]; ring,
        ← Real.exp_add]
      congr 2; ring
    rw [hmul_exp]
    dsimp only [qy, qx]
    rw [ml_quad_completion_of_squares hθ u y x.ofLp]
    dsimp only [Econst]
    rw [mul_assoc c₀, ← Real.exp_add]
    congr 2; ring
  simp_rw [hintegrand]
  rw [integral_const_mul, integral_exp_quad_eq (mlVecQ θ u y) (mlSq_posDef hθ u)]
  dsimp only [c₀]
  have hpi_cancel : (2 * Real.pi) ^ (-(Fintype.card (Fin nD × nx) : ℝ) / 2) *
      (2 * Real.pi) ^ ((Fintype.card (Fin nD × nx) : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add h2pi, show -(Fintype.card (Fin nD × nx) : ℝ) / 2 +
      (Fintype.card (Fin nD × nx) : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
    Real.rpow_neg hdetY.le, Real.rpow_neg hdetX.le]
  calc
    ((2 * Real.pi) ^ (-(Fintype.card (Fin nD × ny) : ℝ) / 2) *
        (2 * Real.pi) ^ (-(Fintype.card (Fin nD × nx) : ℝ) / 2) *
        (((trajCovY θ nD).det ^ ((1 : ℝ) / 2))⁻¹ * ((trajCovX θ nD).det ^ ((1 : ℝ) / 2))⁻¹) *
        Econst) *
        ((2 * Real.pi) ^ ((Fintype.card (Fin nD × nx) : ℝ) / 2) * (mlSq θ u).det ^ ((1 : ℝ) / 2))
      = (2 * Real.pi) ^ (-(Fintype.card (Fin nD × ny) : ℝ) / 2) *
          ((2 * Real.pi) ^ (-(Fintype.card (Fin nD × nx) : ℝ) / 2) *
            (2 * Real.pi) ^ ((Fintype.card (Fin nD × nx) : ℝ) / 2)) *
          ((mlSq θ u).det ^ ((1 : ℝ) / 2) *
            (((trajCovX θ nD).det ^ ((1 : ℝ) / 2))⁻¹ *
              ((trajCovY θ nD).det ^ ((1 : ℝ) / 2))⁻¹)) * Econst := by ring
    _ = _ := by rw [hpi_cancel, mul_one, ← mul_inv, ← div_eq_mul_inv]

/-- Sherman–Morrison–Woodbury formula for $F(\theta)^{-1}$:
$F(\theta)^{-1} = S^{(\mathbf{y})}(\theta)^{-1} - S^{(\mathbf{y})}(\theta)^{-1} \Xi(\theta)
S_{\mathbf{q}}(\theta) \Xi(\theta)^\top S^{(\mathbf{y})}(\theta)^{-1}$. -/
theorem mlMatF_inv_eq {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) :
    (mlMatF θ u)⁻¹ = (trajCovY θ nD)⁻¹ -
      (trajCovY θ nD)⁻¹ * obsBlockDiag θ u * mlSq θ u * (obsBlockDiag θ u)ᵀ *
        (trajCovY θ nD)⁻¹ := by
  have hw := (trajCovY_posDef hθ nD).woodbury_inv_eq_sub' (trajCovX_posDef hθ nD) (obsBlockDiag θ u)
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hw
  rw [mlMatF_def, marginalCovY_def, add_comm, hw, mlSq_def, postPrecisionX_def, add_comm]

/-- Sherman–Morrison–Woodbury formula for $S_{\mathbf{q}}(\theta)$:
$S_{\mathbf{q}}(\theta) = S^{(\mathbf{x})}(\theta) - S^{(\mathbf{x})}(\theta) \Xi(\theta)^\top
F(\theta)^{-1} \Xi(\theta) S^{(\mathbf{x})}(\theta)$. -/
theorem mlSq_eq_sub {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) :
    mlSq θ u = trajCovX θ nD -
      trajCovX θ nD * (obsBlockDiag θ u)ᵀ * (mlMatF θ u)⁻¹ * obsBlockDiag θ u * trajCovX θ nD := by
  have hw := (trajCovX_posDef hθ nD).inv.woodbury_inv_eq_sub (trajCovY_posDef hθ nD).inv
    (obsBlockDiag θ u)
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hw
  have hXii : (trajCovX θ nD)⁻¹⁻¹ = trajCovX θ nD := Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (trajCovX_posDef hθ nD).isUnit)
  have hYii : (trajCovY θ nD)⁻¹⁻¹ = trajCovY θ nD := Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (trajCovY_posDef hθ nD).isUnit)
  rw [mlSq_def, postPrecisionX_def, add_comm, hw, hXii, hYii, mlMatF_def, marginalCovY_def,
    add_comm]

/-- Push-through identity $F(\theta)^{-1} \Xi(\theta) =
S^{(\mathbf{y})}(\theta)^{-1} \Xi(\theta) S_{\mathbf{q}}(\theta) S^{(\mathbf{x})}(\theta)^{-1}$. -/
theorem mlMatF_inv_mul_obsBlockDiag {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) :
    (mlMatF θ u)⁻¹ * obsBlockDiag θ u =
      (trajCovY θ nD)⁻¹ * obsBlockDiag θ u * mlSq θ u * (trajCovX θ nD)⁻¹ := by
  have hcap : IsUnit ((trajCovX θ nD)⁻¹ + (obsBlockDiag θ u)ᵀ * (trajCovY θ nD)⁻¹ *
      obsBlockDiag θ u) := by
    rw [add_comm, ← postPrecisionX_def]; exact (postPrecisionX_posDef hθ u).isUnit
  have hw := Matrix.woodbury_inv_mul_eq (trajCovY_posDef hθ nD).isUnit
    (trajCovX_posDef hθ nD).isUnit hcap
  rw [mlMatF_def, marginalCovY_def, add_comm, hw, mlSq_def, postPrecisionX_def, add_comm]

/-- Three-term reduction of the integrated Gaussian exponent via the Woodbury identities for
$F(\theta)^{-1}$ and $S_{\mathbf{q}}(\theta)$. -/
theorem ml_exponent_eq_three_terms {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    mlVecQ θ u y ⬝ᵥ ((mlSq θ u)⁻¹ *ᵥ mlVecQ θ u y) -
        mlVecZ θ u y ⬝ᵥ ((trajCovY θ nD)⁻¹ *ᵥ mlVecZ θ u y) -
        trajMeanX θ u ⬝ᵥ ((trajCovX θ nD)⁻¹ *ᵥ trajMeanX θ u) =
      -(mlVecZ θ u y ⬝ᵥ ((mlMatF θ u)⁻¹ *ᵥ mlVecZ θ u y)) -
        (obsBlockDiag θ u *ᵥ trajMeanX θ u) ⬝ᵥ
          ((mlMatF θ u)⁻¹ *ᵥ (obsBlockDiag θ u *ᵥ trajMeanX θ u)) -
        2 * (mlVecZ θ u y ⬝ᵥ
          (((trajCovY θ nD)⁻¹ * obsBlockDiag θ u * mlSq θ u * (trajCovX θ nD)⁻¹) *ᵥ
            trajMeanX θ u)) := by
  set Ξ := obsBlockDiag θ u
  set Sy := trajCovY θ nD
  set Sx := trajCovX θ nD
  set Sq := mlSq θ u
  set F := mlMatF θ u
  set z := mlVecZ θ u y
  set mux := trajMeanX θ u
  set b := (Ξᵀ * Sy⁻¹) *ᵥ z - Sx⁻¹ *ᵥ mux
  have hPq : Sq⁻¹ *ᵥ mlVecQ θ u y = -b := by
    rw [mlSq_inv_eq_postPrecisionX hθ u, mlVecQ_def, ← mlVecZ_def, mlSq_def, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (postPrecisionX_posDef hθ u).isUnit), Matrix.one_mulVec]
  have hqb : mlVecQ θ u y ⬝ᵥ (Sq⁻¹ *ᵥ mlVecQ θ u y) = b ⬝ᵥ (Sq *ᵥ b) := by
    rw [hPq, mlVecQ_def, ← mlVecZ_def]
    change (-(Sq *ᵥ b)) ⬝ᵥ (-b) = b ⬝ᵥ (Sq *ᵥ b)
    rw [neg_dotProduct_neg, dotProduct_comm]
  have hSq_sym : Sqᵀ = Sq := mlSq_transpose θ u
  have hSy_sym : Sy⁻¹ᵀ = Sy⁻¹ := by rw [Matrix.transpose_nonsing_inv, trajCovY_transpose]
  have hSx_sym : Sx⁻¹ᵀ = Sx⁻¹ := by rw [Matrix.transpose_nonsing_inv, trajCovX_transpose]
  rw [hqb, quad_symm_sub hSq_sym ((Ξᵀ * Sy⁻¹) *ᵥ z) (Sx⁻¹ *ᵥ mux)]
  have ht1 : ((Ξᵀ * Sy⁻¹) *ᵥ z) ⬝ᵥ (Sq *ᵥ ((Ξᵀ * Sy⁻¹) *ᵥ z)) - z ⬝ᵥ (Sy⁻¹ *ᵥ z) =
      -(z ⬝ᵥ (F⁻¹ *ᵥ z)) := by
    rw [mlMatF_inv_eq hθ u, Matrix.sub_mulVec, dotProduct_sub]
    have h1 : ((Ξᵀ * Sy⁻¹) *ᵥ z) ⬝ᵥ (Sq *ᵥ ((Ξᵀ * Sy⁻¹) *ᵥ z)) =
        z ⬝ᵥ ((Sy⁻¹ * Ξ * Sq * Ξᵀ * Sy⁻¹) *ᵥ z) := by
      rw [dotProduct_comm ((Ξᵀ * Sy⁻¹) *ᵥ z), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_mul, hSy_sym, Matrix.transpose_transpose, dotProduct_comm]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    linarith
  have ht2 : (Sx⁻¹ *ᵥ mux) ⬝ᵥ (Sq *ᵥ (Sx⁻¹ *ᵥ mux)) - mux ⬝ᵥ (Sx⁻¹ *ᵥ mux) =
      -((Ξ *ᵥ mux) ⬝ᵥ (F⁻¹ *ᵥ (Ξ *ᵥ mux))) := by
    have hXdet := (Matrix.isUnit_iff_isUnit_det Sx).mp (trajCovX_posDef hθ nD).isUnit
    have hSq_def : Sq = Sx - Sx * Ξᵀ * F⁻¹ * Ξ * Sx := mlSq_eq_sub hθ u
    have hSq_sand : Sx⁻¹ * Sq * Sx⁻¹ = Sx⁻¹ - Ξᵀ * F⁻¹ * Ξ := by
      rw [hSq_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul Sx hXdet, Matrix.one_mul]
      congr 1
      calc Sx⁻¹ * (Sx * Ξᵀ * F⁻¹ * Ξ * Sx) * Sx⁻¹
          = (Sx⁻¹ * Sx) * (Ξᵀ * F⁻¹ * Ξ) * (Sx * Sx⁻¹) := by simp only [Matrix.mul_assoc]
        _ = Ξᵀ * F⁻¹ * Ξ := by
            rw [Matrix.nonsing_inv_mul Sx hXdet, Matrix.mul_nonsing_inv Sx hXdet,
              Matrix.one_mul, Matrix.mul_one]
    have hlhs : (Sx⁻¹ *ᵥ mux) ⬝ᵥ (Sq *ᵥ (Sx⁻¹ *ᵥ mux)) = mux ⬝ᵥ ((Sx⁻¹ * Sq * Sx⁻¹) *ᵥ mux) := by
      rw [dotProduct_comm (Sx⁻¹ *ᵥ mux), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hSx_sym, dotProduct_comm]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hrhs : (Ξ *ᵥ mux) ⬝ᵥ (F⁻¹ *ᵥ (Ξ *ᵥ mux)) = mux ⬝ᵥ ((Ξᵀ * F⁻¹ * Ξ) *ᵥ mux) := by
      rw [dotProduct_comm (Ξ *ᵥ mux), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        dotProduct_comm]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hlhs, hSq_sand, Matrix.sub_mulVec, dotProduct_sub, hrhs]; ring
  have ht3 : ((Ξᵀ * Sy⁻¹) *ᵥ z) ⬝ᵥ (Sq *ᵥ (Sx⁻¹ *ᵥ mux)) =
      z ⬝ᵥ ((Sy⁻¹ * Ξ * Sq * Sx⁻¹) *ᵥ mux) := by
    rw [dotProduct_comm ((Ξᵀ * Sy⁻¹) *ᵥ z), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_mul, hSy_sym, Matrix.transpose_transpose, dotProduct_comm]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  linarith

/-- Single quadratic-form simplification of the integrated Gaussian exponent:
$-(z(\theta) + \Xi(\theta)\mu^{(\mathbf{x})}(\theta))^\top F(\theta)^{-1}
(z(\theta) + \Xi(\theta)\mu^{(\mathbf{x})}(\theta))$. -/
theorem ml_exponent_simplified {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    mlVecQ θ u y ⬝ᵥ ((mlSq θ u)⁻¹ *ᵥ mlVecQ θ u y) -
        mlVecZ θ u y ⬝ᵥ ((trajCovY θ nD)⁻¹ *ᵥ mlVecZ θ u y) -
        trajMeanX θ u ⬝ᵥ ((trajCovX θ nD)⁻¹ *ᵥ trajMeanX θ u) =
      -((mlVecZ θ u y + obsBlockDiag θ u *ᵥ trajMeanX θ u) ⬝ᵥ
        ((mlMatF θ u)⁻¹ *ᵥ (mlVecZ θ u y + obsBlockDiag θ u *ᵥ trajMeanX θ u))) := by
  have hFinv_sym : (mlMatF θ u)⁻¹ᵀ = (mlMatF θ u)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, mlMatF_transpose]
  rw [ml_exponent_eq_three_terms hθ u y, ← mlMatF_inv_mul_obsBlockDiag hθ u,
    ← Matrix.mulVec_mulVec, quad_symm_add hFinv_sym]
  ring

/-- Matrix determinant factorization linking `postPrecisionX`, `trajCovX`, `trajCovY`, and
`marginalCovY`:
$\det(\Xi^\top S_y^{-1} \Xi + S_x^{-1}) \det(S_x) \det(S_y) = \det(\Xi S_x \Xi^\top + S_y)$. -/
theorem postPrecisionX_det_mul_eq_marginalCovY_det {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) :
    (postPrecisionX θ u).det * (trajCovX θ nD).det * (trajCovY θ nD).det =
      (marginalCovY θ u).det := by
  have hd := Matrix.det_add_mul_mul_eq_mul_det (obsBlockDiag θ u) (obsBlockDiag θ u)ᵀ
    (trajCovY_posDef hθ nD).isUnit (trajCovX_posDef hθ nD).isUnit
  rw [marginalCovY_def, add_comm, hd, add_comm ((trajCovX θ nD)⁻¹), ← postPrecisionX_def]
  ring

/-! ### 3. Closed-Form Marginal Likelihood and Log-Likelihood -/

/-- Exact exponential representation of the marginal likelihood on $\Theta$:
$p(\mathbf{y} \mid \theta, \mathbf{u}) = (2\pi)^{-n_D n_y / 2} \exp(-\frac{1}{2} J(\theta))$. -/
theorem marginalLikelihood_eq_exp_mlCost {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    marginalLikelihood θ u y =
      (2 * Real.pi) ^ (-(Fintype.card (Fin nD × ny) : ℝ) / 2) *
        Real.exp (-(1 / 2) * mlCost u y θ) := by
  rw [marginalLikelihood_eq_integrated hθ u y, ml_exponent_simplified hθ u y, mlCost_def]
  have hdP : 0 < (postPrecisionX θ u).det := (postPrecisionX_posDef hθ u).det_pos
  have hdX : 0 < (trajCovX θ nD).det := (trajCovX_posDef hθ nD).det_pos
  have hdY : 0 < (trajCovY θ nD).det := (trajCovY_posDef hθ nD).det_pos
  have hdetSq : (mlSq θ u).det ^ ((1 : ℝ) / 2) = ((postPrecisionX θ u).det ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [mlSq_def, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.inv_rpow hdP.le]
  have hrpow_log : ∀ {d : ℝ}, 0 < d → Real.exp (-(1 / 2) * Real.log d) = (d ^ ((1 : ℝ) / 2))⁻¹ := by
    intro d hd
    rw [← Real.rpow_neg hd.le, Real.rpow_def_of_pos hd]; ring_nf
  let r := mlVecZ θ u y + obsBlockDiag θ u *ᵥ trajMeanX θ u
  let q := r ⬝ᵥ ((marginalCovY θ u)⁻¹ *ᵥ r)
  have hexp_split : Real.exp (-(1 / 2) *
      (Real.log (postPrecisionX θ u).det + Real.log (trajCovX θ nD).det +
        Real.log (trajCovY θ nD).det + q)) =
      (mlSq θ u).det ^ ((1 : ℝ) / 2) /
        ((trajCovX θ nD).det ^ ((1 : ℝ) / 2) * (trajCovY θ nD).det ^ ((1 : ℝ) / 2)) *
      Real.exp ((1 / 2) * -(r ⬝ᵥ ((mlMatF θ u)⁻¹ *ᵥ r))) := by
    rw [show -(1 / 2) * (Real.log (postPrecisionX θ u).det + Real.log (trajCovX θ nD).det +
          Real.log (trajCovY θ nD).det + q) =
        (-(1 / 2) * Real.log (postPrecisionX θ u).det +
          -(1 / 2) * Real.log (trajCovX θ nD).det +
          -(1 / 2) * Real.log (trajCovY θ nD).det) +
          (1 / 2) * -q by ring,
      Real.exp_add, Real.exp_add, Real.exp_add, hrpow_log hdP, hrpow_log hdX, hrpow_log hdY,
      hdetSq, mlMatF_def]
    have h1 : (postPrecisionX θ u).det ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdP _).ne'
    have h2 : (trajCovX θ nD).det ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdX _).ne'
    have h3 : (trajCovY θ nD).det ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdY _).ne'
    dsimp only [q]
    field_simp [h1, h2, h3]
  rw [← mlVecZ_def, hexp_split, mul_assoc]

/-- The marginal likelihood integral coincides with the closed-form Gaussian density
`marginalOutputPDF θ u (stackEuc y)` on $\Theta$. -/
theorem marginalLikelihood_eq_marginalOutputPDF {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    marginalLikelihood θ u y = marginalOutputPDF θ u (stackEuc y) := by
  rw [marginalLikelihood_eq_exp_mlCost hθ u y, marginalOutputPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [inner_toEuclideanLin_eq_dot, mlCost_def]
  have hdP : 0 < (postPrecisionX θ u).det := (postPrecisionX_posDef hθ u).det_pos
  have hdX : 0 < (trajCovX θ nD).det := (trajCovX_posDef hθ nD).det_pos
  have hdY : 0 < (trajCovY θ nD).det := (trajCovY_posDef hθ nD).det_pos
  have hdF : 0 < (marginalCovY θ u).det := (marginalCovY_posDef hθ u).det_pos
  have hlogF : Real.log (postPrecisionX θ u).det + Real.log (trajCovX θ nD).det +
      Real.log (trajCovY θ nD).det = Real.log (marginalCovY θ u).det := by
    rw [← Real.log_mul hdP.ne' hdX.ne', ← Real.log_mul (mul_pos hdP hdX).ne' hdY.ne',
      postPrecisionX_det_mul_eq_marginalCovY_det hθ u]
  have hr_neg : (stackEuc y - toEuc (marginalMeanY θ u)).ofLp =
      -(feedthroughBlockDiag θ nD *ᵥ stackVec u - stackVec y +
        obsBlockDiag θ u *ᵥ trajMeanX θ u) := by
    change stackVec y - marginalMeanY θ u = _; rw [marginalMeanY_def]; abel
  rw [hr_neg, Matrix.mulVec_neg, neg_dotProduct_neg, hlogF]
  let q := (feedthroughBlockDiag θ nD *ᵥ stackVec u - stackVec y +
    obsBlockDiag θ u *ᵥ trajMeanX θ u) ⬝ᵥ
      ((marginalCovY θ u)⁻¹ *ᵥ (feedthroughBlockDiag θ nD *ᵥ stackVec u - stackVec y +
        obsBlockDiag θ u *ᵥ trajMeanX θ u))
  rw [show -(1 / 2) * (Real.log (marginalCovY θ u).det + q) =
      Real.log (marginalCovY θ u).det * (-(1 : ℝ) / 2) + -q / 2 by ring,
    Real.exp_add, ← Real.rpow_def_of_pos hdF, ← mul_assoc]

/-- Strict positivity of `marginalLikelihood θ u y` for all $\theta \in \Theta$. -/
theorem marginalLikelihood_pos {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    0 < marginalLikelihood θ u y := by
  rw [marginalLikelihood_eq_exp_mlCost hθ u y]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- Exact log-likelihood identity on $\Theta$:
$\log p(\mathbf{y} \mid \theta, \mathbf{u}) =
-\frac{1}{2} J(\theta) - \frac{n_D n_y}{2} \log(2\pi)$. -/
theorem log_marginalLikelihood_eq {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    Real.log (marginalLikelihood θ u y) =
      -(1 / 2) * mlCost u y θ -
        ((Fintype.card (Fin nD × ny) : ℝ) / 2) * Real.log (2 * Real.pi) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [marginalLikelihood_eq_exp_mlCost hθ u y,
    Real.log_mul (Real.rpow_pos_of_pos h2pi _).ne' (Real.exp_pos _).ne',
    Real.log_rpow h2pi, Real.log_exp]
  ring

/-- Discrepancy witness for the normalization sign in Appendix B (`sec_99_appendix.tex`, line 709):
for any $n_D \ge 1$, nonempty output space `ny`, and feasible $\theta \in \Theta$,
$\log p(\mathbf{y} \mid \theta, \mathbf{u}) = -\frac{1}{2} J(\theta) -
\frac{n_D n_y}{2}\log(2\pi)$ disagrees with the printed expression
$-\frac{1}{2} J(\theta) + \frac{n_D n_y}{2}\log(2\pi)$ by $n_D n_y \log(2\pi) > 0$. -/
theorem log_marginalLikelihood_appendix_sign_discrepancy {nD : ℕ} (hnD : 1 ≤ nD) [Nonempty ny]
    {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    Real.log (marginalLikelihood θ u y) ≠
      -(1 / 2) * mlCost u y θ +
        ((Fintype.card (Fin nD × ny) : ℝ) / 2) * Real.log (2 * Real.pi) := by
  rw [log_marginalLikelihood_eq hθ u y]
  have hcard : (0 : ℝ) < (Fintype.card (Fin nD × ny) : ℝ) := by
    have : Nonempty (Fin nD) := ⟨⟨0, hnD⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hlog : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.two_le_pi])
  intro hEq
  linarith [mul_pos hcard hlog]

/-! ### 4. Equivalence Between Likelihood Maximization and Cost Minimization -/

/-- Order-reversing monotonicity equivalence between `marginalLikelihood` and `mlCost` on $\Theta$.
-/
theorem marginalLikelihood_le_iff_mlCost_le {nD : ℕ} {θ₁ θ₂ : ParamSpace nx nu ny}
    (hθ₁ : θ₁ ∈ FeasibleParams nx nu ny) (hθ₂ : θ₂ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    marginalLikelihood θ₁ u y ≤ marginalLikelihood θ₂ u y ↔ mlCost u y θ₂ ≤ mlCost u y θ₁ := by
  rw [marginalLikelihood_eq_exp_mlCost hθ₁ u y, marginalLikelihood_eq_exp_mlCost hθ₂ u y,
    mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos (by positivity) _), Real.exp_le_exp]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Maximizing `marginalLikelihood` on `FeasibleParams nx nu ny` is equivalent to minimizing
`mlCost u y` on `FeasibleParams nx nu ny`. -/
theorem isMaxOn_marginalLikelihood_iff_isMinOn_mlCost {nD : ℕ} {θ₀ : ParamSpace nx nu ny}
    (hθ₀ : θ₀ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    IsMaxOn (fun θ ↦ marginalLikelihood θ u y) (FeasibleParams nx nu ny) θ₀ ↔
      IsMinOn (mlCost u y) (FeasibleParams nx nu ny) θ₀ :=
  forall₂_congr fun _ hθ ↦ marginalLikelihood_le_iff_mlCost_le hθ hθ₀ u y

/-- Equality of the feasible argmax set of `marginalLikelihood` and the feasible argmin set of
`mlCost u y`. -/
theorem argmax_marginalLikelihood_eq_argmin_mlCost {nD : ℕ}
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    {θ ∈ FeasibleParams nx nu ny |
        IsMaxOn (fun θ' ↦ marginalLikelihood θ' u y) (FeasibleParams nx nu ny) θ} =
      {θ ∈ FeasibleParams nx nu ny | IsMinOn (mlCost u y) (FeasibleParams nx nu ny) θ} := by
  ext θ
  exact and_congr_right fun hθ ↦ isMaxOn_marginalLikelihood_iff_isMinOn_mlCost hθ u y

/-- Minimizing `mlCost u y` over $\Theta$ is equivalent to minimizing the extended-real cost
`mlCostEReal u y` over the ambient space $\mathbb{V}$. -/
theorem isMinOn_mlCost_iff_isMinOn_mlCostEReal_univ {nD : ℕ} {θ₀ : ParamSpace nx nu ny}
    (hθ₀ : θ₀ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    IsMinOn (mlCost u y) (FeasibleParams nx nu ny) θ₀ ↔
      IsMinOn (mlCostEReal u y) Set.univ θ₀ := by
  constructor
  · intro hmin θ _
    by_cases hθ : θ ∈ FeasibleParams nx nu ny
    · change mlCostEReal u y θ₀ ≤ mlCostEReal u y θ
      rw [mlCostEReal_of_mem u y hθ₀, mlCostEReal_of_mem u y hθ]
      exact EReal.coe_le_coe_iff.mpr (hmin hθ)
    · change mlCostEReal u y θ₀ ≤ mlCostEReal u y θ
      rw [mlCostEReal_of_not_mem u y hθ]
      exact le_top
  · intro hmin θ hθ
    have hle : mlCostEReal u y θ₀ ≤ mlCostEReal u y θ := hmin (Set.mem_univ θ)
    rw [mlCostEReal_of_mem u y hθ₀, mlCostEReal_of_mem u y hθ] at hle
    exact EReal.coe_le_coe_iff.mp hle

/-- Maximizing `marginalLikelihood` over $\Theta$ is equivalent to minimizing `mlCostEReal u y`
over $\mathbb{V}$. -/
theorem isMaxOn_marginalLikelihood_iff_isMinOn_mlCostEReal_univ {nD : ℕ}
    {θ₀ : ParamSpace nx nu ny} (hθ₀ : θ₀ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    IsMaxOn (fun θ ↦ marginalLikelihood θ u y) (FeasibleParams nx nu ny) θ₀ ↔
      IsMinOn (mlCostEReal u y) Set.univ θ₀ :=
  (isMaxOn_marginalLikelihood_iff_isMinOn_mlCost hθ₀ u y).trans
    (isMinOn_mlCost_iff_isMinOn_mlCostEReal_univ hθ₀ u y)

/-- Unconditional equality between the feasible argmax set of `marginalLikelihood` and the ambient
argmin set of `mlCostEReal u y`. -/
theorem argmax_marginalLikelihood_eq_argmin_mlCostEReal_univ {nD : ℕ}
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    {θ ∈ FeasibleParams nx nu ny |
        IsMaxOn (fun θ' ↦ marginalLikelihood θ' u y) (FeasibleParams nx nu ny) θ} =
      {θ : ParamSpace nx nu ny | IsMinOn (mlCostEReal u y) Set.univ θ} := by
  ext θ
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hθ, hmax⟩ ↦ (isMaxOn_marginalLikelihood_iff_isMinOn_mlCostEReal_univ hθ u y).mp hmax,
    fun hmin ↦ ?_⟩
  have hθ : θ ∈ FeasibleParams nx nu ny := by
    by_contra hnot
    obtain ⟨θ₁, hθ₁⟩ := feasibleParams_nonempty (nx := nx) (nu := nu) (ny := ny)
    have hle : mlCostEReal u y θ ≤ mlCostEReal u y θ₁ := hmin (Set.mem_univ θ₁)
    rw [mlCostEReal_of_not_mem u y hnot, mlCostEReal_of_mem u y hθ₁, top_le_iff] at hle
    exact EReal.coe_ne_top _ hle
  exact ⟨hθ, (isMaxOn_marginalLikelihood_iff_isMinOn_mlCostEReal_univ hθ u y).mpr hmin⟩

/-! ### 5. Complete-Data Bayes Density Rule and Marginalization Bridge -/

private lemma block_schur_gaussianPDFReal_eq_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (m : EuclideanSpace ℝ (ι ⊕ κ)) {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hS : S.PosDef) (x₁ : EuclideanSpace ℝ ι) (x₂ : EuclideanSpace ℝ κ) :
    TauCeti.Probability.multivariateGaussianPDFReal m S
        (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) =
      TauCeti.Probability.multivariateGaussianPDFReal (m.gaussianCondMean S x₂)
          S.gaussianCondCov x₁ *
        TauCeti.Probability.multivariateGaussianPDFReal (EuclideanSpace.sumEquivProd m).2
          (S.submatrix Sum.inr Sum.inr) x₂ := by
  let S₁₁ := S.submatrix Sum.inl Sum.inl
  let S₁₂ := S.submatrix Sum.inl Sum.inr
  let S₂₁ := S.submatrix Sum.inr Sum.inl
  let S₂₂ := S.submatrix Sum.inr Sum.inr
  have hS₂₂ : S₂₂.PosDef := hS.submatrix Sum.inr_injective
  have hSc : S.gaussianCondCov.PosDef := hS.gaussianCondCov
  have hSsym : Sᵀ = S := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian
  have hS₂₂sym : S₂₂ᵀ = S₂₂ := by
    ext i j
    simpa only [S₂₂, Matrix.transpose_apply, Matrix.submatrix_apply] using
      congrFun (congrFun hSsym (Sum.inr i)) (Sum.inr j)
  have hS₂₁ : S₂₁ = S₁₂ᵀ := by
    ext i j
    simpa only [S₂₁, S₁₂, Matrix.transpose_apply, Matrix.submatrix_apply] using
      (congrFun (congrFun hSsym (Sum.inr i)) (Sum.inl j)).symm
  have hblocks : Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ = S := by
    ext (i | i) (j | j) <;> rfl
  let K : Matrix ι κ ℝ := S₁₂ * S₂₂⁻¹
  have hKS₂₂ : K * S₂₂ = S₁₂ := by
    dsimp only [K]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hS₂₂.isUnit), Matrix.mul_one]
  have hS₂₂Kt : S₂₂ * Kᵀ = S₂₁ := by
    dsimp only [K]
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hS₂₂sym, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS₂₂.isUnit),
      Matrix.one_mul, hS₂₁]
  have hSc_eq : S.gaussianCondCov = S₁₁ - S₁₂ * S₂₂⁻¹ * S₂₁ := Matrix.gaussianCondCov_of_posDef hS₂₂
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 K 0 1
  let Linv : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 (-K) 0 1
  let Dinv : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks S.gaussianCondCov⁻¹ 0 0 S₂₂⁻¹
  have hLLinv : L * Linv = 1 := by
    dsimp only [L, Linv]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  have hLinvL : Linv * L = 1 := by
    dsimp only [L, Linv]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  have hL_decomp : L * Matrix.fromBlocks S.gaussianCondCov 0 0 S₂₂ * Lᵀ = S := by
    dsimp only [L]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      Matrix.transpose_one, Matrix.transpose_zero, hKS₂₂, hS₂₂Kt]
    rw [show S₁₂ * Kᵀ = S₁₂ * S₂₂⁻¹ * S₂₁ by
      dsimp only [K]
      rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hS₂₂sym, hS₂₁, Matrix.mul_assoc],
      hSc_eq, sub_add_cancel, hblocks]
  have hSinv : S⁻¹ = Linvᵀ * Dinv * Linv := by
    refine Matrix.inv_eq_right_inv ?_
    have hL_t : Lᵀ * Linvᵀ = 1 := by rw [← Matrix.transpose_mul, hLinvL, Matrix.transpose_one]
    have hD_mul : Matrix.fromBlocks S.gaussianCondCov 0 0 S₂₂ * Dinv = 1 := by
      dsimp only [Dinv]
      rw [Matrix.fromBlocks_multiply]
      simp [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hSc.isUnit),
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS₂₂.isUnit),
        Matrix.fromBlocks_one]
    calc S * (Linvᵀ * Dinv * Linv)
        = L * Matrix.fromBlocks S.gaussianCondCov 0 0 S₂₂ * (Lᵀ * Linvᵀ) * Dinv * Linv := by
            conv_lhs => arg 1; rw [← hL_decomp]
            simp only [Matrix.mul_assoc]
      _ = L * (Matrix.fromBlocks S.gaussianCondCov 0 0 S₂₂ * Dinv) * Linv := by
            rw [hL_t, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD_mul, Matrix.mul_one, hLLinv]
  have hdetS : S.det = S.gaussianCondCov.det * S₂₂.det := by
    let _ := hS₂₂.isUnit.invertible
    conv_lhs => rw [← hblocks]
    rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, ← hSc_eq, mul_comm]
  let m₁ := (EuclideanSpace.sumEquivProd m).1
  let m₂ := (EuclideanSpace.sumEquivProd m).2
  let d₁ : ι → ℝ := (x₁ - m₁).ofLp
  let d₂ : κ → ℝ := (x₂ - m₂).ofLp
  have hd_lp : (EuclideanSpace.sumEquivProd.symm (x₁, x₂) - m).ofLp = Sum.elim d₁ d₂ := by
    ext (i | j) <;> rfl
  have hmcond_lp : (x₁ - m.gaussianCondMean S x₂).ofLp = d₁ - K *ᵥ d₂ := by
    rw [m.gaussianCondMean_of_posDef hS₂₂ x₂]
    have hlin : ((S₁₂ * S₂₂⁻¹).toEuclideanLin (x₂ - m₂)).ofLp = K *ᵥ d₂ := by
      simpa only [Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) (S₁₂ * S₂₂⁻¹) (x₂ - m₂)
    ext i
    change x₁.ofLp i - (m₁.ofLp i + ((S₁₂ * S₂₂⁻¹).toEuclideanLin (x₂ - m₂)).ofLp i) = _
    rw [hlin]; dsimp [d₁]; ring
  have hquad : (Sum.elim d₁ d₂) ⬝ᵥ (S⁻¹ *ᵥ Sum.elim d₁ d₂) =
      (d₁ - K *ᵥ d₂) ⬝ᵥ (S.gaussianCondCov⁻¹ *ᵥ (d₁ - K *ᵥ d₂)) +
        d₂ ⬝ᵥ (S₂₂⁻¹ *ᵥ d₂) := by
    have hLinv_vec : Linv *ᵥ Sum.elim d₁ d₂ = Sum.elim (d₁ - K *ᵥ d₂) d₂ := by
      dsimp only [Linv]
      rw [Matrix.fromBlocks_mulVec]
      simp [Matrix.neg_mulVec, sub_eq_add_neg]
    rw [hSinv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hLinv_vec]
    dsimp only [Dinv]
    rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
      dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [inner_toEuclideanLin_eq_dot, inner_toEuclideanLin_eq_dot, inner_toEuclideanLin_eq_dot,
    hd_lp, hmcond_lp, hquad, Fintype.card_sum, Nat.cast_add,
    show -((Fintype.card ι : ℝ) + (Fintype.card κ : ℝ)) / 2 =
      -(Fintype.card ι : ℝ) / 2 + -(Fintype.card κ : ℝ) / 2 by ring,
    Real.rpow_add h2pi, hdetS, Real.mul_rpow hSc.det_pos.le hS₂₂.det_pos.le,
    show -((d₁ - K *ᵥ d₂) ⬝ᵥ (S.gaussianCondCov⁻¹ *ᵥ (d₁ - K *ᵥ d₂)) +
        d₂ ⬝ᵥ (S₂₂⁻¹ *ᵥ d₂)) / 2 =
      -((d₁ - K *ᵥ d₂) ⬝ᵥ (S.gaussianCondCov⁻¹ *ᵥ (d₁ - K *ᵥ d₂))) / 2 +
      -(d₂ ⬝ᵥ (S₂₂⁻¹ *ᵥ d₂)) / 2 by ring,
    Real.exp_add]
  ring

/-- Bayes' rule for the positive Gaussian densities on $\Theta$:
$p(\mathbf{x}_{0:n_D}, \mathbf{y} \mid \theta, \mathbf{u}) =
p(\mathbf{x}_{0:n_D} \mid \mathbf{y}, \theta, \mathbf{u}) \, p(\mathbf{y} \mid \theta, \mathbf{u})$.
-/
theorem completeDataPDF_eq_posteriorStatePDF_mul {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (x : EuclideanSpace ℝ (Fin (nD + 1) × nx)) :
    completeDataPDF θ u (EuclideanSpace.sumEquivProd.symm (x, stackEuc y)) =
      posteriorStatePDF θ u y x * marginalLikelihood θ u y := by
  rw [completeDataPDF_def, posteriorStatePDF_def, posteriorStateMean_def, posteriorStateCov_def,
    marginalLikelihood_eq_marginalOutputPDF hθ u y, marginalOutputPDF_def,
    block_schur_gaussianPDFReal_eq_mul (completeDataMean θ u) (completeDataCov_posDef hθ u)
      x (stackEuc y)]
  have hm₂ :
      (EuclideanSpace.sumEquivProd (completeDataMean θ u)).2 = toEuc (marginalMeanY θ u) := by
    ext p; rfl
  have hS₂₂ : (completeDataCov θ u).submatrix Sum.inr Sum.inr = marginalCovY θ u := by
    ext p q; rfl
  rw [hm₂, hS₂₂]

/-- Marginalizing the complete-data density
$p(\mathbf{x}_{0:n_D}, \mathbf{y} \mid \theta, \mathbf{u})$ over
$\mathbf{x}_{0:n_D} \in \mathbb{R}^{(n_D + 1) n_x}$ recovers `marginalLikelihood θ u y`. -/
theorem integral_completeDataPDF_eq_marginalLikelihood {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin (nD + 1) × nx),
      completeDataPDF θ u (EuclideanSpace.sumEquivProd.symm (x, stackEuc y))) =
        marginalLikelihood θ u y := by
  simp_rw [completeDataPDF_eq_posteriorStatePDF_mul hθ u y, posteriorStatePDF_def]
  rw [integral_mul_const, integral_gaussianPDFReal_eq_one _ (posteriorStateCov_posDef hθ u),
    one_mul]

end MLFormulation

end Papers.arxiv_2502_15667
