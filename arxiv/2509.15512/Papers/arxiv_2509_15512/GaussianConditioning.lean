module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Calvetti, N. Hyvönen, V. Kolehmainen, E.
   Somersalo, "Spotlight Inversion by Orthogonal Projections", arXiv:2509.15512v2,
   https://arxiv.org/abs/2509.15512v2, DOI: https://doi.org/10.1137/25m1807150. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2509_15512.BayesianLinearModel
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Papers.arxiv_2509_15512.ForwardSpotlight
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Joint Gaussian Covariances and Regular Conditional Distributions

Formalization of the full and region-of-interest (ROI) joint Gaussian covariance matrices,
Schur-complement conditional parameters, stochastic laws, and regular conditional distributions
(`condDistrib`) for the Bayesian linear inverse model from Section 3.1 of:

> D. Calvetti, N. Hyvönen, V. Kolehmainen, and E. Somersalo,
> *Spotlight inversion by orthogonal projections*,
> `arXiv:2509.15512` (`ProjectionPaperRevision.tex`,
> lines 287–403).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2509.15512»`.

- **Joint covariance matrices and Gaussian conditioning parameters**:
  - `bayesianFullJointCov`, `bayesianFullJointCov_def`,
    `posSemidef_bayesianFullJointCov`, `posDef_bayesianFullJointCov`,
    `gaussianCondMean_bayesianFullJointCov`, `gaussianCondCov_bayesianFullJointCov`:
    joint covariance of `(X, B)` and identification of its Gaussian conditional mean and
    covariance with `bayesianPostMean` and `bayesianPostCov`.
  - `bayesianMarginalJointCov`, `bayesianMarginalJointCov_def`,
    `bayesianMarginalJointCov_eq_submatrix`, `posSemidef_bayesianMarginalJointCov`,
    `posDef_bayesianMarginalJointCov`, `gaussianCondMean_bayesianMarginalJointCov`,
    `gaussianCondCov_bayesianMarginalJointCov`:
    joint covariance of `(X₁, B)` and identification of its conditional mean and covariance with
    `spotlightMarginalMean` and `spotlightMarginalCov`.
- **Stochastic model laws and regular conditional distributions**:
  - `hasLaw_spotlightObs`, `hasLaw_spotlightFullJoint`, `hasLaw_spotlightMarginalJoint`,
    `covMatrix_map_spotlightMarginalJoint`:
    Gaussian laws of `B`, `(X, B)`, and `Z = (X₁, B)`, and the second-moment identity
    $\mathbb{E}[Z Z^\top] = \mathrm{bayesianMarginalJointCov}$.
  - `condDistrib_spotlightFull`, `condDistrib_spotlightMarginal`,
    `map_fst_condDistrib_spotlightFull_eq_condDistrib_spotlightMarginal`:
    regular conditional distributions of `X` and `X₁` given `B`, together with measure-level
    equivalence of pushing forward `condDistrib X B P b` to the ROI block and
    `condDistrib X₁ B P b`.

## Source correspondence

- `ProjectionPaperRevision.tex`:
  - Section 3.1, lines 299–310: `hasLaw_spotlightObs`, `hasLaw_spotlightFullJoint`.
  - Section 3.1, lines 312–341 (`\label{eq:marginalX1}`):
    `map_fst_condDistrib_spotlightFull_eq_condDistrib_spotlightMarginal`.
  - Section 3.1, lines 344–373: `bayesianMarginalJointCov`, `hasLaw_spotlightMarginalJoint`,
    `covMatrix_map_spotlightMarginalJoint`, `gaussianCondMean_bayesianMarginalJointCov`,
    `gaussianCondCov_bayesianMarginalJointCov`, `condDistrib_spotlightMarginal`.
  - Section 3.1, lines 375–401: `bayesianFullJointCov`,
    `gaussianCondMean_bayesianFullJointCov`, `gaussianCondCov_bayesianFullJointCov`,
    `condDistrib_spotlightFull`.
-/

@[expose] public section

namespace Papers.arxiv_2509_15512

open MeasureTheory Real
open ProbabilityTheory (multivariateGaussian condDistrib HasLaw IndepFun)
open scoped Matrix MatrixOrder RealInnerProductSpace ENNReal

/-! ### 1. Joint Covariance Matrices and Gaussian Conditioning Identities -/

section JointCovariancesAndConditioning

variable {m n n₁ n₂ : Type*} [DecidableEq m]

section FullJoint

variable [Fintype n]

/-- Joint covariance matrix `Matrix.fromBlocks C (C * Aᵀ) (A * C) (bayesianObsCov A C)` of the
full state-observation vector `(X, B)` on `EuclideanSpace ℝ (n ⊕ m)`. -/
noncomputable def bayesianFullJointCov (A : Matrix m n ℝ) (C : Matrix n n ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks C (C * Aᵀ) (A * C) (bayesianObsCov A C)

/-- Definitional formula for `Papers.«arxiv-2509.15512».bayesianFullJointCov`. -/
theorem bayesianFullJointCov_def (A : Matrix m n ℝ) (C : Matrix n n ℝ) :
    bayesianFullJointCov A C =
      Matrix.fromBlocks C (C * Aᵀ) (A * C) (bayesianObsCov A C) := rfl

@[simp, grind =]
theorem submatrix_bayesianFullJointCov_inl_inl (A : Matrix m n ℝ) (C : Matrix n n ℝ) :
    (bayesianFullJointCov A C).submatrix Sum.inl Sum.inl = C := rfl

@[simp, grind =]
theorem submatrix_bayesianFullJointCov_inl_inr (A : Matrix m n ℝ) (C : Matrix n n ℝ) :
    (bayesianFullJointCov A C).submatrix Sum.inl Sum.inr = C * Aᵀ := rfl

@[simp, grind =]
theorem submatrix_bayesianFullJointCov_inr_inl (A : Matrix m n ℝ) (C : Matrix n n ℝ) :
    (bayesianFullJointCov A C).submatrix Sum.inr Sum.inl = A * C := rfl

@[simp, grind =]
theorem submatrix_bayesianFullJointCov_inr_inr (A : Matrix m n ℝ) (C : Matrix n n ℝ) :
    (bayesianFullJointCov A C).submatrix Sum.inr Sum.inr = bayesianObsCov A C := rfl

private lemma posSemidef_fromBlocks_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := by
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.isHermitian_fromBlocks_iff]
             exact ⟨hS₁.isHermitian, by simp, by simp, hS₂.isHermitian⟩, fun x ↦ ?_⟩
  have hmul : Matrix.fromBlocks S₁ 0 0 S₂ *ᵥ x =
      Sum.elim (S₁ *ᵥ (x ∘ Sum.inl)) (S₂ *ᵥ (x ∘ Sum.inr)) := by
    ext (i | j) <;> simp [Matrix.fromBlocks_mulVec]
  rw [hmul, star_trivial, dotProduct, Fintype.sum_sum_type]
  simpa [dotProduct, star_trivial] using add_nonneg
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hS₁).2 (x ∘ Sum.inl))
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hS₂).2 (x ∘ Sum.inr))

private lemma bayesianFullJointCov_eq_congruence [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (C : Matrix n n ℝ) :
    bayesianFullJointCov A C =
      Matrix.fromBlocks (1 : Matrix n n ℝ) 0 A (1 : Matrix m m ℝ) *
        Matrix.fromBlocks C 0 0 (1 : Matrix m m ℝ) *
        (Matrix.fromBlocks (1 : Matrix n n ℝ) 0 A (1 : Matrix m m ℝ))ᵀ := by
  rw [bayesianFullJointCov_def, bayesianObsCov_def, Matrix.fromBlocks_transpose]
  simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc]

/-- Positive semidefiniteness of `bayesianFullJointCov A C` for `hC : C.PosSemidef`. -/
theorem posSemidef_bayesianFullJointCov [Finite m] (A : Matrix m n ℝ) {C : Matrix n n ℝ}
    (hC : C.PosSemidef) : (bayesianFullJointCov A C).PosSemidef := by
  classical
  let _ := Fintype.ofFinite m
  rw [bayesianFullJointCov_eq_congruence A C, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_fromBlocks_diag hC Matrix.PosSemidef.one).mul_mul_conjTranspose_same _

/-- Positive definiteness of `bayesianFullJointCov A C` for `hC : C.PosDef`. -/
theorem posDef_bayesianFullJointCov [Finite m] (A : Matrix m n ℝ) {C : Matrix n n ℝ}
    (hC : C.PosDef) : (bayesianFullJointCov A C).PosDef := by
  classical
  let _ := Fintype.ofFinite m
  refine (posSemidef_bayesianFullJointCov A hC.posSemidef).posDef_iff_det_ne_zero.mpr ?_
  rw [bayesianFullJointCov_eq_congruence A C, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, Matrix.det_one]
  simpa using hC.det_pos.ne'

/-- Conditional mean of `(0 : EuclideanSpace ℝ (n ⊕ m))` under `bayesianFullJointCov A C` equals
`bayesianPostMean A C b`. -/
@[simp, grind =]
theorem gaussianCondMean_bayesianFullJointCov [Fintype m] (A : Matrix m n ℝ) {C : Matrix n n ℝ}
    (hC : C.PosSemidef) (b : EuclideanSpace ℝ m) :
    (0 : EuclideanSpace ℝ (n ⊕ m)).gaussianCondMean (bayesianFullJointCov A C) b =
      bayesianPostMean A C b := by
  rw [EuclideanSpace.gaussianCondMean_of_posDef 0 (by simpa using posDef_bayesianObsCov A hC) b]
  simp [bayesianPostMean_def]

/-- Conditional covariance `(bayesianFullJointCov A C).gaussianCondCov` equals
`bayesianPostCov A C`. -/
@[simp, grind =]
theorem gaussianCondCov_bayesianFullJointCov [Fintype m] (A : Matrix m n ℝ) {C : Matrix n n ℝ}
    (hC : C.PosSemidef) :
    (bayesianFullJointCov A C).gaussianCondCov = bayesianPostCov A C := by
  rw [Matrix.gaussianCondCov_of_posDef (by simpa using posDef_bayesianObsCov A hC)]
  simp [bayesianPostCov_def, Matrix.mul_assoc]

end FullJoint

section MarginalJoint

variable [Fintype n₁] [Fintype n₂]

/-- Joint covariance matrix of `Z = (X₁, B)` on `EuclideanSpace ℝ (n₁ ⊕ m)` for the partitioned
forward model `A = [A₁, A₂]`, giving the block covariance `E[Z Zᵀ]`. -/
noncomputable def bayesianMarginalJointCov (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) : Matrix (n₁ ⊕ m) (n₁ ⊕ m) ℝ :=
  Matrix.fromBlocks (C.submatrix Sum.inl Sum.inl)
    (C.submatrix Sum.inl Sum.inl * A₁ᵀ + C.submatrix Sum.inl Sum.inr * A₂ᵀ)
    (A₁ * C.submatrix Sum.inl Sum.inl + A₂ * C.submatrix Sum.inr Sum.inl)
    (bayesianObsCov (Matrix.fromCols A₁ A₂) C)

/-- Definitional formula for `Papers.«arxiv-2509.15512».bayesianMarginalJointCov`. -/
theorem bayesianMarginalJointCov_def (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    bayesianMarginalJointCov A₁ A₂ C =
      Matrix.fromBlocks (C.submatrix Sum.inl Sum.inl)
        (C.submatrix Sum.inl Sum.inl * A₁ᵀ + C.submatrix Sum.inl Sum.inr * A₂ᵀ)
        (A₁ * C.submatrix Sum.inl Sum.inl + A₂ * C.submatrix Sum.inr Sum.inl)
        (bayesianObsCov (Matrix.fromCols A₁ A₂) C) := rfl

@[simp, grind =]
theorem submatrix_bayesianMarginalJointCov_inl_inl (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    (bayesianMarginalJointCov A₁ A₂ C).submatrix Sum.inl Sum.inl =
      C.submatrix Sum.inl Sum.inl := rfl

@[simp, grind =]
theorem submatrix_bayesianMarginalJointCov_inl_inr (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    (bayesianMarginalJointCov A₁ A₂ C).submatrix Sum.inl Sum.inr =
      C.submatrix Sum.inl Sum.inl * A₁ᵀ + C.submatrix Sum.inl Sum.inr * A₂ᵀ := rfl

@[simp, grind =]
theorem submatrix_bayesianMarginalJointCov_inr_inl (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    (bayesianMarginalJointCov A₁ A₂ C).submatrix Sum.inr Sum.inl =
      A₁ * C.submatrix Sum.inl Sum.inl + A₂ * C.submatrix Sum.inr Sum.inl := rfl

@[simp, grind =]
theorem submatrix_bayesianMarginalJointCov_inr_inr (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    (bayesianMarginalJointCov A₁ A₂ C).submatrix Sum.inr Sum.inr =
      bayesianObsCov (Matrix.fromCols A₁ A₂) C := rfl

/-- `bayesianMarginalJointCov A₁ A₂ C` is the principal submatrix of
`bayesianFullJointCov (Matrix.fromCols A₁ A₂) C` along `Sum.map Sum.inl id`. -/
theorem bayesianMarginalJointCov_eq_submatrix (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    bayesianMarginalJointCov A₁ A₂ C =
      (bayesianFullJointCov (Matrix.fromCols A₁ A₂) C).submatrix
        (Sum.map Sum.inl id) (Sum.map Sum.inl id) := by
  ext (i | k) (j | l)
  · rfl
  · exact (congrFun (congrFun (submatrix_mul_transpose_fromCols_inl A₁ A₂ C) i) l).symm
  · exact (congrFun (congrFun (submatrix_fromCols_mul_inl A₁ A₂ C) k) j).symm
  · rfl

/-- Positive semidefiniteness of `bayesianMarginalJointCov A₁ A₂ C` for `hC : C.PosSemidef`. -/
theorem posSemidef_bayesianMarginalJointCov [Finite m] (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    {C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hC : C.PosSemidef) :
    (bayesianMarginalJointCov A₁ A₂ C).PosSemidef := by
  rw [bayesianMarginalJointCov_eq_submatrix]
  exact (posSemidef_bayesianFullJointCov (Matrix.fromCols A₁ A₂) hC).submatrix _

/-- Positive definiteness of `bayesianMarginalJointCov A₁ A₂ C` for `hC : C.PosDef`. -/
theorem posDef_bayesianMarginalJointCov [Finite m] (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    {C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hC : C.PosDef) :
    (bayesianMarginalJointCov A₁ A₂ C).PosDef := by
  rw [bayesianMarginalJointCov_eq_submatrix]
  exact (posDef_bayesianFullJointCov (Matrix.fromCols A₁ A₂) hC).submatrix
    (Sum.inl_injective.sumMap Function.injective_id)

/-- Conditional mean `(0 : EuclideanSpace ℝ (n₁ ⊕ m)).gaussianCondMean` under
`bayesianMarginalJointCov A₁ A₂ C` equals `spotlightMarginalMean A₁ A₂ C b`. -/
@[simp, grind =]
theorem gaussianCondMean_bayesianMarginalJointCov [Fintype m]
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    {C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hC : C.PosSemidef) (b : EuclideanSpace ℝ m) :
    (0 : EuclideanSpace ℝ (n₁ ⊕ m)).gaussianCondMean (bayesianMarginalJointCov A₁ A₂ C) b =
      spotlightMarginalMean A₁ A₂ C b := by
  rw [EuclideanSpace.gaussianCondMean_of_posDef 0
    (by simpa using posDef_bayesianObsCov (Matrix.fromCols A₁ A₂) hC) b]
  simp [spotlightMarginalMean_def]

/-- Conditional covariance `(bayesianMarginalJointCov A₁ A₂ C).gaussianCondCov` equals
`spotlightMarginalCov A₁ A₂ C`. -/
@[simp, grind =]
theorem gaussianCondCov_bayesianMarginalJointCov [Fintype m]
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    {C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hC : C.PosSemidef) :
    (bayesianMarginalJointCov A₁ A₂ C).gaussianCondCov = spotlightMarginalCov A₁ A₂ C := by
  rw [Matrix.gaussianCondCov_of_posDef
    (by simpa using posDef_bayesianObsCov (Matrix.fromCols A₁ A₂) hC)]
  simp [spotlightMarginalCov_def, Matrix.mul_assoc]

end MarginalJoint

end JointCovariancesAndConditioning

/-! ### 2. Stochastic Model and Regular Conditional Distributions -/

section StochasticModel

variable {Ω m n n₁ n₂ : Type*} [MeasurableSpace Ω]

private lemma toEuclideanLin_fromBlocks_apply {ι κ ι' κ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
    (M₁₁ : Matrix ι ι' ℝ) (M₁₂ : Matrix ι κ' ℝ) (M₂₁ : Matrix κ ι' ℝ) (M₂₂ : Matrix κ κ' ℝ)
    (u : EuclideanSpace ℝ ι') (v : EuclideanSpace ℝ κ') :
    (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toEuclideanLin
        (EuclideanSpace.sumEquivProd.symm (u, v)) =
      EuclideanSpace.sumEquivProd.symm
        (M₁₁.toEuclideanLin u + M₁₂.toEuclideanLin v,
          M₂₁.toEuclideanLin u + M₂₂.toEuclideanLin v) := by
  ext (i | j)
  · change ((Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toEuclideanLin
        (EuclideanSpace.sumEquivProd.symm (u, v))).ofLp (Sum.inl i) =
      (M₁₁.toEuclideanLin u + M₁₂.toEuclideanLin v).ofLp i
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · change ((Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toEuclideanLin
        (EuclideanSpace.sumEquivProd.symm (u, v))).ofLp (Sum.inr j) =
      (M₂₁.toEuclideanLin u + M₂₂.toEuclideanLin v).ofLp j
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma map_sumEquivProd_symm_prod_multivariateGaussian
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (μ₁ : EuclideanSpace ℝ n) {S₁ : Matrix n n ℝ} (hS₁ : S₁.PosSemidef)
    (μ₂ : EuclideanSpace ℝ m) {S₂ : Matrix m m ℝ} (hS₂ : S₂.PosSemidef) :
    ((multivariateGaussian μ₁ S₁).prod (multivariateGaussian μ₂ S₂)).map
        EuclideanSpace.sumEquivProd.symm =
      multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ₁, μ₂))
        (Matrix.fromBlocks S₁ 0 0 S₂) := by
  apply Measure.ext_of_charFun; funext t
  rw [ProbabilityTheory.charFun_multivariateGaussian (posSemidef_fromBlocks_diag hS₁ hS₂),
    charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hsplit : ∀ p : EuclideanSpace ℝ n × EuclideanSpace ℝ m,
      Complex.exp (⟪EuclideanSpace.sumEquivProd.symm p, t⟫ * Complex.I) =
        Complex.exp (⟪p.1, (EuclideanSpace.sumEquivProd t).1⟫ * Complex.I) *
          Complex.exp (⟪p.2, (EuclideanSpace.sumEquivProd t).2⟫ * Complex.I) := fun p ↦ by
    rw [← Complex.exp_add, show ⟪EuclideanSpace.sumEquivProd.symm p, t⟫ =
        ⟪p.1, (EuclideanSpace.sumEquivProd t).1⟫ + ⟪p.2, (EuclideanSpace.sumEquivProd t).2⟫ by
      simp [PiLp.inner_apply, Fintype.sum_sum_type], Complex.ofReal_add, add_mul]
  simp_rw [hsplit]
  rw [integral_prod_mul
      (f := fun x ↦ Complex.exp (⟪x, (EuclideanSpace.sumEquivProd t).1⟫ * Complex.I))
      (g := fun y ↦ Complex.exp (⟪y, (EuclideanSpace.sumEquivProd t).2⟫ * Complex.I)),
    ← charFun_apply, ← charFun_apply, ProbabilityTheory.charFun_multivariateGaussian hS₁,
    ProbabilityTheory.charFun_multivariateGaussian hS₂, ← Complex.exp_add]
  congr 1
  have hmu : ⟪t, EuclideanSpace.sumEquivProd.symm (μ₁, μ₂)⟫ =
      ⟪(EuclideanSpace.sumEquivProd t).1, μ₁⟫ + ⟪(EuclideanSpace.sumEquivProd t).2, μ₂⟫ := by
    simp [PiLp.inner_apply, Fintype.sum_sum_type]
  have hquad : t.ofLp ⬝ᵥ Matrix.fromBlocks S₁ 0 0 S₂ *ᵥ t.ofLp =
      (EuclideanSpace.sumEquivProd t).1.ofLp ⬝ᵥ S₁ *ᵥ (EuclideanSpace.sumEquivProd t).1.ofLp +
        (EuclideanSpace.sumEquivProd t).2.ofLp ⬝ᵥ
          S₂ *ᵥ (EuclideanSpace.sumEquivProd t).2.ofLp := by
    have hmul : Matrix.fromBlocks S₁ 0 0 S₂ *ᵥ t.ofLp =
        Sum.elim (S₁ *ᵥ (EuclideanSpace.sumEquivProd t).1.ofLp)
          (S₂ *ᵥ (EuclideanSpace.sumEquivProd t).2.ofLp) := by
      ext (i | j) <;> simp [Matrix.fromBlocks_mulVec] <;> rfl
    rw [hmul, dotProduct, Fintype.sum_sum_type]; rfl
  rw [hmu, hquad]; push_cast; ring

private lemma hasLaw_fullJoint_aux [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ n} {E : Ω → EuclideanSpace ℝ m}
    (A : Matrix m n ℝ) {C : Matrix n n ℝ} (hC : C.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 C) P)
    (hE : HasLaw E (multivariateGaussian 0 1) P) (hXE : IndepFun X E P) :
    HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (X ω, A.toEuclideanLin (X ω) + E ω))
      (multivariateGaussian 0 (bayesianFullJointCov A C)) P := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hdiag : (Matrix.fromBlocks C 0 0 (1 : Matrix m m ℝ)).PosSemidef :=
    posSemidef_fromBlocks_diag hC Matrix.PosSemidef.one
  have hpair : HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (X ω, E ω))
      (multivariateGaussian 0 (Matrix.fromBlocks C 0 0 (1 : Matrix m m ℝ))) P := by
    have hmap := map_sumEquivProd_symm_prod_multivariateGaussian (0 : EuclideanSpace ℝ n) hC
      (0 : EuclideanSpace ℝ m) Matrix.PosSemidef.one
    rw [show EuclideanSpace.sumEquivProd.symm
      ((0 : EuclideanSpace ℝ n), (0 : EuclideanSpace ℝ m)) = 0 by simp] at hmap
    exact HasLaw.comp ⟨by fun_prop, hmap⟩ (hXE.hasLaw_prod hX hE)
  let L : Matrix (n ⊕ m) (n ⊕ m) ℝ := Matrix.fromBlocks 1 0 A 1
  have haff := HasLaw.comp (Y := fun z ↦ L.toEuclideanLin z + 0)
    ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian 0 hdiag L 0⟩ hpair
  rw [map_zero, add_zero, (bayesianFullJointCov_eq_congruence A C).symm] at haff
  convert haff using 1; funext ω; dsimp only [Function.comp_apply]
  rw [add_zero, show L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (X ω, E ω)) =
    EuclideanSpace.sumEquivProd.symm (X ω, A.toEuclideanLin (X ω) + E ω) by
    simpa [L] using toEuclideanLin_fromBlocks_apply (1 : Matrix n n ℝ) 0 A 1 (X ω) (E ω)]

section SpotlightStochastic

variable [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
variable {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (n₁ ⊕ n₂)} {E : Ω → EuclideanSpace ℝ m}

/-- Marginal law of the whitened linear observation `B = A₁ X₁ + A₂ X₂ + E` when
`X ~ N(0, C)` and `E ~ N(0, I)` are independent: `B ~ N(0, A C Aᵀ + I)`. -/
theorem hasLaw_spotlightObs (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    {C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hC : C.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 C) P)
    (hE : HasLaw E (multivariateGaussian 0 1) P) (hXE : IndepFun X E P) :
    HasLaw (fun ω ↦ A₁.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).1 +
        A₂.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2 + E ω)
      (multivariateGaussian 0 (bayesianObsCov (Matrix.fromCols A₁ A₂) C)) P := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hAX : HasLaw (fun ω ↦ (Matrix.fromCols A₁ A₂).toEuclideanLin (X ω))
      (multivariateGaussian 0 (Matrix.fromCols A₁ A₂ * C * (Matrix.fromCols A₁ A₂)ᵀ)) P := by
    simpa only [map_zero, add_zero, Function.comp_def] using
      HasLaw.comp (Y := fun x ↦ (Matrix.fromCols A₁ A₂).toEuclideanLin x + 0)
        ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian 0 hC
          (Matrix.fromCols A₁ A₂) 0⟩ hX
  have hACA : (Matrix.fromCols A₁ A₂ * C * (Matrix.fromCols A₁ A₂)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hC.mul_mul_conjTranspose_same (Matrix.fromCols A₁ A₂)
  have hconv : ((multivariateGaussian 0
      (Matrix.fromCols A₁ A₂ * C * (Matrix.fromCols A₁ A₂)ᵀ)).prod
      (multivariateGaussian 0 (1 : Matrix m m ℝ))).map
      (fun p : EuclideanSpace ℝ m × EuclideanSpace ℝ m ↦ p.1 + p.2) =
      multivariateGaussian 0 (bayesianObsCov (Matrix.fromCols A₁ A₂) C) := by
    change (multivariateGaussian 0 (Matrix.fromCols A₁ A₂ * C * (Matrix.fromCols A₁ A₂)ᵀ)) ∗
        (multivariateGaussian 0 (1 : Matrix m m ℝ)) = _
    rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hACA
      Matrix.PosSemidef.one, add_zero, bayesianObsCov_def]
  convert HasLaw.comp (Y := fun p : EuclideanSpace ℝ m × EuclideanSpace ℝ m ↦ p.1 + p.2)
    ⟨by fun_prop, hconv⟩ ((hXE.comp (by fun_prop) measurable_id).hasLaw_prod hAX hE) using 1
  funext ω; exact fromCols_toEuclideanLin_apply A₁ A₂ (X ω) ▸ rfl

/-- Joint Gaussian law of the full state-observation pair `(X, B)` on
`EuclideanSpace ℝ ((n₁ ⊕ n₂) ⊕ m)`. -/
theorem hasLaw_spotlightFullJoint (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    {C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hC : C.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 C) P)
    (hE : HasLaw E (multivariateGaussian 0 1) P) (hXE : IndepFun X E P) :
    HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm
        (X ω, A₁.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).1 +
          A₂.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2 + E ω))
      (multivariateGaussian 0 (bayesianFullJointCov (Matrix.fromCols A₁ A₂) C)) P := by
  convert hasLaw_fullJoint_aux (Matrix.fromCols A₁ A₂) hC hX hE hXE using 1
  funext ω; rw [fromCols_toEuclideanLin_apply]

/-- Joint Gaussian law of the ROI-observation pair `Z = (X₁, B)` on `EuclideanSpace ℝ (n₁ ⊕ m)`
with covariance `bayesianMarginalJointCov A₁ A₂ C`. -/
theorem hasLaw_spotlightMarginalJoint (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    {C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hC : C.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 C) P)
    (hE : HasLaw E (multivariateGaussian 0 1) P) (hXE : IndepFun X E P) :
    HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm
        ((EuclideanSpace.sumEquivProd (X ω)).1,
          A₁.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).1 +
            A₂.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2 + E ω))
      (multivariateGaussian 0 (bayesianMarginalJointCov A₁ A₂ C)) P := by
  have hcomp := TauCeti.Probability.map_comp_multivariateGaussian
    (0 : EuclideanSpace ℝ ((n₁ ⊕ n₂) ⊕ m))
    (posSemidef_bayesianFullJointCov (Matrix.fromCols A₁ A₂) hC) (Sum.map Sum.inl id)
  rw [show (WithLp.toLp 2 fun k : n₁ ⊕ m ↦
      (0 : EuclideanSpace ℝ ((n₁ ⊕ n₂) ⊕ m)) (Sum.map Sum.inl id k)) = 0 by ext (i | j) <;> rfl,
    ← bayesianMarginalJointCov_eq_submatrix A₁ A₂ C] at hcomp
  convert HasLaw.comp ⟨by fun_prop, hcomp⟩ (hasLaw_spotlightFullJoint A₁ A₂ hC hX hE hXE) using 1
  funext ω; ext (i | j) <;> rfl

/-- Second-moment / covariance matrix identity `E[Z Zᵀ] = bayesianMarginalJointCov A₁ A₂ C`
for the centered Gaussian vector `Z = (X₁, B)`. -/
theorem covMatrix_map_spotlightMarginalJoint (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    {C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hC : C.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 C) P)
    (hE : HasLaw E (multivariateGaussian 0 1) P) (hXE : IndepFun X E P) :
    TauCeti.covMatrix (P.map fun ω ↦ EuclideanSpace.sumEquivProd.symm
        ((EuclideanSpace.sumEquivProd (X ω)).1,
          A₁.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).1 +
            A₂.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2 + E ω)) =
      bayesianMarginalJointCov A₁ A₂ C := by
  rw [(hasLaw_spotlightMarginalJoint A₁ A₂ hC hX hE hXE).map_eq,
    TauCeti.Probability.covMatrix_multivariateGaussian 0
      (posSemidef_bayesianMarginalJointCov A₁ A₂ hC)]

/-- Regular conditional distribution of the full state `X` given `B = A₁ X₁ + A₂ X₂ + E`:
for `P.map B`-a.e. `b`, `condDistrib X B P b = N(μ, D)` with `μ = bayesianPostMean [A₁ A₂] C b`
and `D = bayesianPostCov [A₁ A₂] C`. -/
theorem condDistrib_spotlightFull [IsFiniteMeasure P] (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    {C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hC : C.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 C) P)
    (hE : HasLaw E (multivariateGaussian 0 1) P) (hXE : IndepFun X E P) :
    let B : Ω → EuclideanSpace ℝ m := fun ω ↦
      A₁.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).1 +
        A₂.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2 + E ω
    ∀ᵐ b ∂(P.map B),
      condDistrib X B P b =
        multivariateGaussian (bayesianPostMean (Matrix.fromCols A₁ A₂) C b)
          (bayesianPostCov (Matrix.fromCols A₁ A₂) C) := by
  intro B
  have hcond := TauCeti.Probability.condDistrib_multivariateGaussian _ 0
    (hasLaw_spotlightFullJoint A₁ A₂ hC hX hE hXE)
    (posSemidef_bayesianFullJointCov (Matrix.fromCols A₁ A₂) hC)
  rw [show (fun ω ↦ (EuclideanSpace.sumEquivProd
        (EuclideanSpace.sumEquivProd.symm (X ω, B ω))).1) = X by funext ω; simp,
      show (fun ω ↦ (EuclideanSpace.sumEquivProd
        (EuclideanSpace.sumEquivProd.symm (X ω, B ω))).2) = B by funext ω; simp] at hcond
  filter_upwards [hcond] with b hb
  rw [hb, EuclideanSpace.gaussianCondKernel_apply,
    gaussianCondMean_bayesianFullJointCov _ hC, gaussianCondCov_bayesianFullJointCov _ hC]

/-- Regular conditional distribution of the ROI block `X₁` given `B = A₁ X₁ + A₂ X₂ + E` via
the conditioning/lumping joint vector `Z = (X₁, B)`:
for `P.map B`-a.e. `b`, `condDistrib X₁ B P b = N(μ₁, D₁)` with
`μ₁ = spotlightMarginalMean A₁ A₂ C b` and `D₁ = spotlightMarginalCov A₁ A₂ C`. -/
theorem condDistrib_spotlightMarginal [IsFiniteMeasure P]
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    {C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hC : C.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 C) P)
    (hE : HasLaw E (multivariateGaussian 0 1) P) (hXE : IndepFun X E P) :
    let X₁ : Ω → EuclideanSpace ℝ n₁ := fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1
    let B : Ω → EuclideanSpace ℝ m := fun ω ↦
      A₁.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).1 +
        A₂.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2 + E ω
    ∀ᵐ b ∂(P.map B),
      condDistrib X₁ B P b =
        multivariateGaussian (spotlightMarginalMean A₁ A₂ C b)
          (spotlightMarginalCov A₁ A₂ C) := by
  intro X₁ B
  have hcond := TauCeti.Probability.condDistrib_multivariateGaussian _ 0
    (hasLaw_spotlightMarginalJoint A₁ A₂ hC hX hE hXE)
    (posSemidef_bayesianMarginalJointCov A₁ A₂ hC)
  rw [show (fun ω ↦ (EuclideanSpace.sumEquivProd
        (EuclideanSpace.sumEquivProd.symm (X₁ ω, B ω))).1) = X₁ by funext ω; simp,
      show (fun ω ↦ (EuclideanSpace.sumEquivProd
        (EuclideanSpace.sumEquivProd.symm (X₁ ω, B ω))).2) = B by funext ω; simp] at hcond
  filter_upwards [hcond] with b hb
  rw [hb, EuclideanSpace.gaussianCondKernel_apply,
    gaussianCondMean_bayesianMarginalJointCov _ _ hC,
    gaussianCondCov_bayesianMarginalJointCov _ _ hC]

/-- **Measure-level equivalence of full-posterior projection and ROI conditioning**:
for `P.map B`-a.e. `b`, pushing forward the full-state regular conditional distribution
`condDistrib X B P b` along the ROI coordinate projection `x ↦ (EuclideanSpace.sumEquivProd x).1`
recovers the marginal regular conditional distribution `condDistrib X₁ B P b`. -/
theorem map_fst_condDistrib_spotlightFull_eq_condDistrib_spotlightMarginal
    [IsFiniteMeasure P] (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    {C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hC : C.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 C) P)
    (hE : HasLaw E (multivariateGaussian 0 1) P) (hXE : IndepFun X E P) :
    let X₁ : Ω → EuclideanSpace ℝ n₁ := fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1
    let B : Ω → EuclideanSpace ℝ m := fun ω ↦
      A₁.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).1 +
        A₂.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2 + E ω
    ∀ᵐ b ∂(P.map B),
      (condDistrib X B P b).map
          (fun x : EuclideanSpace ℝ (n₁ ⊕ n₂) ↦ (EuclideanSpace.sumEquivProd x).1) =
        condDistrib X₁ B P b := by
  intro X₁ B
  have hfull := condDistrib_spotlightFull A₁ A₂ hC hX hE hXE
  have hmarg := condDistrib_spotlightMarginal A₁ A₂ hC hX hE hXE
  have hD_posSemidef : (bayesianPostCov (Matrix.fromCols A₁ A₂) C).PosSemidef := by
    rw [← gaussianCondCov_bayesianFullJointCov (Matrix.fromCols A₁ A₂) hC]
    exact (posSemidef_bayesianFullJointCov (Matrix.fromCols A₁ A₂) hC).gaussianCondCov
  have hproj_eq :
      (fun x : EuclideanSpace ℝ (n₁ ⊕ n₂) ↦ (EuclideanSpace.sumEquivProd x).1) =
        (fun x : EuclideanSpace ℝ (n₁ ⊕ n₂) ↦ WithLp.toLp 2 (fun i ↦ x (Sum.inl i))) := by
    funext x; rfl
  filter_upwards [hfull, hmarg] with b hfb hmb
  rw [hfb, hmb, hproj_eq,
    TauCeti.Probability.map_comp_multivariateGaussian _ hD_posSemidef Sum.inl,
    submatrix_bayesianPostCov_fromCols_inl]
  congr 1
  exact fst_sumEquivProd_bayesianPostMean_fromCols A₁ A₂ C b

end SpotlightStochastic

end StochasticModel

end Papers.arxiv_2509_15512
