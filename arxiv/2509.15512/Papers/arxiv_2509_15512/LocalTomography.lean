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

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2509_15512.BayesianLinearModel
public import Papers.arxiv_2509_15512.PartialProjection
public import TauCeti.Probability.Distributions.Gaussian.Density

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Local Tomography MAP Estimators, Marginalization Equivalence, and Relative Error

Formalization of the isotropic Gaussian MAP estimator, local-tomography ROI estimators,
marginalization equivalence, orthogonal-clutter exactness, and relative reconstruction error
metric from Section 4.2 (*Local tomography*, lines 802–892) of:

> D. Calvetti, N. Hyvönen, V. Kolehmainen, and E. Somersalo,
> *Spotlight inversion by orthogonal projections*,
> `arXiv:2509.15512` (`ProjectionPaperRevision.tex`).

Concrete `Fin 2` witnesses and the over-truncation sharpness witness live in
`Papers.«arxiv-2509.15512».LocalTomographyWitnesses`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2509.15512»` and rely strictly on standard Lean
axioms.

- **Isotropic Gaussian MAP estimator**:
  `isotropicMapEstimate` (`_def`, `_zero_rhs`, `_zero_matrix`),
  `isotropicMapEstimate_eq_bayesianPostMean`, `isotropicMapEstimate_eq_dual`,
  `isLeast_isotropicMapObjective`, `isMinOn_isotropicMapObjective_iff`,
  `existsUnique_isMin_isotropicMapObjective`, `isMaxOn_isotropicPosteriorPDF_iff`,
  `existsUnique_isMax_isotropicPosteriorPDF`.
- **Local-tomography ROI estimators and equivalences**:
  `fullModelRoiMap` (`_def`, `_zero_rhs`), `marginalizedRoiMap` (`_def`, `_zero_rhs`),
  `naiveRoiMap` (`_def`, `_zero_rhs`, `_zero_matrix`),
  `projectedRoiMap` (`_def`, `_zero_rhs`, `_zero_matrix`),
  `fullModelRoiMap_eq_marginalizedRoiMap`, `projectedRoiMap_eq_normal`,
  `projectedRoiMap_add_clutter`, `fullModelRoiMap_eq_naiveRoiMap_of_isOrtho`,
  `projectedRoiMap_eq_fullModelRoiMap_of_isOrtho_span`,
  `projectedRoiMap_eq_fullModelRoiMap_of_isOrtho`.
- **Relative reconstruction error metric**:
  `relativeReconError` (`_def`, `_nonneg`, `_self`, `_zero_right`, `_eq_zero_iff`, `_triangle`),
  `relativeReconError_marginalizedRoiMap_eq_zero`,
  `relativeReconError_projectedRoiMap_of_isOrtho_eq_zero`.

## Source correspondence

- `ProjectionPaperRevision.tex` (Section 4.2, lines 802–892):
  - Lines 810–826 (`\label{eq:local_model}`, `\label{eq:noisemod}`, `\label{eq:prior}`):
    `isotropicMapEstimate`, `isotropicMapEstimate_eq_bayesianPostMean`,
    `isLeast_isotropicMapObjective`, `existsUnique_isMin_isotropicMapObjective`,
    `existsUnique_isMax_isotropicPosteriorPDF`.
  - Lines 827–829 (`\label{eq:image_error}`): `relativeReconError` and metric lemmas.
  - Lines 840–866 (Figure 4): `fullModelRoiMap`, `marginalizedRoiMap`, `naiveRoiMap`,
    `projectedRoiMap`, `fullModelRoiMap_eq_marginalizedRoiMap`, `projectedRoiMap_eq_normal`,
    `relativeReconError_marginalizedRoiMap_eq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2509_15512

open Real TauCeti.Probability
open scoped Matrix RealInnerProductSpace

private lemma inv_smul_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) {c : ℝ} (hc : c ≠ 0) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)]

/-! ### 1. Isotropic Gaussian MAP Estimator -/

section IsotropicMAP

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Isotropic Gaussian MAP estimator `(Aᵀ A + (σ² / ζ²) I)⁻¹ Aᵀ b` for `B = A X + E` with
`E ~ N(0, σ² I)` and `X ~ N(0, ζ² I)`. -/
noncomputable def isotropicMapEstimate (A : Matrix m n ℝ) (σ ζ : ℝ)
    (b : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  (A.tikhonovMatrix (σ ^ 2 / ζ ^ 2)).toEuclideanLin b

/-- Definitional formula for `isotropicMapEstimate`. -/
theorem isotropicMapEstimate_def (A : Matrix m n ℝ) (σ ζ : ℝ) (b : EuclideanSpace ℝ m) :
    isotropicMapEstimate A σ ζ b = (A.tikhonovMatrix (σ ^ 2 / ζ ^ 2)).toEuclideanLin b := rfl

@[simp, grind =] theorem isotropicMapEstimate_zero_rhs (A : Matrix m n ℝ) (σ ζ : ℝ) :
    isotropicMapEstimate A σ ζ 0 = 0 := by simp [isotropicMapEstimate_def]

@[simp, grind =] theorem isotropicMapEstimate_zero_matrix (σ ζ : ℝ) (b : EuclideanSpace ℝ m) :
    isotropicMapEstimate (0 : Matrix m n ℝ) σ ζ b = 0 := by simp [isotropicMapEstimate_def]

/-- For `0 < σ` and `0 < ζ`, `isotropicMapEstimate A σ ζ b` equals the whitened Bayesian posterior
mean `bayesianPostMean (σ⁻¹ • A) (ζ² • 1) (σ⁻¹ • b)`. -/
theorem isotropicMapEstimate_eq_bayesianPostMean (A : Matrix m n ℝ) {σ ζ : ℝ}
    (hσ : 0 < σ) (hζ : 0 < ζ) (b : EuclideanSpace ℝ m) :
    isotropicMapEstimate A σ ζ b =
      bayesianPostMean (σ⁻¹ • A) ((ζ ^ 2) • (1 : Matrix n n ℝ)) (σ⁻¹ • b) := by
  have hζ2 : 0 < ζ ^ 2 := sq_pos_of_pos hζ
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hC : ((ζ ^ 2) • (1 : Matrix n n ℝ)).PosDef := Matrix.PosDef.one.smul hζ2
  have hCinv : ((ζ ^ 2) • (1 : Matrix n n ℝ))⁻¹ = (ζ ^ 2)⁻¹ • (1 : Matrix n n ℝ) := by
    rw [inv_smul_of_isUnit Matrix.PosDef.one.isUnit hζ2.ne', inv_one]
  have hM : IsUnit (Aᵀ * A + (σ ^ 2 / ζ ^ 2) • (1 : Matrix n n ℝ)) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq]
      using Matrix.isUnit_conjTranspose_mul_self_add_smul_one A (div_pos hσ2 hζ2)
  have hprec : ((ζ ^ 2) • (1 : Matrix n n ℝ))⁻¹ + (σ⁻¹ • A)ᵀ * (σ⁻¹ • A) =
      (σ ^ 2)⁻¹ • (Aᵀ * A + (σ ^ 2 / ζ ^ 2) • (1 : Matrix n n ℝ)) := by
    rw [hCinv, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add,
      smul_smul, add_comm, show σ⁻¹ * σ⁻¹ = (σ ^ 2)⁻¹ by field_simp [hσ.ne'],
      show (σ ^ 2)⁻¹ * (σ ^ 2 / ζ ^ 2) = (ζ ^ 2)⁻¹ by field_simp [hσ.ne', hζ.ne']]
  rw [bayesianPostMean_eq_postCov_mul (σ⁻¹ • A) hC (σ⁻¹ • b), bayesianPostCov_eq_inv _ hC, hprec,
    inv_smul_of_isUnit hM (inv_ne_zero hσ2.ne'), inv_inv, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  simp only [map_smul, LinearMap.smul_apply, smul_smul,
    show σ⁻¹ * (σ ^ 2 * σ⁻¹) = 1 by field_simp [hσ.ne'], one_smul, isotropicMapEstimate_def,
    Matrix.tikhonovMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, id_eq]

/-- Dual (data-space) representation `ζ² Aᵀ (ζ² A Aᵀ + σ² I)⁻¹ b`. -/
theorem isotropicMapEstimate_eq_dual (A : Matrix m n ℝ) {σ ζ : ℝ}
    (hσ : 0 < σ) (hζ : 0 < ζ) (b : EuclideanSpace ℝ m) :
    isotropicMapEstimate A σ ζ b =
      (ζ ^ 2) •
        (Aᵀ * ((ζ ^ 2) • (A * Aᵀ) + (σ ^ 2) • (1 : Matrix m m ℝ))⁻¹).toEuclideanLin b := by
  have hζ2 : 0 < ζ ^ 2 := sq_pos_of_pos hζ
  have hlam : 0 < σ ^ 2 / ζ ^ 2 := div_pos (sq_pos_of_pos hσ) hζ2
  have hM : IsUnit (A * Aᵀ + (σ ^ 2 / ζ ^ 2) • (1 : Matrix m m ℝ)) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq]
      using Matrix.isUnit_self_mul_conjTranspose_add_smul_one A hlam
  have hEq : (ζ ^ 2) • (A * Aᵀ + (σ ^ 2 / ζ ^ 2) • (1 : Matrix m m ℝ)) =
      (ζ ^ 2) • (A * Aᵀ) + (σ ^ 2) • (1 : Matrix m m ℝ) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hζ2.ne']
  rw [isotropicMapEstimate_def, Matrix.tikhonovMatrix_eq_conjTranspose_mul_inv A hlam,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq, ← hEq,
    inv_smul_of_isUnit hM hζ2.ne', Matrix.mul_smul, map_smul, LinearMap.smul_apply, smul_smul,
    mul_inv_cancel₀ hζ2.ne', one_smul]

omit [DecidableEq m] in
private lemma isotropicObjective_eq (A : Matrix m n ℝ) {σ ζ : ℝ} (hσ : σ ≠ 0) (hζ : ζ ≠ 0)
    (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    (2 * σ ^ 2)⁻¹ * ‖A.toEuclideanLin x - b‖ ^ 2 + (2 * ζ ^ 2)⁻¹ * ‖x‖ ^ 2 =
      (2 * σ ^ 2)⁻¹ * A.tikhonovObjective b (σ ^ 2 / ζ ^ 2) x := by
  rw [Matrix.tikhonovObjective_def, mul_add]; congr 1; field_simp [hσ, hζ]

/-- For `0 < σ` and `0 < ζ`, `isotropicMapEstimate A σ ζ b` achieves the global minimum of
`(2 σ²)⁻¹ ‖A x - b‖² + (2 ζ²)⁻¹ ‖x‖²`. -/
theorem isLeast_isotropicMapObjective (A : Matrix m n ℝ) {σ ζ : ℝ}
    (hσ : 0 < σ) (hζ : 0 < ζ) (b : EuclideanSpace ℝ m) :
    let obj : EuclideanSpace ℝ n → ℝ := fun x ↦
      (2 * σ ^ 2)⁻¹ * ‖A.toEuclideanLin x - b‖ ^ 2 + (2 * ζ ^ 2)⁻¹ * ‖x‖ ^ 2
    IsLeast (Set.range obj) (obj (isotropicMapEstimate A σ ζ b)) := by
  intro obj
  have hleast := Matrix.isLeast_tikhonovObjective A b
    (div_pos (sq_pos_of_pos hσ) (sq_pos_of_pos hζ))
  refine ⟨⟨isotropicMapEstimate A σ ζ b, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩; dsimp only [obj]
  rw [isotropicObjective_eq A hσ.ne' hζ.ne' b x,
    isotropicObjective_eq A hσ.ne' hζ.ne' b (isotropicMapEstimate A σ ζ b)]
  exact mul_le_mul_of_nonneg_left (hleast.2 ⟨x, rfl⟩) (by positivity)

/-- Global-minimizer characterization of `isotropicMapEstimate A σ ζ b` for `0 < σ` and
`0 < ζ`. -/
theorem isMinOn_isotropicMapObjective_iff (A : Matrix m n ℝ) {σ ζ : ℝ}
    (hσ : 0 < σ) (hζ : 0 < ζ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    IsMinOn (fun y ↦ (2 * σ ^ 2)⁻¹ * ‖A.toEuclideanLin y - b‖ ^ 2 + (2 * ζ ^ 2)⁻¹ * ‖y‖ ^ 2)
        Set.univ x ↔ x = isotropicMapEstimate A σ ζ b := by
  rw [isMinOn_univ_iff]
  refine ⟨fun h ↦ ?_, fun hx y ↦ hx ▸ (isLeast_isotropicMapObjective A hσ hζ b).2 ⟨y, rfl⟩⟩
  have heq : (2 * σ ^ 2)⁻¹ * A.tikhonovObjective b (σ ^ 2 / ζ ^ 2) x = (2 * σ ^ 2)⁻¹ *
      A.tikhonovObjective b (σ ^ 2 / ζ ^ 2) (isotropicMapEstimate A σ ζ b) := by
    rw [← isotropicObjective_eq A hσ.ne' hζ.ne' b x,
      ← isotropicObjective_eq A hσ.ne' hζ.ne' b (isotropicMapEstimate A σ ζ b)]
    exact le_antisymm (h _) ((isLeast_isotropicMapObjective A hσ hζ b).2 ⟨x, rfl⟩)
  exact (Matrix.tikhonovObjective_eq_iff A b (div_pos (sq_pos_of_pos hσ) (sq_pos_of_pos hζ))
    x).mp (mul_left_cancel₀ (inv_ne_zero (by positivity)) heq)

omit [DecidableEq m] in
/-- Unique global minimization of the negative log-posterior quadratic objective at
`isotropicMapEstimate A σ ζ b` for `0 < σ` and `0 < ζ`. -/
theorem existsUnique_isMin_isotropicMapObjective (A : Matrix m n ℝ) {σ ζ : ℝ}
    (hσ : 0 < σ) (hζ : 0 < ζ) (b : EuclideanSpace ℝ m) :
    ∃! x : EuclideanSpace ℝ n,
      IsMinOn (fun y ↦ (2 * σ ^ 2)⁻¹ * ‖A.toEuclideanLin y - b‖ ^ 2 + (2 * ζ ^ 2)⁻¹ * ‖y‖ ^ 2)
        Set.univ x := by
  classical
  exact ⟨isotropicMapEstimate A σ ζ b, (isMinOn_isotropicMapObjective_iff A hσ hζ b _).mpr rfl,
    fun _ hx ↦ (isMinOn_isotropicMapObjective_iff A hσ hζ b _).mp hx⟩

private lemma neg_inner_inv_smul_one_div_two {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ}
    (hc : c ≠ 0) (z : EuclideanSpace ℝ ι) :
    -⟪z, ((c ^ 2) • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin z⟫ / 2 =
      -((2 * c ^ 2)⁻¹ * ‖z‖ ^ 2) := by
  rw [inv_smul_of_isUnit Matrix.PosDef.one.isUnit (pow_ne_zero 2 hc), inv_one, map_smul,
    Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp [hc]

private lemma isotropicPosteriorPDF_eq (A : Matrix m n ℝ) {σ ζ : ℝ}
    (hσ : 0 < σ) (hζ : 0 < ζ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    multivariateGaussianPDFReal 0 ((ζ ^ 2) • (1 : Matrix n n ℝ)) x *
        multivariateGaussianPDFReal (A.toEuclideanLin x) ((σ ^ 2) • (1 : Matrix m m ℝ)) b =
      ((2 * π) ^ (-(Fintype.card n : ℝ) / 2) *
          ((ζ ^ 2) • (1 : Matrix n n ℝ)).det ^ (-(1 : ℝ) / 2) *
          ((2 * π) ^ (-(Fintype.card m : ℝ) / 2) *
            ((σ ^ 2) • (1 : Matrix m m ℝ)).det ^ (-(1 : ℝ) / 2))) *
        exp (-((2 * σ ^ 2)⁻¹ * ‖A.toEuclideanLin x - b‖ ^ 2 + (2 * ζ ^ 2)⁻¹ * ‖x‖ ^ 2)) := by
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]; dsimp only
  rw [sub_zero, neg_inner_inv_smul_one_div_two hζ.ne' x,
    neg_inner_inv_smul_one_div_two hσ.ne' (b - A.toEuclideanLin x),
    norm_sub_rev b (A.toEuclideanLin x)]
  calc
    (2 * π) ^ (-(Fintype.card n : ℝ) / 2) * ((ζ ^ 2) • (1 : Matrix n n ℝ)).det ^ (-(1 : ℝ) / 2) *
        exp (-((2 * ζ ^ 2)⁻¹ * ‖x‖ ^ 2)) *
        ((2 * π) ^ (-(Fintype.card m : ℝ) / 2) *
          ((σ ^ 2) • (1 : Matrix m m ℝ)).det ^ (-(1 : ℝ) / 2) *
          exp (-((2 * σ ^ 2)⁻¹ * ‖A.toEuclideanLin x - b‖ ^ 2)))
      = ((2 * π) ^ (-(Fintype.card n : ℝ) / 2) *
          ((ζ ^ 2) • (1 : Matrix n n ℝ)).det ^ (-(1 : ℝ) / 2) *
          ((2 * π) ^ (-(Fintype.card m : ℝ) / 2) *
            ((σ ^ 2) • (1 : Matrix m m ℝ)).det ^ (-(1 : ℝ) / 2))) *
          (exp (-((2 * ζ ^ 2)⁻¹ * ‖x‖ ^ 2)) *
            exp (-((2 * σ ^ 2)⁻¹ * ‖A.toEuclideanLin x - b‖ ^ 2))) := by ring
    _ = ((2 * π) ^ (-(Fintype.card n : ℝ) / 2) *
          ((ζ ^ 2) • (1 : Matrix n n ℝ)).det ^ (-(1 : ℝ) / 2) *
          ((2 * π) ^ (-(Fintype.card m : ℝ) / 2) *
            ((σ ^ 2) • (1 : Matrix m m ℝ)).det ^ (-(1 : ℝ) / 2))) *
          exp (-((2 * σ ^ 2)⁻¹ * ‖A.toEuclideanLin x - b‖ ^ 2 + (2 * ζ ^ 2)⁻¹ * ‖x‖ ^ 2)) := by
      rw [← Real.exp_add]; congr 2; ring

/-- Global-maximizer characterization of `isotropicMapEstimate A σ ζ b` for the unnormalized
Gaussian posterior density `π_X(x) * π_{B|X}(b | x)` when `0 < σ` and `0 < ζ`. -/
theorem isMaxOn_isotropicPosteriorPDF_iff (A : Matrix m n ℝ) {σ ζ : ℝ}
    (hσ : 0 < σ) (hζ : 0 < ζ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    IsMaxOn (fun y ↦ multivariateGaussianPDFReal 0 ((ζ ^ 2) • (1 : Matrix n n ℝ)) y *
          multivariateGaussianPDFReal (A.toEuclideanLin y) ((σ ^ 2) • (1 : Matrix m m ℝ)) b)
        Set.univ x ↔ x = isotropicMapEstimate A σ ζ b := by
  have hdn : 0 < ((ζ ^ 2) • (1 : Matrix n n ℝ)).det :=
    (Matrix.PosDef.one.smul (sq_pos_of_pos hζ)).det_pos
  have hdm : 0 < ((σ ^ 2) • (1 : Matrix m m ℝ)).det :=
    (Matrix.PosDef.one.smul (sq_pos_of_pos hσ)).det_pos
  set c : ℝ := (2 * π) ^ (-(Fintype.card n : ℝ) / 2) *
      ((ζ ^ 2) • (1 : Matrix n n ℝ)).det ^ (-(1 : ℝ) / 2) *
      ((2 * π) ^ (-(Fintype.card m : ℝ) / 2) *
        ((σ ^ 2) • (1 : Matrix m m ℝ)).det ^ (-(1 : ℝ) / 2))
  have hc : 0 < c := by positivity
  simp_rw [isMaxOn_univ_iff, isotropicPosteriorPDF_eq A hσ hζ b]
  have hiff : (∀ y, c * exp (-((2 * σ ^ 2)⁻¹ * ‖A.toEuclideanLin y - b‖ ^ 2 +
        (2 * ζ ^ 2)⁻¹ * ‖y‖ ^ 2)) ≤
      c * exp (-((2 * σ ^ 2)⁻¹ * ‖A.toEuclideanLin x - b‖ ^ 2 + (2 * ζ ^ 2)⁻¹ * ‖x‖ ^ 2))) ↔
      IsMinOn (fun y ↦ (2 * σ ^ 2)⁻¹ * ‖A.toEuclideanLin y - b‖ ^ 2 + (2 * ζ ^ 2)⁻¹ * ‖y‖ ^ 2)
        Set.univ x := by
    rw [isMinOn_univ_iff]
    exact forall_congr' fun y ↦ by rw [mul_le_mul_iff_right₀ hc, Real.exp_le_exp, neg_le_neg_iff]
  exact hiff.trans (isMinOn_isotropicMapObjective_iff A hσ hζ b x)

/-- Unique global maximization of the unnormalized Gaussian posterior density at
`isotropicMapEstimate A σ ζ b` for `0 < σ` and `0 < ζ`. -/
theorem existsUnique_isMax_isotropicPosteriorPDF (A : Matrix m n ℝ) {σ ζ : ℝ}
    (hσ : 0 < σ) (hζ : 0 < ζ) (b : EuclideanSpace ℝ m) :
    ∃! x : EuclideanSpace ℝ n,
      IsMaxOn (fun y ↦ multivariateGaussianPDFReal 0 ((ζ ^ 2) • (1 : Matrix n n ℝ)) y *
          multivariateGaussianPDFReal (A.toEuclideanLin y) ((σ ^ 2) • (1 : Matrix m m ℝ)) b)
        Set.univ x :=
  ⟨isotropicMapEstimate A σ ζ b, (isMaxOn_isotropicPosteriorPDF_iff A hσ hζ b _).mpr rfl,
    fun _ hx ↦ (isMaxOn_isotropicPosteriorPDF_iff A hσ hζ b _).mp hx⟩

end IsotropicMAP

/-! ### 2. Comparison of Local-Tomography MAP Estimators -/

section LocalTomographyModels

variable {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

/-- ROI block `x₁*` of the full-domain isotropic MAP estimate for `b = A₁ x₁ + A₂ x₂ + ε`. -/
noncomputable def fullModelRoiMap (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (σ ζ : ℝ) (b : EuclideanSpace ℝ m) : EuclideanSpace ℝ n₁ :=
  (EuclideanSpace.sumEquivProd (isotropicMapEstimate (Matrix.fromCols A₁ A₂) σ ζ b)).1

/-- Definitional formula for `fullModelRoiMap`. -/
theorem fullModelRoiMap_def (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (σ ζ : ℝ) (b : EuclideanSpace ℝ m) :
    fullModelRoiMap A₁ A₂ σ ζ b =
      (EuclideanSpace.sumEquivProd (isotropicMapEstimate (Matrix.fromCols A₁ A₂) σ ζ b)).1 := rfl

@[simp, grind =] theorem fullModelRoiMap_zero_rhs (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (σ ζ : ℝ) : fullModelRoiMap A₁ A₂ σ ζ 0 = 0 := by simp [fullModelRoiMap_def]

/-- Marginalized ROI posterior mean `μ₁` for the whitened isotropic Gaussian model. -/
noncomputable def marginalizedRoiMap (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (σ ζ : ℝ) (b : EuclideanSpace ℝ m) : EuclideanSpace ℝ n₁ :=
  spotlightMarginalMean (σ⁻¹ • A₁) (σ⁻¹ • A₂) ((ζ ^ 2) • 1) (σ⁻¹ • b)

/-- Definitional formula for `marginalizedRoiMap`. -/
theorem marginalizedRoiMap_def (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (σ ζ : ℝ) (b : EuclideanSpace ℝ m) :
    marginalizedRoiMap A₁ A₂ σ ζ b =
      spotlightMarginalMean (σ⁻¹ • A₁) (σ⁻¹ • A₂) ((ζ ^ 2) • 1) (σ⁻¹ • b) := rfl

@[simp, grind =] theorem marginalizedRoiMap_zero_rhs (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (σ ζ : ℝ) : marginalizedRoiMap A₁ A₂ σ ζ 0 = 0 := by simp [marginalizedRoiMap_def]

/-- Naive clutter-ignoring MAP estimate for `b = A₁ x₁ + ε` (approximating `A₂ x₂ = 0`). -/
noncomputable def naiveRoiMap (A₁ : Matrix m n₁ ℝ) (σ ζ : ℝ)
    (b : EuclideanSpace ℝ m) : EuclideanSpace ℝ n₁ :=
  isotropicMapEstimate A₁ σ ζ b

/-- Definitional formula for `naiveRoiMap`. -/
theorem naiveRoiMap_def (A₁ : Matrix m n₁ ℝ) (σ ζ : ℝ) (b : EuclideanSpace ℝ m) :
    naiveRoiMap A₁ σ ζ b = isotropicMapEstimate A₁ σ ζ b := rfl

@[simp, grind =] theorem naiveRoiMap_zero_rhs (A₁ : Matrix m n₁ ℝ) (σ ζ : ℝ) :
    naiveRoiMap A₁ σ ζ 0 = 0 := by simp [naiveRoiMap_def]

@[simp, grind =] theorem naiveRoiMap_zero_matrix (σ ζ : ℝ) (b : EuclideanSpace ℝ m) :
    naiveRoiMap (0 : Matrix m n₁ ℝ) σ ζ b = 0 := by simp [naiveRoiMap_def]

/-- Partially projected spotlight MAP estimate for `P_r^⊥ b = P_r^⊥ A₁ x₁`. -/
noncomputable def projectedRoiMap
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ)
    (A₁ : Matrix m n₁ ℝ) (σ ζ : ℝ) (b : EuclideanSpace ℝ m) : EuclideanSpace ℝ n₁ :=
  isotropicMapEstimate (partialSpotlightProj u r * A₁) σ ζ
    ((partialSpotlightProj u r).toEuclideanLin b)

/-- Definitional formula for `projectedRoiMap`. -/
theorem projectedRoiMap_def
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ)
    (A₁ : Matrix m n₁ ℝ) (σ ζ : ℝ) (b : EuclideanSpace ℝ m) :
    projectedRoiMap u r A₁ σ ζ b =
      isotropicMapEstimate (partialSpotlightProj u r * A₁) σ ζ
        ((partialSpotlightProj u r).toEuclideanLin b) := rfl

@[simp, grind =] theorem projectedRoiMap_zero_rhs
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ)
    (A₁ : Matrix m n₁ ℝ) (σ ζ : ℝ) :
    projectedRoiMap u r A₁ σ ζ 0 = 0 := by simp [projectedRoiMap_def]

@[simp, grind =] theorem projectedRoiMap_zero_matrix
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ)
    (σ ζ : ℝ) (b : EuclideanSpace ℝ m) :
    projectedRoiMap u r (0 : Matrix m n₁ ℝ) σ ζ b = 0 := by simp [projectedRoiMap_def]

/-- **Exact equivalence between full-model ROI MAP and marginalized posterior mean**:
for `0 < σ` and `0 < ζ`, `fullModelRoiMap A₁ A₂ σ ζ b = marginalizedRoiMap A₁ A₂ σ ζ b`. -/
theorem fullModelRoiMap_eq_marginalizedRoiMap (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    {σ ζ : ℝ} (hσ : 0 < σ) (hζ : 0 < ζ) (b : EuclideanSpace ℝ m) :
    fullModelRoiMap A₁ A₂ σ ζ b = marginalizedRoiMap A₁ A₂ σ ζ b := by
  rw [fullModelRoiMap_def, marginalizedRoiMap_def,
    isotropicMapEstimate_eq_bayesianPostMean (Matrix.fromCols A₁ A₂) hσ hζ b]
  have hsmul : σ⁻¹ • Matrix.fromCols A₁ A₂ = Matrix.fromCols (σ⁻¹ • A₁) (σ⁻¹ • A₂) := by
    ext i (j | j) <;> simp
  rw [hsmul, fst_sumEquivProd_bayesianPostMean_fromCols]

/-- Simplified normal-equation operator form of `projectedRoiMap` using `(P_r^⊥)ᵀ P_r^⊥ = P_r^⊥`.
-/
theorem projectedRoiMap_eq_normal
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) (r : ℕ)
    (A₁ : Matrix m n₁ ℝ) (σ ζ : ℝ) (b : EuclideanSpace ℝ m) :
    projectedRoiMap u r A₁ σ ζ b =
      ((A₁ᵀ * partialSpotlightProj u r * A₁ + (σ ^ 2 / ζ ^ 2) • 1)⁻¹ *
        (A₁ᵀ * partialSpotlightProj u r)).toEuclideanLin b := by
  rw [projectedRoiMap_def, isotropicMapEstimate_def, Matrix.tikhonovMatrix_def,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  set P := partialSpotlightProj u r
  have hPT : Pᵀ = P := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (isHermitian_partialSpotlightProj u r).eq
  have hPP : P * P = P := (isIdempotentElem_partialSpotlightProj u r).eq
  rw [RCLike.ofReal_real_eq_id, id_eq, Matrix.transpose_mul, hPT, Matrix.mul_assoc A₁ᵀ P (P * A₁),
    ← Matrix.mul_assoc P P A₁, hPP, ← Matrix.mul_assoc A₁ᵀ P A₁, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same]
  simp only [Matrix.mul_assoc, hPP]

/-- **Clutter invariance of `projectedRoiMap`**: whenever `u` extends `A₂`'s left singular vectors
and `A₂.rank ≤ r`, adding arbitrary nuisance clutter `A₂ x₂` leaves `projectedRoiMap`
unchanged. -/
theorem projectedRoiMap_add_clutter
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) {r : ℕ}
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (hu : ∀ (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂))) (j : Fin (Fintype.card m)),
      (i : ℕ) = j → A₂.toEuclideanLin.singularValues i ≠ 0 →
        u j = A₂.toEuclideanLin.leftSingularVector i)
    (hr : A₂.rank ≤ r) (σ ζ : ℝ) (b : EuclideanSpace ℝ m) (x₂ : EuclideanSpace ℝ n₂) :
    projectedRoiMap u r A₁ σ ζ (b + A₂.toEuclideanLin x₂) = projectedRoiMap u r A₁ σ ζ b := by
  rw [projectedRoiMap_def, map_add, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    partialSpotlightProj_mul_eq_zero_of_rank_le A₂ hu hr, map_zero, LinearMap.zero_apply,
    add_zero, projectedRoiMap_def]

omit [DecidableEq m] in
private lemma transpose_mul_eq_zero_of_isOrtho {A₁ : Matrix m n₁ ℝ} {A₂ : Matrix m n₂ ℝ}
    (hortho : LinearMap.range A₁.toEuclideanLin ⟂ LinearMap.range A₂.toEuclideanLin) :
    A₁ᵀ * A₂ = 0 := by
  ext i j
  have hinner := Submodule.isOrtho_iff_inner_eq.mp hortho _ (LinearMap.mem_range_self _
    (EuclideanSpace.single i 1)) _ (LinearMap.mem_range_self _ (EuclideanSpace.single j 1))
  have hdot : ⟪A₁.toEuclideanLin (EuclideanSpace.single i 1),
      A₂.toEuclideanLin (EuclideanSpace.single j 1)⟫ = (A₁ᵀ * A₂) i j := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
    ring
  rw [← hdot, hinner, Matrix.zero_apply]

/-- When `range A₁ ⟂ range A₂`, `0 < σ`, and `0 < ζ`, the full-domain ROI MAP estimate coincides
with the naive clutter-ignoring MAP estimate. -/
theorem fullModelRoiMap_eq_naiveRoiMap_of_isOrtho
    {A₁ : Matrix m n₁ ℝ} {A₂ : Matrix m n₂ ℝ}
    (hortho : LinearMap.range A₁.toEuclideanLin ⟂ LinearMap.range A₂.toEuclideanLin)
    {σ ζ : ℝ} (hσ : 0 < σ) (hζ : 0 < ζ) (b : EuclideanSpace ℝ m) :
    fullModelRoiMap A₁ A₂ σ ζ b = naiveRoiMap A₁ σ ζ b := by
  have hlam : 0 < σ ^ 2 / ζ ^ 2 := div_pos (sq_pos_of_pos hσ) (sq_pos_of_pos hζ)
  set lam : ℝ := σ ^ 2 / ζ ^ 2
  have h12 : A₁ᵀ * A₂ = 0 := transpose_mul_eq_zero_of_isOrtho hortho
  have h21 : A₂ᵀ * A₁ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose h12
  set B₁ : Matrix n₁ n₁ ℝ := A₁ᵀ * A₁ + lam • 1
  set B₂ : Matrix n₂ n₂ ℝ := A₂ᵀ * A₂ + lam • 1
  have hB₁ : IsUnit B₁ := by
    simpa only [B₁, Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq]
      using Matrix.isUnit_conjTranspose_mul_self_add_smul_one A₁ hlam
  have hB₂ : IsUnit B₂ := by
    simpa only [B₂, Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq]
      using Matrix.isUnit_conjTranspose_mul_self_add_smul_one A₂ hlam
  have hgram : (Matrix.fromCols A₁ A₂)ᵀ * Matrix.fromCols A₁ A₂ + lam • 1 =
      Matrix.fromBlocks B₁ 0 0 B₂ := by
    rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, h12, h21,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
    simp only [smul_zero, add_zero, B₁, B₂]
  have hinv : (Matrix.fromBlocks B₁ 0 0 B₂)⁻¹ = Matrix.fromBlocks B₁⁻¹ 0 0 B₂⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_nonsing_inv B₁ ((Matrix.isUnit_iff_isUnit_det B₁).mp hB₁),
      Matrix.mul_nonsing_inv B₂ ((Matrix.isUnit_iff_isUnit_det B₂).mp hB₂),
      ← Matrix.fromBlocks_one]
  rw [fullModelRoiMap_def, naiveRoiMap_def, isotropicMapEstimate_def, isotropicMapEstimate_def,
    Matrix.tikhonovMatrix_def, Matrix.tikhonovMatrix_def,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, id_eq, hgram, hinv, Matrix.transpose_fromCols]
  ext i
  change ((Matrix.fromBlocks B₁⁻¹ 0 0 B₂⁻¹ * Matrix.fromRows A₁ᵀ A₂ᵀ).toEuclideanLin b).ofLp
      (Sum.inl i) = ((B₁⁻¹ * A₁ᵀ).toEuclideanLin b).ofLp i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero]

private lemma partialSpotlightProj_mul_eq_self_of_isOrtho {A₁ : Matrix m n₁ ℝ}
    {u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)} {r : ℕ}
    (hortho : LinearMap.range A₁.toEuclideanLin ⟂
      Submodule.span ℝ (u '' { j : Fin (Fintype.card m) | j.1 < r })) :
    partialSpotlightProj u r * A₁ = A₁ := by
  apply Matrix.toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, toEuclideanLin_partialSpotlightProj]
  exact Submodule.starProjection_eq_self_iff.mpr
    ((Submodule.isOrtho_iff_le.mp hortho) (LinearMap.mem_range_self _ x))

/-- **Orthogonal-clutter exactness (general subspace form)**: when `range A₁ ⟂ range A₂`,
`range A₁ ⟂ span {u j | j < r}`, `0 < σ`, and `0 < ζ`, `projectedRoiMap` coincides with
`fullModelRoiMap`. -/
theorem projectedRoiMap_eq_fullModelRoiMap_of_isOrtho_span
    {A₁ : Matrix m n₁ ℝ} {A₂ : Matrix m n₂ ℝ}
    (hortho : LinearMap.range A₁.toEuclideanLin ⟂ LinearMap.range A₂.toEuclideanLin)
    {u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)} {r : ℕ}
    (hspan : LinearMap.range A₁.toEuclideanLin ⟂
      Submodule.span ℝ (u '' { j : Fin (Fintype.card m) | j.1 < r }))
    {σ ζ : ℝ} (hσ : 0 < σ) (hζ : 0 < ζ) (b : EuclideanSpace ℝ m) :
    projectedRoiMap u r A₁ σ ζ b = fullModelRoiMap A₁ A₂ σ ζ b := by
  have hPA₁ : partialSpotlightProj u r * A₁ = A₁ :=
    partialSpotlightProj_mul_eq_self_of_isOrtho hspan
  have hAT : A₁ᵀ * partialSpotlightProj u r = A₁ᵀ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← (isHermitian_partialSpotlightProj u r).eq, ← Matrix.conjTranspose_mul, hPA₁,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [projectedRoiMap_eq_normal, Matrix.mul_assoc A₁ᵀ, hPA₁, hAT,
    fullModelRoiMap_eq_naiveRoiMap_of_isOrtho hortho hσ hζ b, naiveRoiMap_def,
    isotropicMapEstimate_def, Matrix.tikhonovMatrix_def,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq]

/-- **Orthogonal-clutter exactness at `r = A₂.rank`**: when `range A₁ ⟂ range A₂`, `u` extends
`A₂`'s left singular vectors, `0 < σ`, and `0 < ζ`, `projectedRoiMap u A₂.rank A₁ σ ζ b` equals
`fullModelRoiMap A₁ A₂ σ ζ b`. -/
theorem projectedRoiMap_eq_fullModelRoiMap_of_isOrtho
    {A₁ : Matrix m n₁ ℝ} {A₂ : Matrix m n₂ ℝ}
    (hortho : LinearMap.range A₁.toEuclideanLin ⟂ LinearMap.range A₂.toEuclideanLin)
    {u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)}
    (hu : ∀ (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂))) (j : Fin (Fintype.card m)),
      (i : ℕ) = j → A₂.toEuclideanLin.singularValues i ≠ 0 →
        u j = A₂.toEuclideanLin.leftSingularVector i)
    {σ ζ : ℝ} (hσ : 0 < σ) (hζ : 0 < ζ) (b : EuclideanSpace ℝ m) :
    projectedRoiMap u A₂.rank A₁ σ ζ b = fullModelRoiMap A₁ A₂ σ ζ b := by
  refine projectedRoiMap_eq_fullModelRoiMap_of_isOrtho_span hortho ?_ hσ hζ b
  rwa [span_partial_eq_range_of_rank A₂ hu]

end LocalTomographyModels

/-! ### 3. Relative Reconstruction Error Metric -/

section RelativeError

/-- Relative Euclidean reconstruction error `d(x, xRef) = ‖x - xRef‖ / ‖xRef‖`. -/
noncomputable def relativeReconError {E : Type*} [NormedAddCommGroup E] (x xRef : E) : ℝ :=
  ‖x - xRef‖ / ‖xRef‖

/-- Definitional formula for `relativeReconError`. -/
theorem relativeReconError_def {E : Type*} [NormedAddCommGroup E] (x xRef : E) :
    relativeReconError x xRef = ‖x - xRef‖ / ‖xRef‖ := rfl

/-- `relativeReconError` is always nonnegative. -/
theorem relativeReconError_nonneg {E : Type*} [NormedAddCommGroup E] (x xRef : E) :
    0 ≤ relativeReconError x xRef := div_nonneg (norm_nonneg _) (norm_nonneg _)

@[simp, grind =] theorem relativeReconError_self {E : Type*} [NormedAddCommGroup E] (x : E) :
    relativeReconError x x = 0 := by simp [relativeReconError_def]

@[simp, grind =] theorem relativeReconError_zero_right {E : Type*} [NormedAddCommGroup E]
    (x : E) : relativeReconError x 0 = 0 := by simp [relativeReconError_def]

/-- For a nonzero reference `xRef ≠ 0`, `relativeReconError x xRef = 0 ↔ x = xRef`. -/
theorem relativeReconError_eq_zero_iff {E : Type*} [NormedAddCommGroup E] {x xRef : E}
    (hxRef : xRef ≠ 0) : relativeReconError x xRef = 0 ↔ x = xRef := by
  rw [relativeReconError_def, div_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero,
    or_iff_left hxRef]

/-- Fixed-reference triangle inequality for `relativeReconError`. -/
theorem relativeReconError_triangle {E : Type*} [NormedAddCommGroup E] (x y xRef : E) :
    relativeReconError x xRef ≤ ‖x - y‖ / ‖xRef‖ + relativeReconError y xRef := by
  rw [relativeReconError_def, relativeReconError_def, ← add_div]
  exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub x y xRef) (norm_nonneg _)

variable {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

/-- The marginalized ROI posterior mean `marginalizedRoiMap` has zero relative error against
`fullModelRoiMap` whenever `0 < σ` and `0 < ζ`. -/
theorem relativeReconError_marginalizedRoiMap_eq_zero (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    {σ ζ : ℝ} (hσ : 0 < σ) (hζ : 0 < ζ) (b : EuclideanSpace ℝ m) :
    relativeReconError (marginalizedRoiMap A₁ A₂ σ ζ b) (fullModelRoiMap A₁ A₂ σ ζ b) = 0 := by
  rw [fullModelRoiMap_eq_marginalizedRoiMap A₁ A₂ hσ hζ b, relativeReconError_self]

/-- In the orthogonal-clutter case (`range A₁ ⟂ range A₂`), `projectedRoiMap` at `r = A₂.rank`
has zero relative error against `fullModelRoiMap`. -/
theorem relativeReconError_projectedRoiMap_of_isOrtho_eq_zero
    {A₁ : Matrix m n₁ ℝ} {A₂ : Matrix m n₂ ℝ}
    (hortho : LinearMap.range A₁.toEuclideanLin ⟂ LinearMap.range A₂.toEuclideanLin)
    {u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)}
    (hu : ∀ (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂))) (j : Fin (Fintype.card m)),
      (i : ℕ) = j → A₂.toEuclideanLin.singularValues i ≠ 0 →
        u j = A₂.toEuclideanLin.leftSingularVector i)
    {σ ζ : ℝ} (hσ : 0 < σ) (hζ : 0 < ζ) (b : EuclideanSpace ℝ m) :
    relativeReconError (projectedRoiMap u A₂.rank A₁ σ ζ b)
      (fullModelRoiMap A₁ A₂ σ ζ b) = 0 := by
  rw [projectedRoiMap_eq_fullModelRoiMap_of_isOrtho hortho hu hσ hζ b, relativeReconError_self]

end RelativeError

end Papers.arxiv_2509_15512
