module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Giulia Bertaglia, Elisa Iacomini, and
Alex Viguerie, "Ensemble-Based Estimation of Alzheimer's Disease Incidence from Dynamic
Population Reconstructions", arXiv:2507.20179 (v1), https://arxiv.org/abs/2507.20179v1.
Original paper copyright (c) 2025 Giulia Bertaglia, Elisa Iacomini, and Alex Viguerie,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Tikhonov Regularization, Discrete Laplacian Penalty, and Augmented Least Squares

This module formalizes the Tikhonov-regularized inverse problem for reconstructing age- and
time-specific Alzheimer's disease incidence hazard rates from discretized mortality observations:
$$\min_{\boldsymbol{\lambda}} \left\{ \|A\boldsymbol{\lambda} - \mathbf{d}\|_2^2 +
  \beta \|R\boldsymbol{\lambda}\|_2^2 \right\}, \qquad \beta > 0,$$
with spatial second-difference (discrete Dirichlet Laplacian) penalty $L = C^\top C$ and
spatiotemporal Kronecker operator $R = I \otimes C$ satisfying $R^\top R = I \otimes L$.

## Main declarations

* `Papers.arxiv_2507_20179.tikhonovObjective`,
  `Papers.arxiv_2507_20179.tikhonovObjective_eq_normSq`,
  `Papers.arxiv_2507_20179.tikhonovObjective_eq_quadratic`: Tikhonov objective functional,
  Euclidean $L^2$ norm-squared identity, and expanded quadratic form.
* `Papers.arxiv_2507_20179.tikhonovNormalMatrix`,
  `Papers.arxiv_2507_20179.posDef_tikhonovNormalMatrix_of_posDef_transpose_mul_self`,
  `Papers.arxiv_2507_20179.posDef_tikhonovNormalMatrix_of_injective`,
  `Papers.arxiv_2507_20179.tikhonovEstimator`,
  `Papers.arxiv_2507_20179.tikhonovObjective_sub_tikhonovEstimator`,
  `Papers.arxiv_2507_20179.existsUnique_isMin_tikhonovObjective`: normal matrix $A^\top A +
  \beta R^\top R$, closed-form estimator $\boldsymbol{\lambda}^* = (A^\top A + \beta R^\top R)^{-1}
  A^\top \mathbf{d}$, exact quadratic excess identity, and global existence-uniqueness theorem.
* `Papers.arxiv_2507_20179.augmentedLeastSquaresMatrix`,
  `Papers.arxiv_2507_20179.augmentedLeastSquaresRhs`,
  `Papers.arxiv_2507_20179.augmentedLeastSquares_normSq_eq_tikhonovObjective`,
  `Papers.arxiv_2507_20179.existsUnique_isMin_augmentedLeastSquares`: exact equivalence with the
  block-stacked augmented least-squares objective
  $\|\begin{bmatrix} A \\ \sqrt{\beta} R \end{bmatrix} \boldsymbol{\lambda} -
  \begin{bmatrix} \mathbf{d} \\ \mathbf{0} \end{bmatrix}\|_2^2$.
* `Papers.arxiv_2507_20179.laplacianCholeskyUpper`,
  `Papers.arxiv_2507_20179.laplacianCholeskyUpper_transpose_mul_self`,
  `Papers.arxiv_2507_20179.spatiotemporalLaplacianPenalty`,
  `Papers.arxiv_2507_20179.spatiotemporalLaplacianPenalty_transpose_mul_self`,
  `Papers.arxiv_2507_20179.posDef_spatiotemporalLaplacianPenalty_transpose_mul_self`,
  `Papers.arxiv_2507_20179.existsUnique_spatiotemporalTikhonov`: Cholesky factorization $L =
  C^\top C$ of the 1D discrete Dirichlet Laplacian (`Matrix.poissonTridiag`), Kronecker penalty
  $R = I_T \otimes_k C$, identity $R^\top R = I_T \otimes_k L \succ 0$, and unique solvability of
  the spatial-Laplacian Tikhonov back-calculation system.

## Source correspondence

* `templateArxiv.tex` (`arXiv:2507.20179v1`), Section 3:
  * Eqs. (9)–(10) (lines 239–253): discrete Laplacian matrix $L$, Cholesky factorization
    $L = C^\top C$, Kronecker operator $R = I \otimes C$, and $R^\top R = I \otimes L$.
  * Eq. (11) (`\label{origSystem}`, lines 255–257): Tikhonov-regularized minimization objective.
  * Section 3 Theorem (`\begin{theorem}`, lines 269–293) and Eq. (12):
    unique global minimizer $\boldsymbol{\lambda} = (A^\top A + \beta R^\top R)^{-1} A^\top
    \mathbf{d}$.
  * Eq. (16) (`\label{augLS}`, lines 295–300): augmented least-squares equivalence.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_20179

noncomputable section

open scoped Matrix Kronecker

/-! ### General Quadratic Tikhonov Objective and Normal Equations -/

section TikhonovGeneral

section NormalMatrixDefs

variable {m n p : Type*} [Fintype m] [Fintype p]

/-- Symmetric Tikhonov normal matrix $M = A^\top A + \beta R^\top R$. -/
def tikhonovNormalMatrix (A : Matrix m n ℝ) (R : Matrix p n ℝ) (β : ℝ) : Matrix n n ℝ :=
  Aᵀ * A + β • (Rᵀ * R)

/-- Defining equation for `tikhonovNormalMatrix`. -/
theorem tikhonovNormalMatrix_def (A : Matrix m n ℝ) (R : Matrix p n ℝ) (β : ℝ) :
    tikhonovNormalMatrix A R β = Aᵀ * A + β • (Rᵀ * R) := rfl

@[simp, grind =]
theorem tikhonovNormalMatrix_apply (A : Matrix m n ℝ) (R : Matrix p n ℝ) (β : ℝ) (i j : n) :
    tikhonovNormalMatrix A R β i j = (Aᵀ * A + β • (Rᵀ * R)) i j := rfl

/-- Symmetry of `tikhonovNormalMatrix A R β` for all `A`, `R`, and `β`. -/
theorem isSymm_tikhonovNormalMatrix (A : Matrix m n ℝ) (R : Matrix p n ℝ) (β : ℝ) :
    (tikhonovNormalMatrix A R β).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [tikhonovNormalMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  · congr 1
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Positive semidefiniteness of `tikhonovNormalMatrix A R β` whenever `0 ≤ β`. -/
theorem posSemidef_tikhonovNormalMatrix [Finite n] (A : Matrix m n ℝ) (R : Matrix p n ℝ) {β : ℝ}
    (hβ : 0 ≤ β) :
    (tikhonovNormalMatrix A R β).PosSemidef := by
  rw [tikhonovNormalMatrix_def]
  have hGramA : (Aᵀ * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hGramR : (Rᵀ * R).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self R
  exact hGramA.add (hGramR.smul hβ)

/-- Strict positive definiteness of `tikhonovNormalMatrix A R β` when `0 < β` and
`Rᵀ * R` is positive definite. -/
theorem posDef_tikhonovNormalMatrix_of_posDef_transpose_mul_self [Finite n] (A : Matrix m n ℝ)
    {R : Matrix p n ℝ} {β : ℝ} (hβ : 0 < β) (hR : (Rᵀ * R).PosDef) :
    (tikhonovNormalMatrix A R β).PosDef := by
  rw [tikhonovNormalMatrix_def]
  have hGramA : (Aᵀ * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  exact Matrix.PosDef.posSemidef_add hGramA (hR.smul hβ)

end NormalMatrixDefs

section ObjectiveAndNormalMatrix

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- Tikhonov-regularized least-squares objective
$J(\boldsymbol{\lambda}) = \|A\boldsymbol{\lambda} - \mathbf{d}\|_2^2 +
\beta \|R\boldsymbol{\lambda}\|_2^2$. -/
def tikhonovObjective (A : Matrix m n ℝ) (d : m → ℝ) (R : Matrix p n ℝ) (β : ℝ)
    (lam : n → ℝ) : ℝ :=
  (A *ᵥ lam - d) ⬝ᵥ (A *ᵥ lam - d) + β * ((R *ᵥ lam) ⬝ᵥ (R *ᵥ lam))

/-- Defining equation for `tikhonovObjective`. -/
theorem tikhonovObjective_def (A : Matrix m n ℝ) (d : m → ℝ) (R : Matrix p n ℝ) (β : ℝ)
    (lam : n → ℝ) :
    tikhonovObjective A d R β lam =
      (A *ᵥ lam - d) ⬝ᵥ (A *ᵥ lam - d) + β * ((R *ᵥ lam) ⬝ᵥ (R *ᵥ lam)) := rfl

@[simp, grind =]
theorem tikhonovObjective_apply (A : Matrix m n ℝ) (d : m → ℝ) (R : Matrix p n ℝ) (β : ℝ)
    (lam : n → ℝ) :
    tikhonovObjective A d R β lam =
      (A *ᵥ lam - d) ⬝ᵥ (A *ᵥ lam - d) + β * ((R *ᵥ lam) ⬝ᵥ (R *ᵥ lam)) := rfl

private lemma dotProduct_self_eq_normSq_toLp {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

/-- Expression of `tikhonovObjective` in terms of Euclidean $L^2$ norms on `EuclideanSpace ℝ`. -/
theorem tikhonovObjective_eq_normSq (A : Matrix m n ℝ) (d : m → ℝ) (R : Matrix p n ℝ) (β : ℝ)
    (lam : n → ℝ) :
    tikhonovObjective A d R β lam =
      ‖WithLp.toLp 2 (A *ᵥ lam - d)‖ ^ 2 + β * ‖WithLp.toLp 2 (R *ᵥ lam)‖ ^ 2 := by
  rw [tikhonovObjective_apply, dotProduct_self_eq_normSq_toLp, dotProduct_self_eq_normSq_toLp]

/-- Nonnegativity of `tikhonovObjective` whenever `0 ≤ β`. -/
theorem tikhonovObjective_nonneg (A : Matrix m n ℝ) (d : m → ℝ) (R : Matrix p n ℝ) {β : ℝ}
    (hβ : 0 ≤ β) (lam : n → ℝ) :
    0 ≤ tikhonovObjective A d R β lam := by
  rw [tikhonovObjective_eq_normSq]
  positivity

/-- Quadratic form identity
$\boldsymbol{\lambda}^\top (A^\top A + \beta R^\top R)\boldsymbol{\lambda} =
\|A\boldsymbol{\lambda}\|_2^2 + \beta \|R\boldsymbol{\lambda}\|_2^2$. -/
theorem dotProduct_tikhonovNormalMatrix_mulVec (A : Matrix m n ℝ) (R : Matrix p n ℝ) (β : ℝ)
    (lam : n → ℝ) :
    lam ⬝ᵥ (tikhonovNormalMatrix A R β *ᵥ lam) =
      (A *ᵥ lam) ⬝ᵥ (A *ᵥ lam) + β * ((R *ᵥ lam) ⬝ᵥ (R *ᵥ lam)) := by
  simp only [tikhonovNormalMatrix_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    dotProduct_smul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    smul_eq_mul]

/-- Strict positive definiteness of `tikhonovNormalMatrix A R β` when `0 < β` and `R.mulVec` is
injective (i.e. `R` has full column rank). -/
theorem posDef_tikhonovNormalMatrix_of_injective (A : Matrix m n ℝ) {R : Matrix p n ℝ} {β : ℝ}
    (hβ : 0 < β) (hR : Function.Injective R.mulVec) :
    (tikhonovNormalMatrix A R β).PosDef := by
  have hPosR : (Rᵀ * R).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self R hR
  exact posDef_tikhonovNormalMatrix_of_posDef_transpose_mul_self A hβ hPosR

/-- Expanded quadratic form representation of `tikhonovObjective`:
$J(\boldsymbol{\lambda}) = \boldsymbol{\lambda}^\top (A^\top A + \beta R^\top R)
\boldsymbol{\lambda} - 2 \mathbf{d}^\top (A\boldsymbol{\lambda}) + \mathbf{d}^\top \mathbf{d}$.
-/
theorem tikhonovObjective_eq_quadratic (A : Matrix m n ℝ) (d : m → ℝ) (R : Matrix p n ℝ) (β : ℝ)
    (lam : n → ℝ) :
    tikhonovObjective A d R β lam =
      lam ⬝ᵥ (tikhonovNormalMatrix A R β *ᵥ lam) - 2 * (d ⬝ᵥ (A *ᵥ lam)) + (d ⬝ᵥ d) := by
  rw [tikhonovObjective_apply, dotProduct_tikhonovNormalMatrix_mulVec, sub_dotProduct,
    dotProduct_sub, dotProduct_sub, dotProduct_comm (A *ᵥ lam) d]
  ring

end ObjectiveAndNormalMatrix

section EstimatorAndExcess

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]

/-- Matrix unit invertibility of `tikhonovNormalMatrix A R β` whenever it is positive definite. -/
theorem isUnit_tikhonovNormalMatrix {A : Matrix m n ℝ} {R : Matrix p n ℝ} {β : ℝ}
    (hPos : (tikhonovNormalMatrix A R β).PosDef) :
    IsUnit (tikhonovNormalMatrix A R β) :=
  hPos.isUnit

/-- Closed-form Tikhonov-regularized estimator
$\boldsymbol{\lambda}^* = (A^\top A + \beta R^\top R)^{-1} A^\top \mathbf{d}$. -/
def tikhonovEstimator (A : Matrix m n ℝ) (d : m → ℝ) (R : Matrix p n ℝ) (β : ℝ) : n → ℝ :=
  (tikhonovNormalMatrix A R β)⁻¹ *ᵥ (Aᵀ *ᵥ d)

/-- Defining equation for `tikhonovEstimator`. -/
theorem tikhonovEstimator_def (A : Matrix m n ℝ) (d : m → ℝ) (R : Matrix p n ℝ) (β : ℝ) :
    tikhonovEstimator A d R β = (tikhonovNormalMatrix A R β)⁻¹ *ᵥ (Aᵀ *ᵥ d) := rfl

@[simp, grind =]
theorem tikhonovEstimator_apply (A : Matrix m n ℝ) (d : m → ℝ) (R : Matrix p n ℝ) (β : ℝ)
    (i : n) :
    tikhonovEstimator A d R β i = ((tikhonovNormalMatrix A R β)⁻¹ *ᵥ (Aᵀ *ᵥ d)) i := rfl

/-- Normal equation $(A^\top A + \beta R^\top R) \boldsymbol{\lambda}^* = A^\top \mathbf{d}$
satisfied by `tikhonovEstimator` whenever `tikhonovNormalMatrix A R β` is positive definite. -/
theorem tikhonovNormalMatrix_mulVec_tikhonovEstimator {A : Matrix m n ℝ} (d : m → ℝ)
    {R : Matrix p n ℝ} {β : ℝ} (hPos : (tikhonovNormalMatrix A R β).PosDef) :
    tikhonovNormalMatrix A R β *ᵥ tikhonovEstimator A d R β = Aᵀ *ᵥ d := by
  have hDet : IsUnit (tikhonovNormalMatrix A R β).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit
  rw [tikhonovEstimator_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDet,
    Matrix.one_mulVec]

/-- Exact quadratic excess identity around `tikhonovEstimator`:
$J(\boldsymbol{\lambda}) - J(\boldsymbol{\lambda}^*) =
(\boldsymbol{\lambda} - \boldsymbol{\lambda}^*)^\top (A^\top A + \beta R^\top R)
(\boldsymbol{\lambda} - \boldsymbol{\lambda}^*)$. -/
theorem tikhonovObjective_sub_tikhonovEstimator {A : Matrix m n ℝ} (d : m → ℝ)
    {R : Matrix p n ℝ} {β : ℝ} (hPos : (tikhonovNormalMatrix A R β).PosDef) (lam : n → ℝ) :
    tikhonovObjective A d R β lam -
        tikhonovObjective A d R β (tikhonovEstimator A d R β) =
      (lam - tikhonovEstimator A d R β) ⬝ᵥ
        (tikhonovNormalMatrix A R β *ᵥ (lam - tikhonovEstimator A d R β)) := by
  set M := tikhonovNormalMatrix A R β
  set xStar := tikhonovEstimator A d R β
  have hNormEq : M *ᵥ xStar = Aᵀ *ᵥ d := tikhonovNormalMatrix_mulVec_tikhonovEstimator d hPos
  have hSymm : M.IsSymm := isSymm_tikhonovNormalMatrix A R β
  have hCross : xStar ⬝ᵥ (M *ᵥ lam) = lam ⬝ᵥ (M *ᵥ xStar) := by
    conv_lhs => rw [← hSymm.eq]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hData : ∀ v : n → ℝ, d ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (M *ᵥ xStar) := fun v ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose A, Matrix.vecMul_transpose,
      ← hNormEq, dotProduct_comm]
  rw [tikhonovObjective_eq_quadratic, tikhonovObjective_eq_quadratic,
    sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, dotProduct_sub, hCross, hData lam,
    hData xStar]
  ring

/-- Global optimality of `tikhonovEstimator`:
$J(\boldsymbol{\lambda}^*) \le J(\boldsymbol{\lambda})$ for every
$\boldsymbol{\lambda} \in \mathbb{R}^n$. -/
theorem tikhonovObjective_tikhonovEstimator_le {A : Matrix m n ℝ} (d : m → ℝ)
    {R : Matrix p n ℝ} {β : ℝ} (hPos : (tikhonovNormalMatrix A R β).PosDef) (lam : n → ℝ) :
    tikhonovObjective A d R β (tikhonovEstimator A d R β) ≤ tikhonovObjective A d R β lam := by
  have hExcess := tikhonovObjective_sub_tikhonovEstimator d hPos lam
  have hNonneg : 0 ≤ (lam - tikhonovEstimator A d R β) ⬝ᵥ
      (tikhonovNormalMatrix A R β *ᵥ (lam - tikhonovEstimator A d R β)) := by
    simpa [star_trivial] using
      hPos.posSemidef.dotProduct_mulVec_nonneg (lam - tikhonovEstimator A d R β)
  linarith

/-- Strict global optimality of `tikhonovEstimator`:
$J(\boldsymbol{\lambda}^*) < J(\boldsymbol{\lambda})$ for every
$\boldsymbol{\lambda} \ne \boldsymbol{\lambda}^*$. -/
theorem tikhonovObjective_lt_of_ne_tikhonovEstimator {A : Matrix m n ℝ} (d : m → ℝ)
    {R : Matrix p n ℝ} {β : ℝ} (hPos : (tikhonovNormalMatrix A R β).PosDef) {lam : n → ℝ}
    (hne : lam ≠ tikhonovEstimator A d R β) :
    tikhonovObjective A d R β (tikhonovEstimator A d R β) < tikhonovObjective A d R β lam := by
  have hExcess := tikhonovObjective_sub_tikhonovEstimator d hPos lam
  have hDiffNe : lam - tikhonovEstimator A d R β ≠ 0 := sub_ne_zero.mpr hne
  have hPosQuad : 0 < (lam - tikhonovEstimator A d R β) ⬝ᵥ
      (tikhonovNormalMatrix A R β *ᵥ (lam - tikhonovEstimator A d R β)) := by
    simpa [star_trivial] using hPos.dotProduct_mulVec_pos hDiffNe
  linarith

end EstimatorAndExcess

section Uniqueness

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- **Existence and uniqueness of the Tikhonov-regularized minimizer.** When
$A^\top A + \beta R^\top R$ is positive definite, `tikhonovObjective A d R β` admits a unique
global minimizer, given explicitly by $\boldsymbol{\lambda}^* = (A^\top A + \beta R^\top R)^{-1}
A^\top \mathbf{d}$. -/
theorem existsUnique_isMin_tikhonovObjective {A : Matrix m n ℝ} (d : m → ℝ)
    {R : Matrix p n ℝ} {β : ℝ} (hPos : (tikhonovNormalMatrix A R β).PosDef) :
    ∃! lamStar : n → ℝ, ∀ lam : n → ℝ,
      tikhonovObjective A d R β lamStar ≤ tikhonovObjective A d R β lam := by
  classical
  refine ⟨tikhonovEstimator A d R β, tikhonovObjective_tikhonovEstimator_le d hPos, fun y hy ↦ ?_⟩
  by_contra hne
  exact not_lt_of_ge (hy (tikhonovEstimator A d R β))
    (tikhonovObjective_lt_of_ne_tikhonovEstimator d hPos hne)

/-- Existence and uniqueness of the Tikhonov-regularized minimizer whenever `0 < β` and
`Rᵀ * R` is positive definite. -/
theorem existsUnique_isMin_tikhonovObjective_of_posDef_penalty (A : Matrix m n ℝ) (d : m → ℝ)
    {R : Matrix p n ℝ} {β : ℝ} (hβ : 0 < β) (hR : (Rᵀ * R).PosDef) :
    ∃! lamStar : n → ℝ, ∀ lam : n → ℝ,
      tikhonovObjective A d R β lamStar ≤ tikhonovObjective A d R β lam :=
  existsUnique_isMin_tikhonovObjective d
    (posDef_tikhonovNormalMatrix_of_posDef_transpose_mul_self A hβ hR)

end Uniqueness

/-! ### Augmented Least-Squares Reformulation -/

section AugmentedLeastSquares

section AugmentedDefs

variable {m n p : Type*}

/-- Augmented block matrix $\begin{bmatrix} A \\ \sqrt{\beta} R \end{bmatrix} \in
\mathbb{R}^{(m \oplus p) \times n}$ stacking the forward operator $A$ over the scaled penalty
operator $\sqrt{\beta} R$. -/
def augmentedLeastSquaresMatrix (A : Matrix m n ℝ) (R : Matrix p n ℝ) (β : ℝ) :
    Matrix (m ⊕ p) n ℝ :=
  Matrix.of fun i j ↦ match i with
    | Sum.inl r => A r j
    | Sum.inr r => Real.sqrt β * R r j

/-- Defining equation for `augmentedLeastSquaresMatrix`. -/
theorem augmentedLeastSquaresMatrix_def (A : Matrix m n ℝ) (R : Matrix p n ℝ) (β : ℝ) :
    augmentedLeastSquaresMatrix A R β =
      Matrix.of fun i j ↦ match i with
        | Sum.inl r => A r j
        | Sum.inr r => Real.sqrt β * R r j := rfl

@[simp, grind =]
theorem augmentedLeastSquaresMatrix_apply_inl (A : Matrix m n ℝ) (R : Matrix p n ℝ) (β : ℝ)
    (r : m) (j : n) :
    augmentedLeastSquaresMatrix A R β (Sum.inl r) j = A r j := rfl

@[simp, grind =]
theorem augmentedLeastSquaresMatrix_apply_inr (A : Matrix m n ℝ) (R : Matrix p n ℝ) (β : ℝ)
    (r : p) (j : n) :
    augmentedLeastSquaresMatrix A R β (Sum.inr r) j = Real.sqrt β * R r j := rfl

/-- Augmented right-hand side vector $\begin{bmatrix} \mathbf{d} \\ \mathbf{0} \end{bmatrix}
\in \mathbb{R}^{m \oplus p}$. -/
def augmentedLeastSquaresRhs (d : m → ℝ) : m ⊕ p → ℝ :=
  Sum.elim d 0

/-- Defining equation for `augmentedLeastSquaresRhs`. -/
theorem augmentedLeastSquaresRhs_def (d : m → ℝ) :
    (augmentedLeastSquaresRhs d : m ⊕ p → ℝ) = Sum.elim d 0 := rfl

@[simp, grind =]
theorem augmentedLeastSquaresRhs_apply_inl (d : m → ℝ) (r : m) :
    (augmentedLeastSquaresRhs d : m ⊕ p → ℝ) (Sum.inl r) = d r := rfl

@[simp, grind =]
theorem augmentedLeastSquaresRhs_apply_inr (d : m → ℝ) (r : p) :
    (augmentedLeastSquaresRhs d : m ⊕ p → ℝ) (Sum.inr r) = 0 := rfl

end AugmentedDefs

section AugmentedEquivalence

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- Exact objective equivalence between the augmented least-squares residual norm squared
$\left\| \begin{bmatrix} A \\ \sqrt{\beta} R \end{bmatrix} \boldsymbol{\lambda} -
\begin{bmatrix} \mathbf{d} \\ \mathbf{0} \end{bmatrix} \right\|_2^2$ and
`tikhonovObjective A d R β lam` for all `0 ≤ β`. -/
theorem augmentedLeastSquares_normSq_eq_tikhonovObjective (A : Matrix m n ℝ) (d : m → ℝ)
    (R : Matrix p n ℝ) {β : ℝ} (hβ : 0 ≤ β) (lam : n → ℝ) :
    ‖WithLp.toLp 2
      (augmentedLeastSquaresMatrix A R β *ᵥ lam - augmentedLeastSquaresRhs d)‖ ^ 2 =
      tikhonovObjective A d R β lam := by
  rw [EuclideanSpace.norm_sq_eq, tikhonovObjective_apply, Fintype.sum_sum_type]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  have hLeft :
      (∑ r : m, ((∑ j : n, augmentedLeastSquaresMatrix A R β (Sum.inl r) j * lam j) -
          (augmentedLeastSquaresRhs d : m ⊕ p → ℝ) (Sum.inl r)) ^ 2) =
        (A *ᵥ lam - d) ⬝ᵥ (A *ᵥ lam - d) := by
    simp only [augmentedLeastSquaresMatrix_apply_inl, augmentedLeastSquaresRhs_apply_inl,
      dotProduct, Pi.sub_apply, Matrix.mulVec, sq]
  have hRight :
      (∑ r : p, ((∑ j : n, augmentedLeastSquaresMatrix A R β (Sum.inr r) j * lam j) -
          (augmentedLeastSquaresRhs d : m ⊕ p → ℝ) (Sum.inr r)) ^ 2) =
        β * ((R *ᵥ lam) ⬝ᵥ (R *ᵥ lam)) := by
    simp only [augmentedLeastSquaresMatrix_apply_inr, augmentedLeastSquaresRhs_apply_inr,
      sub_zero, dotProduct, Matrix.mulVec]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt hβ, sq]
  rw [hLeft, hRight]
  simp only [dotProduct, Pi.sub_apply, Matrix.mulVec]

/-- Unique global minimizer of the augmented least-squares problem, coinciding with
`tikhonovEstimator A d R β`. -/
theorem existsUnique_isMin_augmentedLeastSquares {A : Matrix m n ℝ} (d : m → ℝ)
    {R : Matrix p n ℝ} {β : ℝ} (hβ : 0 ≤ β) (hPos : (tikhonovNormalMatrix A R β).PosDef) :
    ∃! lamStar : n → ℝ, ∀ lam : n → ℝ,
      ‖WithLp.toLp 2
        (augmentedLeastSquaresMatrix A R β *ᵥ lamStar - augmentedLeastSquaresRhs d)‖ ^ 2 ≤
      ‖WithLp.toLp 2
        (augmentedLeastSquaresMatrix A R β *ᵥ lam - augmentedLeastSquaresRhs d)‖ ^ 2 := by
  simpa only [augmentedLeastSquares_normSq_eq_tikhonovObjective A d R hβ] using
    existsUnique_isMin_tikhonovObjective d hPos

end AugmentedEquivalence

end AugmentedLeastSquares

end TikhonovGeneral

/-! ### Discrete Dirichlet Laplacian Cholesky Factor and Spatiotemporal Kronecker Operator -/

section SpatiotemporalLaplacian

/-- Positive-definite symmetric matrix wrapper for the 1D discrete Dirichlet Laplacian
`Matrix.poissonTridiag K'`. -/
def poissonPosDefMatrix (K' : ℕ) : TauCeti.PosDefMatrix K' :=
  ⟨⟨Matrix.poissonTridiag K',
      Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.isSymm_poissonTridiag K')⟩,
    Matrix.posDef_poissonTridiag K'⟩

/-- Upper-triangular Cholesky factor $C \in \mathbb{R}^{K' \times K'}$ of the 1D discrete
Dirichlet Laplacian tridiagonal matrix $L = \mathrm{poissonTridiag}\,K'$, satisfying
$C^\top C = L$. -/
def laplacianCholeskyUpper (K' : ℕ) : Matrix (Fin K') (Fin K') ℝ :=
  (TauCeti.cholesky (poissonPosDefMatrix K')).1ᵀ

/-- Defining equation for `laplacianCholeskyUpper`. -/
theorem laplacianCholeskyUpper_def (K' : ℕ) :
    laplacianCholeskyUpper K' = (TauCeti.cholesky (poissonPosDefMatrix K')).1ᵀ := rfl

/-- Lower-triangularity of the transpose $(C)^\top$ of `laplacianCholeskyUpper K'`. -/
theorem isLowerTriangular_laplacianCholeskyUpper_transpose (K' : ℕ) :
    (laplacianCholeskyUpper K')ᵀ.IsLowerTriangular := by
  rw [laplacianCholeskyUpper_def, Matrix.transpose_transpose]
  exact (TauCeti.cholesky (poissonPosDefMatrix K')).2.1

/-- Cholesky factorization identity $C^\top C = L$ for the 1D discrete Dirichlet Laplacian
`Matrix.poissonTridiag K'`. -/
theorem laplacianCholeskyUpper_transpose_mul_self (K' : ℕ) :
    (laplacianCholeskyUpper K')ᵀ * laplacianCholeskyUpper K' = Matrix.poissonTridiag K' := by
  rw [laplacianCholeskyUpper_def, Matrix.transpose_transpose]
  exact TauCeti.cholesky_mul_transpose (poissonPosDefMatrix K')

/-- Spatiotemporal Kronecker regularization operator $R = I_T \otimes C \in
\mathbb{R}^{(T \times K') \times (T \times K')}$ applying spatial second-difference smoothing
independently across each year epoch $s \in \mathrm{Fin}\,T$. -/
def spatiotemporalLaplacianPenalty (T K' : ℕ) :
    Matrix (Fin T × Fin K') (Fin T × Fin K') ℝ :=
  (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ laplacianCholeskyUpper K'

/-- Defining equation for `spatiotemporalLaplacianPenalty`. -/
theorem spatiotemporalLaplacianPenalty_def (T K' : ℕ) :
    spatiotemporalLaplacianPenalty T K' =
      (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ laplacianCholeskyUpper K' := rfl

/-- Kronecker Gram matrix identity $R^\top R = (I_T \otimes C)^\top (I_T \otimes C) =
I_T \otimes L$. -/
theorem spatiotemporalLaplacianPenalty_transpose_mul_self (T K' : ℕ) :
    (spatiotemporalLaplacianPenalty T K')ᵀ * spatiotemporalLaplacianPenalty T K' =
      (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Matrix.poissonTridiag K' := by
  rw [spatiotemporalLaplacianPenalty_def, ← Matrix.kroneckerMap_transpose,
    ← Matrix.mul_kronecker_mul, Matrix.transpose_one, Matrix.mul_one,
    laplacianCholeskyUpper_transpose_mul_self]

/-- Strict positive definiteness of $R^\top R = I_T \otimes L$ for all $T, K' \in \mathbb{N}$. -/
theorem posDef_spatiotemporalLaplacianPenalty_transpose_mul_self (T K' : ℕ) :
    ((spatiotemporalLaplacianPenalty T K')ᵀ * spatiotemporalLaplacianPenalty T K').PosDef := by
  rw [spatiotemporalLaplacianPenalty_transpose_mul_self]
  exact Matrix.PosDef.one_kronecker (Matrix.posDef_poissonTridiag K')

/-- Strict positive definiteness of the spatiotemporal Tikhonov normal matrix
$A^\top A + \beta R^\top R$ with $R = I_T \otimes C$ for any forward matrix $A$ and $\beta > 0$. -/
theorem posDef_spatiotemporalTikhonovNormalMatrix {m : Type*} [Fintype m] (T K' : ℕ)
    (A : Matrix m (Fin T × Fin K') ℝ) {β : ℝ} (hβ : 0 < β) :
    (tikhonovNormalMatrix A (spatiotemporalLaplacianPenalty T K') β).PosDef :=
  posDef_tikhonovNormalMatrix_of_posDef_transpose_mul_self A hβ
    (posDef_spatiotemporalLaplacianPenalty_transpose_mul_self T K')

/-- Unique solvability of the spatial-Laplacian Tikhonov-regularized back-calculation system
for any forward matrix $A \in \mathbb{R}^{m \times (T \times K')}$, mortality vector
$\mathbf{d} \in \mathbb{R}^m$, and regularization parameter $\beta > 0$. -/
theorem existsUnique_spatiotemporalTikhonov {m : Type*} [Fintype m] (T K' : ℕ)
    (A : Matrix m (Fin T × Fin K') ℝ) (d : m → ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃! lamStar : Fin T × Fin K' → ℝ, ∀ lam : Fin T × Fin K' → ℝ,
      tikhonovObjective A d (spatiotemporalLaplacianPenalty T K') β lamStar ≤
        tikhonovObjective A d (spatiotemporalLaplacianPenalty T K') β lam :=
  existsUnique_isMin_tikhonovObjective d (posDef_spatiotemporalTikhonovNormalMatrix T K' A hβ)

end SpatiotemporalLaplacian

end

end Papers.arxiv_2507_20179
