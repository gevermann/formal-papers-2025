module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malena Sabaté Landman, Yuji Nakatsukasa,
   "Randomized flexible Krylov methods for $\ell_p$ regularization", arXiv:2510.11237v1,
   https://arxiv.org/abs/2510.11237v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for Randomized Flexible Krylov Methods for $\ell_p$ Regularization

Core mathematical definitions and API for Malena Sabaté Landman and Yuji Nakatsukasa,
*Randomized flexible Krylov methods for $\ell_p$ regularization* (`arXiv:2510.11237`), covering
the $\ell_2$–$\ell_p$ regularized inverse problem, quadratic tangent majorants, unsmoothed and
smoothed iteratively reweighted norm (IRN) weights, Majorization–Minimization schemes,
regularization parameter criteria (discrepancy principle and generalized cross-validation),
leverage-score row sampling, and subspace embedding predicates.

## Main declarations

- `Papers.«arxiv-2510.11237».l2LpObjective`: $\ell_2$–$\ell_p$ objective
  $\|\mathbf{A}\mathbf{x} - \mathbf{b}\|_2^2 + \lambda \|\mathbf{\Psi}\mathbf{x}\|_p^p$.
- `Papers.«arxiv-2510.11237».unsmoothedWeights`: diagonal IRN weight matrix
  $\mathbf{W}^p(\mathbf{z}) = \mathrm{diag}(|z_i|^{(p-2)/2})$.
- `Papers.«arxiv-2510.11237».smoothWeights` and
  `Papers.«arxiv-2510.11237».smoothWeightsInv`: smoothed diagonal IRN weight matrix
  $\mathbf{W}^{p,\tau}(\mathbf{z}) = \mathrm{diag}((z_i^2 + \tau^2)^{(p-2)/4})$ and its inverse.
- `Papers.«arxiv-2510.11237».smoothedObjective` and
  `Papers.«arxiv-2510.11237».literalSmoothedObjective`: smoothed $\ell_2$–$\ell_p$ objective
  and the literal expression in equation (2.3) of `arXiv:2510.11237`.
- `Papers.«arxiv-2510.11237».quadraticMajorantConst` and
  `Papers.«arxiv-2510.11237».quadraticMajorant`: quadratic tangent majorant $Q_k^{p,\tau}$.
- `Papers.«arxiv-2510.11237».IsQuadraticMajorant` and
  `Papers.«arxiv-2510.11237».IsQuadraticTangentMajorant`: majorization and first-order tangency.
- `Papers.«arxiv-2510.11237».mmStep`, `Papers.«arxiv-2510.11237».mmIter`, and
  `Papers.«arxiv-2510.11237».mmVarLamIter`: Majorization–Minimization schemes (Algorithms 1–2).
- `Papers.«arxiv-2510.11237».SatisfiesDiscrepancyPrinciple`, `Papers.«arxiv-2510.11237».noiseLevel`,
  and `Papers.«arxiv-2510.11237».gcvFunctional`: regularization parameter selection functionals.
- `Papers.«arxiv-2510.11237».leverageSamplingMatrix` and
  `Papers.«arxiv-2510.11237».IsNormSubspaceEmbedding`: leverage-score row-sampling sketch and
  linear-norm subspace embedding bridge to `Matrix.IsSubspaceEmbedding`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2510.11237`), Section 1 (`eq:linear_pbm`, `eq:l2lp`).
- `main_arxiv.tex` (`arXiv:2510.11237`), Section 2 (`eq:smooth_weights`, `eq:majorant`,
  `eq:smoothed`, `alg:MM`, `eq:reweighted_std`).
- `main_arxiv.tex` (`arXiv:2510.11237`), Section 2.1 (`eq:rep_param_optim`, `eq:dp`,
  `noiselevel`, `G(λ)`, `alg:MM_reg_param`).
- `main_arxiv.tex` (`arXiv:2510.11237`), Section 3 (`eq:subspace_embedding`, leverage scores).
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2510_11237

/-! ### $\ell_2$–$\ell_p$ Objective and IRN Weight Matrices -/

section Objectives

variable {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype k]

/-- The $\ell_2$–$\ell_p$ Tikhonov regularization objective
`‖A x - b‖₂ ^ 2 + lam * ∑ i, |(Ψ x) i| ^ p` from equation (1.2) (`eq:l2lp`). -/
noncomputable def l2LpObjective (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) (lam p : ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ∑ i : k, |(Ψ.toEuclideanLin x).ofLp i| ^ p

/-- Definitional unfolding of `l2LpObjective`. -/
theorem l2LpObjective_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) (lam p : ℝ) (x : EuclideanSpace ℝ n) :
    l2LpObjective A b Ψ lam p x =
      ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ∑ i : k, |(Ψ.toEuclideanLin x).ofLp i| ^ p := by
  rfl

/-- Nonnegativity of `l2LpObjective` when `0 ≤ lam`. -/
theorem l2LpObjective_nonneg (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (p : ℝ) (x : EuclideanSpace ℝ n) :
    0 ≤ l2LpObjective A b Ψ lam p x := by
  rw [l2LpObjective_def]
  refine add_nonneg (sq_nonneg _) (mul_nonneg hlam (Finset.sum_nonneg fun i _ ↦ ?_))
  exact Real.rpow_nonneg (abs_nonneg _) p

end Objectives

section Weights

variable {k : Type*} [DecidableEq k]

/-- The unsmoothed diagonal IRN weight matrix
`W^p(z) = diag(|z_1|^{(p-2)/2}, ..., |z_k|^{(p-2)/2})` from Section 2. -/
noncomputable def unsmoothedWeights (p : ℝ) (z : EuclideanSpace ℝ k) : Matrix k k ℝ :=
  Matrix.diagonal fun i : k ↦ |z.ofLp i| ^ ((p - 2) / 2)

/-- Definitional unfolding of `unsmoothedWeights`. -/
theorem unsmoothedWeights_def (p : ℝ) (z : EuclideanSpace ℝ k) :
    unsmoothedWeights p z = Matrix.diagonal fun i : k ↦ |z.ofLp i| ^ ((p - 2) / 2) := by
  rfl

/-- Entrywise evaluation of `unsmoothedWeights`. -/
@[simp]
theorem unsmoothedWeights_apply (p : ℝ) (z : EuclideanSpace ℝ k) (i j : k) :
    unsmoothedWeights p z i j = if i = j then |z.ofLp i| ^ ((p - 2) / 2) else 0 := by
  rw [unsmoothedWeights_def, Matrix.diagonal_apply]

/-- The smoothed diagonal IRN weight matrix
`W^{p,τ}(z) = diag((z_1^2 + τ^2)^{(p-2)/4}, ..., (z_k^2 + τ^2)^{(p-2)/4})`
from equation (2.1) (`eq:smooth_weights`). -/
noncomputable def smoothWeights (p τ : ℝ) (z : EuclideanSpace ℝ k) : Matrix k k ℝ :=
  Matrix.diagonal fun i : k ↦ ((z.ofLp i) ^ 2 + τ ^ 2) ^ ((p - 2) / 4)

/-- Definitional unfolding of `smoothWeights`. -/
theorem smoothWeights_def (p τ : ℝ) (z : EuclideanSpace ℝ k) :
    smoothWeights p τ z = Matrix.diagonal fun i : k ↦ ((z.ofLp i) ^ 2 + τ ^ 2) ^ ((p - 2) / 4) := by
  rfl

/-- Entrywise evaluation of `smoothWeights`. -/
@[simp]
theorem smoothWeights_apply (p τ : ℝ) (z : EuclideanSpace ℝ k) (i j : k) :
    smoothWeights p τ z i j = if i = j then ((z.ofLp i) ^ 2 + τ ^ 2) ^ ((p - 2) / 4) else 0 := by
  rw [smoothWeights_def, Matrix.diagonal_apply]

/-- Transposing `smoothWeights` leaves it unchanged. -/
@[simp]
theorem smoothWeights_transpose (p τ : ℝ) (z : EuclideanSpace ℝ k) :
    (smoothWeights p τ z)ᵀ = smoothWeights p τ z := by
  rw [smoothWeights_def, Matrix.diagonal_transpose]

/-- Inverse of the smoothed diagonal IRN weight matrix, with diagonal entries
`((z_i)^2 + τ^2)^{(2-p)/4}`. -/
noncomputable def smoothWeightsInv (p τ : ℝ) (z : EuclideanSpace ℝ k) : Matrix k k ℝ :=
  Matrix.diagonal fun i : k ↦ ((z.ofLp i) ^ 2 + τ ^ 2) ^ ((2 - p) / 4)

/-- Definitional unfolding of `smoothWeightsInv`. -/
theorem smoothWeightsInv_def (p τ : ℝ) (z : EuclideanSpace ℝ k) :
    smoothWeightsInv p τ z =
      Matrix.diagonal fun i : k ↦ ((z.ofLp i) ^ 2 + τ ^ 2) ^ ((2 - p) / 4) := by
  rfl

/-- Entrywise evaluation of `smoothWeightsInv`. -/
@[simp]
theorem smoothWeightsInv_apply (p τ : ℝ) (z : EuclideanSpace ℝ k) (i j : k) :
    smoothWeightsInv p τ z i j =
      if i = j then ((z.ofLp i) ^ 2 + τ ^ 2) ^ ((2 - p) / 4) else 0 := by
  rw [smoothWeightsInv_def, Matrix.diagonal_apply]

/-- Transposing `smoothWeightsInv` leaves it unchanged. -/
@[simp]
theorem smoothWeightsInv_transpose (p τ : ℝ) (z : EuclideanSpace ℝ k) :
    (smoothWeightsInv p τ z)ᵀ = smoothWeightsInv p τ z := by
  rw [smoothWeightsInv_def, Matrix.diagonal_transpose]

/-- For `τ ≠ 0`, every diagonal entry of `smoothWeights p τ z` is strictly positive. -/
theorem smoothWeights_diag_pos (p : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (z : EuclideanSpace ℝ k) (i : k) :
    0 < smoothWeights p τ z i i := by
  rw [smoothWeights_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  refine Real.rpow_pos_of_pos ?_ _
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hτ)

end Weights

section WeightsLinear

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- For `τ ≠ 0`, `smoothWeights p τ z * smoothWeightsInv p τ z = 1`. -/
@[simp]
theorem smoothWeights_mul_smoothWeightsInv (p : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (z : EuclideanSpace ℝ k) :
    smoothWeights p τ z * smoothWeightsInv p τ z = 1 := by
  rw [smoothWeights_def, smoothWeightsInv_def, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    have hpos : 0 < (z.ofLp i) ^ 2 + τ ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hτ)
    rw [← Real.rpow_add hpos]
    have hexp : (p - 2) / 4 + (2 - p) / 4 = 0 := by ring
    rw [hexp, Real.rpow_zero]
  · rfl

/-- For `τ ≠ 0`, `smoothWeightsInv p τ z * smoothWeights p τ z = 1`. -/
@[simp]
theorem smoothWeightsInv_mul_smoothWeights (p : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (z : EuclideanSpace ℝ k) :
    smoothWeightsInv p τ z * smoothWeights p τ z = 1 := by
  rw [smoothWeights_def, smoothWeightsInv_def, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    have hpos : 0 < (z.ofLp i) ^ 2 + τ ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hτ)
    rw [← Real.rpow_add hpos]
    have hexp : (2 - p) / 4 + (p - 2) / 4 = 0 := by ring
    rw [hexp, Real.rpow_zero]
  · rfl

/-- For `τ ≠ 0`, `smoothWeights p τ z` is invertible (`IsUnit`). -/
theorem smoothWeights_isUnit (p : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (z : EuclideanSpace ℝ k) :
    IsUnit (smoothWeights p τ z) := by
  refine ⟨⟨smoothWeights p τ z, smoothWeightsInv p τ z,
    smoothWeights_mul_smoothWeightsInv p hτ z,
    smoothWeightsInv_mul_smoothWeights p hτ z⟩, rfl⟩

/-- When `τ ≠ 0`, `(smoothWeights p τ z)⁻¹ = smoothWeightsInv p τ z`. -/
@[simp]
theorem smoothWeights_inv_eq (p : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (z : EuclideanSpace ℝ k) :
    (smoothWeights p τ z)⁻¹ = smoothWeightsInv p τ z :=
  Matrix.inv_eq_right_inv (smoothWeights_mul_smoothWeightsInv p hτ z)

/-- The squared Euclidean norm of `smoothWeights p τ z₀` applied to `z` equals
`∑ i, ((z₀ i)^2 + τ^2)^{(p-2)/2} * (z i)^2`. -/
theorem norm_smoothWeights_toEuclideanLin_sq (p τ : ℝ) (z₀ z : EuclideanSpace ℝ k) :
    ‖(smoothWeights p τ z₀).toEuclideanLin z‖ ^ 2 =
      ∑ i : k, ((z₀.ofLp i) ^ 2 + τ ^ 2) ^ ((p - 2) / 2) * (z.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : ((smoothWeights p τ z₀).toEuclideanLin z).ofLp i =
      ((z₀.ofLp i) ^ 2 + τ ^ 2) ^ ((p - 2) / 4) * z.ofLp i := by
    change (smoothWeights p τ z₀ *ᵥ z.ofLp) i = _
    simp [Matrix.mulVec, dotProduct]
  rw [hcoord, Real.norm_eq_abs, sq_abs, mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hexp : (p - 2) / 4 * (2 : ℕ) = (p - 2) / 2 := by norm_num; ring
  rw [hexp]

end WeightsLinear

/-! ### Smoothed Objective and Quadratic Tangent Majorants -/

section Majorants

variable {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- The smoothed $\ell_2$–$\ell_p$ objective
`‖A x - b‖₂^2 + (2 * lam / p) * ∑ i, ((Ψ x)_i^2 + τ^2)^{p/2}`
for which `quadraticMajorant p τ A b Ψ lam x₀` is a genuine quadratic tangent majorant. -/
noncomputable def smoothedObjective (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) (lam : ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  ‖A.toEuclideanLin x - b‖ ^ 2 +
    (2 * lam / p) * ∑ i : k, (((Ψ.toEuclideanLin x).ofLp i) ^ 2 + τ ^ 2) ^ (p / 2)

omit [DecidableEq k] in
/-- Definitional unfolding of `smoothedObjective`. -/
theorem smoothedObjective_def (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) (lam : ℝ) (x : EuclideanSpace ℝ n) :
    smoothedObjective p τ A b Ψ lam x =
      ‖A.toEuclideanLin x - b‖ ^ 2 +
        (2 * lam / p) * ∑ i : k, (((Ψ.toEuclideanLin x).ofLp i) ^ 2 + τ ^ 2) ^ (p / 2) := by
  rfl

omit [DecidableEq k] in
/-- Nonnegativity of `smoothedObjective` for `0 < p` and `0 ≤ lam`. -/
theorem smoothedObjective_nonneg {p : ℝ} (hp : 0 < p) (τ : ℝ) (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (Ψ : Matrix k n ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : EuclideanSpace ℝ n) :
    0 ≤ smoothedObjective p τ A b Ψ lam x := by
  rw [smoothedObjective_def]
  refine add_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg (by linarith) hp.le) ?_)
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _

/-- The verbatim smoothed expression from equation (2.3) (`eq:smoothed`) of `arXiv:2510.11237`:
`‖A x - b‖₂^2 + lam * ‖W^{p,τ}(Ψ x) (Ψ x)‖₂^2`. -/
noncomputable def literalSmoothedObjective (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) (lam : ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  ‖A.toEuclideanLin x - b‖ ^ 2 +
    lam * ‖(smoothWeights p τ (Ψ.toEuclideanLin x)).toEuclideanLin (Ψ.toEuclideanLin x)‖ ^ 2

/-- Definitional unfolding of `literalSmoothedObjective`. -/
theorem literalSmoothedObjective_def (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) (lam : ℝ) (x : EuclideanSpace ℝ n) :
    literalSmoothedObjective p τ A b Ψ lam x =
      ‖A.toEuclideanLin x - b‖ ^ 2 +
        lam *
          ‖(smoothWeights p τ (Ψ.toEuclideanLin x)).toEuclideanLin (Ψ.toEuclideanLin x)‖ ^ 2 := by
  rfl

/-- Nonnegativity of `literalSmoothedObjective` for `0 ≤ lam`. -/
theorem literalSmoothedObjective_nonneg (p τ : ℝ) (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (Ψ : Matrix k n ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : EuclideanSpace ℝ n) :
    0 ≤ literalSmoothedObjective p τ A b Ψ lam x := by
  rw [literalSmoothedObjective_def]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hlam (sq_nonneg _))

/-- The additive tangent-matching constant `c_k^τ` in the quadratic majorant `Q_k^{p,τ}`
from equation (2.2) (`eq:majorant`), chosen so that `Q_k^{p,τ}(x₀) = smoothedObjective(x₀)`. -/
noncomputable def quadraticMajorantConst (p τ : ℝ) (Ψ : Matrix k n ℝ)
    (lam : ℝ) (x₀ : EuclideanSpace ℝ n) : ℝ :=
  (2 * lam / p) * ∑ i : k, (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) ^ (p / 2) -
    lam *
      ‖(smoothWeights p τ (Ψ.toEuclideanLin x₀)).toEuclideanLin (Ψ.toEuclideanLin x₀)‖ ^ 2

/-- Definitional unfolding of `quadraticMajorantConst`. -/
theorem quadraticMajorantConst_def (p τ : ℝ) (Ψ : Matrix k n ℝ)
    (lam : ℝ) (x₀ : EuclideanSpace ℝ n) :
    quadraticMajorantConst p τ Ψ lam x₀ =
      (2 * lam / p) * ∑ i : k, (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) ^ (p / 2) -
        lam *
          ‖(smoothWeights p τ (Ψ.toEuclideanLin x₀)).toEuclideanLin (Ψ.toEuclideanLin x₀)‖ ^ 2 := by
  rfl

/-- The quadratic tangent majorant `Q_k^{p,τ}(x)` at `x₀` from equation (2.2) (`eq:majorant`):
`‖A x - b‖₂^2 + lam * ‖W^{p,τ}(Ψ x₀) (Ψ x)‖₂^2 + c_k^τ`. -/
noncomputable def quadraticMajorant (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) (lam : ℝ) (x₀ x : EuclideanSpace ℝ n) : ℝ :=
  ‖A.toEuclideanLin x - b‖ ^ 2 +
    lam * ‖(smoothWeights p τ (Ψ.toEuclideanLin x₀)).toEuclideanLin (Ψ.toEuclideanLin x)‖ ^ 2 +
    quadraticMajorantConst p τ Ψ lam x₀

/-- Definitional unfolding of `quadraticMajorant`. -/
theorem quadraticMajorant_def (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) (lam : ℝ) (x₀ x : EuclideanSpace ℝ n) :
    quadraticMajorant p τ A b Ψ lam x₀ x =
      ‖A.toEuclideanLin x - b‖ ^ 2 +
        lam * ‖(smoothWeights p τ (Ψ.toEuclideanLin x₀)).toEuclideanLin (Ψ.toEuclideanLin x)‖ ^ 2 +
        quadraticMajorantConst p τ Ψ lam x₀ := by
  rfl

/-- Subtracting `c_k^τ` from `quadraticMajorant` leaves the unshifted quadratic objective
`‖A x - b‖₂^2 + lam * ‖W_k Ψ x‖₂^2`. -/
theorem quadraticMajorant_sub_const (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) (lam : ℝ) (x₀ x : EuclideanSpace ℝ n) :
    quadraticMajorant p τ A b Ψ lam x₀ x - quadraticMajorantConst p τ Ψ lam x₀ =
      ‖A.toEuclideanLin x - b‖ ^ 2 +
        lam *
          ‖(smoothWeights p τ (Ψ.toEuclideanLin x₀)).toEuclideanLin (Ψ.toEuclideanLin x)‖ ^ 2 := by
  rw [quadraticMajorant_def]
  ring

/-- Tangency at the expansion point: `Q_k^{p,τ}(x₀) = smoothedObjective(x₀)`. -/
@[simp]
theorem quadraticMajorant_self (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) (lam : ℝ) (x₀ : EuclideanSpace ℝ n) :
    quadraticMajorant p τ A b Ψ lam x₀ x₀ = smoothedObjective p τ A b Ψ lam x₀ := by
  rw [quadraticMajorant_def, quadraticMajorantConst_def, smoothedObjective_def]
  ring

/-- A function `Q : E → ℝ` is a *quadratic majorant* of `f : E → ℝ` at `x₀` if `f x ≤ Q x` for all
`x` and `Q x₀ = f x₀` (Section 2). -/
def IsQuadraticMajorant {E : Type*} (f Q : E → ℝ) (x₀ : E) : Prop :=
  (∀ x : E, f x ≤ Q x) ∧ Q x₀ = f x₀

/-- Definitional unfolding of `IsQuadraticMajorant`. -/
theorem isQuadraticMajorant_def {E : Type*} (f Q : E → ℝ) (x₀ : E) :
    IsQuadraticMajorant f Q x₀ ↔ (∀ x : E, f x ≤ Q x) ∧ Q x₀ = f x₀ :=
  Iff.rfl

/-- A function `Q : E → ℝ` is a *quadratic tangent majorant* of `f : E → ℝ` at `x₀` if it
majorizes `f`, agrees with `f` at `x₀`, and has matching Fréchet derivative at `x₀`
(Section 2, line 87). -/
def IsQuadraticTangentMajorant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f Q : E → ℝ) (x₀ : E) : Prop :=
  IsQuadraticMajorant f Q x₀ ∧ fderiv ℝ Q x₀ = fderiv ℝ f x₀

/-- Definitional unfolding of `IsQuadraticTangentMajorant`. -/
theorem isQuadraticTangentMajorant_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f Q : E → ℝ) (x₀ : E) :
    IsQuadraticTangentMajorant f Q x₀ ↔
      IsQuadraticMajorant f Q x₀ ∧ fderiv ℝ Q x₀ = fderiv ℝ f x₀ :=
  Iff.rfl

end Majorants

/-! ### Majorization–Minimization Schemes and Parameter Choice Criteria -/

section AlgorithmsAndCriteria

variable {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- One step of the Quadratic Majorization–Minimization scheme (Algorithm 1, `alg:MM`):
minimizes `quadraticMajorant p τ A b Ψ lam x₀` over `EuclideanSpace ℝ n`. -/
noncomputable def mmStep (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) (lam : ℝ) (x₀ : EuclideanSpace ℝ n) : EuclideanSpace ℝ n := by
  classical
  exact if h : ∃ xStar : EuclideanSpace ℝ n,
      ∀ x : EuclideanSpace ℝ n,
        quadraticMajorant p τ A b Ψ lam x₀ xStar ≤ quadraticMajorant p τ A b Ψ lam x₀ x then
    Classical.choose h
  else
    x₀

/-- Whenever `quadraticMajorant p τ A b Ψ lam x₀` admits a global minimizer,
`mmStep p τ A b Ψ lam x₀` attains its global minimum. -/
theorem mmStep_isMin_of_exists (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) (lam : ℝ) (x₀ : EuclideanSpace ℝ n)
    (hex : ∃ xStar : EuclideanSpace ℝ n,
      ∀ x : EuclideanSpace ℝ n,
        quadraticMajorant p τ A b Ψ lam x₀ xStar ≤ quadraticMajorant p τ A b Ψ lam x₀ x) :
    ∀ x : EuclideanSpace ℝ n,
      quadraticMajorant p τ A b Ψ lam x₀ (mmStep p τ A b Ψ lam x₀) ≤
        quadraticMajorant p τ A b Ψ lam x₀ x := by
  classical
  have hdef : mmStep p τ A b Ψ lam x₀ =
      if h : ∃ xStar : EuclideanSpace ℝ n,
          ∀ x : EuclideanSpace ℝ n,
            quadraticMajorant p τ A b Ψ lam x₀ xStar ≤ quadraticMajorant p τ A b Ψ lam x₀ x then
        Classical.choose h
      else
        x₀ := by
    rfl
  simp only [hdef, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- `kMax` iterations of Algorithm 1 (`alg:MM`) starting from `x₀`. -/
noncomputable def mmIter (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) (lam : ℝ) : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n
  | 0, x₀ => x₀
  | iter + 1, x₀ => mmStep p τ A b Ψ lam (mmIter p τ A b Ψ lam iter x₀)

/-- Zero iterations of `mmIter` returns `x₀`. -/
@[simp]
theorem mmIter_zero (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) (lam : ℝ) (x₀ : EuclideanSpace ℝ n) :
    mmIter p τ A b Ψ lam 0 x₀ = x₀ := by
  rfl

/-- Successor step of `mmIter`. -/
@[simp]
theorem mmIter_succ (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) (lam : ℝ) (iter : ℕ) (x₀ : EuclideanSpace ℝ n) :
    mmIter p τ A b Ψ lam (iter + 1) x₀ = mmStep p τ A b Ψ lam (mmIter p τ A b Ψ lam iter x₀) := by
  rfl

/-- `kMax` outer iterations of Algorithm 2 (`alg:MM_reg_param`) with a parameter-selection
schedule `lamSeq : ℕ → EuclideanSpace ℝ n → ℝ` producing the regularization parameter at each
outer step. -/
noncomputable def mmVarLamIter (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) (lamSeq : ℕ → EuclideanSpace ℝ n → ℝ) :
    ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ n
  | 0, x₀ => x₀
  | iter + 1, x₀ =>
      let prev := mmVarLamIter p τ A b Ψ lamSeq iter x₀
      mmStep p τ A b Ψ (lamSeq iter prev) prev

/-- Zero iterations of `mmVarLamIter` returns `x₀`. -/
@[simp]
theorem mmVarLamIter_zero (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) (lamSeq : ℕ → EuclideanSpace ℝ n → ℝ) (x₀ : EuclideanSpace ℝ n) :
    mmVarLamIter p τ A b Ψ lamSeq 0 x₀ = x₀ := by
  rfl

/-- Successor step of `mmVarLamIter`. -/
@[simp]
theorem mmVarLamIter_succ (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) (lamSeq : ℕ → EuclideanSpace ℝ n → ℝ) (iter : ℕ)
    (x₀ : EuclideanSpace ℝ n) :
    mmVarLamIter p τ A b Ψ lamSeq (iter + 1) x₀ =
      mmStep p τ A b Ψ (lamSeq iter (mmVarLamIter p τ A b Ψ lamSeq iter x₀))
        (mmVarLamIter p τ A b Ψ lamSeq iter x₀) := by
  rfl

/-- Morozov's discrepancy principle condition `‖A x_k(λ_k) - b‖₂ = τ_λ * ‖ε‖₂`
from equation (2.5) (`eq:dp`). -/
def SatisfiesDiscrepancyPrinciple (A : Matrix m n ℝ) (b eps : EuclideanSpace ℝ m)
    (tauLam : ℝ) (x : EuclideanSpace ℝ n) : Prop :=
  ‖A.toEuclideanLin x - b‖ = tauLam * ‖eps‖

/-- Definitional unfolding of `SatisfiesDiscrepancyPrinciple`. -/
@[simp, grind =]
theorem satisfiesDiscrepancyPrinciple_iff {A : Matrix m n ℝ} {b eps : EuclideanSpace ℝ m}
    {tauLam : ℝ} {x : EuclideanSpace ℝ n} :
    SatisfiesDiscrepancyPrinciple A b eps tauLam x ↔
      ‖A.toEuclideanLin x - b‖ = tauLam * ‖eps‖ :=
  Iff.rfl

/-- Relative noise level `nl = ‖ε‖₂ / ‖b - A x_true‖₂` from equation (2.6) (`noiselevel`). -/
noncomputable def noiseLevel (A : Matrix m n ℝ) (b eps : EuclideanSpace ℝ m)
    (xTrue : EuclideanSpace ℝ n) : ℝ :=
  ‖eps‖ / ‖b - A.toEuclideanLin xTrue‖

/-- Definitional unfolding of `noiseLevel`. -/
theorem noiseLevel_def (A : Matrix m n ℝ) (b eps : EuclideanSpace ℝ m)
    (xTrue : EuclideanSpace ℝ n) :
    noiseLevel A b eps xTrue = ‖eps‖ / ‖b - A.toEuclideanLin xTrue‖ := by
  rfl

/-- Generalized cross-validation (GCV) functional from Section 2.1:
`G(λ) = ‖A x_k(λ) - b‖₂ / tr(I_m - A_k A_k^†(λ))` where
`A_k^†(λ) = (A_k^T A_k + λ I_n)^{-1} A_k^T` (`Ak.tikhonovMatrix lam`). -/
noncomputable def gcvFunctional [DecidableEq m]
    (A : Matrix m n ℝ) (Ak : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (lam : ℝ) (xLam : EuclideanSpace ℝ n) : ℝ :=
  ‖A.toEuclideanLin xLam - b‖ /
    Matrix.trace ((1 : Matrix m m ℝ) - Ak * Ak.tikhonovMatrix lam)

/-- Definitional unfolding of `gcvFunctional`. -/
theorem gcvFunctional_def [DecidableEq m]
    (A : Matrix m n ℝ) (Ak : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (lam : ℝ) (xLam : EuclideanSpace ℝ n) :
    gcvFunctional A Ak b lam xLam =
      ‖A.toEuclideanLin xLam - b‖ /
        Matrix.trace ((1 : Matrix m m ℝ) - Ak * Ak.tikhonovMatrix lam) := by
  rfl

end AlgorithmsAndCriteria

/-! ### Sketching Matrices and Linear-Norm Subspace Embeddings -/

section Sketching

variable {s m : Type*} [Fintype s] [Fintype m]

/-- Weighted row-sampling (leverage-score sampling) matrix `S : Matrix s m ℝ` from Section 3:
row `i : s` selects row `ξ i : m` of the target matrix and rescales it by
`Real.sqrt ((∑ k, weights k) / (Fintype.card s * weights (ξ i)))`. -/
noncomputable def leverageSamplingMatrix [DecidableEq m]
    (weights : m → ℝ) (ξ : s → m) : Matrix s m ℝ :=
  fun i j ↦
    if j = ξ i then
      Real.sqrt ((∑ r : m, weights r) / ((Fintype.card s : ℝ) * weights j))
    else
      0

/-- Definitional unfolding of `leverageSamplingMatrix`. -/
theorem leverageSamplingMatrix_def [DecidableEq m]
    (weights : m → ℝ) (ξ : s → m) :
    leverageSamplingMatrix weights ξ = fun i j ↦
      if j = ξ i then
        Real.sqrt ((∑ r : m, weights r) / ((Fintype.card s : ℝ) * weights j))
      else
        0 := by
  rfl

/-- Entrywise evaluation of `leverageSamplingMatrix`. -/
@[simp]
theorem leverageSamplingMatrix_apply [DecidableEq m]
    (weights : m → ℝ) (ξ : s → m) (i : s) (j : m) :
    leverageSamplingMatrix weights ξ i j =
      if j = ξ i then
        Real.sqrt ((∑ r : m, weights r) / ((Fintype.card s : ℝ) * weights j))
      else
        0 := by
  rfl

/-- Linear-norm `ε`-subspace embedding property from equation (3.1) (`eq:subspace_embedding`):
`0 ≤ ε < 1` and `(1 - ε) * ‖x‖ ≤ ‖S x‖ ≤ (1 + ε) * ‖x‖` for every `x ∈ Y`. -/
def IsNormSubspaceEmbedding [DecidableEq m]
    (S : Matrix s m ℝ) (Y : Submodule ℝ (EuclideanSpace ℝ m)) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ε < 1 ∧ ∀ x ∈ Y,
    (1 - ε) * ‖x‖ ≤ ‖S.toEuclideanLin x‖ ∧ ‖S.toEuclideanLin x‖ ≤ (1 + ε) * ‖x‖

/-- Definitional unfolding of `IsNormSubspaceEmbedding`. -/
@[simp, grind =]
theorem isNormSubspaceEmbedding_iff [DecidableEq m]
    {S : Matrix s m ℝ} {Y : Submodule ℝ (EuclideanSpace ℝ m)} {ε : ℝ} :
    IsNormSubspaceEmbedding S Y ε ↔
      0 ≤ ε ∧ ε < 1 ∧ ∀ x ∈ Y,
        (1 - ε) * ‖x‖ ≤ ‖S.toEuclideanLin x‖ ∧ ‖S.toEuclideanLin x‖ ≤ (1 + ε) * ‖x‖ :=
  Iff.rfl

/-- Squaring a linear-norm `ε`-subspace embedding yields the squared-norm bounds
`(1 - ε)^2 * ‖x‖^2 ≤ ‖S x‖^2 ≤ (1 + ε)^2 * ‖x‖^2`. -/
theorem IsNormSubspaceEmbedding.sq_bounds [DecidableEq m]
    {S : Matrix s m ℝ} {Y : Submodule ℝ (EuclideanSpace ℝ m)} {ε : ℝ}
    (hS : IsNormSubspaceEmbedding S Y ε) {x : EuclideanSpace ℝ m} (hx : x ∈ Y) :
    (1 - ε) ^ 2 * ‖x‖ ^ 2 ≤ ‖S.toEuclideanLin x‖ ^ 2 ∧
      ‖S.toEuclideanLin x‖ ^ 2 ≤ (1 + ε) ^ 2 * ‖x‖ ^ 2 := by
  obtain ⟨h0, h1, hbound⟩ := hS
  obtain ⟨hlo, hhi⟩ := hbound x hx
  have h1sub : 0 ≤ 1 - ε := by linarith
  have h1add : 0 ≤ 1 + ε := by linarith
  constructor
  · calc
      (1 - ε) ^ 2 * ‖x‖ ^ 2 = ((1 - ε) * ‖x‖) ^ 2 := by ring
      _ ≤ ‖S.toEuclideanLin x‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg h1sub (norm_nonneg _)) hlo 2
  · calc
      ‖S.toEuclideanLin x‖ ^ 2 ≤ ((1 + ε) * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hhi 2
      _ = (1 + ε) ^ 2 * ‖x‖ ^ 2 := by ring

/-- Any squared-norm `ε`-subspace embedding (`Matrix.IsSubspaceEmbedding`) implies the linear-norm
`ε`-subspace embedding (`IsNormSubspaceEmbedding`) because `1 - ε ≤ √(1 - ε)` and
`√(1 + ε) ≤ 1 + ε` for `0 ≤ ε < 1`. -/
theorem isNormSubspaceEmbedding_of_isSubspaceEmbedding [DecidableEq m]
    {S : Matrix s m ℝ} {Y : Submodule ℝ (EuclideanSpace ℝ m)} {ε : ℝ}
    (hS : S.IsSubspaceEmbedding Y ε) :
    IsNormSubspaceEmbedding S Y ε := by
  refine ⟨hS.nonneg, hS.lt_one, fun x hx ↦ ?_⟩
  have h0 := hS.nonneg
  have h1 := hS.lt_one
  have h1sub : 0 ≤ 1 - ε := by linarith
  have h1add : 0 ≤ 1 + ε := by linarith
  have hsq1 : (1 - ε) ^ 2 ≤ 1 - ε := by nlinarith
  have hsq2 : 1 + ε ≤ (1 + ε) ^ 2 := by nlinarith
  have hloSqrt : 1 - ε ≤ Real.sqrt (1 - ε) := by
    calc
      1 - ε = Real.sqrt ((1 - ε) ^ 2) := (Real.sqrt_sq h1sub).symm
      _ ≤ Real.sqrt (1 - ε) := Real.sqrt_le_sqrt hsq1
  have hhiSqrt : Real.sqrt (1 + ε) ≤ 1 + ε := by
    calc
      Real.sqrt (1 + ε) ≤ Real.sqrt ((1 + ε) ^ 2) := Real.sqrt_le_sqrt hsq2
      _ = 1 + ε := Real.sqrt_sq h1add
  refine ⟨?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right hloSqrt (norm_nonneg _)) (hS.sqrt_mul_norm_le hx)
  · exact le_trans (hS.norm_le_sqrt_mul hx) (mul_le_mul_of_nonneg_right hhiSqrt (norm_nonneg _))

end Sketching

end Papers.arxiv_2510_11237
