module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Kuang, Alexis Montoison, Vishwas Rao,
   François Pacaud, Mihai Anitescu, "Recovering sparse DFT from missing signals via interior
   point method on GPU", arXiv:2502.04217 (v1), https://arxiv.org/abs/2502.04217v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2502_04217.KKTWellPosedness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Reduction and Diagonal-Block Preconditioning of the Interior-Point KKT System

This module formalizes the linear-algebraic reduction of the primal-dual interior-point Newton KKT
system and the structural analysis of its $2 \times 2$ block preconditioner for the slack LASSO
quadratic program (`arXiv:2502.04217v1`) under standard Lean axioms, over arbitrary finite
observation index types `obs`, primal dimension `n : ℕ`, matrix `Mperp : Matrix obs (Fin n) ℝ`,
and positive interior iterates `s₁ ν₁ s₂ ν₂ : Fin n → ℝ`.

## Main declarations

* `Papers.arxiv_2502_04217.sigmaDiag`, `Papers.arxiv_2502_04217.lambdaOneDiag`,
  `Papers.arxiv_2502_04217.lambdaTwoDiag`: positive definite diagonal scaling matrices
  $\Sigma_1 = S_1^{-1} V_1$, $\Sigma_2 = S_2^{-1} V_2$, $\Lambda_1 = \Sigma_1 + \Sigma_2$, and
  $\Lambda_2 = \Sigma_1 - \Sigma_2$, together with inversion and symmetry properties.
* `Papers.arxiv_2502_04217.augmentedKKTMatrix`, `Papers.arxiv_2502_04217.IsAugmentedKKTStep`,
  `Papers.arxiv_2502_04217.kktNewtonRHS`, `Papers.arxiv_2502_04217.intermediateKKTMatrix`,
  `Papers.arxiv_2502_04217.IsIntermediateKKTStep`, `Papers.arxiv_2502_04217.condensedKKTMatrix`,
  `Papers.arxiv_2502_04217.condensedRHSBeta`, `Papers.arxiv_2502_04217.condensedRHSC`:
  symmetric $6 \times 6$ augmented, $4 \times 4$ intermediate, and $2 \times 2$ condensed KKT
  block operators, Newton right-hand sides, and exact two-stage block elimination equivalences
  (`isAugmentedKKTStep_iff_isIntermediateKKTStep`, `isIntermediateKKTStep_iff_condensedKKT`,
  `isAugmentedKKTStep_iff_condensedKKT`).
* `Papers.arxiv_2502_04217.dotProduct_condensedKKTMatrix_mulVec`,
  `Papers.arxiv_2502_04217.posDef_condensedKKTMatrix`,
  `Papers.arxiv_2502_04217.existsUnique_augmentedKKTStep`,
  `Papers.arxiv_2502_04217.isUnit_augmentedKKTMatrix`: quadratic form decomposition, strict
  positive definiteness of the condensed KKT matrix $K$, and unique solvability and invertibility
  of the full $6 \times 6$ augmented KKT system.
* `Papers.arxiv_2502_04217.kktPreconditioner`, `Papers.arxiv_2502_04217.precondSchurB`,
  `Papers.arxiv_2502_04217.precondDiagD`,
  `Papers.arxiv_2502_04217.precondSchurB_posDef_and_precondDiagD_eq`,
  `Papers.arxiv_2502_04217.kktPreconditioner_inv_eq`,
  `Papers.arxiv_2502_04217.lambdaOne_mul_precondDiagD_inv_eq`,
  `Papers.arxiv_2502_04217.lambdaOne_mul_precondDiagD_inv_diag_mem_Ioo`,
  `Papers.arxiv_2502_04217.precondKKTMatrix`,
  `Papers.arxiv_2502_04217.precondKKT_eq_fromBlocks`: symmetric positive definite preconditioner
  $P$, diagonal matrices $B$ and $D$, closed-form block inverse $P^{-1}$, strict $(0, 1)$ diagonal
  bounds on $\Lambda_1 D^{-1}$, and exact lower block-triangular form of $P^{-1} K$.

## Source correspondence

* Section 3.4, Eqs. (3.27)–(3.28): `sigmaDiag`,
  `sigmaDiag_eq_inv_mul`, `posDef_sigmaDiag`, `augmentedKKTMatrix`, `IsAugmentedKKTStep`,
  `augmentedKKTMatrix_mulVec_iff`, `kktNewtonRHS`.
* Section 3.4, Eqs. (3.29)–(3.33):
  `lambdaOneDiag`, `lambdaTwoDiag`, `intermediateKKTMatrix`, `IsIntermediateKKTStep`,
  `isAugmentedKKTStep_iff_isIntermediateKKTStep`, `condensedKKTMatrix`, `condensedRHSBeta`,
  `condensedRHSC`, `isIntermediateKKTStep_iff_condensedKKT`, `isAugmentedKKTStep_iff_condensedKKT`,
  `posDef_condensedKKTMatrix`, `existsUnique_augmentedKKTStep`.
* Section 3.5, Eqs. (3.38)–(3.42) and Propositions 3.8, 3.9, 3.10: `kktPreconditioner`,
  `precondSchurB`, `precondDiagD`,
  `precondSchurB_eq_inv_mul_precondDiagD`, `precondSchurB_posDef_and_precondDiagD_eq`,
  `kktPreconditioner_inv_eq`, `lambdaOne_mul_precondDiagD_inv_eq`,
  `lambdaOne_mul_precondDiagD_inv_diag_mem_Ioo`, `precondKKTMatrix`, `precondKKT_eq_fromBlocks`.

## Formalization Notes

* In `arXiv:2502.04217v1`, Section 3.4 (p. 11, line 706, below Eq. (3.28)) writes the sixth
  right-hand-side block as $r_6 = z + \beta - s_2$, repeating $r_5$'s sign, whereas the sixth
  barrier KKT equation in Eq. (3.23) and the sixth row
  $\Delta\beta - \Delta z - \Delta s_2 = r_6$ of Eq. (3.27) correspond to the second slack equality
  residual $z - \beta - s_2$ (`kktNewtonRHS_primalEq_eq_zero_of_isSlackFeasible`, and sparse-DFT
  counterexample `errata_sec34_kktNewtonRHS_r6_counterexample` in `PreconditionedLimit.lean`);
  `kktNewtonRHS` uses the repaired residual $r_6 = z - \beta - s_2$, while all block-elimination
  theorems hold for arbitrary right-hand-side vectors $(r_1, r_2, r_3, r_4, r_5, r_6)$.
-/

public section

namespace Papers.arxiv_2502_04217

open scoped Matrix

/-! ### Part 1: Diagonal Scaling Matrices $\Sigma_1, \Sigma_2, \Lambda_1, \Lambda_2$ -/

private theorem inv_diagonal_of_ne_zero {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext i; exact mul_inv_cancel₀ (hd i)

private theorem isSymm_transpose_mul_self' {obs : Type*} [Fintype obs] {n : ℕ}
    (M : Matrix obs (Fin n) ℝ) : (Mᵀ * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Diagonal interior-point scaling matrix $\Sigma = \mathrm{diag}(\nu_i / s_i)$ associated with a
slack vector $s \in \mathbb{R}^n$ and bound multiplier vector $\nu \in \mathbb{R}^n$. -/
noncomputable def sigmaDiag {n : ℕ} (s ν : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ ν i / s i)

/-- Unfolding equation for `sigmaDiag`. -/
theorem sigmaDiag_def {n : ℕ} (s ν : Fin n → ℝ) :
    sigmaDiag s ν = Matrix.diagonal (fun i ↦ ν i / s i) := by rfl

/-- Diagonal entry of `sigmaDiag s ν` at index `i`. -/
@[simp, grind =]
theorem sigmaDiag_apply_same {n : ℕ} (s ν : Fin n → ℝ) (i : Fin n) :
    sigmaDiag s ν i i = ν i / s i := by simp [sigmaDiag]

/-- Off-diagonal entries of `sigmaDiag s ν` vanish. -/
theorem sigmaDiag_apply_of_ne {n : ℕ} (s ν : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    sigmaDiag s ν i j = 0 := by simp [sigmaDiag, Matrix.diagonal_apply_ne _ hij]

/-- Coordinatewise action of `sigmaDiag s ν` on a vector $v \in \mathbb{R}^n$. -/
@[simp, grind =]
theorem sigmaDiag_mulVec {n : ℕ} (s ν v : Fin n → ℝ) (i : Fin n) :
    (sigmaDiag s ν *ᵥ v) i = (ν i / s i) * v i := by simp [sigmaDiag, Matrix.mulVec_diagonal]

/-- Factorization $\mathrm{diag}(s)^{-1} \mathrm{diag}(\nu) = \Sigma$ for strictly positive $s$. -/
theorem sigmaDiag_eq_inv_mul {n : ℕ} {s ν : Fin n → ℝ} (hs : ∀ i, 0 < s i) :
    (Matrix.diagonal s)⁻¹ * Matrix.diagonal ν = sigmaDiag s ν := by
  rw [inv_diagonal_of_ne_zero (fun i ↦ (hs i).ne'), Matrix.diagonal_mul_diagonal, sigmaDiag_def]
  congr 1; ext i; rw [div_eq_inv_mul]

/-- The diagonal scaling matrix `sigmaDiag s ν` is symmetric. -/
theorem isSymm_sigmaDiag {n : ℕ} (s ν : Fin n → ℝ) : (sigmaDiag s ν).IsSymm :=
  Matrix.isSymm_diagonal _

/-- When $s > 0$ and $\nu > 0$ componentwise, `sigmaDiag s ν` is strictly positive definite. -/
theorem posDef_sigmaDiag {n : ℕ} {s ν : Fin n → ℝ}
    (hs : ∀ i, 0 < s i) (hν : ∀ i, 0 < ν i) : (sigmaDiag s ν).PosDef := by
  rw [sigmaDiag_def, Matrix.posDef_diagonal_iff]; exact fun i ↦ div_pos (hν i) (hs i)

/-- When $s > 0$ and $\nu > 0$ componentwise, `sigmaDiag s ν` is invertible. -/
theorem isUnit_sigmaDiag {n : ℕ} {s ν : Fin n → ℝ}
    (hs : ∀ i, 0 < s i) (hν : ∀ i, 0 < ν i) : IsUnit (sigmaDiag s ν) :=
  (posDef_sigmaDiag hs hν).isUnit

/-- Explicit diagonal inverse $(\Sigma)^{-1} = \mathrm{diag}(s_i / \nu_i)$ for $s, \nu > 0$. -/
theorem sigmaDiag_inv_eq {n : ℕ} {s ν : Fin n → ℝ}
    (hs : ∀ i, 0 < s i) (hν : ∀ i, 0 < ν i) :
    (sigmaDiag s ν)⁻¹ = Matrix.diagonal (fun i ↦ s i / ν i) := by
  rw [sigmaDiag_def, inv_diagonal_of_ne_zero (fun i ↦ div_ne_zero (hν i).ne' (hs i).ne')]
  congr 1; ext i; exact inv_div (ν i) (s i)

/-- Diagonal entry of `(sigmaDiag s ν)⁻¹` for $s, \nu > 0$. -/
theorem sigmaDiag_inv_apply_same {n : ℕ} {s ν : Fin n → ℝ}
    (hs : ∀ i, 0 < s i) (hν : ∀ i, 0 < ν i) (i : Fin n) :
    (sigmaDiag s ν)⁻¹ i i = s i / ν i := by
  rw [sigmaDiag_inv_eq hs hν, Matrix.diagonal_apply_eq]

/-- Coordinatewise action of `(sigmaDiag s ν)⁻¹` on a vector $v \in \mathbb{R}^n$ for
$s, \nu > 0$. -/
theorem sigmaDiag_inv_mulVec {n : ℕ} {s ν : Fin n → ℝ}
    (hs : ∀ i, 0 < s i) (hν : ∀ i, 0 < ν i) (v : Fin n → ℝ) (i : Fin n) :
    ((sigmaDiag s ν)⁻¹ *ᵥ v) i = (s i / ν i) * v i := by
  rw [sigmaDiag_inv_eq hs hν, Matrix.mulVec_diagonal]

/-- Right-inverse identity $\Sigma \Sigma^{-1} = I$ for $s, \nu > 0$. -/
theorem sigmaDiag_mul_inv {n : ℕ} {s ν : Fin n → ℝ}
    (hs : ∀ i, 0 < s i) (hν : ∀ i, 0 < ν i) :
    sigmaDiag s ν * (sigmaDiag s ν)⁻¹ = 1 := by
  rw [sigmaDiag_inv_eq hs hν, sigmaDiag_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext i
  have hs0 := (hs i).ne'; have hν0 := (hν i).ne'; field_simp

/-- Left-inverse identity $\Sigma^{-1} \Sigma = I$ for $s, \nu > 0$. -/
theorem inv_mul_sigmaDiag {n : ℕ} {s ν : Fin n → ℝ}
    (hs : ∀ i, 0 < s i) (hν : ∀ i, 0 < ν i) :
    (sigmaDiag s ν)⁻¹ * sigmaDiag s ν = 1 := by
  rw [sigmaDiag_inv_eq hs hν, sigmaDiag_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext i
  have hs0 := (hs i).ne'; have hν0 := (hν i).ne'; field_simp

/-- Action cancellation $\Sigma (\Sigma^{-1} v) = v$ for $s, \nu > 0$. -/
theorem sigmaDiag_mulVec_inv_mulVec {n : ℕ} {s ν : Fin n → ℝ}
    (hs : ∀ i, 0 < s i) (hν : ∀ i, 0 < ν i) (v : Fin n → ℝ) :
    sigmaDiag s ν *ᵥ ((sigmaDiag s ν)⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, sigmaDiag_mul_inv hs hν, Matrix.one_mulVec]

/-- Action cancellation $\Sigma^{-1} (\Sigma v) = v$ for $s, \nu > 0$. -/
theorem sigmaDiag_inv_mulVec_mulVec {n : ℕ} {s ν : Fin n → ℝ}
    (hs : ∀ i, 0 < s i) (hν : ∀ i, 0 < ν i) (v : Fin n → ℝ) :
    (sigmaDiag s ν)⁻¹ *ᵥ (sigmaDiag s ν *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, inv_mul_sigmaDiag hs hν, Matrix.one_mulVec]

/-- Sum diagonal scaling matrix $\Lambda_1 = \Sigma_1 + \Sigma_2$. -/
noncomputable def lambdaOneDiag {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  sigmaDiag s₁ ν₁ + sigmaDiag s₂ ν₂

/-- Unfolding equation for `lambdaOneDiag`. -/
theorem lambdaOneDiag_def {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    lambdaOneDiag s₁ ν₁ s₂ ν₂ = sigmaDiag s₁ ν₁ + sigmaDiag s₂ ν₂ := by rfl

/-- Explicit diagonal matrix representation of `lambdaOneDiag`. -/
theorem lambdaOneDiag_eq_diagonal {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    lambdaOneDiag s₁ ν₁ s₂ ν₂ = Matrix.diagonal (fun i ↦ ν₁ i / s₁ i + ν₂ i / s₂ i) := by
  rw [lambdaOneDiag_def, sigmaDiag_def, sigmaDiag_def, Matrix.diagonal_add]

/-- Diagonal entry of `lambdaOneDiag s₁ ν₁ s₂ ν₂` at index `i`. -/
@[simp, grind =]
theorem lambdaOneDiag_apply_same {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) (i : Fin n) :
    lambdaOneDiag s₁ ν₁ s₂ ν₂ i i = ν₁ i / s₁ i + ν₂ i / s₂ i := by
  rw [lambdaOneDiag_eq_diagonal, Matrix.diagonal_apply_eq]

/-- Off-diagonal entries of `lambdaOneDiag s₁ ν₁ s₂ ν₂` vanish. -/
theorem lambdaOneDiag_apply_of_ne {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    lambdaOneDiag s₁ ν₁ s₂ ν₂ i j = 0 := by
  rw [lambdaOneDiag_eq_diagonal, Matrix.diagonal_apply_ne _ hij]

/-- Coordinatewise action of `lambdaOneDiag s₁ ν₁ s₂ ν₂` on a vector $v \in \mathbb{R}^n$. -/
@[simp, grind =]
theorem lambdaOneDiag_mulVec {n : ℕ} (s₁ ν₁ s₂ ν₂ v : Fin n → ℝ) (i : Fin n) :
    (lambdaOneDiag s₁ ν₁ s₂ ν₂ *ᵥ v) i = (ν₁ i / s₁ i + ν₂ i / s₂ i) * v i := by
  rw [lambdaOneDiag_eq_diagonal, Matrix.mulVec_diagonal]

/-- Symmetry of `lambdaOneDiag`. -/
theorem isSymm_lambdaOneDiag {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    (lambdaOneDiag s₁ ν₁ s₂ ν₂).IsSymm := by
  rw [lambdaOneDiag_eq_diagonal]; exact Matrix.isSymm_diagonal _

/-- Strict positive definiteness of $\Lambda_1 = \Sigma_1 + \Sigma_2$ when $s_1, \nu_1, s_2, \nu_2$
are strictly positive. -/
theorem posDef_lambdaOneDiag {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    (lambdaOneDiag s₁ ν₁ s₂ ν₂).PosDef :=
  (posDef_sigmaDiag hs₁ hν₁).add (posDef_sigmaDiag hs₂ hν₂)

/-- Invertibility of `lambdaOneDiag` for $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem isUnit_lambdaOneDiag {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    IsUnit (lambdaOneDiag s₁ ν₁ s₂ ν₂) :=
  (posDef_lambdaOneDiag hs₁ hν₁ hs₂ hν₂).isUnit

/-- Difference diagonal scaling matrix $\Lambda_2 = \Sigma_1 - \Sigma_2$. -/
noncomputable def lambdaTwoDiag {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  sigmaDiag s₁ ν₁ - sigmaDiag s₂ ν₂

/-- Unfolding equation for `lambdaTwoDiag`. -/
theorem lambdaTwoDiag_def {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    lambdaTwoDiag s₁ ν₁ s₂ ν₂ = sigmaDiag s₁ ν₁ - sigmaDiag s₂ ν₂ := by rfl

/-- Explicit diagonal matrix representation of `lambdaTwoDiag`. -/
theorem lambdaTwoDiag_eq_diagonal {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    lambdaTwoDiag s₁ ν₁ s₂ ν₂ = Matrix.diagonal (fun i ↦ ν₁ i / s₁ i - ν₂ i / s₂ i) := by
  rw [lambdaTwoDiag_def, sigmaDiag_def, sigmaDiag_def, Matrix.diagonal_sub]

/-- Diagonal entry of `lambdaTwoDiag s₁ ν₁ s₂ ν₂` at index `i`. -/
@[simp, grind =]
theorem lambdaTwoDiag_apply_same {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) (i : Fin n) :
    lambdaTwoDiag s₁ ν₁ s₂ ν₂ i i = ν₁ i / s₁ i - ν₂ i / s₂ i := by
  rw [lambdaTwoDiag_eq_diagonal, Matrix.diagonal_apply_eq]

/-- Off-diagonal entries of `lambdaTwoDiag s₁ ν₁ s₂ ν₂` vanish. -/
theorem lambdaTwoDiag_apply_of_ne {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    lambdaTwoDiag s₁ ν₁ s₂ ν₂ i j = 0 := by
  rw [lambdaTwoDiag_eq_diagonal, Matrix.diagonal_apply_ne _ hij]

/-- Coordinatewise action of `lambdaTwoDiag s₁ ν₁ s₂ ν₂` on a vector $v \in \mathbb{R}^n$. -/
@[simp, grind =]
theorem lambdaTwoDiag_mulVec {n : ℕ} (s₁ ν₁ s₂ ν₂ v : Fin n → ℝ) (i : Fin n) :
    (lambdaTwoDiag s₁ ν₁ s₂ ν₂ *ᵥ v) i = (ν₁ i / s₁ i - ν₂ i / s₂ i) * v i := by
  rw [lambdaTwoDiag_eq_diagonal, Matrix.mulVec_diagonal]

/-- Symmetry of `lambdaTwoDiag`. -/
theorem isSymm_lambdaTwoDiag {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    (lambdaTwoDiag s₁ ν₁ s₂ ν₂).IsSymm := by
  rw [lambdaTwoDiag_eq_diagonal]; exact Matrix.isSymm_diagonal _

/-! ### Part 2: Augmented $6 \times 6$, Intermediate $4 \times 4$, and Condensed $2 \times 2$ KKT
Systems -/

/-- Packing six $n$-dimensional block vectors
$(\Delta\beta, \Delta z, \Delta s_1, \Delta s_2, \Delta y_1, \Delta y_2)$ into $\mathbb{R}^{6n}$
indexed by `(Fin n ⊕ Fin n) ⊕ ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n))`. -/
def packKKT6 {n : ℕ} (dβ dz ds₁ ds₂ dy₁ dy₂ : Fin n → ℝ) :
    (Fin n ⊕ Fin n) ⊕ ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) → ℝ :=
  Sum.elim (Sum.elim dβ dz) (Sum.elim (Sum.elim ds₁ ds₂) (Sum.elim dy₁ dy₂))

/-- Unfolding equation for `packKKT6`. -/
theorem packKKT6_def {n : ℕ} (dβ dz ds₁ ds₂ dy₁ dy₂ : Fin n → ℝ) :
    packKKT6 dβ dz ds₁ ds₂ dy₁ dy₂ =
      Sum.elim (Sum.elim dβ dz) (Sum.elim (Sum.elim ds₁ ds₂) (Sum.elim dy₁ dy₂)) := by rfl

/-- Full $6 \times 6$ block augmented KKT matrix
$\begin{bmatrix}
  M_\perp^\top M_\perp & 0 & 0 & 0 & -I & I \\
  0 & 0 & 0 & 0 & -I & -I \\
  0 & 0 & \Sigma_1 & 0 & -I & 0 \\
  0 & 0 & 0 & \Sigma_2 & 0 & -I \\
  -I & -I & -I & 0 & 0 & 0 \\
  I & -I & 0 & -I & 0 & 0
\end{bmatrix}$
on `(Fin n ⊕ Fin n) ⊕ ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n))`. -/
noncomputable def augmentedKKTMatrix {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    Matrix ((Fin n ⊕ Fin n) ⊕ ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)))
      ((Fin n ⊕ Fin n) ⊕ ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n))) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (Mperpᵀ * Mperp) 0 0 0)
    (Matrix.fromCols 0 (Matrix.fromBlocks (-1) 1 (-1) (-1)))
    (Matrix.fromRows 0 (Matrix.fromBlocks (-1) (-1) 1 (-1)))
    (Matrix.fromBlocks
      (Matrix.fromBlocks (sigmaDiag s₁ ν₁) 0 0 (sigmaDiag s₂ ν₂))
      (Matrix.fromBlocks (-1) 0 0 (-1))
      (Matrix.fromBlocks (-1) 0 0 (-1))
      0)

/-- Unfolding equation for `augmentedKKTMatrix`. -/
theorem augmentedKKTMatrix_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    augmentedKKTMatrix Mperp s₁ ν₁ s₂ ν₂ =
      Matrix.fromBlocks
        (Matrix.fromBlocks (Mperpᵀ * Mperp) 0 0 0)
        (Matrix.fromCols 0 (Matrix.fromBlocks (-1) 1 (-1) (-1)))
        (Matrix.fromRows 0 (Matrix.fromBlocks (-1) (-1) 1 (-1)))
        (Matrix.fromBlocks
          (Matrix.fromBlocks (sigmaDiag s₁ ν₁) 0 0 (sigmaDiag s₂ ν₂))
          (Matrix.fromBlocks (-1) 0 0 (-1))
          (Matrix.fromBlocks (-1) 0 0 (-1))
          0) := by rfl

/-- The $6 \times 6$ augmented KKT matrix `augmentedKKTMatrix` is symmetric. -/
theorem isSymm_augmentedKKTMatrix {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    (augmentedKKTMatrix Mperp s₁ ν₁ s₂ ν₂).IsSymm := by
  rw [augmentedKKTMatrix_def]
  refine Matrix.IsSymm.fromBlocks ?_ ?_ ?_
  · exact Matrix.IsSymm.fromBlocks (isSymm_transpose_mul_self' Mperp)
      Matrix.transpose_zero Matrix.isSymm_zero
  · rw [Matrix.transpose_fromCols, Matrix.transpose_zero, Matrix.fromBlocks_transpose]; simp
  · refine Matrix.IsSymm.fromBlocks ?_ ?_ Matrix.isSymm_zero
    · exact Matrix.IsSymm.fromBlocks (isSymm_sigmaDiag s₁ ν₁)
        Matrix.transpose_zero (isSymm_sigmaDiag s₂ ν₂)
    · rw [Matrix.fromBlocks_transpose]; simp

/-- Block-equation predicate for a step $(\Delta\beta, \Delta z, \Delta s_1, \Delta s_2,
\Delta y_1, \Delta y_2)$ solving the $6 \times 6$ augmented KKT linear system with right-hand side
$(r_1, r_2, r_3, r_4, r_5, r_6)$. -/
def IsAugmentedKKTStep {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ)
    (dβ dz ds₁ ds₂ dy₁ dy₂ r₁ r₂ r₃ r₄ r₅ r₆ : Fin n → ℝ) : Prop :=
  (Mperpᵀ * Mperp) *ᵥ dβ - dy₁ + dy₂ = r₁ ∧
  -dy₁ - dy₂ = r₂ ∧
  sigmaDiag s₁ ν₁ *ᵥ ds₁ - dy₁ = r₃ ∧
  sigmaDiag s₂ ν₂ *ᵥ ds₂ - dy₂ = r₄ ∧
  -dβ - dz - ds₁ = r₅ ∧
  dβ - dz - ds₂ = r₆

/-- Unfolding equation for `IsAugmentedKKTStep`. -/
theorem isAugmentedKKTStep_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ)
    (dβ dz ds₁ ds₂ dy₁ dy₂ r₁ r₂ r₃ r₄ r₅ r₆ : Fin n → ℝ) :
    IsAugmentedKKTStep Mperp s₁ ν₁ s₂ ν₂ dβ dz ds₁ ds₂ dy₁ dy₂ r₁ r₂ r₃ r₄ r₅ r₆ ↔
      (Mperpᵀ * Mperp) *ᵥ dβ - dy₁ + dy₂ = r₁ ∧
      -dy₁ - dy₂ = r₂ ∧
      sigmaDiag s₁ ν₁ *ᵥ ds₁ - dy₁ = r₃ ∧
      sigmaDiag s₂ ν₂ *ᵥ ds₂ - dy₂ = r₄ ∧
      -dβ - dz - ds₁ = r₅ ∧
      dβ - dz - ds₂ = r₆ := by rfl

/-- Action of `augmentedKKTMatrix` on `packKKT6 dβ dz ds₁ ds₂ dy₁ dy₂`. -/
theorem augmentedKKTMatrix_mulVec_packKKT6 {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ dβ dz ds₁ ds₂ dy₁ dy₂ : Fin n → ℝ) :
    augmentedKKTMatrix Mperp s₁ ν₁ s₂ ν₂ *ᵥ packKKT6 dβ dz ds₁ ds₂ dy₁ dy₂ =
      packKKT6 ((Mperpᵀ * Mperp) *ᵥ dβ - dy₁ + dy₂) (-dy₁ - dy₂)
        (sigmaDiag s₁ ν₁ *ᵥ ds₁ - dy₁) (sigmaDiag s₂ ν₂ *ᵥ ds₂ - dy₂)
        (-dβ - dz - ds₁) (dβ - dz - ds₂) := by
  ext (⟨i | i⟩ | (⟨i | i⟩ | ⟨i | i⟩)) <;>
    simp [augmentedKKTMatrix, packKKT6, Matrix.fromBlocks_mulVec,
      Matrix.fromRows_mulVec, Matrix.neg_mulVec] <;>
    ring

/-- Matrix-vector characterization of `IsAugmentedKKTStep`. -/
theorem augmentedKKTMatrix_mulVec_iff {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ)
    (dβ dz ds₁ ds₂ dy₁ dy₂ r₁ r₂ r₃ r₄ r₅ r₆ : Fin n → ℝ) :
    augmentedKKTMatrix Mperp s₁ ν₁ s₂ ν₂ *ᵥ packKKT6 dβ dz ds₁ ds₂ dy₁ dy₂ =
      packKKT6 r₁ r₂ r₃ r₄ r₅ r₆ ↔
      IsAugmentedKKTStep Mperp s₁ ν₁ s₂ ν₂ dβ dz ds₁ ds₂ dy₁ dy₂ r₁ r₂ r₃ r₄ r₅ r₆ := by
  rw [augmentedKKTMatrix_mulVec_packKKT6, isAugmentedKKTStep_def]
  refine ⟨fun h ↦ ⟨by ext i; exact congr_fun h (Sum.inl (Sum.inl i)),
    by ext i; exact congr_fun h (Sum.inl (Sum.inr i)),
    by ext i; exact congr_fun h (Sum.inr (Sum.inl (Sum.inl i))),
    by ext i; exact congr_fun h (Sum.inr (Sum.inl (Sum.inr i))),
    by ext i; exact congr_fun h (Sum.inr (Sum.inr (Sum.inl i))),
    by ext i; exact congr_fun h (Sum.inr (Sum.inr (Sum.inr i)))⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

/-- Newton residual right-hand side tuple $(r_1, r_2, r_3, r_4, r_5, r_6)$ for the primal-dual
interior-point KKT system, with $r_1 = M_\perp^\top (b - M_\perp \beta) - y_1 + y_2$,
$r_2 = \lambda e - y_1 - y_2$, $r_3 = y_1 - \nu_1$, $r_4 = y_2 - \nu_2$, $r_5 = z + \beta - s_1$,
and $r_6 = z - \beta - s_2$. -/
noncomputable def kktNewtonRHS {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) :=
  (Mperpᵀ *ᵥ (b - Mperp *ᵥ β) - y₁ + y₂, (fun _ ↦ lam) - y₁ - y₂,
   y₁ - ν₁, y₂ - ν₂, z + β - s₁, z - β - s₂)

/-- Unfolding equation for `kktNewtonRHS`. -/
@[simp, grind =]
theorem kktNewtonRHS_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) :
    kktNewtonRHS Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ =
      (Mperpᵀ *ᵥ (b - Mperp *ᵥ β) - y₁ + y₂, (fun _ ↦ lam) - y₁ - y₂,
       y₁ - ν₁, y₂ - ν₂, z + β - s₁, z - β - s₂) := by rfl

/-- At any primal slack-feasible point $(\beta, z, s_1, s_2)$, the fifth and sixth primal equality
residual blocks $r_5 = z + \beta - s_1$ and $r_6 = z - \beta - s_2$ of `kktNewtonRHS` vanish. -/
theorem kktNewtonRHS_primalEq_eq_zero_of_isSlackFeasible {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ)
    {β z s₁ s₂ : Fin n → ℝ} (hFeas : IsSlackFeasible β z s₁ s₂)
    (y₁ y₂ ν₁ ν₂ : Fin n → ℝ) :
    (kktNewtonRHS Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂).2.2.2.2.1 = 0 ∧
      (kktNewtonRHS Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂).2.2.2.2.2 = 0 := by
  rw [isSlackFeasible_def] at hFeas; exact ⟨hFeas.1, hFeas.2.1⟩

/-- Intermediate $4 \times 4$ KKT matrix
$\begin{bmatrix}
  M_\perp^\top M_\perp & 0 & -I & I \\
  0 & 0 & -I & -I \\
  -I & -I & -\Sigma_1^{-1} & 0 \\
  I & -I & 0 & -\Sigma_2^{-1}
\end{bmatrix}$
obtained after eliminating $(\Delta s_1, \Delta s_2)$, indexed by
`(Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)`. -/
noncomputable def intermediateKKTMatrix {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    Matrix ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (Mperpᵀ * Mperp) 0 0 0)
    (Matrix.fromBlocks (-1) 1 (-1) (-1))
    (Matrix.fromBlocks (-1) (-1) 1 (-1))
    (Matrix.fromBlocks (-(sigmaDiag s₁ ν₁)⁻¹) 0 0 (-(sigmaDiag s₂ ν₂)⁻¹))

/-- Unfolding equation for `intermediateKKTMatrix`. -/
theorem intermediateKKTMatrix_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    intermediateKKTMatrix Mperp s₁ ν₁ s₂ ν₂ =
      Matrix.fromBlocks
        (Matrix.fromBlocks (Mperpᵀ * Mperp) 0 0 0)
        (Matrix.fromBlocks (-1) 1 (-1) (-1))
        (Matrix.fromBlocks (-1) (-1) 1 (-1))
        (Matrix.fromBlocks (-(sigmaDiag s₁ ν₁)⁻¹) 0 0 (-(sigmaDiag s₂ ν₂)⁻¹)) := by rfl

/-- The $4 \times 4$ intermediate KKT matrix `intermediateKKTMatrix` is symmetric. -/
theorem isSymm_intermediateKKTMatrix {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    (intermediateKKTMatrix Mperp s₁ ν₁ s₂ ν₂).IsSymm := by
  have hInvSymm : ∀ s ν : Fin n → ℝ, (-(sigmaDiag s ν)⁻¹).IsSymm := fun s ν ↦ by
    rw [sigmaDiag_def, Matrix.inv_diagonal, Matrix.diagonal_neg]; exact Matrix.isSymm_diagonal _
  rw [intermediateKKTMatrix_def]
  refine Matrix.IsSymm.fromBlocks ?_ ?_ ?_
  · exact Matrix.IsSymm.fromBlocks (isSymm_transpose_mul_self' Mperp)
      Matrix.transpose_zero Matrix.isSymm_zero
  · rw [Matrix.fromBlocks_transpose]; simp
  · exact Matrix.IsSymm.fromBlocks (hInvSymm s₁ ν₁) Matrix.transpose_zero (hInvSymm s₂ ν₂)

/-- Block-equation predicate for $(\Delta\beta, \Delta z, \Delta y_1, \Delta y_2)$ solving the
$4 \times 4$ intermediate KKT linear system with reduced right-hand side
$(r_1, r_2, r_5 + \Sigma_1^{-1} r_3, r_6 + \Sigma_2^{-1} r_4)$. -/
def IsIntermediateKKTStep {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ)
    (dβ dz dy₁ dy₂ r₁ r₂ r₃ r₄ r₅ r₆ : Fin n → ℝ) : Prop :=
  (Mperpᵀ * Mperp) *ᵥ dβ - dy₁ + dy₂ = r₁ ∧
  -dy₁ - dy₂ = r₂ ∧
  -dβ - dz - (sigmaDiag s₁ ν₁)⁻¹ *ᵥ dy₁ = r₅ + (sigmaDiag s₁ ν₁)⁻¹ *ᵥ r₃ ∧
  dβ - dz - (sigmaDiag s₂ ν₂)⁻¹ *ᵥ dy₂ = r₆ + (sigmaDiag s₂ ν₂)⁻¹ *ᵥ r₄

/-- Unfolding equation for `IsIntermediateKKTStep`. -/
theorem isIntermediateKKTStep_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ)
    (dβ dz dy₁ dy₂ r₁ r₂ r₃ r₄ r₅ r₆ : Fin n → ℝ) :
    IsIntermediateKKTStep Mperp s₁ ν₁ s₂ ν₂ dβ dz dy₁ dy₂ r₁ r₂ r₃ r₄ r₅ r₆ ↔
      (Mperpᵀ * Mperp) *ᵥ dβ - dy₁ + dy₂ = r₁ ∧
      -dy₁ - dy₂ = r₂ ∧
      -dβ - dz - (sigmaDiag s₁ ν₁)⁻¹ *ᵥ dy₁ = r₅ + (sigmaDiag s₁ ν₁)⁻¹ *ᵥ r₃ ∧
      dβ - dz - (sigmaDiag s₂ ν₂)⁻¹ *ᵥ dy₂ = r₆ + (sigmaDiag s₂ ν₂)⁻¹ *ᵥ r₄ := by rfl

/-- Action of `intermediateKKTMatrix` on a $4$-block vector $(\Delta\beta, \Delta z, \Delta y_1,
\Delta y_2)$. -/
theorem intermediateKKTMatrix_mulVec {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ dβ dz dy₁ dy₂ : Fin n → ℝ) :
    intermediateKKTMatrix Mperp s₁ ν₁ s₂ ν₂ *ᵥ
        Sum.elim (Sum.elim dβ dz) (Sum.elim dy₁ dy₂) =
      Sum.elim
        (Sum.elim ((Mperpᵀ * Mperp) *ᵥ dβ - dy₁ + dy₂) (-dy₁ - dy₂))
        (Sum.elim (-dβ - dz - (sigmaDiag s₁ ν₁)⁻¹ *ᵥ dy₁)
          (dβ - dz - (sigmaDiag s₂ ν₂)⁻¹ *ᵥ dy₂)) := by
  ext (⟨i | i⟩ | ⟨i | i⟩) <;>
    simp [intermediateKKTMatrix, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec] <;>
    ring

/-- Matrix-vector characterization of `IsIntermediateKKTStep`. -/
theorem intermediateKKTMatrix_mulVec_iff {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ)
    (dβ dz dy₁ dy₂ r₁ r₂ r₃ r₄ r₅ r₆ : Fin n → ℝ) :
    intermediateKKTMatrix Mperp s₁ ν₁ s₂ ν₂ *ᵥ
        Sum.elim (Sum.elim dβ dz) (Sum.elim dy₁ dy₂) =
      Sum.elim (Sum.elim r₁ r₂)
        (Sum.elim (r₅ + (sigmaDiag s₁ ν₁)⁻¹ *ᵥ r₃) (r₆ + (sigmaDiag s₂ ν₂)⁻¹ *ᵥ r₄)) ↔
      IsIntermediateKKTStep Mperp s₁ ν₁ s₂ ν₂ dβ dz dy₁ dy₂ r₁ r₂ r₃ r₄ r₅ r₆ := by
  rw [intermediateKKTMatrix_mulVec, isIntermediateKKTStep_def]
  refine ⟨fun h ↦ ⟨by ext i; exact congr_fun h (Sum.inl (Sum.inl i)),
    by ext i; exact congr_fun h (Sum.inl (Sum.inr i)),
    by ext i; exact congr_fun h (Sum.inr (Sum.inl i)),
    by ext i; exact congr_fun h (Sum.inr (Sum.inr i))⟩, ?_⟩
  rintro ⟨h1, h2, h3, h4⟩; rw [h1, h2, h3, h4]

/-- First block-reduction equivalence: for strictly positive interior iterates $s_1, \nu_1, s_2,
\nu_2 > 0$, solving the $6 \times 6$ augmented KKT system is equivalent to solving the $4 \times 4$
intermediate KKT system together with recovering $\Delta s_1 = \Sigma_1^{-1}(r_3 + \Delta y_1)$ and
$\Delta s_2 = \Sigma_2^{-1}(r_4 + \Delta y_2)$. -/
theorem isAugmentedKKTStep_iff_isIntermediateKKTStep {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i)
    (dβ dz ds₁ ds₂ dy₁ dy₂ r₁ r₂ r₃ r₄ r₅ r₆ : Fin n → ℝ) :
    IsAugmentedKKTStep Mperp s₁ ν₁ s₂ ν₂ dβ dz ds₁ ds₂ dy₁ dy₂ r₁ r₂ r₃ r₄ r₅ r₆ ↔
      IsIntermediateKKTStep Mperp s₁ ν₁ s₂ ν₂ dβ dz dy₁ dy₂ r₁ r₂ r₃ r₄ r₅ r₆ ∧
        ds₁ = (sigmaDiag s₁ ν₁)⁻¹ *ᵥ (r₃ + dy₁) ∧
        ds₂ = (sigmaDiag s₂ ν₂)⁻¹ *ᵥ (r₄ + dy₂) := by
  rw [isAugmentedKKTStep_def, isIntermediateKKTStep_def]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hds₁ : ds₁ = (sigmaDiag s₁ ν₁)⁻¹ *ᵥ (r₃ + dy₁) := by
      have heq : sigmaDiag s₁ ν₁ *ᵥ ds₁ = r₃ + dy₁ := by
        ext i; have hi := congr_fun h3 i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith
      rw [← heq, sigmaDiag_inv_mulVec_mulVec hs₁ hν₁]
    have hds₂ : ds₂ = (sigmaDiag s₂ ν₂)⁻¹ *ᵥ (r₄ + dy₂) := by
      have heq : sigmaDiag s₂ ν₂ *ᵥ ds₂ = r₄ + dy₂ := by
        ext i; have hi := congr_fun h4 i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith
      rw [← heq, sigmaDiag_inv_mulVec_mulVec hs₂ hν₂]
    refine ⟨⟨h1, h2, ?_, ?_⟩, hds₁, hds₂⟩
    · ext i; have hi := congr_fun h5 i; rw [hds₁, Matrix.mulVec_add] at hi
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
    · ext i; have hi := congr_fun h6 i; rw [hds₂, Matrix.mulVec_add] at hi
      simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith
  · rintro ⟨⟨h1, h2, h34, h44⟩, rfl, rfl⟩
    refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
    · rw [sigmaDiag_mulVec_inv_mulVec hs₁ hν₁]; ext i; simp
    · rw [sigmaDiag_mulVec_inv_mulVec hs₂ hν₂]; ext i; simp
    · ext i; have hi := congr_fun h34 i; rw [Matrix.mulVec_add]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
    · ext i; have hi := congr_fun h44 i; rw [Matrix.mulVec_add]
      simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith

/-- Condensed $2 \times 2$ block KKT matrix
$K = \begin{bmatrix} M_\perp^\top M_\perp + \Lambda_1 & \Lambda_2 \\ \Lambda_2 & \Lambda_1
\end{bmatrix}$ on `Fin n ⊕ Fin n`. -/
noncomputable def condensedKKTMatrix {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Mperpᵀ * Mperp + lambdaOneDiag s₁ ν₁ s₂ ν₂) (lambdaTwoDiag s₁ ν₁ s₂ ν₂)
    (lambdaTwoDiag s₁ ν₁ s₂ ν₂) (lambdaOneDiag s₁ ν₁ s₂ ν₂)

/-- Unfolding equation for `condensedKKTMatrix`. -/
theorem condensedKKTMatrix_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂ =
      Matrix.fromBlocks (Mperpᵀ * Mperp + lambdaOneDiag s₁ ν₁ s₂ ν₂) (lambdaTwoDiag s₁ ν₁ s₂ ν₂)
        (lambdaTwoDiag s₁ ν₁ s₂ ν₂) (lambdaOneDiag s₁ ν₁ s₂ ν₂) := by rfl

/-- First block right-hand side $r_\beta := r_1 - \Sigma_1 (r_5 + \Sigma_1^{-1} r_3) +
\Sigma_2 (r_6 + \Sigma_2^{-1} r_4)$ of the condensed $2 \times 2$ KKT system. -/
noncomputable def condensedRHSBeta {n : ℕ} (s₁ ν₁ s₂ ν₂ r₁ r₃ r₄ r₅ r₆ : Fin n → ℝ) :
    Fin n → ℝ :=
  r₁ - sigmaDiag s₁ ν₁ *ᵥ (r₅ + (sigmaDiag s₁ ν₁)⁻¹ *ᵥ r₃) +
    sigmaDiag s₂ ν₂ *ᵥ (r₆ + (sigmaDiag s₂ ν₂)⁻¹ *ᵥ r₄)

/-- Unfolding equation for `condensedRHSBeta`. -/
theorem condensedRHSBeta_def {n : ℕ} (s₁ ν₁ s₂ ν₂ r₁ r₃ r₄ r₅ r₆ : Fin n → ℝ) :
    condensedRHSBeta s₁ ν₁ s₂ ν₂ r₁ r₃ r₄ r₅ r₆ =
      r₁ - sigmaDiag s₁ ν₁ *ᵥ (r₅ + (sigmaDiag s₁ ν₁)⁻¹ *ᵥ r₃) +
        sigmaDiag s₂ ν₂ *ᵥ (r₆ + (sigmaDiag s₂ ν₂)⁻¹ *ᵥ r₄) := by rfl

/-- Expanded inverse-free formula $r_\beta = r_1 - r_3 + r_4 - \Sigma_1 r_5 + \Sigma_2 r_6$ when
$s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem condensedRHSBeta_eq {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i)
    (r₁ r₃ r₄ r₅ r₆ : Fin n → ℝ) :
    condensedRHSBeta s₁ ν₁ s₂ ν₂ r₁ r₃ r₄ r₅ r₆ =
      r₁ - r₃ + r₄ - sigmaDiag s₁ ν₁ *ᵥ r₅ + sigmaDiag s₂ ν₂ *ᵥ r₆ := by
  rw [condensedRHSBeta_def, Matrix.mulVec_add, Matrix.mulVec_add,
    sigmaDiag_mulVec_inv_mulVec hs₁ hν₁, sigmaDiag_mulVec_inv_mulVec hs₂ hν₂]
  ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- Second block right-hand side $r_c := r_2 - \Sigma_1 (r_5 + \Sigma_1^{-1} r_3) -
\Sigma_2 (r_6 + \Sigma_2^{-1} r_4)$ of the condensed $2 \times 2$ KKT system. -/
noncomputable def condensedRHSC {n : ℕ} (s₁ ν₁ s₂ ν₂ r₂ r₃ r₄ r₅ r₆ : Fin n → ℝ) :
    Fin n → ℝ :=
  r₂ - sigmaDiag s₁ ν₁ *ᵥ (r₅ + (sigmaDiag s₁ ν₁)⁻¹ *ᵥ r₃) -
    sigmaDiag s₂ ν₂ *ᵥ (r₆ + (sigmaDiag s₂ ν₂)⁻¹ *ᵥ r₄)

/-- Unfolding equation for `condensedRHSC`. -/
theorem condensedRHSC_def {n : ℕ} (s₁ ν₁ s₂ ν₂ r₂ r₃ r₄ r₅ r₆ : Fin n → ℝ) :
    condensedRHSC s₁ ν₁ s₂ ν₂ r₂ r₃ r₄ r₅ r₆ =
      r₂ - sigmaDiag s₁ ν₁ *ᵥ (r₅ + (sigmaDiag s₁ ν₁)⁻¹ *ᵥ r₃) -
        sigmaDiag s₂ ν₂ *ᵥ (r₆ + (sigmaDiag s₂ ν₂)⁻¹ *ᵥ r₄) := by rfl

/-- Expanded inverse-free formula $r_c = r_2 - r_3 - r_4 - \Sigma_1 r_5 - \Sigma_2 r_6$ when
$s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem condensedRHSC_eq {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i)
    (r₂ r₃ r₄ r₅ r₆ : Fin n → ℝ) :
    condensedRHSC s₁ ν₁ s₂ ν₂ r₂ r₃ r₄ r₅ r₆ =
      r₂ - r₃ - r₄ - sigmaDiag s₁ ν₁ *ᵥ r₅ - sigmaDiag s₂ ν₂ *ᵥ r₆ := by
  rw [condensedRHSC_def, Matrix.mulVec_add, Matrix.mulVec_add,
    sigmaDiag_mulVec_inv_mulVec hs₁ hν₁, sigmaDiag_mulVec_inv_mulVec hs₂ hν₂]
  ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- Action of `condensedKKTMatrix` on `Sum.elim dβ dz`. -/
theorem condensedKKTMatrix_mulVec {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ dβ dz : Fin n → ℝ) :
    condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂ *ᵥ Sum.elim dβ dz =
      Sum.elim
        ((Mperpᵀ * Mperp + lambdaOneDiag s₁ ν₁ s₂ ν₂) *ᵥ dβ + lambdaTwoDiag s₁ ν₁ s₂ ν₂ *ᵥ dz)
        (lambdaTwoDiag s₁ ν₁ s₂ ν₂ *ᵥ dβ + lambdaOneDiag s₁ ν₁ s₂ ν₂ *ᵥ dz) := by
  ext (i | i) <;> simp [condensedKKTMatrix, Matrix.fromBlocks_mulVec]

/-- Block-equation characterization of `condensedKKTMatrix *ᵥ Sum.elim dβ dz = Sum.elim rβ rc`. -/
theorem condensedKKTMatrix_mulVec_iff {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ dβ dz rβ rc : Fin n → ℝ) :
    condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂ *ᵥ Sum.elim dβ dz = Sum.elim rβ rc ↔
      (Mperpᵀ * Mperp + lambdaOneDiag s₁ ν₁ s₂ ν₂) *ᵥ dβ +
        lambdaTwoDiag s₁ ν₁ s₂ ν₂ *ᵥ dz = rβ ∧
      lambdaTwoDiag s₁ ν₁ s₂ ν₂ *ᵥ dβ + lambdaOneDiag s₁ ν₁ s₂ ν₂ *ᵥ dz = rc := by
  rw [condensedKKTMatrix_mulVec]
  refine ⟨fun h ↦ ⟨by ext i; exact congr_fun h (Sum.inl i),
    by ext i; exact congr_fun h (Sum.inr i)⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; rfl

/-- Second block-reduction equivalence: for strictly positive interior iterates $s_1, \nu_1, s_2,
\nu_2 > 0$, solving the $4 \times 4$ intermediate KKT system is equivalent to solving the
$2 \times 2$ condensed KKT system $K (\Delta\beta, \Delta z) = (r_\beta, r_c)$ together with
$\Delta y_1 = \Sigma_1(-\Delta\beta - \Delta z - r_5 - \Sigma_1^{-1} r_3)$ and
$\Delta y_2 = \Sigma_2(\Delta\beta - \Delta z - r_6 - \Sigma_2^{-1} r_4)$. -/
theorem isIntermediateKKTStep_iff_condensedKKT {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i)
    (dβ dz dy₁ dy₂ r₁ r₂ r₃ r₄ r₅ r₆ : Fin n → ℝ) :
    IsIntermediateKKTStep Mperp s₁ ν₁ s₂ ν₂ dβ dz dy₁ dy₂ r₁ r₂ r₃ r₄ r₅ r₆ ↔
      condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂ *ᵥ Sum.elim dβ dz =
        Sum.elim (condensedRHSBeta s₁ ν₁ s₂ ν₂ r₁ r₃ r₄ r₅ r₆)
          (condensedRHSC s₁ ν₁ s₂ ν₂ r₂ r₃ r₄ r₅ r₆) ∧
      dy₁ = sigmaDiag s₁ ν₁ *ᵥ (-dβ - dz - r₅ - (sigmaDiag s₁ ν₁)⁻¹ *ᵥ r₃) ∧
      dy₂ = sigmaDiag s₂ ν₂ *ᵥ (dβ - dz - r₆ - (sigmaDiag s₂ ν₂)⁻¹ *ᵥ r₄) := by
  rw [isIntermediateKKTStep_def, condensedKKTMatrix_mulVec_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hdy₁ : dy₁ = sigmaDiag s₁ ν₁ *ᵥ (-dβ - dz - r₅ - (sigmaDiag s₁ ν₁)⁻¹ *ᵥ r₃) := by
      have heq : (sigmaDiag s₁ ν₁)⁻¹ *ᵥ dy₁ = -dβ - dz - r₅ - (sigmaDiag s₁ ν₁)⁻¹ *ᵥ r₃ := by
        ext i; have hi := congr_fun h3 i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
      rw [← heq, sigmaDiag_mulVec_inv_mulVec hs₁ hν₁]
    have hdy₂ : dy₂ = sigmaDiag s₂ ν₂ *ᵥ (dβ - dz - r₆ - (sigmaDiag s₂ ν₂)⁻¹ *ᵥ r₄) := by
      have heq : (sigmaDiag s₂ ν₂)⁻¹ *ᵥ dy₂ = dβ - dz - r₆ - (sigmaDiag s₂ ν₂)⁻¹ *ᵥ r₄ := by
        ext i; have hi := congr_fun h4 i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith
      rw [← heq, sigmaDiag_mulVec_inv_mulVec hs₂ hν₂]
    refine ⟨⟨?_, ?_⟩, hdy₁, hdy₂⟩
    · ext i; have hi := congr_fun h1 i; rw [hdy₁, hdy₂] at hi
      rw [condensedRHSBeta_def, Matrix.add_mulVec]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, lambdaOneDiag_mulVec,
        lambdaTwoDiag_mulVec, sigmaDiag_mulVec] at hi ⊢
      linarith
    · ext i; have hi := congr_fun h2 i; rw [hdy₁, hdy₂] at hi; rw [condensedRHSC_def]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, lambdaOneDiag_mulVec,
        lambdaTwoDiag_mulVec, sigmaDiag_mulVec] at hi ⊢
      linarith
  · rintro ⟨⟨hc1, hc2⟩, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i; have hi := congr_fun hc1 i; rw [condensedRHSBeta_def, Matrix.add_mulVec] at hi
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, lambdaOneDiag_mulVec,
        lambdaTwoDiag_mulVec, sigmaDiag_mulVec] at hi ⊢
      linarith
    · ext i; have hi := congr_fun hc2 i; rw [condensedRHSC_def] at hi
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, lambdaOneDiag_mulVec,
        lambdaTwoDiag_mulVec, sigmaDiag_mulVec] at hi ⊢
      linarith
    · rw [sigmaDiag_inv_mulVec_mulVec hs₁ hν₁]
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring
    · rw [sigmaDiag_inv_mulVec_mulVec hs₂ hν₂]
      ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring

/-- Full augmented-to-condensed equivalence: for $s_1, \nu_1, s_2, \nu_2 > 0$, solving the
$6 \times 6$ augmented KKT system is equivalent to solving the $2 \times 2$ condensed KKT system
together with explicit back-substitution formulas for $(\Delta y_1, \Delta y_2, \Delta s_1,
\Delta s_2)$. -/
theorem isAugmentedKKTStep_iff_condensedKKT {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i)
    (dβ dz ds₁ ds₂ dy₁ dy₂ r₁ r₂ r₃ r₄ r₅ r₆ : Fin n → ℝ) :
    IsAugmentedKKTStep Mperp s₁ ν₁ s₂ ν₂ dβ dz ds₁ ds₂ dy₁ dy₂ r₁ r₂ r₃ r₄ r₅ r₆ ↔
      condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂ *ᵥ Sum.elim dβ dz =
        Sum.elim (condensedRHSBeta s₁ ν₁ s₂ ν₂ r₁ r₃ r₄ r₅ r₆)
          (condensedRHSC s₁ ν₁ s₂ ν₂ r₂ r₃ r₄ r₅ r₆) ∧
      dy₁ = sigmaDiag s₁ ν₁ *ᵥ (-dβ - dz - r₅ - (sigmaDiag s₁ ν₁)⁻¹ *ᵥ r₃) ∧
      dy₂ = sigmaDiag s₂ ν₂ *ᵥ (dβ - dz - r₆ - (sigmaDiag s₂ ν₂)⁻¹ *ᵥ r₄) ∧
      ds₁ = (sigmaDiag s₁ ν₁)⁻¹ *ᵥ (r₃ + dy₁) ∧
      ds₂ = (sigmaDiag s₂ ν₂)⁻¹ *ᵥ (r₄ + dy₂) := by
  rw [isAugmentedKKTStep_iff_isIntermediateKKTStep Mperp hs₁ hν₁ hs₂ hν₂,
    isIntermediateKKTStep_iff_condensedKKT Mperp hs₁ hν₁ hs₂ hν₂]
  tauto

/-- Direct slack-step variant of `isAugmentedKKTStep_iff_condensedKKT` expressing $\Delta s_1 =
-\Delta\beta - \Delta z - r_5$ and $\Delta s_2 = \Delta\beta - \Delta z - r_6$ directly in terms of
$(\Delta\beta, \Delta z)$. -/
theorem isAugmentedKKTStep_iff_condensedKKT_direct {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i)
    (dβ dz ds₁ ds₂ dy₁ dy₂ r₁ r₂ r₃ r₄ r₅ r₆ : Fin n → ℝ) :
    IsAugmentedKKTStep Mperp s₁ ν₁ s₂ ν₂ dβ dz ds₁ ds₂ dy₁ dy₂ r₁ r₂ r₃ r₄ r₅ r₆ ↔
      condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂ *ᵥ Sum.elim dβ dz =
        Sum.elim (condensedRHSBeta s₁ ν₁ s₂ ν₂ r₁ r₃ r₄ r₅ r₆)
          (condensedRHSC s₁ ν₁ s₂ ν₂ r₂ r₃ r₄ r₅ r₆) ∧
      dy₁ = sigmaDiag s₁ ν₁ *ᵥ (-dβ - dz - r₅ - (sigmaDiag s₁ ν₁)⁻¹ *ᵥ r₃) ∧
      dy₂ = sigmaDiag s₂ ν₂ *ᵥ (dβ - dz - r₆ - (sigmaDiag s₂ ν₂)⁻¹ *ᵥ r₄) ∧
      ds₁ = -dβ - dz - r₅ ∧
      ds₂ = dβ - dz - r₆ := by
  rw [isAugmentedKKTStep_iff_condensedKKT Mperp hs₁ hν₁ hs₂ hν₂]
  refine and_congr_right fun _ ↦ and_congr_right fun hdy₁ ↦ and_congr_right fun hdy₂ ↦ ?_
  have h1 : (sigmaDiag s₁ ν₁)⁻¹ *ᵥ (r₃ + dy₁) = -dβ - dz - r₅ := by
    rw [hdy₁, Matrix.mulVec_add, sigmaDiag_inv_mulVec_mulVec hs₁ hν₁]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  have h2 : (sigmaDiag s₂ ν₂)⁻¹ *ᵥ (r₄ + dy₂) = dβ - dz - r₆ := by
    rw [hdy₂, Matrix.mulVec_add, sigmaDiag_inv_mulVec_mulVec hs₂ hν₂]
    ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [h1, h2]

/-- Exact sum-of-squares quadratic form decomposition of `condensedKKTMatrix`:
$(d_\beta, d_z)^\top K (d_\beta, d_z) = \|M_\perp d_\beta\|_2^2 +
(d_\beta + d_z)^\top \Sigma_1 (d_\beta + d_z) + (d_\beta - d_z)^\top \Sigma_2 (d_\beta - d_z)$. -/
theorem dotProduct_condensedKKTMatrix_mulVec {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ dβ dz : Fin n → ℝ) :
    (Sum.elim dβ dz) ⬝ᵥ (condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂ *ᵥ Sum.elim dβ dz) =
      (∑ r, ((Mperp *ᵥ dβ) r) ^ 2) +
        (dβ + dz) ⬝ᵥ (sigmaDiag s₁ ν₁ *ᵥ (dβ + dz)) +
        (dβ - dz) ⬝ᵥ (sigmaDiag s₂ ν₂ *ᵥ (dβ - dz)) := by
  rw [condensedKKTMatrix_mulVec, Matrix.dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.add_mulVec, dotProduct_add,
    ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec_self]
  have hdiag :
      dβ ⬝ᵥ (lambdaOneDiag s₁ ν₁ s₂ ν₂ *ᵥ dβ) + dβ ⬝ᵥ (lambdaTwoDiag s₁ ν₁ s₂ ν₂ *ᵥ dz) +
        (dz ⬝ᵥ (lambdaTwoDiag s₁ ν₁ s₂ ν₂ *ᵥ dβ) + dz ⬝ᵥ (lambdaOneDiag s₁ ν₁ s₂ ν₂ *ᵥ dz)) =
      (dβ + dz) ⬝ᵥ (sigmaDiag s₁ ν₁ *ᵥ (dβ + dz)) +
        (dβ - dz) ⬝ᵥ (sigmaDiag s₂ ν₂ *ᵥ (dβ - dz)) := by
    simp only [dotProduct, lambdaOneDiag_mulVec, lambdaTwoDiag_mulVec, sigmaDiag_mulVec,
      Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Symmetry of the condensed $2 \times 2$ KKT matrix `condensedKKTMatrix`. -/
theorem isSymm_condensedKKTMatrix {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    (condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂).IsSymm := by
  rw [condensedKKTMatrix_def]
  exact Matrix.IsSymm.fromBlocks
    ((isSymm_transpose_mul_self' Mperp).add (isSymm_lambdaOneDiag s₁ ν₁ s₂ ν₂))
    (isSymm_lambdaTwoDiag s₁ ν₁ s₂ ν₂) (isSymm_lambdaOneDiag s₁ ν₁ s₂ ν₂)

/-- Strict positive definiteness of the condensed $2 \times 2$ KKT matrix `condensedKKTMatrix` for
arbitrary `Mperp` whenever $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem posDef_condensedKKTMatrix {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    (condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂).PosDef := by
  have hSymm := isSymm_condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂
  have hSig₁ := posDef_sigmaDiag hs₁ hν₁
  have hSig₂ := posDef_sigmaDiag hs₂ hν₂
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.2 hSymm) fun x hx ↦ ?_
  rw [star_trivial]
  let dβ : Fin n → ℝ := x ∘ Sum.inl
  let dz : Fin n → ℝ := x ∘ Sum.inr
  have hx_eq : x = Sum.elim dβ dz := (Sum.elim_comp_inl_inr x).symm
  rw [hx_eq, dotProduct_condensedKKTMatrix_mulVec]
  have hsq : 0 ≤ ∑ r, ((Mperp *ᵥ dβ) r) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq₁_nn : 0 ≤ (dβ + dz) ⬝ᵥ (sigmaDiag s₁ ν₁ *ᵥ (dβ + dz)) := by
    simpa [star_trivial] using hSig₁.posSemidef.dotProduct_mulVec_nonneg (dβ + dz)
  have hq₂_nn : 0 ≤ (dβ - dz) ⬝ᵥ (sigmaDiag s₂ ν₂ *ᵥ (dβ - dz)) := by
    simpa [star_trivial] using hSig₂.posSemidef.dotProduct_mulVec_nonneg (dβ - dz)
  by_cases hsum : dβ + dz = 0
  · have hdiff : dβ - dz ≠ 0 := fun hsub ↦ hx <| by
      rw [hx_eq]; ext (i | i) <;>
        (have h1 := congr_fun hsum i; have h2 := congr_fun hsub i
         simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Sum.elim_inl, Sum.elim_inr] at *
         linarith)
    have hq₂_pos : 0 < (dβ - dz) ⬝ᵥ (sigmaDiag s₂ ν₂ *ᵥ (dβ - dz)) := by
      simpa [star_trivial] using hSig₂.dotProduct_mulVec_pos hdiff
    linarith
  · have hq₁_pos : 0 < (dβ + dz) ⬝ᵥ (sigmaDiag s₁ ν₁ *ᵥ (dβ + dz)) := by
      simpa [star_trivial] using hSig₁.dotProduct_mulVec_pos hsum
    linarith

/-- Invertibility of `condensedKKTMatrix` for $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem isUnit_condensedKKTMatrix {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    IsUnit (condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂) :=
  (posDef_condensedKKTMatrix Mperp hs₁ hν₁ hs₂ hν₂).isUnit

/-- Unique solvability of the $2 \times 2$ condensed KKT system for any right-hand side
$(r_\beta, r_c)$ when $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem existsUnique_condensedKKTStep {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i)
    (rβ rc : Fin n → ℝ) :
    ∃! p : (Fin n → ℝ) × (Fin n → ℝ),
      condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂ *ᵥ Sum.elim p.1 p.2 = Sum.elim rβ rc := by
  have hK := posDef_condensedKKTMatrix Mperp hs₁ hν₁ hs₂ hν₂
  have hDet : IsUnit (condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hK.isUnit
  let sol : Fin n ⊕ Fin n → ℝ := (condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂)⁻¹ *ᵥ Sum.elim rβ rc
  have hmul : condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂ *ᵥ sol = Sum.elim rβ rc := by
    simp only [sol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDet, Matrix.one_mulVec]
  refine ⟨(sol ∘ Sum.inl, sol ∘ Sum.inr), ?_, ?_⟩
  · dsimp only; rwa [Sum.elim_comp_inl_inr sol]
  · rintro ⟨dβ, dz⟩ hstep
    have hsol_eq : Sum.elim dβ dz = sol := hK.mulVec_injective (hstep.trans hmul.symm)
    ext i
    · exact congr_fun hsol_eq (Sum.inl i)
    · exact congr_fun hsol_eq (Sum.inr i)

/-- Unique solvability of the full $6 \times 6$ augmented KKT linear system for every right-hand
side $(r_1, r_2, r_3, r_4, r_5, r_6)$ whenever $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem existsUnique_augmentedKKTStep {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i)
    (r₁ r₂ r₃ r₄ r₅ r₆ : Fin n → ℝ) :
    ∃! step :
        (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ),
      IsAugmentedKKTStep Mperp s₁ ν₁ s₂ ν₂
        step.1 step.2.1 step.2.2.1 step.2.2.2.1 step.2.2.2.2.1 step.2.2.2.2.2
        r₁ r₂ r₃ r₄ r₅ r₆ := by
  obtain ⟨⟨dβ₀, dz₀⟩, hCond₀, hUniq₀⟩ :=
    existsUnique_condensedKKTStep Mperp hs₁ hν₁ hs₂ hν₂
      (condensedRHSBeta s₁ ν₁ s₂ ν₂ r₁ r₃ r₄ r₅ r₆)
      (condensedRHSC s₁ ν₁ s₂ ν₂ r₂ r₃ r₄ r₅ r₆)
  let dy₁₀ := sigmaDiag s₁ ν₁ *ᵥ (-dβ₀ - dz₀ - r₅ - (sigmaDiag s₁ ν₁)⁻¹ *ᵥ r₃)
  let dy₂₀ := sigmaDiag s₂ ν₂ *ᵥ (dβ₀ - dz₀ - r₆ - (sigmaDiag s₂ ν₂)⁻¹ *ᵥ r₄)
  refine ⟨(dβ₀, dz₀, -dβ₀ - dz₀ - r₅, dβ₀ - dz₀ - r₆, dy₁₀, dy₂₀), ?_, ?_⟩
  · dsimp only at hCond₀ ⊢
    rw [isAugmentedKKTStep_iff_condensedKKT_direct Mperp hs₁ hν₁ hs₂ hν₂]
    exact ⟨hCond₀, rfl, rfl, rfl, rfl⟩
  · rintro ⟨dβ, dz, ds₁, ds₂, dy₁, dy₂⟩ hStep
    dsimp only at hStep
    rw [isAugmentedKKTStep_iff_condensedKKT_direct Mperp hs₁ hν₁ hs₂ hν₂] at hStep
    rcases hStep with ⟨hCond, hdy₁, hdy₂, hds₁, hds₂⟩
    have hp := hUniq₀ (dβ, dz) hCond
    have hdβ : dβ = dβ₀ := congr_arg Prod.fst hp
    have hdz : dz = dz₀ := congr_arg Prod.snd hp
    subst hdβ hdz
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext hds₁ (Prod.ext hds₂ (Prod.ext hdy₁ hdy₂))))

/-- Invertibility of the $4 \times 4$ intermediate KKT matrix `intermediateKKTMatrix` for
$s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem isUnit_intermediateKKTMatrix {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    IsUnit (intermediateKKTMatrix Mperp s₁ ν₁ s₂ ν₂) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  set d := x - y
  have hdiff : intermediateKKTMatrix Mperp s₁ ν₁ s₂ ν₂ *ᵥ d = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  let dβ := d ∘ Sum.inl ∘ Sum.inl; let dz := d ∘ Sum.inl ∘ Sum.inr
  let dy₁ := d ∘ Sum.inr ∘ Sum.inl; let dy₂ := d ∘ Sum.inr ∘ Sum.inr
  have hd_eq : d = Sum.elim (Sum.elim dβ dz) (Sum.elim dy₁ dy₂) := by
    ext (⟨i | i⟩ | ⟨i | i⟩) <;> rfl
  have h0_eq : (0 : (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) → ℝ) =
      Sum.elim (Sum.elim (0 : Fin n → ℝ) (0 : Fin n → ℝ))
        (Sum.elim ((0 : Fin n → ℝ) + (sigmaDiag s₁ ν₁)⁻¹ *ᵥ (0 : Fin n → ℝ))
          ((0 : Fin n → ℝ) + (sigmaDiag s₂ ν₂)⁻¹ *ᵥ (0 : Fin n → ℝ))) := by
    ext (⟨i | i⟩ | ⟨i | i⟩) <;> simp
  rw [hd_eq, h0_eq, intermediateKKTMatrix_mulVec_iff,
    isIntermediateKKTStep_iff_condensedKKT Mperp hs₁ hν₁ hs₂ hν₂] at hdiff
  rcases hdiff with ⟨hCond, hdy₁, hdy₂⟩
  have hRHS0 :
      Sum.elim (condensedRHSBeta s₁ ν₁ s₂ ν₂ 0 0 0 0 0)
        (condensedRHSC s₁ ν₁ s₂ ν₂ 0 0 0 0 0) = 0 := by
    ext (i | i) <;> simp [condensedRHSBeta, condensedRHSC]
  rw [hRHS0] at hCond
  have hK := posDef_condensedKKTMatrix Mperp hs₁ hν₁ hs₂ hν₂
  have hdβz : Sum.elim dβ dz = 0 :=
    hK.mulVec_injective (hCond.trans (Matrix.mulVec_zero _).symm)
  have hdβ0 : dβ = 0 := by ext i; exact congr_fun hdβz (Sum.inl i)
  have hdz0 : dz = 0 := by ext i; exact congr_fun hdβz (Sum.inr i)
  have hdy₁0 : dy₁ = 0 := by simp [hdy₁, hdβ0, hdz0]
  have hdy₂0 : dy₂ = 0 := by simp [hdy₂, hdβ0, hdz0]
  have hd0 : d = 0 := by rw [hd_eq, hdβ0, hdz0, hdy₁0, hdy₂0]; ext (⟨i | i⟩ | ⟨i | i⟩) <;> rfl
  exact sub_eq_zero.1 hd0

/-- Invertibility of the full $6 \times 6$ augmented KKT matrix `augmentedKKTMatrix` for
$s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem isUnit_augmentedKKTMatrix {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    IsUnit (augmentedKKTMatrix Mperp s₁ ν₁ s₂ ν₂) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  set d := x - y
  have hdiff : augmentedKKTMatrix Mperp s₁ ν₁ s₂ ν₂ *ᵥ d = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  let dβ := d ∘ Sum.inl ∘ Sum.inl; let dz := d ∘ Sum.inl ∘ Sum.inr
  let ds₁ := d ∘ Sum.inr ∘ Sum.inl ∘ Sum.inl; let ds₂ := d ∘ Sum.inr ∘ Sum.inl ∘ Sum.inr
  let dy₁ := d ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl; let dy₂ := d ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr
  have hd_eq : d = packKKT6 dβ dz ds₁ ds₂ dy₁ dy₂ := by
    ext (⟨i | i⟩ | (⟨i | i⟩ | ⟨i | i⟩)) <;> rfl
  have h0_eq : (0 : (Fin n ⊕ Fin n) ⊕ ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) → ℝ) =
      packKKT6 0 0 0 0 0 0 := by
    ext (⟨i | i⟩ | (⟨i | i⟩ | ⟨i | i⟩)) <;> rfl
  rw [hd_eq, h0_eq, augmentedKKTMatrix_mulVec_iff] at hdiff
  have hZeroStep : IsAugmentedKKTStep Mperp s₁ ν₁ s₂ ν₂ 0 0 0 0 0 0 0 0 0 0 0 0 := by
    simp [IsAugmentedKKTStep]
  obtain ⟨_, -, hUniq⟩ := existsUnique_augmentedKKTStep Mperp hs₁ hν₁ hs₂ hν₂ 0 0 0 0 0 0
  have hEq := (hUniq (dβ, dz, ds₁, ds₂, dy₁, dy₂) hdiff).trans
    (hUniq (0, 0, 0, 0, 0, 0) hZeroStep).symm
  have hdβ0 : dβ = 0 := congr_arg Prod.fst hEq
  have hdz0 : dz = 0 := congr_arg (fun p ↦ p.2.1) hEq
  have hds₁0 : ds₁ = 0 := congr_arg (fun p ↦ p.2.2.1) hEq
  have hds₂0 : ds₂ = 0 := congr_arg (fun p ↦ p.2.2.2.1) hEq
  have hdy₁0 : dy₁ = 0 := congr_arg (fun p ↦ p.2.2.2.2.1) hEq
  have hdy₂0 : dy₂ = 0 := congr_arg (fun p ↦ p.2.2.2.2.2) hEq
  have hd0 : d = 0 := by rw [hd_eq, hdβ0, hdz0, hds₁0, hds₂0, hdy₁0, hdy₂0, ← h0_eq]
  exact sub_eq_zero.1 hd0

/-! ### Part 3: Preconditioner $P$, Diagonal Matrices $B, D$, Explicit Inverse $P^{-1}$, and
Block-Triangular $P^{-1} K$ -/

/-- The $2 \times 2$ block diagonal-entry preconditioner
$P = \begin{bmatrix} I + \Lambda_1 & \Lambda_2 \\ \Lambda_2 & \Lambda_1 \end{bmatrix}$ on
`Fin n ⊕ Fin n`. -/
noncomputable def kktPreconditioner {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (1 + lambdaOneDiag s₁ ν₁ s₂ ν₂) (lambdaTwoDiag s₁ ν₁ s₂ ν₂)
    (lambdaTwoDiag s₁ ν₁ s₂ ν₂) (lambdaOneDiag s₁ ν₁ s₂ ν₂)

/-- Unfolding equation for `kktPreconditioner`. -/
theorem kktPreconditioner_def {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    kktPreconditioner s₁ ν₁ s₂ ν₂ =
      Matrix.fromBlocks (1 + lambdaOneDiag s₁ ν₁ s₂ ν₂) (lambdaTwoDiag s₁ ν₁ s₂ ν₂)
        (lambdaTwoDiag s₁ ν₁ s₂ ν₂) (lambdaOneDiag s₁ ν₁ s₂ ν₂) := by rfl

/-- Evaluating `condensedKKTMatrix` at the $n \times n$ identity matrix recovers
`kktPreconditioner`. -/
theorem kktPreconditioner_eq_condensedKKTMatrix_one {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    kktPreconditioner s₁ ν₁ s₂ ν₂ =
      condensedKKTMatrix (1 : Matrix (Fin n) (Fin n) ℝ) s₁ ν₁ s₂ ν₂ := by
  rw [kktPreconditioner_def, condensedKKTMatrix_def, Matrix.transpose_one, one_mul]

/-- Additive decomposition $K = P + \begin{bmatrix} M_\perp^\top M_\perp - I & 0 \\ 0 & 0
\end{bmatrix}$ relating `condensedKKTMatrix` to `kktPreconditioner`. -/
theorem condensedKKTMatrix_eq_kktPreconditioner_add {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂ =
      kktPreconditioner s₁ ν₁ s₂ ν₂ + Matrix.fromBlocks (Mperpᵀ * Mperp - 1) 0 0 0 := by
  rw [condensedKKTMatrix_def, kktPreconditioner_def, Matrix.fromBlocks_add]
  congr 1
  · ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
  all_goals simp

/-- Symmetry of `kktPreconditioner`. -/
theorem isSymm_kktPreconditioner {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    (kktPreconditioner s₁ ν₁ s₂ ν₂).IsSymm := by
  rw [kktPreconditioner_eq_condensedKKTMatrix_one]; exact isSymm_condensedKKTMatrix _ s₁ ν₁ s₂ ν₂

/-- Strict positive definiteness of `kktPreconditioner` when $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem posDef_kktPreconditioner {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    (kktPreconditioner s₁ ν₁ s₂ ν₂).PosDef := by
  rw [kktPreconditioner_eq_condensedKKTMatrix_one]
  exact posDef_condensedKKTMatrix _ hs₁ hν₁ hs₂ hν₂

/-- Invertibility of `kktPreconditioner` when $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem isUnit_kktPreconditioner {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    IsUnit (kktPreconditioner s₁ ν₁ s₂ ν₂) :=
  (posDef_kktPreconditioner hs₁ hν₁ hs₂ hν₂).isUnit

/-- Schur-complement diagonal matrix $B = \Lambda_1 - \Lambda_2 (I + \Lambda_1)^{-1} \Lambda_2$ of
the preconditioner $P$. -/
noncomputable def precondSchurB {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  lambdaOneDiag s₁ ν₁ s₂ ν₂ -
    lambdaTwoDiag s₁ ν₁ s₂ ν₂ * (1 + lambdaOneDiag s₁ ν₁ s₂ ν₂)⁻¹ * lambdaTwoDiag s₁ ν₁ s₂ ν₂

/-- Unfolding equation for `precondSchurB`. -/
theorem precondSchurB_def {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    precondSchurB s₁ ν₁ s₂ ν₂ =
      lambdaOneDiag s₁ ν₁ s₂ ν₂ -
        lambdaTwoDiag s₁ ν₁ s₂ ν₂ * (1 + lambdaOneDiag s₁ ν₁ s₂ ν₂)⁻¹ *
          lambdaTwoDiag s₁ ν₁ s₂ ν₂ := by rfl

/-- Denominator diagonal matrix $D = \Lambda_1 (I + \Lambda_1) - \Lambda_2^2$ of the preconditioner
$P$. -/
noncomputable def precondDiagD {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  lambdaOneDiag s₁ ν₁ s₂ ν₂ * (1 + lambdaOneDiag s₁ ν₁ s₂ ν₂) - lambdaTwoDiag s₁ ν₁ s₂ ν₂ ^ 2

/-- Unfolding equation for `precondDiagD`. -/
theorem precondDiagD_def {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    precondDiagD s₁ ν₁ s₂ ν₂ =
      lambdaOneDiag s₁ ν₁ s₂ ν₂ * (1 + lambdaOneDiag s₁ ν₁ s₂ ν₂) -
        lambdaTwoDiag s₁ ν₁ s₂ ν₂ ^ 2 := by rfl

/-- Explicit diagonal representation of `precondDiagD`:
$D_{ii} = \frac{\nu_{1,i}}{s_{1,i}} + \frac{\nu_{2,i}}{s_{2,i}} +
4 \frac{\nu_{1,i}}{s_{1,i}} \frac{\nu_{2,i}}{s_{2,i}}$. -/
theorem precondDiagD_eq_diagonal {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    precondDiagD s₁ ν₁ s₂ ν₂ =
      Matrix.diagonal (fun i ↦
        ν₁ i / s₁ i + ν₂ i / s₂ i + 4 * (ν₁ i / s₁ i) * (ν₂ i / s₂ i)) := by
  rw [precondDiagD_def, lambdaOneDiag_eq_diagonal, lambdaTwoDiag_eq_diagonal, sq]
  simp only [← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_sub]
  congr 1; ext i; ring

/-- Polynomial identity $D = \Sigma_1 + \Sigma_2 + 4 \Sigma_1 \Sigma_2$. -/
theorem precondDiagD_eq_sigmaDiag {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    precondDiagD s₁ ν₁ s₂ ν₂ =
      sigmaDiag s₁ ν₁ + sigmaDiag s₂ ν₂ + (4 : ℝ) • (sigmaDiag s₁ ν₁ * sigmaDiag s₂ ν₂) := by
  rw [precondDiagD_eq_diagonal, sigmaDiag_def, sigmaDiag_def]
  simp only [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul, Matrix.diagonal_add]
  congr 1; ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Diagonal entry of `precondDiagD s₁ ν₁ s₂ ν₂` at index `i`. -/
@[simp, grind =]
theorem precondDiagD_apply_same {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) (i : Fin n) :
    precondDiagD s₁ ν₁ s₂ ν₂ i i =
      ν₁ i / s₁ i + ν₂ i / s₂ i + 4 * (ν₁ i / s₁ i) * (ν₂ i / s₂ i) := by
  rw [precondDiagD_eq_diagonal, Matrix.diagonal_apply_eq]

/-- Off-diagonal entries of `precondDiagD s₁ ν₁ s₂ ν₂` vanish. -/
theorem precondDiagD_apply_of_ne {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    precondDiagD s₁ ν₁ s₂ ν₂ i j = 0 := by
  rw [precondDiagD_eq_diagonal, Matrix.diagonal_apply_ne _ hij]

/-- Symmetry of `precondDiagD`. -/
theorem isSymm_precondDiagD {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    (precondDiagD s₁ ν₁ s₂ ν₂).IsSymm := by
  rw [precondDiagD_eq_diagonal]; exact Matrix.isSymm_diagonal _

/-- Strict positive definiteness of $D = \Lambda_1 (I + \Lambda_1) - \Lambda_2^2$ when
$s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem posDef_precondDiagD {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    (precondDiagD s₁ ν₁ s₂ ν₂).PosDef := by
  rw [precondDiagD_eq_diagonal, Matrix.posDef_diagonal_iff]
  intro i
  have h1 : 0 < ν₁ i / s₁ i := div_pos (hν₁ i) (hs₁ i)
  have h2 : 0 < ν₂ i / s₂ i := div_pos (hν₂ i) (hs₂ i)
  positivity

/-- Invertibility of `precondDiagD` when $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem isUnit_precondDiagD {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    IsUnit (precondDiagD s₁ ν₁ s₂ ν₂) :=
  (posDef_precondDiagD hs₁ hν₁ hs₂ hν₂).isUnit

/-- Explicit diagonal representation of `(precondDiagD s₁ ν₁ s₂ ν₂)⁻¹` when
$s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem precondDiagD_inv_eq_diagonal {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹ =
      Matrix.diagonal (fun i ↦
        (ν₁ i / s₁ i + ν₂ i / s₂ i + 4 * (ν₁ i / s₁ i) * (ν₂ i / s₂ i))⁻¹) := by
  rw [precondDiagD_eq_diagonal, inv_diagonal_of_ne_zero]; intro i
  have h1 : 0 < ν₁ i / s₁ i := div_pos (hν₁ i) (hs₁ i)
  have h2 : 0 < ν₂ i / s₂ i := div_pos (hν₂ i) (hs₂ i)
  positivity

private theorem one_add_lambdaOneDiag_inv_eq_diagonal {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    (1 + lambdaOneDiag s₁ ν₁ s₂ ν₂)⁻¹ =
      Matrix.diagonal (fun i ↦ (1 + (ν₁ i / s₁ i + ν₂ i / s₂ i))⁻¹) := by
  rw [lambdaOneDiag_eq_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_add,
    inv_diagonal_of_ne_zero]
  intro i
  have h1 : 0 < ν₁ i / s₁ i := div_pos (hν₁ i) (hs₁ i)
  have h2 : 0 < ν₂ i / s₂ i := div_pos (hν₂ i) (hs₂ i)
  positivity

/-- Explicit diagonal representation of `precondSchurB` when $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem precondSchurB_eq_diagonal {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    precondSchurB s₁ ν₁ s₂ ν₂ =
      Matrix.diagonal (fun i ↦
        (ν₁ i / s₁ i + ν₂ i / s₂ i + 4 * (ν₁ i / s₁ i) * (ν₂ i / s₂ i)) /
          (1 + ν₁ i / s₁ i + ν₂ i / s₂ i)) := by
  rw [precondSchurB_def, one_add_lambdaOneDiag_inv_eq_diagonal hs₁ hν₁ hs₂ hν₂,
    lambdaOneDiag_eq_diagonal, lambdaTwoDiag_eq_diagonal]
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub]
  congr 1; ext i
  have h1 : 0 < ν₁ i / s₁ i := div_pos (hν₁ i) (hs₁ i)
  have h2 : 0 < ν₂ i / s₂ i := div_pos (hν₂ i) (hs₂ i)
  have hden : 1 + (ν₁ i / s₁ i + ν₂ i / s₂ i) ≠ 0 := by positivity
  have hden' : 1 + ν₁ i / s₁ i + ν₂ i / s₂ i ≠ 0 := by positivity
  field_simp; ring

/-- Diagonal factorization $B = (I + \Lambda_1)^{-1} D$ for $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem precondSchurB_eq_inv_mul_precondDiagD {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    precondSchurB s₁ ν₁ s₂ ν₂ =
      (1 + lambdaOneDiag s₁ ν₁ s₂ ν₂)⁻¹ * precondDiagD s₁ ν₁ s₂ ν₂ := by
  rw [precondSchurB_eq_diagonal hs₁ hν₁ hs₂ hν₂,
    one_add_lambdaOneDiag_inv_eq_diagonal hs₁ hν₁ hs₂ hν₂,
    precondDiagD_eq_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; ring

/-- Diagonal entry of `precondSchurB s₁ ν₁ s₂ ν₂` at index `i` for $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem precondSchurB_apply_same {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i)
    (i : Fin n) :
    precondSchurB s₁ ν₁ s₂ ν₂ i i =
      (ν₁ i / s₁ i + ν₂ i / s₂ i + 4 * (ν₁ i / s₁ i) * (ν₂ i / s₂ i)) /
        (1 + ν₁ i / s₁ i + ν₂ i / s₂ i) := by
  rw [precondSchurB_eq_diagonal hs₁ hν₁ hs₂ hν₂, Matrix.diagonal_apply_eq]

/-- Off-diagonal entries of `precondSchurB s₁ ν₁ s₂ ν₂` vanish for $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem precondSchurB_apply_of_ne {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i)
    {i j : Fin n} (hij : i ≠ j) :
    precondSchurB s₁ ν₁ s₂ ν₂ i j = 0 := by
  rw [precondSchurB_eq_diagonal hs₁ hν₁ hs₂ hν₂, Matrix.diagonal_apply_ne _ hij]

/-- Symmetry of `precondSchurB`. -/
theorem isSymm_precondSchurB {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    (precondSchurB s₁ ν₁ s₂ ν₂).IsSymm := by
  rw [precondSchurB_def, lambdaOneDiag_eq_diagonal, lambdaTwoDiag_eq_diagonal,
    ← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.inv_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub]
  exact Matrix.isSymm_diagonal _

/-- Strict positive definiteness of $B$ when $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem posDef_precondSchurB {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    (precondSchurB s₁ ν₁ s₂ ν₂).PosDef := by
  rw [precondSchurB_eq_diagonal hs₁ hν₁ hs₂ hν₂, Matrix.posDef_diagonal_iff]
  intro i
  have h1 : 0 < ν₁ i / s₁ i := div_pos (hν₁ i) (hs₁ i)
  have h2 : 0 < ν₂ i / s₂ i := div_pos (hν₂ i) (hs₂ i)
  positivity

/-- Invertibility of `precondSchurB` when $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem isUnit_precondSchurB {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    IsUnit (precondSchurB s₁ ν₁ s₂ ν₂) :=
  (posDef_precondSchurB hs₁ hν₁ hs₂ hν₂).isUnit

/-- Positive definiteness of $B$ and $D$ together with the structural identity
$D = \Sigma_1 + \Sigma_2 + 4 \Sigma_1 \Sigma_2$ for $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem precondSchurB_posDef_and_precondDiagD_eq {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    (precondSchurB s₁ ν₁ s₂ ν₂).PosDef ∧
      (precondDiagD s₁ ν₁ s₂ ν₂).PosDef ∧
      precondDiagD s₁ ν₁ s₂ ν₂ =
        sigmaDiag s₁ ν₁ + sigmaDiag s₂ ν₂ + (4 : ℝ) • (sigmaDiag s₁ ν₁ * sigmaDiag s₂ ν₂) :=
  ⟨posDef_precondSchurB hs₁ hν₁ hs₂ hν₂, posDef_precondDiagD hs₁ hν₁ hs₂ hν₂,
    precondDiagD_eq_sigmaDiag s₁ ν₁ s₂ ν₂⟩

/-- Explicit diagonal representation of `(precondSchurB s₁ ν₁ s₂ ν₂)⁻¹` for
$s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem precondSchurB_inv_eq_diagonal {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    (precondSchurB s₁ ν₁ s₂ ν₂)⁻¹ =
      Matrix.diagonal (fun i ↦
        (1 + ν₁ i / s₁ i + ν₂ i / s₂ i) /
          (ν₁ i / s₁ i + ν₂ i / s₂ i + 4 * (ν₁ i / s₁ i) * (ν₂ i / s₂ i))) := by
  rw [precondSchurB_eq_diagonal hs₁ hν₁ hs₂ hν₂, inv_diagonal_of_ne_zero]
  · congr 1; ext i; exact inv_div _ _
  · intro i
    have h1 : 0 < ν₁ i / s₁ i := div_pos (hν₁ i) (hs₁ i)
    have h2 : 0 < ν₂ i / s₂ i := div_pos (hν₂ i) (hs₂ i)
    positivity

/-- Inverse factorization $B^{-1} = D^{-1} (I + \Lambda_1)$ for $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem precondSchurB_inv_eq {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    (precondSchurB s₁ ν₁ s₂ ν₂)⁻¹ =
      (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹ * (1 + lambdaOneDiag s₁ ν₁ s₂ ν₂) := by
  rw [precondSchurB_inv_eq_diagonal hs₁ hν₁ hs₂ hν₂, precondDiagD_inv_eq_diagonal hs₁ hν₁ hs₂ hν₂,
    lambdaOneDiag_eq_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_add,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext i; ring

/-- Commutativity $D^{-1} \Lambda_2 = \Lambda_2 D^{-1}$ of the diagonal matrices $D^{-1}$ and
$\Lambda_2$. -/
theorem precondDiagD_inv_mul_lambdaTwo_eq {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹ * lambdaTwoDiag s₁ ν₁ s₂ ν₂ =
      lambdaTwoDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹ := by
  rw [precondDiagD_eq_diagonal, Matrix.inv_diagonal, lambdaTwoDiag_eq_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; exact mul_comm _ _

/-- Closed-form $2 \times 2$ block inverse of `kktPreconditioner`:
$P^{-1} = \begin{bmatrix} \Lambda_1 D^{-1} & -\Lambda_2 D^{-1} \\ -D^{-1} \Lambda_2 & B^{-1}
\end{bmatrix}$ for $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem kktPreconditioner_inv_eq {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    (kktPreconditioner s₁ ν₁ s₂ ν₂)⁻¹ =
      Matrix.fromBlocks
        (lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹)
        (-lambdaTwoDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹)
        (-(precondDiagD s₁ ν₁ s₂ ν₂)⁻¹ * lambdaTwoDiag s₁ ν₁ s₂ ν₂)
        (precondSchurB s₁ ν₁ s₂ ν₂)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [kktPreconditioner_def, ← Matrix.fromBlocks_one, Matrix.fromBlocks_multiply]
  have hD0 : ∀ i, ν₁ i / s₁ i + ν₂ i / s₂ i + 4 * (ν₁ i / s₁ i) * (ν₂ i / s₂ i) ≠ 0 := fun i ↦ by
    have h1 : 0 < ν₁ i / s₁ i := div_pos (hν₁ i) (hs₁ i)
    have h2 : 0 < ν₂ i / s₂ i := div_pos (hν₂ i) (hs₂ i)
    positivity
  congr 1
  · rw [precondDiagD_inv_eq_diagonal hs₁ hν₁ hs₂ hν₂, lambdaOneDiag_eq_diagonal,
      lambdaTwoDiag_eq_diagonal]
    simp only [← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.diagonal_neg,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    set a := ν₁ i / s₁ i; set b := ν₂ i / s₂ i; set d := a + b + 4 * a * b
    calc (1 + (a + b)) * ((a + b) * d⁻¹) + (a - b) * (-d⁻¹ * (a - b))
        = d * d⁻¹ := by simp only [d]; ring
      _ = 1 := mul_inv_cancel₀ (hD0 i)
  · rw [precondDiagD_inv_eq_diagonal hs₁ hν₁ hs₂ hν₂, precondSchurB_inv_eq_diagonal hs₁ hν₁ hs₂ hν₂,
      lambdaOneDiag_eq_diagonal, lambdaTwoDiag_eq_diagonal, ← Matrix.diagonal_zero]
    simp only [← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.diagonal_neg,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext i; have hd := hD0 i; field_simp; ring
  · rw [precondDiagD_inv_eq_diagonal hs₁ hν₁ hs₂ hν₂, lambdaOneDiag_eq_diagonal,
      lambdaTwoDiag_eq_diagonal, ← Matrix.diagonal_zero]
    simp only [Matrix.diagonal_neg, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
    congr 1; ext i; ring
  · rw [precondDiagD_inv_eq_diagonal hs₁ hν₁ hs₂ hν₂, precondSchurB_inv_eq_diagonal hs₁ hν₁ hs₂ hν₂,
      lambdaOneDiag_eq_diagonal, lambdaTwoDiag_eq_diagonal, ← Matrix.diagonal_one]
    simp only [Matrix.diagonal_neg, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
    congr 1; ext i
    set a := ν₁ i / s₁ i; set b := ν₂ i / s₂ i; set d := a + b + 4 * a * b
    calc (a - b) * (-(a - b) * d⁻¹) + (a + b) * ((1 + a + b) / d)
        = d * d⁻¹ := by rw [div_eq_mul_inv]; simp only [d]; ring
      _ = 1 := mul_inv_cancel₀ (hD0 i)

/-- Explicit diagonal representation of the $(1, 1)$ inverse block $\Lambda_1 D^{-1}$ for
$s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem lambdaOne_mul_precondDiagD_inv_eq_diagonal {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹ =
      Matrix.diagonal (fun i ↦
        (ν₁ i / s₁ i + ν₂ i / s₂ i) /
          (ν₁ i / s₁ i + ν₂ i / s₂ i + 4 * (ν₁ i / s₁ i) * (ν₂ i / s₂ i))) := by
  rw [lambdaOneDiag_eq_diagonal, precondDiagD_inv_eq_diagonal hs₁ hν₁ hs₂ hν₂,
    Matrix.diagonal_mul_diagonal]
  rfl

/-- Diagonal entry of $\Lambda_1 D^{-1}$ at index `i` for $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem lambdaOne_mul_precondDiagD_inv_apply_same {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i)
    (i : Fin n) :
    (lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i =
      (ν₁ i / s₁ i + ν₂ i / s₂ i) /
        (ν₁ i / s₁ i + ν₂ i / s₂ i + 4 * (ν₁ i / s₁ i) * (ν₂ i / s₂ i)) := by
  rw [lambdaOne_mul_precondDiagD_inv_eq_diagonal hs₁ hν₁ hs₂ hν₂, Matrix.diagonal_apply_eq]

/-- Off-diagonal entries of $\Lambda_1 D^{-1}$ vanish for $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem lambdaOne_mul_precondDiagD_inv_apply_of_ne {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i)
    {i j : Fin n} (hij : i ≠ j) :
    (lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i j = 0 := by
  rw [lambdaOne_mul_precondDiagD_inv_eq_diagonal hs₁ hν₁ hs₂ hν₂, Matrix.diagonal_apply_ne _ hij]

/-- Explicit diagonal representation of $\Lambda_2 D^{-1}$ for $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem lambdaTwo_mul_precondDiagD_inv_eq_diagonal {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    lambdaTwoDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹ =
      Matrix.diagonal (fun i ↦
        (ν₁ i / s₁ i - ν₂ i / s₂ i) /
          (ν₁ i / s₁ i + ν₂ i / s₂ i + 4 * (ν₁ i / s₁ i) * (ν₂ i / s₂ i))) := by
  rw [lambdaTwoDiag_eq_diagonal, precondDiagD_inv_eq_diagonal hs₁ hν₁ hs₂ hν₂,
    Matrix.diagonal_mul_diagonal]
  rfl

/-- Diagonal entry of $\Lambda_2 D^{-1}$ at index `i` for $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem lambdaTwo_mul_precondDiagD_inv_apply_same {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i)
    (i : Fin n) :
    (lambdaTwoDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i =
      (ν₁ i / s₁ i - ν₂ i / s₂ i) /
        (ν₁ i / s₁ i + ν₂ i / s₂ i + 4 * (ν₁ i / s₁ i) * (ν₂ i / s₂ i)) := by
  rw [lambdaTwo_mul_precondDiagD_inv_eq_diagonal hs₁ hν₁ hs₂ hν₂, Matrix.diagonal_apply_eq]

/-- Off-diagonal entries of $\Lambda_2 D^{-1}$ vanish for $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem lambdaTwo_mul_precondDiagD_inv_apply_of_ne {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i)
    {i j : Fin n} (hij : i ≠ j) :
    (lambdaTwoDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i j = 0 := by
  rw [lambdaTwo_mul_precondDiagD_inv_eq_diagonal hs₁ hν₁ hs₂ hν₂, Matrix.diagonal_apply_ne _ hij]

/-- Both algebraic representations of the $(1, 1)$ preconditioner-inverse block:
$\Lambda_1 D^{-1} = (\Sigma_1 + \Sigma_2)(\Sigma_1 + \Sigma_2 + 4 \Sigma_1 \Sigma_2)^{-1} =
(\Sigma_1^{-1} + \Sigma_2^{-1})(\Sigma_1^{-1} + \Sigma_2^{-1} + 4 I)^{-1}$ when
$s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem lambdaOne_mul_precondDiagD_inv_eq {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹ =
        (sigmaDiag s₁ ν₁ + sigmaDiag s₂ ν₂) *
          (sigmaDiag s₁ ν₁ + sigmaDiag s₂ ν₂ +
            (4 : ℝ) • (sigmaDiag s₁ ν₁ * sigmaDiag s₂ ν₂))⁻¹ ∧
      lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹ =
        ((sigmaDiag s₁ ν₁)⁻¹ + (sigmaDiag s₂ ν₂)⁻¹) *
          ((sigmaDiag s₁ ν₁)⁻¹ + (sigmaDiag s₂ ν₂)⁻¹ +
            (4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by
  refine ⟨by rw [lambdaOneDiag_def, precondDiagD_eq_sigmaDiag], ?_⟩
  rw [lambdaOne_mul_precondDiagD_inv_eq_diagonal hs₁ hν₁ hs₂ hν₂,
    sigmaDiag_inv_eq hs₁ hν₁, sigmaDiag_inv_eq hs₂ hν₂]
  simp only [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
  rw [inv_diagonal_of_ne_zero, Matrix.diagonal_mul_diagonal]
  · congr 1; ext i; simp only [Pi.smul_apply, smul_eq_mul]
    have h1 := (hs₁ i).ne'; have h2 := (hν₁ i).ne'
    have h3 := (hs₂ i).ne'; have h4 := (hν₂ i).ne'
    have hD : ν₁ i / s₁ i + ν₂ i / s₂ i + 4 * (ν₁ i / s₁ i) * (ν₂ i / s₂ i) ≠ 0 := by
      have hp1 : 0 < ν₁ i / s₁ i := div_pos (hν₁ i) (hs₁ i)
      have hp2 : 0 < ν₂ i / s₂ i := div_pos (hν₂ i) (hs₂ i)
      positivity
    have hInvD : s₁ i / ν₁ i + s₂ i / ν₂ i + 4 * 1 ≠ 0 := by
      have hp1 : 0 < s₁ i / ν₁ i := div_pos (hs₁ i) (hν₁ i)
      have hp2 : 0 < s₂ i / ν₂ i := div_pos (hs₂ i) (hν₂ i)
      positivity
    field_simp; ring
  · intro i; simp only [Pi.smul_apply, smul_eq_mul]
    have hp1 : 0 < s₁ i / ν₁ i := div_pos (hs₁ i) (hν₁ i)
    have hp2 : 0 < s₂ i / ν₂ i := div_pos (hs₂ i) (hν₂ i)
    positivity

/-- Every diagonal entry of $\Lambda_1 D^{-1}$ lies strictly in $(0, 1)$ when
$s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem lambdaOne_mul_precondDiagD_inv_diag_mem_Ioo {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    ∀ i : Fin n,
      0 < (lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i ∧
        (lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i < 1 := by
  intro i
  rw [lambdaOne_mul_precondDiagD_inv_apply_same hs₁ hν₁ hs₂ hν₂]
  have h1 : 0 < ν₁ i / s₁ i := div_pos (hν₁ i) (hs₁ i)
  have h2 : 0 < ν₂ i / s₂ i := div_pos (hν₂ i) (hs₂ i)
  have hprod : 0 < 4 * (ν₁ i / s₁ i) * (ν₂ i / s₂ i) := by positivity
  have hden : 0 < ν₁ i / s₁ i + ν₂ i / s₂ i + 4 * (ν₁ i / s₁ i) * (ν₂ i / s₂ i) := by linarith
  exact ⟨div_pos (add_pos h1 h2) hden, (div_lt_one hden).2 (by linarith)⟩

/-- Every diagonal entry of $\Lambda_2 D^{-1}$ lies strictly in $(-1, 1)$ when
$s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem lambdaTwo_mul_precondDiagD_inv_diag_mem_Ioo {n : ℕ} {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    ∀ i : Fin n,
      -1 < (lambdaTwoDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i ∧
        (lambdaTwoDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i < 1 := by
  intro i
  rw [lambdaTwo_mul_precondDiagD_inv_apply_same hs₁ hν₁ hs₂ hν₂]
  have h1 : 0 < ν₁ i / s₁ i := div_pos (hν₁ i) (hs₁ i)
  have h2 : 0 < ν₂ i / s₂ i := div_pos (hν₂ i) (hs₂ i)
  have hprod : 0 < 4 * (ν₁ i / s₁ i) * (ν₂ i / s₂ i) := by positivity
  have hden : 0 < ν₁ i / s₁ i + ν₂ i / s₂ i + 4 * (ν₁ i / s₁ i) * (ν₂ i / s₂ i) := by linarith
  exact ⟨(lt_div_iff₀ hden).2 (by linarith), (div_lt_iff₀ hden).2 (by linarith)⟩

/-- Left-preconditioned condensed KKT matrix $P^{-1} K$ on `Fin n ⊕ Fin n`. -/
noncomputable def precondKKTMatrix {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  (kktPreconditioner s₁ ν₁ s₂ ν₂)⁻¹ * condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂

/-- Unfolding equation for `precondKKTMatrix`. -/
theorem precondKKTMatrix_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    precondKKTMatrix Mperp s₁ ν₁ s₂ ν₂ =
      (kktPreconditioner s₁ ν₁ s₂ ν₂)⁻¹ * condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂ := by rfl

/-- Exact lower block-triangular structure of the preconditioned KKT matrix:
$P^{-1} K = \begin{bmatrix} I + \Lambda_1 D^{-1} (M_\perp^\top M_\perp - I) & 0 \\
-D^{-1} \Lambda_2 (M_\perp^\top M_\perp - I) & I \end{bmatrix}$ for $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem precondKKT_eq_fromBlocks {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    precondKKTMatrix Mperp s₁ ν₁ s₂ ν₂ =
      Matrix.fromBlocks
        (1 + lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹ * (Mperpᵀ * Mperp - 1))
        0
        (-(precondDiagD s₁ ν₁ s₂ ν₂)⁻¹ * lambdaTwoDiag s₁ ν₁ s₂ ν₂ * (Mperpᵀ * Mperp - 1))
        1 := by
  have hDetP : IsUnit (kktPreconditioner s₁ ν₁ s₂ ν₂).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_kktPreconditioner hs₁ hν₁ hs₂ hν₂)
  rw [precondKKTMatrix_def, condensedKKTMatrix_eq_kktPreconditioner_add, mul_add,
    Matrix.nonsing_inv_mul _ hDetP, ← Matrix.fromBlocks_one,
    kktPreconditioner_inv_eq hs₁ hν₁ hs₂ hν₂, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  simp

/-- Invertibility of `precondKKTMatrix` for $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem isUnit_precondKKTMatrix {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    IsUnit (precondKKTMatrix Mperp s₁ ν₁ s₂ ν₂) := by
  rw [precondKKTMatrix_def]
  exact ((Matrix.isUnit_nonsing_inv_iff).2 (isUnit_kktPreconditioner hs₁ hν₁ hs₂ hν₂)).mul
    (isUnit_condensedKKTMatrix Mperp hs₁ hν₁ hs₂ hν₂)

/-- When $M_\perp$ has orthonormal columns ($M_\perp^\top M_\perp = I$, corresponding to complete
observations), the preconditioned matrix $P^{-1} K$ is identically the $2n \times 2n$ identity
matrix. -/
theorem precondKKTMatrix_eq_one_of_transpose_mul_self_eq_one {obs : Type*} [Fintype obs] {n : ℕ}
    {Mperp : Matrix obs (Fin n) ℝ} (horth : Mperpᵀ * Mperp = 1)
    {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    precondKKTMatrix Mperp s₁ ν₁ s₂ ν₂ = 1 := by
  rw [precondKKT_eq_fromBlocks Mperp hs₁ hν₁ hs₂ hν₂, horth, sub_self, mul_zero, add_zero,
    mul_zero, Matrix.fromBlocks_one]

end Papers.arxiv_2502_04217
