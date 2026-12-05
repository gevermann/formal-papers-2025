module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicol\'as A. Barnafi, Massimiliano Lupo
   Pasini, "Two-Level Sketching Alternating Anderson acceleration for Complex Physics
   Applications", arXiv:2505.08587 (v2), https://arxiv.org/abs/2505.08587. Original paper
   copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockSketching
public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized

/-!
# Physics-Based Component Masks and Coupled PDE Benchmark Operators (`arXiv:2505.08587`)

Formalization of Section 5 (`\label{section:tests}`) of Nicolás A. Barnafi and Massimiliano Lupo
Pasini, *Two-Level Sketching Alternating Anderson Acceleration for Complex Physics Applications*
(`main.tex`), establishing the operator-algebraic, Schur-complement,
Lipschitz-residual, elliptic-conservation, and fixed-point masking properties of the four PDE tests:

1. **Canonical two-field masks on `n₁ ⊕ n₂` (`\label{eq:up-masks}`)**: projectors
   `firstBlockProj` and `secondBlockProj`, partition of unity,
   mutual annihilation, orthogonality, and Pythagorean norm splitting.
2. **Coupled Stokes system, pressure Schur complement & residual (`Subsection 5.1`)**: saddle-point
   matrix `stokesMatrix` (realizing `Matrix.stabilizedSaddleMatrix K B 0`), exact
   `Matrix.schurComplement1` reduction, LDU factorization, SPD/full-row-rank invertibility,
   block-diagonal preconditioners and masked Stokes residuals (`precondLinearResidual`,
   `firstBlockProj`, `secondBlockProj`), Lipschitz continuity, and the `Fin 2 ⊕ Fin 1` witness.
3. **`p`-Laplace preconditioned residual (`Subsection 5.2`, `\label{eq:plaplace-fp}`)**:
   `laplacePrecondResidual`, zero equivalence, and Lipschitz constant transfer.
4. **Bidomain coupled residual & elliptic cancellation (`Subsection 5.3`, `\label{eq:bidomain}`)**:
   `bidomainResidual`, damped Picard fixed-point equivalence, exact transmembrane
   reaction cancellation, and single-potential reduction when `K_e` or `K_i` is invertible.
5. **Stationary Navier–Stokes Oseen–Picard velocity-mask equivalence (`Subsection 5.4`)**:
   `oseenPicardMap`, fixed-point characterization, velocity-mask consistency, and
   `[Nontrivial]` pressure-mask insufficiency.

## Main declarations

All declarations below reside in the `Papers.arxiv_2505_08587` namespace:
- Masks: `firstBlockProj`, `secondBlockProj`, `firstBlockProj_def`, `secondBlockProj_def`,
  `firstBlockProj_eq_fromBlocks`, `secondBlockProj_eq_fromBlocks`,
  `colSelectMatrix_inl_mul_transpose`, `colSelectMatrix_inr_mul_transpose`,
  `firstBlockProj_add_secondBlockProj`, `one_sub_firstBlockProj`, `one_sub_secondBlockProj`,
  `firstBlockProj_mul_secondBlockProj`, `secondBlockProj_mul_firstBlockProj`,
  `inner_firstBlockProj_secondBlockProj`, `norm_sq_eq_firstBlockProj_add_secondBlockProj`.
- Stokes & residual: `stokesMatrix`, `stokesMatrix_def`, `stokesMatrix_eq_stabilizedSaddleMatrix`,
  `stokesMatrix_mulVec_sumElim`, `isSymm_stokesMatrix`,
  `stokesMatrix_mulVec_sumElim_eq_sumElim_iff`, `stokesMatrix_mulVec_sumElim_eq_iff`,
  `stokesMatrix_eq_ldu`, `det_stokesMatrix`, `isUnit_stokesMatrix_iff`,
  `isUnit_stokesMatrix_iff_hasFullRowRank`, `isUnit_stokesMatrix_of_posDef`,
  `existsUnique_stokesMatrix_mulVec_of_posDef`,
  `existsUnique_stokesMatrix_toEuclideanLin_of_posDef`, `precondLinearResidual`,
  `precondLinearResidual_def`, `precondLinearResidual_eq_zero_iff`,
  `sub_precondLinearResidual_eq_self_iff`, `lipschitzWith_precondLinearResidual`,
  `firstBlockProj_mul_fromBlocks_zero`, `secondBlockProj_mul_fromBlocks_zero`,
  `precondLinearResidual_fromBlocks_stokesMatrix_eq_zero_iff`,
  `firstBlockProj_precondLinearResidual_fromBlocks_stokesMatrix`,
  `secondBlockProj_precondLinearResidual_fromBlocks_stokesMatrix`,
  `stokesVelExample`, `stokesDivExample`, `posDef_stokesVelExample`,
  `hasFullRowRank_stokesDivExample`, `posDef_schurComplement1_stokesExample`,
  `isUnit_stokesMatrix_stokesExample`, `not_isUnit_stokesMatrix_zero_div`.
- `p`-Laplace: `laplacePrecondResidual`, `laplacePrecondResidual_def`,
  `laplacePrecondResidual_eq_zero_iff`, `sub_laplacePrecondResidual_eq_self_iff`,
  `lipschitzWith_laplacePrecondResidual`.
- Bidomain: `bidomainResidual`, `bidomainResidual_def`, `bidomainResidual_eq_zero_iff`,
  `sub_smul_bidomainResidual_eq_self_iff`, `sub_bidomainResidual_eq_self_iff`,
  `bidomainResidual_fst_add_snd`, `bidomainResidual_fst_add_snd_eq_zero_iff_fst_eq`,
  `bidomainResidual_eq_zero_iff_reduced_snd`, `bidomainResidual_eq_zero_iff_reduced_fst`.
- Oseen–Picard: `oseenPicardMap`, `oseenPicardMap_def`, `oseenPicardMap_iterate_succ`,
  `isFixedPt_oseenPicardMap_iff`, `oseenPicardMap_velocity_residual_eq_zero_iff`,
  `oseenPicardMap_pressure_residual_eq_zero_iff`,
  `exists_pressure_residual_zero_not_isFixedPt_oseenPicardMap`.

## Source correspondence

Corresponds to `main.tex`, Section `\label{section:tests}`:
- `\label{eq:up-masks}` (`lines 518–526`, `655–658`, `743–747`): `firstBlockProj`,
  `secondBlockProj`, `firstBlockProj_add_secondBlockProj`,
  `norm_sq_eq_firstBlockProj_add_secondBlockProj`.
- Subsection 5.1 (`lines 497–540`): `stokesMatrix`, `stokesMatrix_eq_stabilizedSaddleMatrix`,
  `stokesMatrix_mulVec_sumElim_eq_iff`, `isUnit_stokesMatrix_iff_hasFullRowRank`,
  `isUnit_stokesMatrix_of_posDef`, `precondLinearResidual`,
  `lipschitzWith_precondLinearResidual`,
  `precondLinearResidual_fromBlocks_stokesMatrix_eq_zero_iff`,
  `firstBlockProj_precondLinearResidual_fromBlocks_stokesMatrix`,
  `secondBlockProj_precondLinearResidual_fromBlocks_stokesMatrix`,
  `stokesVelExample`, `stokesDivExample`, `posDef_schurComplement1_stokesExample`.
- Subsection 5.2 (`\label{eq:plaplace-fp}`, `lines 584–597`): `laplacePrecondResidual`,
  `laplacePrecondResidual_eq_zero_iff`, `lipschitzWith_laplacePrecondResidual`.
- Subsection 5.3 (`\label{eq:bidomain}`, `lines 638–664`): `bidomainResidual`,
  `sub_smul_bidomainResidual_eq_self_iff`, `bidomainResidual_fst_add_snd`,
  `bidomainResidual_fst_add_snd_eq_zero_iff_fst_eq`.
- Subsection 5.4 (`lines 721–760`): `oseenPicardMap`, `isFixedPt_oseenPicardMap_iff`,
  `oseenPicardMap_velocity_residual_eq_zero_iff`,
  `exists_pressure_residual_zero_not_isFixedPt_oseenPicardMap`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2505_08587

/-! ### 1. Canonical Coupled Two-Field Component Masks on `n₁ ⊕ n₂` -/

section TwoFieldMasks

section FirstMaskBasic
variable (n₁ n₂ : Type*) [Fintype n₁] [DecidableEq n₁] [DecidableEq n₂]

/-- Diagonal block-projection matrix onto the first field `n₁` of a coupled two-field index set
`n₁ ⊕ n₂`, defined via `Matrix.rowBlockProj` on `Finset.univ.map Function.Embedding.inl`. -/
def firstBlockProj : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ :=
  Matrix.rowBlockProj (n₁ ⊕ n₂) (Finset.univ.map Function.Embedding.inl)

/-- Definitional expansion of `NumericalAnalysis.firstBlockProj`. -/
theorem firstBlockProj_def :
    firstBlockProj n₁ n₂ =
      Matrix.rowBlockProj (n₁ ⊕ n₂) (Finset.univ.map Function.Embedding.inl) := by rfl

@[simp, grind =] theorem firstBlockProj_inl_inl (i j : n₁) :
    firstBlockProj n₁ n₂ (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0 := by
  rw [firstBlockProj_def, Matrix.rowBlockProj_apply]; simp
@[simp, grind =] theorem firstBlockProj_inl_inr (i : n₁) (j : n₂) :
    firstBlockProj n₁ n₂ (Sum.inl i) (Sum.inr j) = 0 := by
  rw [firstBlockProj_def, Matrix.rowBlockProj_apply]; simp
@[simp, grind =] theorem firstBlockProj_inr_inl (i : n₂) (j : n₁) :
    firstBlockProj n₁ n₂ (Sum.inr i) (Sum.inl j) = 0 := by
  rw [firstBlockProj_def, Matrix.rowBlockProj_apply]; simp
@[simp, grind =] theorem firstBlockProj_inr_inr (i j : n₂) :
    firstBlockProj n₁ n₂ (Sum.inr i) (Sum.inr j) = 0 := by
  rw [firstBlockProj_def, Matrix.rowBlockProj_apply]; simp

/-- `2 × 2` block-matrix representation `diag(I, 0)` of `firstBlockProj n₁ n₂`. -/
theorem firstBlockProj_eq_fromBlocks :
    firstBlockProj n₁ n₂ = Matrix.fromBlocks (1 : Matrix n₁ n₁ ℝ) 0 0 (0 : Matrix n₂ n₂ ℝ) := by
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- Outer product `I_{:, inl} * I_{:, inl}ᵀ` of the first-field column-selection matrix recovers
`firstBlockProj n₁ n₂`. -/
@[grind =] theorem colSelectMatrix_inl_mul_transpose :
    Matrix.colSelectMatrix (n₁ ⊕ n₂) Function.Embedding.inl *
        (Matrix.colSelectMatrix (n₁ ⊕ n₂) Function.Embedding.inl)ᵀ = firstBlockProj n₁ n₂ := by
  rw [Matrix.colSelectMatrix_mul_transpose, ← firstBlockProj_def]

@[simp, grind =] theorem transpose_firstBlockProj :
    (firstBlockProj n₁ n₂)ᵀ = firstBlockProj n₁ n₂ := by
  rw [firstBlockProj_def, Matrix.transpose_rowBlockProj]

/-- `firstBlockProj n₁ n₂` is symmetric. -/
theorem isSymm_firstBlockProj : (firstBlockProj n₁ n₂).IsSymm := transpose_firstBlockProj n₁ n₂

end FirstMaskBasic

section SecondMaskBasic
variable (n₁ n₂ : Type*) [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]

/-- Diagonal block-projection matrix onto the second field `n₂` of a coupled two-field index set
`n₁ ⊕ n₂`, defined via `Matrix.rowBlockProj` on `Finset.univ.map Function.Embedding.inr`. -/
def secondBlockProj : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ :=
  Matrix.rowBlockProj (n₁ ⊕ n₂) (Finset.univ.map Function.Embedding.inr)

/-- Definitional expansion of `NumericalAnalysis.secondBlockProj`. -/
theorem secondBlockProj_def :
    secondBlockProj n₁ n₂ =
      Matrix.rowBlockProj (n₁ ⊕ n₂) (Finset.univ.map Function.Embedding.inr) := by rfl

@[simp, grind =] theorem secondBlockProj_inl_inl (i j : n₁) :
    secondBlockProj n₁ n₂ (Sum.inl i) (Sum.inl j) = 0 := by
  rw [secondBlockProj_def, Matrix.rowBlockProj_apply]; simp
@[simp, grind =] theorem secondBlockProj_inl_inr (i : n₁) (j : n₂) :
    secondBlockProj n₁ n₂ (Sum.inl i) (Sum.inr j) = 0 := by
  rw [secondBlockProj_def, Matrix.rowBlockProj_apply]; simp
@[simp, grind =] theorem secondBlockProj_inr_inl (i : n₂) (j : n₁) :
    secondBlockProj n₁ n₂ (Sum.inr i) (Sum.inl j) = 0 := by
  rw [secondBlockProj_def, Matrix.rowBlockProj_apply]; simp
@[simp, grind =] theorem secondBlockProj_inr_inr (i j : n₂) :
    secondBlockProj n₁ n₂ (Sum.inr i) (Sum.inr j) = if i = j then 1 else 0 := by
  rw [secondBlockProj_def, Matrix.rowBlockProj_apply]; simp

/-- `2 × 2` block-matrix representation `diag(0, I)` of `secondBlockProj n₁ n₂`. -/
theorem secondBlockProj_eq_fromBlocks :
    secondBlockProj n₁ n₂ = Matrix.fromBlocks (0 : Matrix n₁ n₁ ℝ) 0 0 (1 : Matrix n₂ n₂ ℝ) := by
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- Outer product `I_{:, inr} * I_{:, inr}ᵀ` of the second-field column-selection matrix recovers
`secondBlockProj n₁ n₂`. -/
@[grind =] theorem colSelectMatrix_inr_mul_transpose :
    Matrix.colSelectMatrix (n₁ ⊕ n₂) Function.Embedding.inr *
        (Matrix.colSelectMatrix (n₁ ⊕ n₂) Function.Embedding.inr)ᵀ = secondBlockProj n₁ n₂ := by
  rw [Matrix.colSelectMatrix_mul_transpose, ← secondBlockProj_def]

@[simp, grind =] theorem transpose_secondBlockProj :
    (secondBlockProj n₁ n₂)ᵀ = secondBlockProj n₁ n₂ := by
  rw [secondBlockProj_def, Matrix.transpose_rowBlockProj]

/-- `secondBlockProj n₁ n₂` is symmetric. -/
theorem isSymm_secondBlockProj : (secondBlockProj n₁ n₂).IsSymm := transpose_secondBlockProj n₁ n₂

end SecondMaskBasic

section TwoFieldMasksFintype
variable (n₁ n₂ : Type*) [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]

@[simp, grind =] theorem firstBlockProj_mul_self :
    firstBlockProj n₁ n₂ * firstBlockProj n₁ n₂ = firstBlockProj n₁ n₂ := by
  rw [firstBlockProj_def, Matrix.rowBlockProj_mul_self]
@[simp, grind =] theorem secondBlockProj_mul_self :
    secondBlockProj n₁ n₂ * secondBlockProj n₁ n₂ = secondBlockProj n₁ n₂ := by
  rw [secondBlockProj_def, Matrix.rowBlockProj_mul_self]

/-- Complementary partition of unity: the first-field and second-field masks sum to `1`. -/
theorem firstBlockProj_add_secondBlockProj :
    firstBlockProj n₁ n₂ + secondBlockProj n₁ n₂ = 1 := by
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- Complement of the first-field projector equals the second-field projector. -/
theorem one_sub_firstBlockProj : 1 - firstBlockProj n₁ n₂ = secondBlockProj n₁ n₂ := by
  rw [← firstBlockProj_add_secondBlockProj n₁ n₂, add_sub_cancel_left]

/-- Complement of the second-field projector equals the first-field projector. -/
theorem one_sub_secondBlockProj : 1 - secondBlockProj n₁ n₂ = firstBlockProj n₁ n₂ := by
  rw [← firstBlockProj_add_secondBlockProj n₁ n₂, add_sub_cancel_right]

/-- Mutual annihilation: `firstBlockProj n₁ n₂ * secondBlockProj n₁ n₂ = 0`. -/
@[simp, grind =] theorem firstBlockProj_mul_secondBlockProj :
    firstBlockProj n₁ n₂ * secondBlockProj n₁ n₂ = 0 := by
  rw [firstBlockProj_eq_fromBlocks, secondBlockProj_eq_fromBlocks, Matrix.fromBlocks_multiply]; simp

/-- Mutual annihilation: `secondBlockProj n₁ n₂ * firstBlockProj n₁ n₂ = 0`. -/
@[simp, grind =] theorem secondBlockProj_mul_firstBlockProj :
    secondBlockProj n₁ n₂ * firstBlockProj n₁ n₂ = 0 := by
  rw [firstBlockProj_eq_fromBlocks, secondBlockProj_eq_fromBlocks, Matrix.fromBlocks_multiply]; simp

@[simp, grind =] theorem firstBlockProj_mulVec_sumElim (u : n₁ → ℝ) (p : n₂ → ℝ) :
    firstBlockProj n₁ n₂ *ᵥ Sum.elim u p = Sum.elim u (0 : n₂ → ℝ) := by
  rw [firstBlockProj_eq_fromBlocks, Matrix.fromBlocks_mulVec]; simp
@[simp, grind =] theorem secondBlockProj_mulVec_sumElim (u : n₁ → ℝ) (p : n₂ → ℝ) :
    secondBlockProj n₁ n₂ *ᵥ Sum.elim u p = Sum.elim (0 : n₁ → ℝ) p := by
  rw [secondBlockProj_eq_fromBlocks, Matrix.fromBlocks_mulVec]; simp
@[simp, grind =] theorem firstBlockProj_toEuclideanLin_inl
    (z : EuclideanSpace ℝ (n₁ ⊕ n₂)) (i : n₁) :
    ((firstBlockProj n₁ n₂).toEuclideanLin z) (Sum.inl i) = z (Sum.inl i) := by
  simp [firstBlockProj_def, Matrix.rowBlockProj_def, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
@[simp, grind =] theorem firstBlockProj_toEuclideanLin_inr
    (z : EuclideanSpace ℝ (n₁ ⊕ n₂)) (j : n₂) :
    ((firstBlockProj n₁ n₂).toEuclideanLin z) (Sum.inr j) = 0 := by
  simp [firstBlockProj_def, Matrix.rowBlockProj_def, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
@[simp, grind =] theorem secondBlockProj_toEuclideanLin_inl
    (z : EuclideanSpace ℝ (n₁ ⊕ n₂)) (i : n₁) :
    ((secondBlockProj n₁ n₂).toEuclideanLin z) (Sum.inl i) = 0 := by
  simp [secondBlockProj_def, Matrix.rowBlockProj_def, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
@[simp, grind =] theorem secondBlockProj_toEuclideanLin_inr
    (z : EuclideanSpace ℝ (n₁ ⊕ n₂)) (j : n₂) :
    ((secondBlockProj n₁ n₂).toEuclideanLin z) (Sum.inr j) = z (Sum.inr j) := by
  simp [secondBlockProj_def, Matrix.rowBlockProj_def, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]

/-- Squared Euclidean norm of the first-field projection equals the sum of squares over `n₁`. -/
theorem norm_firstBlockProj_toEuclideanLin_sq (z : EuclideanSpace ℝ (n₁ ⊕ n₂)) :
    ‖(firstBlockProj n₁ n₂).toEuclideanLin z‖ ^ 2 = ∑ i : n₁, (z (Sum.inl i)) ^ 2 := by
  rw [firstBlockProj_def, Matrix.norm_rowBlockProj_toEuclideanLin_sq, Finset.sum_map]; rfl

/-- Squared Euclidean norm of the second-field projection equals the sum of squares over `n₂`. -/
theorem norm_secondBlockProj_toEuclideanLin_sq (z : EuclideanSpace ℝ (n₁ ⊕ n₂)) :
    ‖(secondBlockProj n₁ n₂).toEuclideanLin z‖ ^ 2 = ∑ j : n₂, (z (Sum.inr j)) ^ 2 := by
  rw [secondBlockProj_def, Matrix.norm_rowBlockProj_toEuclideanLin_sq, Finset.sum_map]; rfl

/-- Euclidean orthogonality of the first-field and second-field projections. -/
theorem inner_firstBlockProj_secondBlockProj (z : EuclideanSpace ℝ (n₁ ⊕ n₂)) :
    ⟪(firstBlockProj n₁ n₂).toEuclideanLin z, (secondBlockProj n₁ n₂).toEuclideanLin z⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]; simp

/-- Exact Pythagorean norm decomposition of `z : EuclideanSpace ℝ (n₁ ⊕ n₂)` into its first-field
and second-field masked components. -/
theorem norm_sq_eq_firstBlockProj_add_secondBlockProj (z : EuclideanSpace ℝ (n₁ ⊕ n₂)) :
    ‖z‖ ^ 2 = ‖(firstBlockProj n₁ n₂).toEuclideanLin z‖ ^ 2 +
        ‖(secondBlockProj n₁ n₂).toEuclideanLin z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, norm_firstBlockProj_toEuclideanLin_sq,
    norm_secondBlockProj_toEuclideanLin_sq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- First-field projection is norm-nonexpansive on `EuclideanSpace ℝ (n₁ ⊕ n₂)`. -/
theorem norm_firstBlockProj_toEuclideanLin_le (z : EuclideanSpace ℝ (n₁ ⊕ n₂)) :
    ‖(firstBlockProj n₁ n₂).toEuclideanLin z‖ ≤ ‖z‖ := by
  nlinarith [norm_sq_eq_firstBlockProj_add_secondBlockProj n₁ n₂ z,
    sq_nonneg ‖(secondBlockProj n₁ n₂).toEuclideanLin z‖,
    norm_nonneg ((firstBlockProj n₁ n₂).toEuclideanLin z), norm_nonneg z]

/-- Second-field projection is norm-nonexpansive on `EuclideanSpace ℝ (n₁ ⊕ n₂)`. -/
theorem norm_secondBlockProj_toEuclideanLin_le (z : EuclideanSpace ℝ (n₁ ⊕ n₂)) :
    ‖(secondBlockProj n₁ n₂).toEuclideanLin z‖ ≤ ‖z‖ := by
  nlinarith [norm_sq_eq_firstBlockProj_add_secondBlockProj n₁ n₂ z,
    sq_nonneg ‖(firstBlockProj n₁ n₂).toEuclideanLin z‖,
    norm_nonneg ((secondBlockProj n₁ n₂).toEuclideanLin z), norm_nonneg z]

end TwoFieldMasksFintype
end TwoFieldMasks

/-! ### 2. Coupled Stokes Saddle-Point System, Pressure Schur Complement & Residual -/

section StokesSaddlePoint
variable {n_u n_p : Type*}

/-- Coupled `2 × 2` Stokes saddle-point block matrix `[[K, Bᵀ], [B, 0]]` on `n_u ⊕ n_p`,
coupling viscous stiffness `K : Matrix n_u n_u ℝ` and discrete divergence `B : Matrix n_p n_u ℝ`. -/
def stokesMatrix (K : Matrix n_u n_u ℝ) (B : Matrix n_p n_u ℝ) :
    Matrix (n_u ⊕ n_p) (n_u ⊕ n_p) ℝ := Matrix.fromBlocks K Bᵀ B 0

/-- Definitional expansion of `NumericalAnalysis.stokesMatrix`. -/
theorem stokesMatrix_def (K : Matrix n_u n_u ℝ) (B : Matrix n_p n_u ℝ) :
    stokesMatrix K B = Matrix.fromBlocks K Bᵀ B 0 := by rfl

@[simp, grind =] theorem stokesMatrix_inl_inl (K : Matrix n_u n_u ℝ) (B : Matrix n_p n_u ℝ)
    (i j : n_u) : stokesMatrix K B (Sum.inl i) (Sum.inl j) = K i j := by rfl
@[simp, grind =] theorem stokesMatrix_inl_inr (K : Matrix n_u n_u ℝ) (B : Matrix n_p n_u ℝ)
    (i : n_u) (j : n_p) : stokesMatrix K B (Sum.inl i) (Sum.inr j) = B j i := by rfl
@[simp, grind =] theorem stokesMatrix_inr_inl (K : Matrix n_u n_u ℝ) (B : Matrix n_p n_u ℝ)
    (i : n_p) (j : n_u) : stokesMatrix K B (Sum.inr i) (Sum.inl j) = B i j := by rfl
@[simp, grind =] theorem stokesMatrix_inr_inr (K : Matrix n_u n_u ℝ) (B : Matrix n_p n_u ℝ)
    (i j : n_p) : stokesMatrix K B (Sum.inr i) (Sum.inr j) = 0 := by rfl

/-- Block matrix-vector evaluation of `stokesMatrix K B` on `Sum.elim u p`. -/
@[simp, grind =] theorem stokesMatrix_mulVec_sumElim [Fintype n_u] [Fintype n_p]
    (K : Matrix n_u n_u ℝ) (B : Matrix n_p n_u ℝ) (u : n_u → ℝ) (p : n_p → ℝ) :
    stokesMatrix K B *ᵥ Sum.elim u p = Sum.elim (K *ᵥ u + Bᵀ *ᵥ p) (B *ᵥ u) := by
  rw [stokesMatrix_def, Matrix.fromBlocks_mulVec]; simp

/-- Transpose of `stokesMatrix K B` equals `stokesMatrix Kᵀ B`. -/
theorem transpose_stokesMatrix (K : Matrix n_u n_u ℝ) (B : Matrix n_p n_u ℝ) :
    (stokesMatrix K B)ᵀ = stokesMatrix Kᵀ B := by ext (i | i) (j | j) <;> rfl

/-- Whenever `K` is symmetric, the coupled Stokes matrix `stokesMatrix K B` is symmetric. -/
theorem isSymm_stokesMatrix {K : Matrix n_u n_u ℝ} (hK : K.IsSymm) (B : Matrix n_p n_u ℝ) :
    (stokesMatrix K B).IsSymm := by rw [Matrix.IsSymm, transpose_stokesMatrix, hK.eq]

/-- `stokesMatrix K B` coincides with the unstabilized (`S = 0`) case of
`Matrix.stabilizedSaddleMatrix`. -/
theorem stokesMatrix_eq_stabilizedSaddleMatrix (K : Matrix n_u n_u ℝ) (B : Matrix n_p n_u ℝ) :
    stokesMatrix K B = Matrix.stabilizedSaddleMatrix K B 0 := by
  rw [stokesMatrix_def, Matrix.stabilizedSaddleMatrix_def, neg_zero]

/-- Exact pressure Schur-complement reduction for general Stokes right-hand sides `Sum.elim F G`:
when `IsUnit K`, `stokesMatrix K B *ᵥ Sum.elim u p = Sum.elim F G` holds if and only if
`u = K⁻¹ *ᵥ (F - Bᵀ *ᵥ p)` and `Matrix.schurComplement1 K B *ᵥ p = (B * K⁻¹) *ᵥ F - G`. -/
theorem stokesMatrix_mulVec_sumElim_eq_sumElim_iff [Fintype n_u] [Fintype n_p] [DecidableEq n_u]
    {K : Matrix n_u n_u ℝ} (hK : IsUnit K) (B : Matrix n_p n_u ℝ)
    (F : n_u → ℝ) (G : n_p → ℝ) (u : n_u → ℝ) (p : n_p → ℝ) :
    stokesMatrix K B *ᵥ Sum.elim u p = Sum.elim F G ↔
      u = K⁻¹ *ᵥ (F - Bᵀ *ᵥ p) ∧ Matrix.schurComplement1 K B *ᵥ p = (B * K⁻¹) *ᵥ F - G := by
  have hK_det : IsUnit K.det := K.isUnit_iff_isUnit_det.mp hK
  have hK_mul : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv K hK_det
  have hK_inv : K⁻¹ * K = 1 := Matrix.nonsing_inv_mul K hK_det
  have hsum : ∀ (u₁ u₂ : n_u → ℝ) (p₁ p₂ : n_p → ℝ),
      Sum.elim u₁ p₁ = Sum.elim u₂ p₂ ↔ u₁ = u₂ ∧ p₁ = p₂ := fun u₁ u₂ p₁ p₂ ↦
    ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i),
      funext fun j ↦ congrFun h (Sum.inr j)⟩, fun ⟨hu, hp⟩ ↦ by rw [hu, hp]⟩
  rw [stokesMatrix_mulVec_sumElim, hsum]
  have hu_iff : K *ᵥ u + Bᵀ *ᵥ p = F ↔ u = K⁻¹ *ᵥ (F - Bᵀ *ᵥ p) := by
    rw [← eq_sub_iff_add_eq]
    exact ⟨fun h ↦ by rw [← h, Matrix.mulVec_mulVec, hK_inv, Matrix.one_mulVec],
      fun h ↦ by rw [h, Matrix.mulVec_mulVec, hK_mul, Matrix.one_mulVec]⟩
  rw [hu_iff]
  refine and_congr_right fun hu ↦ ?_
  rw [hu, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.schurComplement1_def]
  exact ⟨fun h ↦ by rw [← h, sub_sub_cancel], fun h ↦ by rw [h, sub_sub_cancel]⟩

/-- **Exact Pressure Schur Complement Reduction**: for invertible stiffness `K` and any momentum
forcing `F : n_u → ℝ`, `(u, p)` solves `stokesMatrix K B *ᵥ Sum.elim u p = Sum.elim F 0` if and
only if `u = K⁻¹ *ᵥ (F - Bᵀ *ᵥ p)` and `Matrix.schurComplement1 K B *ᵥ p = (B * K⁻¹) *ᵥ F`. -/
theorem stokesMatrix_mulVec_sumElim_eq_iff [Fintype n_u] [Fintype n_p] [DecidableEq n_u]
    {K : Matrix n_u n_u ℝ} (hK : IsUnit K) (B : Matrix n_p n_u ℝ)
    (F : n_u → ℝ) (u : n_u → ℝ) (p : n_p → ℝ) :
    stokesMatrix K B *ᵥ Sum.elim u p = Sum.elim F 0 ↔
      u = K⁻¹ *ᵥ (F - Bᵀ *ᵥ p) ∧ Matrix.schurComplement1 K B *ᵥ p = (B * K⁻¹) *ᵥ F := by
  simpa only [sub_zero] using stokesMatrix_mulVec_sumElim_eq_sumElim_iff hK B F 0 u p

/-- Block LDU factorization of `stokesMatrix K B` when `IsUnit K`. -/
theorem stokesMatrix_eq_ldu [Fintype n_u] [Fintype n_p] [DecidableEq n_u] [DecidableEq n_p]
    {K : Matrix n_u n_u ℝ} (hK : IsUnit K) (B : Matrix n_p n_u ℝ) :
    stokesMatrix K B = Matrix.fromBlocks 1 0 (B * K⁻¹) 1 *
      Matrix.fromBlocks K 0 0 (-Matrix.schurComplement1 K B) *
      Matrix.fromBlocks 1 (K⁻¹ * Bᵀ) 0 1 := by
  rw [stokesMatrix_eq_stabilizedSaddleMatrix, Matrix.stabilizedSaddleMatrix_eq_ldu B 0 hK,
    Matrix.stabilizedSchur_zero_right]

/-- Determinant formula for `stokesMatrix K B` in terms of `K` and
`Matrix.schurComplement1 K B`. -/
theorem det_stokesMatrix [Fintype n_u] [Fintype n_p] [DecidableEq n_u] [DecidableEq n_p]
    {K : Matrix n_u n_u ℝ} (hK : IsUnit K) (B : Matrix n_p n_u ℝ) :
    (stokesMatrix K B).det = K.det * (-Matrix.schurComplement1 K B).det := by
  rw [stokesMatrix_eq_stabilizedSaddleMatrix, Matrix.det_stabilizedSaddleMatrix B 0 hK,
    Matrix.stabilizedSchur_zero_right]

/-- When `IsUnit K`, `stokesMatrix K B` is invertible iff `Matrix.schurComplement1 K B` is. -/
theorem isUnit_stokesMatrix_iff [Fintype n_u] [Fintype n_p] [DecidableEq n_u] [DecidableEq n_p]
    {K : Matrix n_u n_u ℝ} (hK : IsUnit K) (B : Matrix n_p n_u ℝ) :
    IsUnit (stokesMatrix K B) ↔ IsUnit (Matrix.schurComplement1 K B) := by
  rw [stokesMatrix_eq_stabilizedSaddleMatrix, Matrix.isUnit_stabilizedSaddleMatrix_iff B 0 hK,
    Matrix.stabilizedSchur_zero_right]

/-- When `K` is positive definite, `stokesMatrix K B` is invertible if and only if `B` has full
row rank (discrete inf–sup condition). -/
theorem isUnit_stokesMatrix_iff_hasFullRowRank [Fintype n_u] [Fintype n_p]
    [DecidableEq n_u] [DecidableEq n_p] {K : Matrix n_u n_u ℝ} {B : Matrix n_p n_u ℝ}
    (hK : K.PosDef) : IsUnit (stokesMatrix K B) ↔ B.HasFullRowRank := by
  rw [stokesMatrix_eq_stabilizedSaddleMatrix, Matrix.isUnit_stabilizedSaddleMatrix_zero_iff hK]

/-- When `K` is positive definite and `B` has full row rank, `stokesMatrix K B` is invertible. -/
theorem isUnit_stokesMatrix_of_posDef [Fintype n_u] [Fintype n_p]
    [DecidableEq n_u] [DecidableEq n_p] {K : Matrix n_u n_u ℝ} {B : Matrix n_p n_u ℝ}
    (hK : K.PosDef) (hB : B.HasFullRowRank) : IsUnit (stokesMatrix K B) := by
  rw [stokesMatrix_eq_stabilizedSaddleMatrix]
  exact Matrix.isUnit_stabilizedSaddleMatrix_of_hasFullRowRank hK Matrix.PosSemidef.zero hB

/-- Unique solvability of the coupled Stokes linear system for every right-hand side `rhs` when
`K` is positive definite and `B` has full row rank. -/
theorem existsUnique_stokesMatrix_mulVec_of_posDef [Fintype n_u] [Fintype n_p]
    {K : Matrix n_u n_u ℝ} {B : Matrix n_p n_u ℝ} (hK : K.PosDef) (hB : B.HasFullRowRank)
    (rhs : n_u ⊕ n_p → ℝ) : ∃! z : n_u ⊕ n_p → ℝ, stokesMatrix K B *ᵥ z = rhs := by
  have hrhs : Sum.elim (rhs ∘ Sum.inl) (rhs ∘ Sum.inr) = rhs := by ext (_ | _) <;> rfl
  simpa only [stokesMatrix_eq_stabilizedSaddleMatrix, hrhs] using
    Matrix.existsUnique_stabilizedSaddleMatrix_mulVec_of_posDef hK Matrix.PosSemidef.zero
      (fun _ hBq _ ↦ hB.transpose_mulVec_eq_zero_iff.mp hBq) (rhs ∘ Sum.inl) (rhs ∘ Sum.inr)

/-- Unique solvability of the coupled Stokes operator on `EuclideanSpace ℝ (n_u ⊕ n_p)` when `K`
is positive definite and `B` has full row rank. -/
theorem existsUnique_stokesMatrix_toEuclideanLin_of_posDef [Fintype n_u] [Fintype n_p]
    [DecidableEq n_u] [DecidableEq n_p] {K : Matrix n_u n_u ℝ} {B : Matrix n_p n_u ℝ}
    (hK : K.PosDef) (hB : B.HasFullRowRank) (rhs : EuclideanSpace ℝ (n_u ⊕ n_p)) :
    ∃! z : EuclideanSpace ℝ (n_u ⊕ n_p), (stokesMatrix K B).toEuclideanLin z = rhs := by
  obtain ⟨z₀, hz₀, huniq⟩ := existsUnique_stokesMatrix_mulVec_of_posDef hK hB rhs.ofLp
  exact ⟨WithLp.toLp 2 z₀, WithLp.ofLp_injective 2 hz₀, fun z hz ↦
    WithLp.ofLp_injective 2 (huniq z.ofLp (congrArg WithLp.ofLp hz))⟩

end StokesSaddlePoint

section PrecondLinearResidual
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Preconditioned linear residual `P⁻¹ (A x - b)` on `EuclideanSpace ℝ m` driving the
preconditioned Richardson iteration `x^{k+1} = x^k - P⁻¹ (A x^k - b)`. -/
noncomputable def precondLinearResidual (P A : Matrix m m ℝ) (b x : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ m := P⁻¹.toEuclideanLin (A.toEuclideanLin x - b)

/-- Definitional expansion of `NumericalAnalysis.precondLinearResidual`. -/
theorem precondLinearResidual_def (P A : Matrix m m ℝ) (b x : EuclideanSpace ℝ m) :
    precondLinearResidual P A b x = P⁻¹.toEuclideanLin (A.toEuclideanLin x - b) := by rfl

@[simp, grind =] theorem precondLinearResidual_apply (P A : Matrix m m ℝ)
    (b x : EuclideanSpace ℝ m) :
    precondLinearResidual P A b x = P⁻¹.toEuclideanLin (A.toEuclideanLin x - b) := by rfl

/-- When `P` is invertible, `precondLinearResidual P A b x = 0 ↔ A.toEuclideanLin x = b`. -/
theorem precondLinearResidual_eq_zero_iff {P : Matrix m m ℝ} (hP : IsUnit P)
    (A : Matrix m m ℝ) (b x : EuclideanSpace ℝ m) :
    precondLinearResidual P A b x = 0 ↔ A.toEuclideanLin x = b := by
  have hP_mul : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hP)
  rw [precondLinearResidual_def, ← sub_eq_zero (a := A.toEuclideanLin x)]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  calc A.toEuclideanLin x - b
      = (P * P⁻¹).toEuclideanLin (A.toEuclideanLin x - b) := by
          rw [hP_mul]; simp [Matrix.toEuclideanLin]
    _ = P.toEuclideanLin (P⁻¹.toEuclideanLin (A.toEuclideanLin x - b)) := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    _ = 0 := by rw [h, map_zero]

/-- Fixed points of `x ↦ x - precondLinearResidual P A b x` with invertible `P` coincide with
solutions of `A.toEuclideanLin x = b`. -/
theorem sub_precondLinearResidual_eq_self_iff {P : Matrix m m ℝ} (hP : IsUnit P)
    (A : Matrix m m ℝ) (b x : EuclideanSpace ℝ m) :
    x - precondLinearResidual P A b x = x ↔ A.toEuclideanLin x = b := by
  rw [sub_eq_self, precondLinearResidual_eq_zero_iff hP]

/-- Increment identity for `precondLinearResidual`. -/
theorem precondLinearResidual_sub (P A : Matrix m m ℝ) (b x y : EuclideanSpace ℝ m) :
    precondLinearResidual P A b x - precondLinearResidual P A b y =
      (P⁻¹ * A).toEuclideanLin (x - y) := by
  rw [precondLinearResidual_def, precondLinearResidual_def, ← map_sub, sub_sub_sub_cancel_right,
    ← map_sub]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- Global Lipschitz continuity of `precondLinearResidual P A b` with constant
`‖(P⁻¹ * A).toEuclideanLin.toContinuousLinearMap‖₊`. -/
theorem lipschitzWith_precondLinearResidual (P A : Matrix m m ℝ) (b : EuclideanSpace ℝ m) :
    LipschitzWith ‖(P⁻¹ * A).toEuclideanLin.toContinuousLinearMap‖₊
      (precondLinearResidual P A b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, precondLinearResidual_sub]
  exact (P⁻¹ * A).toEuclideanLin.toContinuousLinearMap.le_opNorm (x - y)

end PrecondLinearResidual

section BlockDiagPrecond
variable {n_u n_p : Type*} [Fintype n_u] [Fintype n_p] [DecidableEq n_u] [DecidableEq n_p]

/-- Block-diagonal matrices commute with `firstBlockProj`. -/
theorem firstBlockProj_mul_fromBlocks_zero (P_u : Matrix n_u n_u ℝ) (P_p : Matrix n_p n_p ℝ) :
    firstBlockProj n_u n_p * Matrix.fromBlocks P_u 0 0 P_p =
      Matrix.fromBlocks P_u 0 0 P_p * firstBlockProj n_u n_p := by
  rw [firstBlockProj_eq_fromBlocks, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp

/-- Block-diagonal matrices commute with `secondBlockProj`. -/
theorem secondBlockProj_mul_fromBlocks_zero (P_u : Matrix n_u n_u ℝ) (P_p : Matrix n_p n_p ℝ) :
    secondBlockProj n_u n_p * Matrix.fromBlocks P_u 0 0 P_p =
      Matrix.fromBlocks P_u 0 0 P_p * secondBlockProj n_u n_p := by
  rw [secondBlockProj_eq_fromBlocks, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp

/-- Under invertible velocity and pressure preconditioner blocks `P_u` and `P_p`, the
block-diagonally preconditioned Stokes residual vanishes at `z` if and only if `z` solves the
coupled Stokes system `(stokesMatrix K B).toEuclideanLin z = rhs`. -/
theorem precondLinearResidual_fromBlocks_stokesMatrix_eq_zero_iff
    {P_u : Matrix n_u n_u ℝ} {P_p : Matrix n_p n_p ℝ} (hPu : IsUnit P_u) (hPp : IsUnit P_p)
    (K : Matrix n_u n_u ℝ) (B : Matrix n_p n_u ℝ) (rhs z : EuclideanSpace ℝ (n_u ⊕ n_p)) :
    precondLinearResidual (Matrix.fromBlocks P_u 0 0 P_p) (stokesMatrix K B) rhs z = 0 ↔
      (stokesMatrix K B).toEuclideanLin z = rhs :=
  precondLinearResidual_eq_zero_iff (Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨hPu, hPp⟩)
    (stokesMatrix K B) rhs z

private lemma precondLinearResidual_fromBlocks_stokesMatrix_eq
    {P_u : Matrix n_u n_u ℝ} {P_p : Matrix n_p n_p ℝ} (hPu : IsUnit P_u) (hPp : IsUnit P_p)
    (K : Matrix n_u n_u ℝ) (B : Matrix n_p n_u ℝ) (F u : n_u → ℝ) (p : n_p → ℝ) :
    precondLinearResidual (Matrix.fromBlocks P_u 0 0 P_p) (stokesMatrix K B)
        (WithLp.toLp 2 (Sum.elim F 0)) (WithLp.toLp 2 (Sum.elim u p)) =
      WithLp.toLp 2 (Sum.elim (P_u⁻¹ *ᵥ (K *ᵥ u + Bᵀ *ᵥ p - F)) (P_p⁻¹ *ᵥ (B *ᵥ u))) := by
  have hinv : (Matrix.fromBlocks P_u 0 0 P_p)⁻¹ = Matrix.fromBlocks P_u⁻¹ 0 0 P_p⁻¹ := by
    rw [Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff P_u 0 P_p (iff_of_true hPu hPp),
      Matrix.mul_zero, Matrix.zero_mul, neg_zero]
  apply WithLp.ofLp_injective 2
  change (Matrix.fromBlocks P_u 0 0 P_p)⁻¹ *ᵥ
      (stokesMatrix K B *ᵥ Sum.elim u p - Sum.elim F 0) =
    Sum.elim (P_u⁻¹ *ᵥ (K *ᵥ u + Bᵀ *ᵥ p - F)) (P_p⁻¹ *ᵥ (B *ᵥ u))
  have hsub : Sum.elim (K *ᵥ u + Bᵀ *ᵥ p) (B *ᵥ u) - Sum.elim F 0 =
      Sum.elim (K *ᵥ u + Bᵀ *ᵥ p - F) (B *ᵥ u) := by
    ext (i | j) <;> simp
  rw [hinv, stokesMatrix_mulVec_sumElim, hsub, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add]

/-- Applying the velocity mask `(firstBlockProj n_u n_p).toEuclideanLin` to the block-diagonally
preconditioned Stokes residual isolates the preconditioned momentum residual
`P_u⁻¹ *ᵥ (K *ᵥ u + Bᵀ *ᵥ p - F)` on the velocity block. -/
theorem firstBlockProj_precondLinearResidual_fromBlocks_stokesMatrix
    {P_u : Matrix n_u n_u ℝ} {P_p : Matrix n_p n_p ℝ} (hPu : IsUnit P_u) (hPp : IsUnit P_p)
    (K : Matrix n_u n_u ℝ) (B : Matrix n_p n_u ℝ) (F u : n_u → ℝ) (p : n_p → ℝ) :
    (firstBlockProj n_u n_p).toEuclideanLin
        (precondLinearResidual (Matrix.fromBlocks P_u 0 0 P_p) (stokesMatrix K B)
          (WithLp.toLp 2 (Sum.elim F 0)) (WithLp.toLp 2 (Sum.elim u p))) =
      WithLp.toLp 2 (Sum.elim (P_u⁻¹ *ᵥ (K *ᵥ u + Bᵀ *ᵥ p - F)) 0) := by
  rw [precondLinearResidual_fromBlocks_stokesMatrix_eq hPu hPp]
  exact WithLp.ofLp_injective 2 (firstBlockProj_mulVec_sumElim n_u n_p _ _)

/-- Applying the pressure mask `(secondBlockProj n_u n_p).toEuclideanLin` to the block-diagonally
preconditioned Stokes residual isolates the preconditioned divergence residual
`P_p⁻¹ *ᵥ (B *ᵥ u)` on the pressure block. -/
theorem secondBlockProj_precondLinearResidual_fromBlocks_stokesMatrix
    {P_u : Matrix n_u n_u ℝ} {P_p : Matrix n_p n_p ℝ} (hPu : IsUnit P_u) (hPp : IsUnit P_p)
    (K : Matrix n_u n_u ℝ) (B : Matrix n_p n_u ℝ) (F u : n_u → ℝ) (p : n_p → ℝ) :
    (secondBlockProj n_u n_p).toEuclideanLin
        (precondLinearResidual (Matrix.fromBlocks P_u 0 0 P_p) (stokesMatrix K B)
          (WithLp.toLp 2 (Sum.elim F 0)) (WithLp.toLp 2 (Sum.elim u p))) =
      WithLp.toLp 2 (Sum.elim (0 : n_u → ℝ) (P_p⁻¹ *ᵥ (B *ᵥ u))) := by
  rw [precondLinearResidual_fromBlocks_stokesMatrix_eq hPu hPp]
  exact WithLp.ofLp_injective 2 (secondBlockProj_mulVec_sumElim n_u n_p _ _)

end BlockDiagPrecond

section StokesBenchmarkExample

/-- Concrete `2 × 2` SPD velocity stiffness benchmark matrix `diag(2, 2)`. -/
def stokesVelExample : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 2]
/-- Concrete `1 × 2` full-row-rank discrete divergence benchmark matrix `[[1, 0]]`. -/
def stokesDivExample : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
/-- Definitional expansion of `NumericalAnalysis.stokesVelExample`. -/
theorem stokesVelExample_def : stokesVelExample = Matrix.diagonal ![2, 2] := by rfl
/-- Definitional expansion of `NumericalAnalysis.stokesDivExample`. -/
theorem stokesDivExample_def : stokesDivExample = Matrix.of ![![1, 0]] := by rfl
@[simp, grind =] theorem stokesVelExample_apply (i j : Fin 2) :
    stokesVelExample i j = if i = j then (![2, 2] : Fin 2 → ℝ) i else 0 := by
  rw [stokesVelExample_def, Matrix.diagonal_apply]
@[simp, grind =] theorem stokesDivExample_apply (i : Fin 1) (j : Fin 2) :
    stokesDivExample i j = (![![1, 0]] : Fin 1 → Fin 2 → ℝ) i j := by rfl

/-- `stokesVelExample` is symmetric positive definite. -/
theorem posDef_stokesVelExample : stokesVelExample.PosDef := by
  rw [stokesVelExample_def]; refine Matrix.PosDef.diagonal fun i ↦ ?_; fin_cases i <;> norm_num

/-- `stokesDivExample` has full row rank. -/
theorem hasFullRowRank_stokesDivExample : stokesDivExample.HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_surjective_mulVec]; intro y; refine ⟨![y 0, 0], ?_⟩
  ext i; fin_cases i; simp [stokesDivExample_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Positive definiteness of `Matrix.schurComplement1 stokesVelExample stokesDivExample`. -/
theorem posDef_schurComplement1_stokesExample :
    (Matrix.schurComplement1 stokesVelExample stokesDivExample).PosDef :=
  posDef_stokesVelExample.posDef_schurComplement1 hasFullRowRank_stokesDivExample

/-- Nonsingularity of `stokesMatrix stokesVelExample stokesDivExample` on `Fin 2 ⊕ Fin 1`. -/
theorem isUnit_stokesMatrix_stokesExample :
    IsUnit (stokesMatrix stokesVelExample stokesDivExample) :=
  isUnit_stokesMatrix_of_posDef posDef_stokesVelExample hasFullRowRank_stokesDivExample

/-- Sharpness negative witness on `Fin 2 ⊕ Fin 1`: replacing `stokesDivExample` by the
rank-deficient zero divergence matrix `0 : Matrix (Fin 1) (Fin 2) ℝ` destroys invertibility. -/
theorem not_isUnit_stokesMatrix_zero_div :
    ¬ IsUnit (stokesMatrix stokesVelExample (0 : Matrix (Fin 1) (Fin 2) ℝ)) := by
  rw [isUnit_stokesMatrix_iff posDef_stokesVelExample.isUnit, Matrix.schurComplement1_def,
    Matrix.zero_mul, Matrix.zero_mul]
  intro h0
  have hdet : IsUnit (0 : Matrix (Fin 1) (Fin 1) ℝ).det :=
    (0 : Matrix (Fin 1) (Fin 1) ℝ).isUnit_iff_isUnit_det.mp h0
  simp at hdet

end StokesBenchmarkExample

/-! ### 3. `p`-Laplace Preconditioned Fixed-Point Equivalence & Lipschitz Transfer -/

section LaplacePrecond
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Laplace-stabilized preconditioned nonlinear residual `T(u) = β⁻¹ • M⁻¹ (F u)` on
`EuclideanSpace ℝ n` driving the quasi-Newton fixed-point update `u^{k+1} = u^k - T(u^k)`. -/
noncomputable def laplacePrecondResidual (β : ℝ) (M : Matrix n n ℝ)
    (F : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (u : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ n := β⁻¹ • M⁻¹.toEuclideanLin (F u)

/-- Definitional expansion of `NumericalAnalysis.laplacePrecondResidual`. -/
theorem laplacePrecondResidual_def (β : ℝ) (M : Matrix n n ℝ)
    (F : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (u : EuclideanSpace ℝ n) :
    laplacePrecondResidual β M F u = β⁻¹ • M⁻¹.toEuclideanLin (F u) := by rfl

@[simp, grind =] theorem laplacePrecondResidual_apply (β : ℝ) (M : Matrix n n ℝ)
    (F : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (u : EuclideanSpace ℝ n) :
    laplacePrecondResidual β M F u = β⁻¹ • M⁻¹.toEuclideanLin (F u) := by rfl

/-- For nonzero stabilization parameter `β ≠ 0` and invertible preconditioner `M`,
`laplacePrecondResidual β M F u = 0` holds if and only if `F u = 0`. -/
theorem laplacePrecondResidual_eq_zero_iff {β : ℝ} {M : Matrix n n ℝ} (hβ : β ≠ 0) (hM : IsUnit M)
    (F : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (u : EuclideanSpace ℝ n) :
    laplacePrecondResidual β M F u = 0 ↔ F u = 0 := by
  have hM_mul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM)
  rw [laplacePrecondResidual_def, smul_eq_zero, inv_eq_zero, or_iff_right hβ]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  calc F u = (M * M⁻¹).toEuclideanLin (F u) := by rw [hM_mul]; simp [Matrix.toEuclideanLin]
    _ = M.toEuclideanLin (M⁻¹.toEuclideanLin (F u)) := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    _ = 0 := by rw [h, map_zero]

/-- Fixed points of `u ↦ u - laplacePrecondResidual β M F u` (`β ≠ 0`, `IsUnit M`) coincide with
zeros of `F`. -/
theorem sub_laplacePrecondResidual_eq_self_iff {β : ℝ} {M : Matrix n n ℝ} (hβ : β ≠ 0)
    (hM : IsUnit M) (F : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (u : EuclideanSpace ℝ n) :
    u - laplacePrecondResidual β M F u = u ↔ F u = 0 := by
  rw [sub_eq_self, laplacePrecondResidual_eq_zero_iff hβ hM]

/-- **Lipschitz transfer for the Laplace-stabilized residual**: if `F` is `L_F`-Lipschitz on
`EuclideanSpace ℝ n`, then `laplacePrecondResidual β M F` is Lipschitz with constant
`‖β⁻¹‖₊ * ‖M⁻¹.toEuclideanLin.toContinuousLinearMap‖₊ * L_F`. -/
theorem lipschitzWith_laplacePrecondResidual (β : ℝ) (M : Matrix n n ℝ)
    {F : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {L_F : ℝ≥0} (hF : LipschitzWith L_F F) :
    LipschitzWith (‖β⁻¹‖₊ * ‖M⁻¹.toEuclideanLin.toContinuousLinearMap‖₊ * L_F)
      (laplacePrecondResidual β M F) := by
  let T := M⁻¹.toEuclideanLin.toContinuousLinearMap
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, laplacePrecondResidual_def, laplacePrecondResidual_def,
    ← smul_sub, norm_smul]
  have hT : ‖M⁻¹.toEuclideanLin (F u) - M⁻¹.toEuclideanLin (F v)‖ ≤ ‖T‖ * ‖F u - F v‖ := by
    rw [← map_sub]; exact T.le_opNorm (F u - F v)
  have hF_le : ‖F u - F v‖ ≤ (L_F : ℝ) * ‖u - v‖ := by
    simpa only [dist_eq_norm] using hF.dist_le_mul u v
  calc ‖β⁻¹‖ * ‖M⁻¹.toEuclideanLin (F u) - M⁻¹.toEuclideanLin (F v)‖
      ≤ ‖β⁻¹‖ * (‖T‖ * ‖F u - F v‖) := by gcongr
    _ ≤ ‖β⁻¹‖ * (‖T‖ * ((L_F : ℝ) * ‖u - v‖)) := by gcongr
    _ = ↑(‖β⁻¹‖₊ * ‖T‖₊ * L_F) * ‖u - v‖ := by simp only [NNReal.coe_mul, coe_nnNorm]; ring

end LaplacePrecond

/-! ### 4. Bidomain Coupled Residual & Transmembrane Elliptic Cancellation -/

section Bidomain
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Coupled discrete Bidomain residual `(K_e u_e + R (u_e - u_i), K_i u_i - R (u_e - u_i))` on
`E × E`, coupling linear elliptic conductivity operators `K_e, K_i : E →ₗ[ℝ] E` via opposite-sign
transmembrane reaction `R (u_e - u_i)`. -/
def bidomainResidual (K_e K_i : E →ₗ[ℝ] E) (R : E → E) (u : E × E) : E × E :=
  (K_e u.1 + R (u.1 - u.2), K_i u.2 - R (u.1 - u.2))

/-- Definitional expansion of `NumericalAnalysis.bidomainResidual`. -/
theorem bidomainResidual_def (K_e K_i : E →ₗ[ℝ] E) (R : E → E) (u : E × E) :
    bidomainResidual K_e K_i R u = (K_e u.1 + R (u.1 - u.2), K_i u.2 - R (u.1 - u.2)) := by rfl

@[simp, grind =] theorem bidomainResidual_fst (K_e K_i : E →ₗ[ℝ] E) (R : E → E) (u : E × E) :
    (bidomainResidual K_e K_i R u).1 = K_e u.1 + R (u.1 - u.2) := by rfl
@[simp, grind =] theorem bidomainResidual_snd (K_e K_i : E →ₗ[ℝ] E) (R : E → E) (u : E × E) :
    (bidomainResidual K_e K_i R u).2 = K_i u.2 - R (u.1 - u.2) := by rfl

/-- Zero characterization of `bidomainResidual`. -/
theorem bidomainResidual_eq_zero_iff (K_e K_i : E →ₗ[ℝ] E) (R : E → E) (u : E × E) :
    bidomainResidual K_e K_i R u = 0 ↔
      K_e u.1 + R (u.1 - u.2) = 0 ∧ K_i u.2 - R (u.1 - u.2) = 0 := by rw [Prod.ext_iff]; simp

/-- Damped Picard fixed-point equivalence for the Bidomain system (`ω ≠ 0`). -/
theorem sub_smul_bidomainResidual_eq_self_iff {ω : ℝ} (hω : ω ≠ 0)
    (K_e K_i : E →ₗ[ℝ] E) (R : E → E) (u : E × E) :
    u - ω • bidomainResidual K_e K_i R u = u ↔
      K_e u.1 + R (u.1 - u.2) = 0 ∧ K_i u.2 - R (u.1 - u.2) = 0 := by
  rw [sub_eq_self, smul_eq_zero, or_iff_right hω, bidomainResidual_eq_zero_iff]

/-- Undamped Picard fixed-point equivalence `u - bidomainResidual K_e K_i R u = u`. -/
theorem sub_bidomainResidual_eq_self_iff (K_e K_i : E →ₗ[ℝ] E) (R : E → E) (u : E × E) :
    u - bidomainResidual K_e K_i R u = u ↔
      K_e u.1 + R (u.1 - u.2) = 0 ∧ K_i u.2 - R (u.1 - u.2) = 0 := by
  simpa only [one_smul] using sub_smul_bidomainResidual_eq_self_iff one_ne_zero K_e K_i R u

/-- **Exact Transmembrane Elliptic Conservation Identity**: adding the extracellular and
intracellular Bidomain residuals cancels the nonlinear transmembrane coupling `R (u.1 - u.2)`
identically, leaving the purely linear elliptic sum `K_e u.1 + K_i u.2`. -/
theorem bidomainResidual_fst_add_snd (K_e K_i : E →ₗ[ℝ] E) (R : E → E) (u : E × E) :
    (bidomainResidual K_e K_i R u).1 + (bidomainResidual K_e K_i R u).2 = K_e u.1 + K_i u.2 := by
  rw [bidomainResidual_fst, bidomainResidual_snd]; abel

/-- When the extracellular stiffness operator is a linear equivalence `e_e : E ≃ₗ[ℝ] E`, vanishing
of the summed Bidomain residual uniquely determines `u.1 = -e_e.symm (K_i u.2)` from `u.2`. -/
theorem bidomainResidual_fst_add_snd_eq_zero_iff_fst_eq (e_e : E ≃ₗ[ℝ] E) (K_i : E →ₗ[ℝ] E)
    (R : E → E) (u : E × E) :
    (bidomainResidual e_e.toLinearMap K_i R u).1 +
        (bidomainResidual e_e.toLinearMap K_i R u).2 = 0 ↔ u.1 = -e_e.symm (K_i u.2) := by
  rw [bidomainResidual_fst_add_snd, LinearEquiv.coe_coe, add_eq_zero_iff_eq_neg,
    ← map_neg e_e.symm]
  exact ⟨fun h ↦ by simpa only [e_e.symm_apply_apply] using congrArg e_e.symm h,
    fun h ↦ by simpa only [e_e.apply_symm_apply, map_neg] using congrArg e_e h⟩

/-- Exact reduction of `bidomainResidual e_e.toLinearMap K_i R u = 0` to a single intracellular
nonlinear equation together with `u.1 = -e_e.symm (K_i u.2)`. -/
theorem bidomainResidual_eq_zero_iff_reduced_snd (e_e : E ≃ₗ[ℝ] E) (K_i : E →ₗ[ℝ] E)
    (R : E → E) (u : E × E) :
    bidomainResidual e_e.toLinearMap K_i R u = 0 ↔
      u.1 = -e_e.symm (K_i u.2) ∧ K_i u.2 - R (-e_e.symm (K_i u.2) - u.2) = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hu₁, h₂⟩ ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := (bidomainResidual_eq_zero_iff _ _ _ _).mp h
    have hsum : (bidomainResidual e_e.toLinearMap K_i R u).1 +
        (bidomainResidual e_e.toLinearMap K_i R u).2 = 0 := by
      rw [bidomainResidual_fst, bidomainResidual_snd, h₁, h₂, add_zero]
    have hu₁ := (bidomainResidual_fst_add_snd_eq_zero_iff_fst_eq e_e K_i R u).mp hsum
    exact ⟨hu₁, hu₁ ▸ h₂⟩
  · rw [bidomainResidual_eq_zero_iff]
    refine ⟨?_, hu₁.symm ▸ h₂⟩
    have he : e_e.toLinearMap u.1 = -K_i u.2 := by
      rw [hu₁, LinearEquiv.coe_coe, map_neg, e_e.apply_symm_apply]
    rw [he, hu₁]; exact neg_add_eq_zero.mpr (sub_eq_zero.mp h₂)

/-- Exact symmetric reduction of `bidomainResidual K_e e_i.toLinearMap R u = 0` to a single
extracellular nonlinear equation together with `u.2 = -e_i.symm (K_e u.1)`. -/
theorem bidomainResidual_eq_zero_iff_reduced_fst (K_e : E →ₗ[ℝ] E) (e_i : E ≃ₗ[ℝ] E)
    (R : E → E) (u : E × E) :
    bidomainResidual K_e e_i.toLinearMap R u = 0 ↔
      u.2 = -e_i.symm (K_e u.1) ∧ K_e u.1 + R (u.1 + e_i.symm (K_e u.1)) = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hu₂, h₁⟩ ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := (bidomainResidual_eq_zero_iff _ _ _ _).mp h
    have hsum : K_e u.1 + e_i u.2 = 0 := by
      have hs := bidomainResidual_fst_add_snd K_e e_i.toLinearMap R u
      rw [bidomainResidual_fst, bidomainResidual_snd, h₁, h₂, add_zero, LinearEquiv.coe_coe] at hs
      exact hs.symm
    have hu₂ : u.2 = -e_i.symm (K_e u.1) := by
      have heq : e_i u.2 = -K_e u.1 := eq_neg_of_add_eq_zero_right hsum
      simpa only [e_i.symm_apply_apply, map_neg] using congrArg e_i.symm heq
    exact ⟨hu₂, by simpa only [hu₂, sub_neg_eq_add] using h₁⟩
  · rw [bidomainResidual_eq_zero_iff]
    have hsub : u.1 - u.2 = u.1 + e_i.symm (K_e u.1) := by rw [hu₂, sub_neg_eq_add]
    refine ⟨hsub ▸ h₁, ?_⟩
    have hi : e_i.toLinearMap u.2 = -K_e u.1 := by
      rw [hu₂, LinearEquiv.coe_coe, map_neg, e_i.apply_symm_apply]
    rw [hi, hsub, eq_neg_of_add_eq_zero_right h₁, sub_self]

end Bidomain

/-! ### 5. Stationary Navier–Stokes Oseen–Picard Velocity-Mask Fixed-Point Equivalence -/

section OseenPicard
variable {E_u E_p : Type*}

/-- Coupled stationary Navier–Stokes Oseen–Picard solution operator `(u, p) ↦ (S_u u, S_p u)`,
modeling the linearized Oseen saddle-point solve whose output `(u^{k+1}, p^{k+1})` depends on
`(u^k, p^k)` solely through the convective velocity `u^k`. -/
def oseenPicardMap (S_u : E_u → E_u) (S_p : E_u → E_p) (z : E_u × E_p) : E_u × E_p :=
  (S_u z.1, S_p z.1)
/-- Definitional expansion of `NumericalAnalysis.oseenPicardMap`. -/
theorem oseenPicardMap_def (S_u : E_u → E_u) (S_p : E_u → E_p) (z : E_u × E_p) :
    oseenPicardMap S_u S_p z = (S_u z.1, S_p z.1) := by rfl
@[simp, grind =] theorem oseenPicardMap_apply (S_u : E_u → E_u) (S_p : E_u → E_p) (z : E_u × E_p) :
    oseenPicardMap S_u S_p z = (S_u z.1, S_p z.1) := by rfl
/-- Velocity projection of `oseenPicardMap S_u S_p z`. -/
theorem oseenPicardMap_fst (S_u : E_u → E_u) (S_p : E_u → E_p) (z : E_u × E_p) :
    (oseenPicardMap S_u S_p z).1 = S_u z.1 := by rfl
/-- Pressure projection of `oseenPicardMap S_u S_p z`. -/
theorem oseenPicardMap_snd (S_u : E_u → E_u) (S_p : E_u → E_p) (z : E_u × E_p) :
    (oseenPicardMap S_u S_p z).2 = S_p z.1 := by rfl

/-- Every positive iterate `(oseenPicardMap S_u S_p)^[k + 1] z` depends solely on `z.1` and equals
`(S_u^[k + 1] z.1, S_p (S_u^[k] z.1))`. -/
theorem oseenPicardMap_iterate_succ (S_u : E_u → E_u) (S_p : E_u → E_p) (k : ℕ) (z : E_u × E_p) :
    (oseenPicardMap S_u S_p)^[k + 1] z = (S_u^[k + 1] z.1, S_p (S_u^[k] z.1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply' (oseenPicardMap S_u S_p) (k + 1) z, ih, oseenPicardMap_apply,
      ← Function.iterate_succ_apply' S_u (k + 1) z.1]

/-- **Oseen–Picard Velocity-Mask Fixed-Point Equivalence**: `z = (u, p)` is a coupled fixed point
of `oseenPicardMap S_u S_p` if and only if `u` is a fixed point of `S_u` and `p = S_p u`. -/
theorem isFixedPt_oseenPicardMap_iff (S_u : E_u → E_u) (S_p : E_u → E_p) (z : E_u × E_p) :
    Function.IsFixedPt (oseenPicardMap S_u S_p) z ↔
      Function.IsFixedPt S_u z.1 ∧ z.2 = S_p z.1 := by
  simp [Function.IsFixedPt, Prod.ext_iff, eq_comm]

/-- Vanishing of the velocity-masked Oseen–Picard residual `z.1 - (oseenPicardMap S_u S_p z).1` is
necessary and sufficient for `z.1` to be a fixed point of `S_u`. -/
theorem oseenPicardMap_velocity_residual_eq_zero_iff [AddCommGroup E_u]
    (S_u : E_u → E_u) (S_p : E_u → E_p) (z : E_u × E_p) :
    z.1 - (oseenPicardMap S_u S_p z).1 = 0 ↔ Function.IsFixedPt S_u z.1 := by
  simp [Function.IsFixedPt, sub_eq_zero, eq_comm]

/-- Vanishing of the pressure-masked Oseen–Picard residual `z.2 - (oseenPicardMap S_u S_p z).2`
merely enforces the slave relation `z.2 = S_p z.1` without constraining the velocity residual. -/
theorem oseenPicardMap_pressure_residual_eq_zero_iff [AddCommGroup E_p]
    (S_u : E_u → E_u) (S_p : E_u → E_p) (z : E_u × E_p) :
    z.2 - (oseenPicardMap S_u S_p z).2 = 0 ↔ z.2 = S_p z.1 := by simp [sub_eq_zero]

/-- **Pressure-Mask Insufficiency for Oseen–Picard Navier–Stokes**: on any nontrivial velocity
space `[Nontrivial E_u]` and additive pressure group `[AddCommGroup E_p]`, there exist operators
`S_u : E_u → E_u`, `S_p : E_u → E_p` (admitting a unique coupled fixed point) and a state
`z : E_u × E_p` whose pressure-only residual vanishes identically
(`z.2 - (oseenPicardMap S_u S_p z).2 = 0`) while `z` is not a fixed point of
`oseenPicardMap S_u S_p`. -/
theorem exists_pressure_residual_zero_not_isFixedPt_oseenPicardMap
    [Nontrivial E_u] [AddCommGroup E_p] :
    ∃ (S_u : E_u → E_u) (S_p : E_u → E_p) (z : E_u × E_p),
      (∃! w : E_u × E_p, Function.IsFixedPt (oseenPicardMap S_u S_p) w) ∧
        z.2 - (oseenPicardMap S_u S_p z).2 = 0 ∧
        ¬ Function.IsFixedPt (oseenPicardMap S_u S_p) z := by
  obtain ⟨u₀, u₁, hne⟩ := exists_pair_ne E_u
  refine ⟨fun _ ↦ u₁, fun _ ↦ 0, (u₀, 0), ?_, by simp, ?_⟩
  · refine ⟨(u₁, 0), by simp [Function.IsFixedPt], fun w hw ↦ ?_⟩
    obtain ⟨hw₁, hw₂⟩ := (isFixedPt_oseenPicardMap_iff _ _ w).mp hw
    exact Prod.ext hw₁.symm hw₂
  · rw [isFixedPt_oseenPicardMap_iff]
    exact fun ⟨hu, _⟩ ↦ hne hu.symm

end OseenPicard

end Papers.arxiv_2505_08587
