module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nordström, "Open Boundary Conditions
   for Nonlinear Initial Boundary Value Problems", arXiv:2503.05883v1,
   https://arxiv.org/abs/2503.05883v1, DOI: https://doi.org/10.1016/j.jcp.2025.113909. Original
   paper copyright (c) 2025 Jan Nordström (retained under CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Symmetrization, Characteristic Splitting, and Inertia of Boundary Flux Matrices

This module formalizes the boundary-matrix linear algebra underlying the energy-stable open
boundary condition framework of Jan Nordström, *Open Boundary Conditions for Nonlinear Initial
Boundary Value Problems* (`arXiv:2503.05883`):

1. **Symmetrization of boundary flux matrices**: decomposing a square real matrix $M$ via its
   symmetric part $\tilde{A} = \frac{1}{2}(M + M^{\mathrm{T}})$ and showing that the
   skew-symmetric part vanishes identically in the quadratic form $u^{\mathrm{T}} M u =
   u^{\mathrm{T}} \tilde{A} u$.
2. **Nonnegative/negative diagonal splitting and characteristic projections**: splitting a real
   diagonal $\Lambda = \mathrm{diag}(d_i)$ into its nonnegative part $\Lambda^+$ (including zero
   diagonal entries) and strictly negative part $\Lambda^-$, together with entrywise square-root
   diagonals $\sqrt{\Lambda^+}$ and $\sqrt{|\Lambda^-|}$, reduced characteristic index subtypes
   `Matrix.PosIndex` and `Matrix.NegIndex`, coordinate selection matrices $I^+$ (`Matrix.posProj`)
   and $I^-$ (`Matrix.negProj`), and reduced diagonal matrices.
3. **Square-root characteristic factors and quadratic-form decompositions**: both the full
   $\iota \times \iota$ factors $A^+ = \sqrt{\Lambda^+} T^{-1}$, $A^- = \sqrt{|\Lambda^-|} T^{-1}$
   and the reduced characteristic factors, proving the congruence quadratic-form splittings and
   difference-of-squares factorizations together with the penalty-matrix transpose identities
   $(I^- T^{-1})^{\mathrm{T}} \sqrt{|\Lambda^-\rvert} = (A_{\mathrm{red}}^-)^{\mathrm{T}}$ and
   $(T^{-1})^{\mathrm{T}} \sqrt{|\Lambda^-\rvert} = (A^-)^{\mathrm{T}}$.
4. **Sylvester's law of inertia for congruence diagonalizations**: invariance of the numbers of
   strictly positive, strictly negative, zero, and nonnegative diagonal entries across all
   invertible congruence diagonalizations $T^{\mathrm{T}} \tilde{A} T = \mathrm{diag}(d)$,
   identification with the quadratic-form inertia indices `sigPos` and `sigNeg` and with the
   eigenvalue sign counts of $\tilde{A}$, orthogonal eigenvector diagonalization where
   $U^{-1} = U^{\mathrm{T}}$, and concrete finite-dimensional witnesses for non-orthogonal
   congruences ($T^{-1} \neq T^{\mathrm{T}}$) and zero-eigenvalue characteristic splitting.

## Main declarations

* **Symmetrization**:
  `Matrix.symmetrize`, `Matrix.symmetrize_def`, `Matrix.symmetrize_apply`,
  `Matrix.isSymm_symmetrize`, `Matrix.IsSymm.symmetrize_eq`, `Matrix.symmetrize_transpose`,
  `Matrix.symmetrize_idem`, `Matrix.dotProduct_sub_transpose_mulVec_self`,
  `Matrix.dotProduct_symmetrize_mulVec`.
* **Diagonal parts, characteristic projections, and reduced diagonals**:
  `Matrix.posPartDiag`, `Matrix.negPartDiag`, `Matrix.sqrtPosDiag`, `Matrix.sqrtAbsNegDiag`,
  `Matrix.posPartDiag_add_negPartDiag`, `Matrix.posSemidef_posPartDiag`,
  `Matrix.posSemidef_neg_negPartDiag`, `Matrix.posSemidef_sqrtPosDiag`,
  `Matrix.posSemidef_sqrtAbsNegDiag`, `Matrix.sqrtPosDiag_mul_self`,
  `Matrix.sqrtAbsNegDiag_mul_self`, `Matrix.PosIndex`, `Matrix.NegIndex`, `Matrix.posProj`,
  `Matrix.negProj`, `Matrix.posProj_mulVec`, `Matrix.negProj_mulVec`, `Matrix.reducedPosDiag`,
  `Matrix.reducedNegDiag`, `Matrix.sqrtReducedPosDiag`, `Matrix.sqrtAbsReducedNegDiag`,
  `Matrix.posSemidef_reducedPosDiag`, `Matrix.posDef_neg_reducedNegDiag`,
  `Matrix.sqrtReducedPosDiag_mul_self`, `Matrix.sqrtAbsReducedNegDiag_mul_self`,
  `Matrix.transpose_posProj_mul_posProj_add_transpose_negProj_mul_negProj`,
  `Matrix.transpose_posProj_mul_reducedPosDiag_mul_posProj`,
  `Matrix.transpose_negProj_mul_reducedNegDiag_mul_negProj`.
* **Square-root characteristic factors and quadratic-form factorizations**:
  `Matrix.posCharFactor`, `Matrix.negCharFactor`, `Matrix.reducedPosCharFactor`,
  `Matrix.reducedNegCharFactor`, `Matrix.posProj_mul_posCharFactor`,
  `Matrix.negProj_mul_negCharFactor`, `Matrix.transpose_posProj_mul_reducedPosCharFactor`,
  `Matrix.transpose_negProj_mul_reducedNegCharFactor`, `Matrix.dotProduct_congrDiag_eq`,
  `Matrix.dotProduct_congrDiag_eq_pos_add_neg`, `Matrix.dotProduct_reducedPosDiag_posProj_mulVec`,
  `Matrix.dotProduct_reducedNegDiag_negProj_mulVec`,
  `Matrix.dotProduct_congrDiag_eq_reduced_pos_add_neg`,
  `Matrix.dotProduct_congrDiag_eq_charFactor_sub`,
  `Matrix.dotProduct_congrDiag_eq_reducedCharFactor_sub`,
  `Matrix.transpose_negProj_mul_inv_mul_sqrtAbsReducedNegDiag`,
  `Matrix.transpose_inv_mul_sqrtAbsNegDiag`,
  `Matrix.transpose_posProj_mul_inv_mul_sqrtReducedPosDiag`,
  `Matrix.transpose_inv_mul_sqrtPosDiag`.
* **Sylvester's law of inertia and witnesses**:
  `Matrix.isSymm_of_congrDiag`, `Matrix.IsSymm.eigenvalues`, `Matrix.IsSymm.eigenvectorUnitary`,
  `Matrix.IsSymm.isUnit_eigenvectorUnitary`, `Matrix.IsSymm.inv_eigenvectorUnitary`,
  `Matrix.IsSymm.transpose_eigenvectorUnitary_mul_self_mul`,
  `Matrix.card_pos_congrDiag_eq_sigPos`, `Matrix.card_neg_congrDiag_eq_sigNeg`,
  `Matrix.IsSymm.card_pos_eigenvalues_eq_sigPos`, `Matrix.IsSymm.card_neg_eigenvalues_eq_sigNeg`,
  `Matrix.card_pos_congrDiag_eq_card_pos_eigenvalues`,
  `Matrix.card_neg_congrDiag_eq_card_neg_eigenvalues`,
  `Matrix.card_zero_congrDiag_eq_card_zero_eigenvalues`,
  `Matrix.card_posIndex_congrDiag_eq_card_nonneg_eigenvalues`,
  `Matrix.exists_nonOrthogonal_congruence_fin_two`,
  `Matrix.card_posIndex_and_negIndex_fin_three_sonic`.

## Source correspondence

Corresponds to `Note_BC_CFD_V6.tex`:
* Subsection 2.2 (`\label{BC_theory}`, lines 189–193): `Matrix.symmetrize`,
  `Matrix.isSymm_symmetrize`, `Matrix.IsSymm.symmetrize_eq`,
  `Matrix.dotProduct_sub_transpose_mulVec_self`, `Matrix.dotProduct_symmetrize_mulVec`.
* Subsection 2.2, Equation (2.4) (`\label{1Dprimalstab_trans_final}`, lines 197–215) and Section 3,
  line 265: `Matrix.posPartDiag`, `Matrix.negPartDiag`, `Matrix.sqrtPosDiag`,
  `Matrix.sqrtAbsNegDiag`, `Matrix.PosIndex`, `Matrix.NegIndex`, `Matrix.posProj`,
  `Matrix.negProj`, `Matrix.reducedPosDiag`, `Matrix.reducedNegDiag`, `Matrix.sqrtReducedPosDiag`,
  `Matrix.sqrtAbsReducedNegDiag`, `Matrix.dotProduct_congrDiag_eq`,
  `Matrix.dotProduct_congrDiag_eq_pos_add_neg`,
  `Matrix.dotProduct_congrDiag_eq_reduced_pos_add_neg`.
* Subsection 2.2, lines 210–212 and Remark 2.5 (`\label{Sylvester}`, lines 220–223):
  `Matrix.card_pos_congrDiag_eq_sigPos`, `Matrix.card_neg_congrDiag_eq_sigNeg`,
  `Matrix.card_pos_congrDiag_eq_card_pos_eigenvalues`,
  `Matrix.card_neg_congrDiag_eq_card_neg_eigenvalues`,
  `Matrix.card_zero_congrDiag_eq_card_zero_eigenvalues`,
  `Matrix.card_posIndex_congrDiag_eq_card_nonneg_eigenvalues`,
  `Matrix.IsSymm.isUnit_eigenvectorUnitary`, `Matrix.IsSymm.inv_eigenvectorUnitary`,
  `Matrix.IsSymm.transpose_eigenvectorUnitary_mul_self_mul`,
  `Matrix.exists_nonOrthogonal_congruence_fin_two`,
  `Matrix.card_posIndex_and_negIndex_fin_three_sonic`.
* Section 3, Equation (3.4) (`\label{1Dprimalstab_trans_final_simp}`, lines 286–296):
  `Matrix.posCharFactor`, `Matrix.negCharFactor`, `Matrix.reducedPosCharFactor`,
  `Matrix.reducedNegCharFactor`, `Matrix.dotProduct_congrDiag_eq_charFactor_sub`,
  `Matrix.dotProduct_congrDiag_eq_reducedCharFactor_sub`,
  `Matrix.transpose_negProj_mul_inv_mul_sqrtAbsReducedNegDiag`,
  `Matrix.transpose_inv_mul_sqrtAbsNegDiag`.
-/

public section

open QuadraticMap
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2503_05883

open Matrix

/-! ### 1. Symmetrization of boundary flux matrices -/

section Symmetrize

variable {ι : Type*}

/-- Symmetric part $\tilde{A} = \frac{1}{2}(M + M^{\mathrm{T}})$ of a real square matrix $M$. -/
noncomputable def symmetrize (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

/-- Definitional unfolding of `Matrix.symmetrize`. -/
theorem symmetrize_def (M : Matrix ι ι ℝ) :
    symmetrize M = (1 / 2 : ℝ) • (M + Mᵀ) := by rfl

/-- Entrywise formula for `Matrix.symmetrize`. -/
@[simp, grind =]
theorem symmetrize_apply (M : Matrix ι ι ℝ) (i j : ι) :
    symmetrize M i j = 2⁻¹ * (M i j + M j i) := by
  simp [symmetrize_def]

/-- The symmetrization of any real square matrix is symmetric. -/
@[simp]
theorem isSymm_symmetrize (M : Matrix ι ι ℝ) : (symmetrize M).IsSymm :=
  (isSymm_add_transpose_self M).smul (1 / 2 : ℝ)

/-- Symmetrizing an already symmetric real matrix leaves it unchanged. -/
@[simp]
theorem IsSymm.symmetrize_eq {M : Matrix ι ι ℝ} (hM : M.IsSymm) : symmetrize M = M := by
  ext i j
  rw [symmetrize_apply, hM.apply i j]
  ring

/-- A matrix and its transpose have the same symmetrization. -/
@[simp, grind =]
theorem symmetrize_transpose (M : Matrix ι ι ℝ) : symmetrize Mᵀ = symmetrize M := by
  rw [symmetrize_def, symmetrize_def, transpose_transpose, add_comm]

/-- Symmetrization is idempotent. -/
theorem symmetrize_idem (M : Matrix ι ι ℝ) : symmetrize (symmetrize M) = symmetrize M :=
  IsSymm.symmetrize_eq (isSymm_symmetrize M)

/-- The skew-symmetric part $M - M^{\mathrm{T}}$ vanishes identically in the quadratic form
$u^{\mathrm{T}} (M - M^{\mathrm{T}}) u = 0$. -/
theorem dotProduct_sub_transpose_mulVec_self [Fintype ι] (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    u ⬝ᵥ ((M - Mᵀ) *ᵥ u) = 0 := by
  rw [sub_mulVec, dotProduct_sub, dotProduct_transpose_mulVec, sub_self]

/-- Replacing a real matrix $M$ by its symmetric part $\frac{1}{2}(M + M^{\mathrm{T}})$ preserves
the quadratic form $u^{\mathrm{T}} M u$. -/
theorem dotProduct_symmetrize_mulVec [Fintype ι] (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    u ⬝ᵥ (symmetrize M *ᵥ u) = u ⬝ᵥ (M *ᵥ u) := by
  rw [symmetrize_def, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add,
    dotProduct_transpose_mulVec, smul_eq_mul]
  ring

end Symmetrize

/-! ### 2. Nonnegative/negative diagonal splitting and characteristic projections -/

/-- Index subtype $\{i : \iota \mid 0 \le d_i\}$ for the nonnegative characteristic variables
$W^+$, including zero diagonal entries. -/
abbrev PosIndex {ι : Type*} (d : ι → ℝ) : Type _ :=
  {i : ι // 0 ≤ d i}

/-- Index subtype $\{i : \iota \mid d_i < 0\}$ for the strictly negative characteristic variables
$W^-$. -/
abbrev NegIndex {ι : Type*} (d : ι → ℝ) : Type _ :=
  {i : ι // d i < 0}

section DiagSplitting

variable {ι : Type*} [DecidableEq ι]

/-- Nonnegative diagonal part $\Lambda^+ = \mathrm{diag}(\max(d_i, 0))$ of $d$. -/
noncomputable def posPartDiag (d : ι → ℝ) : Matrix ι ι ℝ :=
  diagonal fun i ↦ max (d i) 0

/-- Negative diagonal part $\Lambda^- = \mathrm{diag}(\min(d_i, 0))$ of $d$. -/
noncomputable def negPartDiag (d : ι → ℝ) : Matrix ι ι ℝ :=
  diagonal fun i ↦ min (d i) 0

/-- Nonnegative square-root diagonal $\sqrt{\Lambda^+} = \mathrm{diag}(\sqrt{\max(d_i, 0)})$. -/
noncomputable def sqrtPosDiag (d : ι → ℝ) : Matrix ι ι ℝ :=
  diagonal fun i ↦ √(max (d i) 0)

/-- Negative-part modulus square-root diagonal
$\sqrt{|\Lambda^-|} = \mathrm{diag}(\sqrt{-\min(d_i, 0)})$. -/
noncomputable def sqrtAbsNegDiag (d : ι → ℝ) : Matrix ι ι ℝ :=
  diagonal fun i ↦ √(-min (d i) 0)

theorem posPartDiag_def (d : ι → ℝ) : posPartDiag d = diagonal fun i ↦ max (d i) 0 := by rfl

theorem negPartDiag_def (d : ι → ℝ) : negPartDiag d = diagonal fun i ↦ min (d i) 0 := by rfl

theorem sqrtPosDiag_def (d : ι → ℝ) : sqrtPosDiag d = diagonal fun i ↦ √(max (d i) 0) := by rfl

theorem sqrtAbsNegDiag_def (d : ι → ℝ) :
    sqrtAbsNegDiag d = diagonal fun i ↦ √(-min (d i) 0) := by rfl

@[simp, grind =] theorem posPartDiag_apply (d : ι → ℝ) (i j : ι) :
    posPartDiag d i j = if i = j then max (d i) 0 else 0 := by
  simp [posPartDiag_def, diagonal_apply]

@[simp, grind =] theorem negPartDiag_apply (d : ι → ℝ) (i j : ι) :
    negPartDiag d i j = if i = j then min (d i) 0 else 0 := by
  simp [negPartDiag_def, diagonal_apply]

@[simp, grind =] theorem sqrtPosDiag_apply (d : ι → ℝ) (i j : ι) :
    sqrtPosDiag d i j = if i = j then √(max (d i) 0) else 0 := by
  simp [sqrtPosDiag_def, diagonal_apply]

@[simp, grind =] theorem sqrtAbsNegDiag_apply (d : ι → ℝ) (i j : ι) :
    sqrtAbsNegDiag d i j = if i = j then √(-min (d i) 0) else 0 := by
  simp [sqrtAbsNegDiag_def, diagonal_apply]

@[simp]
theorem isSymm_posPartDiag (d : ι → ℝ) : (posPartDiag d).IsSymm := isSymm_diagonal _

@[simp]
theorem isSymm_negPartDiag (d : ι → ℝ) : (negPartDiag d).IsSymm := isSymm_diagonal _

@[simp]
theorem isSymm_sqrtPosDiag (d : ι → ℝ) : (sqrtPosDiag d).IsSymm := isSymm_diagonal _

@[simp]
theorem isSymm_sqrtAbsNegDiag (d : ι → ℝ) : (sqrtAbsNegDiag d).IsSymm := isSymm_diagonal _

/-- Additive splitting $\Lambda^+ + \Lambda^- = \Lambda$ of a real diagonal matrix into its
nonnegative and negative parts. -/
theorem posPartDiag_add_negPartDiag (d : ι → ℝ) :
    posPartDiag d + negPartDiag d = diagonal d := by
  rw [posPartDiag_def, negPartDiag_def, diagonal_add]
  congr 1 with i
  simpa only [add_zero] using max_add_min (d i) 0

/-- The nonnegative diagonal part $\Lambda^+$ is positive semidefinite. -/
theorem posSemidef_posPartDiag (d : ι → ℝ) : (posPartDiag d).PosSemidef :=
  PosSemidef.diagonal fun i ↦ le_max_right (d i) 0

/-- The negated negative diagonal part $-\Lambda^- = |\Lambda^-|$ is positive semidefinite. -/
theorem posSemidef_neg_negPartDiag (d : ι → ℝ) : (-negPartDiag d).PosSemidef := by
  rw [negPartDiag_def, diagonal_neg]
  exact PosSemidef.diagonal fun i ↦ neg_nonneg.mpr (min_le_right (d i) 0)

/-- The nonnegative square-root diagonal $\sqrt{\Lambda^+}$ is positive semidefinite. -/
theorem posSemidef_sqrtPosDiag (d : ι → ℝ) : (sqrtPosDiag d).PosSemidef :=
  PosSemidef.diagonal fun _ ↦ Real.sqrt_nonneg _

/-- The negative-part modulus square-root diagonal $\sqrt{|\Lambda^-|}$ is positive semidefinite. -/
theorem posSemidef_sqrtAbsNegDiag (d : ι → ℝ) : (sqrtAbsNegDiag d).PosSemidef :=
  PosSemidef.diagonal fun _ ↦ Real.sqrt_nonneg _

/-- Selection matrix $I^+ : \mathrm{PosIndex}(d) \times \iota \to \mathbb{R}$ extracting the
nonnegative characteristic coordinates $W^+ = I^+ W$. -/
def posProj (d : ι → ℝ) : Matrix (PosIndex d) ι ℝ :=
  Matrix.of fun i j ↦ if (i : ι) = j then 1 else 0

/-- Selection matrix $I^- : \mathrm{NegIndex}(d) \times \iota \to \mathbb{R}$ extracting the
strictly negative characteristic coordinates $W^- = I^- W$. -/
def negProj (d : ι → ℝ) : Matrix (NegIndex d) ι ℝ :=
  Matrix.of fun i j ↦ if (i : ι) = j then 1 else 0

theorem posProj_def (d : ι → ℝ) :
    posProj d = Matrix.of fun (i : PosIndex d) j ↦ if (i : ι) = j then 1 else 0 := by rfl

theorem negProj_def (d : ι → ℝ) :
    negProj d = Matrix.of fun (i : NegIndex d) j ↦ if (i : ι) = j then 1 else 0 := by rfl

@[simp, grind =] theorem posProj_apply (d : ι → ℝ) (i : PosIndex d) (j : ι) :
    posProj d i j = if (i : ι) = j then 1 else 0 := by rfl

@[simp, grind =] theorem negProj_apply (d : ι → ℝ) (i : NegIndex d) (j : ι) :
    negProj d i j = if (i : ι) = j then 1 else 0 := by rfl

/-- Reduced nonnegative diagonal matrix $\Lambda_{\mathrm{red}}^+$ on `Matrix.PosIndex d`. -/
def reducedPosDiag (d : ι → ℝ) : Matrix (PosIndex d) (PosIndex d) ℝ :=
  diagonal fun i ↦ d i.1

/-- Reduced strictly negative diagonal matrix $\Lambda_{\mathrm{red}}^-$ on `Matrix.NegIndex d`. -/
def reducedNegDiag (d : ι → ℝ) : Matrix (NegIndex d) (NegIndex d) ℝ :=
  diagonal fun i ↦ d i.1

/-- Reduced nonnegative square-root diagonal $\sqrt{\Lambda_{\mathrm{red}}^+}$ on
`Matrix.PosIndex d`. -/
noncomputable def sqrtReducedPosDiag (d : ι → ℝ) : Matrix (PosIndex d) (PosIndex d) ℝ :=
  diagonal fun i : PosIndex d ↦ √(d i.1)

/-- Reduced negative-part modulus square-root diagonal $\sqrt{|\Lambda_{\mathrm{red}}^-|}$ on
`Matrix.NegIndex d`. -/
noncomputable def sqrtAbsReducedNegDiag (d : ι → ℝ) : Matrix (NegIndex d) (NegIndex d) ℝ :=
  diagonal fun i : NegIndex d ↦ √(-d i.1)

theorem reducedPosDiag_def (d : ι → ℝ) : reducedPosDiag d = diagonal fun i ↦ d i.1 := by rfl

theorem reducedNegDiag_def (d : ι → ℝ) : reducedNegDiag d = diagonal fun i ↦ d i.1 := by rfl

theorem sqrtReducedPosDiag_def (d : ι → ℝ) :
    sqrtReducedPosDiag d = diagonal fun i : PosIndex d ↦ √(d i.1) := by rfl

theorem sqrtAbsReducedNegDiag_def (d : ι → ℝ) :
    sqrtAbsReducedNegDiag d = diagonal fun i : NegIndex d ↦ √(-d i.1) := by rfl

@[simp, grind =] theorem reducedPosDiag_apply (d : ι → ℝ) (i j : PosIndex d) :
    reducedPosDiag d i j = if i = j then d i.1 else 0 := by
  simp [reducedPosDiag_def, diagonal_apply]

@[simp, grind =] theorem reducedNegDiag_apply (d : ι → ℝ) (i j : NegIndex d) :
    reducedNegDiag d i j = if i = j then d i.1 else 0 := by
  simp [reducedNegDiag_def, diagonal_apply]

@[simp, grind =] theorem sqrtReducedPosDiag_apply (d : ι → ℝ) (i j : PosIndex d) :
    sqrtReducedPosDiag d i j = if i = j then √(d i.1) else 0 := by
  simp [sqrtReducedPosDiag_def, diagonal_apply]

@[simp, grind =] theorem sqrtAbsReducedNegDiag_apply (d : ι → ℝ) (i j : NegIndex d) :
    sqrtAbsReducedNegDiag d i j = if i = j then √(-d i.1) else 0 := by
  simp [sqrtAbsReducedNegDiag_def, diagonal_apply]

@[simp] theorem isSymm_reducedPosDiag (d : ι → ℝ) : (reducedPosDiag d).IsSymm := isSymm_diagonal _

@[simp] theorem isSymm_reducedNegDiag (d : ι → ℝ) : (reducedNegDiag d).IsSymm := isSymm_diagonal _

@[simp] theorem isSymm_sqrtReducedPosDiag (d : ι → ℝ) :
    (sqrtReducedPosDiag d).IsSymm := isSymm_diagonal _

@[simp] theorem isSymm_sqrtAbsReducedNegDiag (d : ι → ℝ) :
    (sqrtAbsReducedNegDiag d).IsSymm := isSymm_diagonal _

/-- The reduced nonnegative diagonal matrix is positive semidefinite. -/
theorem posSemidef_reducedPosDiag (d : ι → ℝ) : (reducedPosDiag d).PosSemidef :=
  PosSemidef.diagonal fun i ↦ i.2

/-- The negated reduced strictly negative diagonal matrix is strictly positive definite. -/
theorem posDef_neg_reducedNegDiag (d : ι → ℝ) : (-reducedNegDiag d).PosDef := by
  rw [reducedNegDiag_def, diagonal_neg]
  exact PosDef.diagonal fun i ↦ neg_pos.mpr i.2

end DiagSplitting

section InertiaPartition

variable {ι : Type*} [Fintype ι]

private lemma card_nonneg_add_card_neg (f : ι → ℝ) :
    Fintype.card {i : ι // 0 ≤ f i} + Fintype.card {i : ι // f i < 0} = Fintype.card ι := by
  classical
  simp only [Fintype.card_subtype]
  rw [← Finset.card_union_of_disjoint]
  · rw [← Finset.card_univ]
    congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt 0 (f i)
  · rw [Finset.disjoint_filter]
    intro i _ hge hlt
    linarith

private lemma card_pos_add_card_neg_add_card_zero (f : ι → ℝ) :
    Fintype.card {i : ι // 0 < f i} + Fintype.card {i : ι // f i < 0} +
        Fintype.card {i : ι // f i = 0} =
      Fintype.card ι := by
  classical
  have hnonneg : Fintype.card {i : ι // 0 < f i} + Fintype.card {i : ι // f i = 0} =
      Fintype.card {i : ι // 0 ≤ f i} := by
    simp only [Fintype.card_subtype]
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.elim le_of_lt ge_of_eq, fun h ↦ (lt_or_eq_of_le h).imp id Eq.symm⟩
    · rw [Finset.disjoint_filter]
      intro i _ hpos hzero
      linarith
  have htotal := card_nonneg_add_card_neg f
  omega

end InertiaPartition

section DiagSplittingFintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp, grind =] theorem posPartDiag_mulVec (d : ι → ℝ) (w : ι → ℝ) (i : ι) :
    (posPartDiag d *ᵥ w) i = max (d i) 0 * w i := by rw [posPartDiag_def, mulVec_diagonal]

@[simp, grind =] theorem negPartDiag_mulVec (d : ι → ℝ) (w : ι → ℝ) (i : ι) :
    (negPartDiag d *ᵥ w) i = min (d i) 0 * w i := by rw [negPartDiag_def, mulVec_diagonal]

@[simp, grind =] theorem sqrtPosDiag_mulVec (d : ι → ℝ) (w : ι → ℝ) (i : ι) :
    (sqrtPosDiag d *ᵥ w) i = √(max (d i) 0) * w i := by rw [sqrtPosDiag_def, mulVec_diagonal]

@[simp, grind =] theorem sqrtAbsNegDiag_mulVec (d : ι → ℝ) (w : ι → ℝ) (i : ι) :
    (sqrtAbsNegDiag d *ᵥ w) i = √(-min (d i) 0) * w i := by
  rw [sqrtAbsNegDiag_def, mulVec_diagonal]

/-- Squaring $\sqrt{\Lambda^+}$ recovers $\Lambda^+$. -/
@[simp] theorem sqrtPosDiag_mul_self (d : ι → ℝ) :
    sqrtPosDiag d * sqrtPosDiag d = posPartDiag d := by
  rw [sqrtPosDiag_def, posPartDiag_def, diagonal_mul_diagonal]
  congr 1 with i
  exact Real.mul_self_sqrt (le_max_right (d i) 0)

/-- Squaring $\sqrt{|\Lambda^-|}$ recovers $-\Lambda^- = |\Lambda^-|$. -/
@[simp] theorem sqrtAbsNegDiag_mul_self (d : ι → ℝ) :
    sqrtAbsNegDiag d * sqrtAbsNegDiag d = -negPartDiag d := by
  rw [sqrtAbsNegDiag_def, negPartDiag_def, diagonal_neg, diagonal_mul_diagonal]
  congr 1 with i
  exact Real.mul_self_sqrt (neg_nonneg.mpr (min_le_right (d i) 0))

/-- Applying the selection matrix $I^+$ extracts the nonnegative characteristic coordinates
$(I^+ w)_i = w_i$. -/
@[simp, grind =] theorem posProj_mulVec (d : ι → ℝ) (w : ι → ℝ) (i : PosIndex d) :
    (posProj d *ᵥ w) i = w i.1 := by simp [mulVec, dotProduct, posProj_apply]

/-- Applying the selection matrix $I^-$ extracts the negative characteristic coordinates
$(I^- w)_i = w_i$. -/
@[simp, grind =] theorem negProj_mulVec (d : ι → ℝ) (w : ι → ℝ) (i : NegIndex d) :
    (negProj d *ᵥ w) i = w i.1 := by simp [mulVec, dotProduct, negProj_apply]

@[simp, grind =] theorem reducedPosDiag_mulVec (d : ι → ℝ) (v : PosIndex d → ℝ) (i : PosIndex d) :
    (reducedPosDiag d *ᵥ v) i = d i.1 * v i := by rw [reducedPosDiag_def, mulVec_diagonal]

@[simp, grind =] theorem reducedNegDiag_mulVec (d : ι → ℝ) (v : NegIndex d → ℝ) (i : NegIndex d) :
    (reducedNegDiag d *ᵥ v) i = d i.1 * v i := by rw [reducedNegDiag_def, mulVec_diagonal]

@[simp, grind =] theorem sqrtReducedPosDiag_mulVec (d : ι → ℝ) (v : PosIndex d → ℝ)
    (i : PosIndex d) :
    (sqrtReducedPosDiag d *ᵥ v) i = √(d i.1) * v i := by
  rw [sqrtReducedPosDiag_def, mulVec_diagonal]

@[simp, grind =] theorem sqrtAbsReducedNegDiag_mulVec (d : ι → ℝ) (v : NegIndex d → ℝ)
    (i : NegIndex d) :
    (sqrtAbsReducedNegDiag d *ᵥ v) i = √(-d i.1) * v i := by
  rw [sqrtAbsReducedNegDiag_def, mulVec_diagonal]

/-- Squaring $\sqrt{\Lambda_{\mathrm{red}}^+}$ recovers $\Lambda_{\mathrm{red}}^+$. -/
@[simp]
theorem sqrtReducedPosDiag_mul_self (d : ι → ℝ) :
    sqrtReducedPosDiag d * sqrtReducedPosDiag d = reducedPosDiag d := by
  rw [sqrtReducedPosDiag_def, reducedPosDiag_def, diagonal_mul_diagonal]
  congr 1 with i
  exact Real.mul_self_sqrt i.2

/-- Squaring $\sqrt{|\Lambda_{\mathrm{red}}^-|}$ recovers $-\Lambda_{\mathrm{red}}^-$. -/
@[simp]
theorem sqrtAbsReducedNegDiag_mul_self (d : ι → ℝ) :
    sqrtAbsReducedNegDiag d * sqrtAbsReducedNegDiag d = -reducedNegDiag d := by
  rw [sqrtAbsReducedNegDiag_def, reducedNegDiag_def, diagonal_neg, diagonal_mul_diagonal]
  congr 1 with i
  exact Real.mul_self_sqrt (neg_nonneg.mpr i.2.le)

private lemma sum_subtype_ite_eq (p : ι → Prop) [DecidablePred p] (f : ι → ℝ) (j k : ι) :
    (∑ i : {i : ι // p i}, (if (i : ι) = j then (1 : ℝ) else 0) * f i.1 *
        (if (i : ι) = k then 1 else 0)) =
      if j = k then (if p j then f j else 0) else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp)
    (fun i ↦ (if i = j then (1 : ℝ) else 0) * f i * (if i = k then 1 else 0)), Finset.sum_filter]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have hsum : (∑ x : ι, if p x then
          (if x = j then (1 : ℝ) else 0) * f x * (if x = j then 1 else 0) else 0) =
        ∑ x : ι, if x = j then (if p x then f x else 0) else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxj : x = j <;> simp [hxj]
    rw [hsum, Finset.sum_ite_eq' Finset.univ j]
    simp
  · simp only [hjk, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxj : x = j
    · subst hxj; simp [hjk]
    · simp [hxj]

private lemma transpose_subProj_mul_diagonal_mul_subProj (p : ι → Prop) [DecidablePred p]
    (f : ι → ℝ) :
    let P : Matrix {i : ι // p i} ι ℝ := Matrix.of fun i j ↦ if (i : ι) = j then 1 else 0
    Pᵀ * diagonal (fun i : {i : ι // p i} ↦ f i.1) * P =
      diagonal (fun j : ι ↦ if p j then f j else 0) := by
  intro P
  ext j k
  rw [Matrix.mul_assoc, Matrix.mul_apply, diagonal_apply]
  have hrow : ∀ i : {i : ι // p i},
      (Pᵀ j i) * (diagonal (fun l : {i : ι // p i} ↦ f l.1) * P) i k =
        (if (i : ι) = j then (1 : ℝ) else 0) * f i.1 * (if (i : ι) = k then 1 else 0) := by
    intro i
    simp [P, transpose_apply, diagonal_mul]
  simp_rw [hrow, sum_subtype_ite_eq p f j k]

/-- Complementary resolution of the identity $(I^+)^{\mathrm{T}} I^+ + (I^-)^{\mathrm{T}} I^- = I$
induced by partitioning $\iota$ into $\{0 \le d_i\}$ and $\{d_i < 0\}$. -/
theorem transpose_posProj_mul_posProj_add_transpose_negProj_mul_negProj (d : ι → ℝ) :
    (posProj d)ᵀ * posProj d + (negProj d)ᵀ * negProj d = 1 := by
  have hp := transpose_subProj_mul_diagonal_mul_subProj (fun i ↦ 0 ≤ d i) (fun _ ↦ (1 : ℝ))
  have hn := transpose_subProj_mul_diagonal_mul_subProj (fun i ↦ d i < 0) (fun _ ↦ (1 : ℝ))
  simp only [diagonal_one, Matrix.mul_one] at hp hn
  rw [posProj_def, negProj_def, hp, hn, diagonal_add, ← diagonal_one]
  congr 1 with j
  by_cases hdj : 0 ≤ d j
  · simp [hdj, not_lt.mpr hdj]
  · simp [hdj, not_le.mp hdj]

/-- Embedding the reduced nonnegative diagonal via $I^+$ recovers $\Lambda^+$. -/
theorem transpose_posProj_mul_reducedPosDiag_mul_posProj (d : ι → ℝ) :
    (posProj d)ᵀ * reducedPosDiag d * posProj d = posPartDiag d := by
  rw [posProj_def, reducedPosDiag_def, posPartDiag_def,
    transpose_subProj_mul_diagonal_mul_subProj (fun i ↦ 0 ≤ d i) d]
  congr 1 with j
  by_cases hdj : 0 ≤ d j
  · simp [hdj]
  · simp [hdj, max_eq_right (le_of_not_ge hdj)]

/-- Embedding the reduced negative diagonal via $I^-$ recovers $\Lambda^-$. -/
theorem transpose_negProj_mul_reducedNegDiag_mul_negProj (d : ι → ℝ) :
    (negProj d)ᵀ * reducedNegDiag d * negProj d = negPartDiag d := by
  rw [negProj_def, reducedNegDiag_def, negPartDiag_def,
    transpose_subProj_mul_diagonal_mul_subProj (fun i ↦ d i < 0) d]
  congr 1 with j
  by_cases hdj : d j < 0
  · simp [hdj, min_eq_left hdj.le]
  · simp [hdj, min_eq_right (not_lt.mp hdj)]

private lemma transpose_posProj_mul_sqrtReducedPosDiag_mul_posProj (d : ι → ℝ) :
    (posProj d)ᵀ * sqrtReducedPosDiag d * posProj d = sqrtPosDiag d := by
  rw [posProj_def, sqrtReducedPosDiag_def, sqrtPosDiag_def,
    transpose_subProj_mul_diagonal_mul_subProj (fun i ↦ 0 ≤ d i) (fun x ↦ √(d x))]
  congr 1 with j
  by_cases hdj : 0 ≤ d j
  · simp [hdj]
  · simp [hdj, max_eq_right (le_of_not_ge hdj)]

private lemma transpose_negProj_mul_sqrtAbsReducedNegDiag_mul_negProj (d : ι → ℝ) :
    (negProj d)ᵀ * sqrtAbsReducedNegDiag d * negProj d = sqrtAbsNegDiag d := by
  rw [negProj_def, sqrtAbsReducedNegDiag_def, sqrtAbsNegDiag_def,
    transpose_subProj_mul_diagonal_mul_subProj (fun i ↦ d i < 0) (fun x ↦ √(-d x))]
  congr 1 with j
  by_cases hdj : d j < 0
  · simp [hdj, min_eq_left hdj.le]
  · simp [hdj, min_eq_right (not_lt.mp hdj)]

/-! ### 3. Square-root characteristic factors -/

/-- Full $\iota \times \iota$ nonnegative characteristic factor $A^+ = \sqrt{\Lambda^+} T^{-1}$. -/
noncomputable def posCharFactor (d : ι → ℝ) (T : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  sqrtPosDiag d * T⁻¹

/-- Full $\iota \times \iota$ negative characteristic factor $A^- = \sqrt{|\Lambda^-|} T^{-1}$. -/
noncomputable def negCharFactor (d : ι → ℝ) (T : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  sqrtAbsNegDiag d * T⁻¹

/-- Reduced nonnegative characteristic factor
$A_{\mathrm{red}}^+ = \sqrt{\Lambda_{\mathrm{red}}^+} I^+ T^{-1}$. -/
noncomputable def reducedPosCharFactor (d : ι → ℝ) (T : Matrix ι ι ℝ) :
    Matrix (PosIndex d) ι ℝ :=
  sqrtReducedPosDiag d * posProj d * T⁻¹

/-- Reduced negative characteristic factor
$A_{\mathrm{red}}^- = \sqrt{|\Lambda_{\mathrm{red}}^-|} I^- T^{-1}$. -/
noncomputable def reducedNegCharFactor (d : ι → ℝ) (T : Matrix ι ι ℝ) :
    Matrix (NegIndex d) ι ℝ :=
  sqrtAbsReducedNegDiag d * negProj d * T⁻¹

theorem posCharFactor_def (d : ι → ℝ) (T : Matrix ι ι ℝ) :
    posCharFactor d T = sqrtPosDiag d * T⁻¹ := by rfl

theorem negCharFactor_def (d : ι → ℝ) (T : Matrix ι ι ℝ) :
    negCharFactor d T = sqrtAbsNegDiag d * T⁻¹ := by rfl

theorem reducedPosCharFactor_def (d : ι → ℝ) (T : Matrix ι ι ℝ) :
    reducedPosCharFactor d T = sqrtReducedPosDiag d * posProj d * T⁻¹ := by rfl

theorem reducedNegCharFactor_def (d : ι → ℝ) (T : Matrix ι ι ℝ) :
    reducedNegCharFactor d T = sqrtAbsReducedNegDiag d * negProj d * T⁻¹ := by rfl

theorem posCharFactor_mulVec (d : ι → ℝ) (T : Matrix ι ι ℝ) (u : ι → ℝ) :
    posCharFactor d T *ᵥ u = sqrtPosDiag d *ᵥ (T⁻¹ *ᵥ u) := by
  rw [posCharFactor_def, mulVec_mulVec]

theorem negCharFactor_mulVec (d : ι → ℝ) (T : Matrix ι ι ℝ) (u : ι → ℝ) :
    negCharFactor d T *ᵥ u = sqrtAbsNegDiag d *ᵥ (T⁻¹ *ᵥ u) := by
  rw [negCharFactor_def, mulVec_mulVec]

theorem reducedPosCharFactor_mulVec (d : ι → ℝ) (T : Matrix ι ι ℝ) (u : ι → ℝ) :
    reducedPosCharFactor d T *ᵥ u = sqrtReducedPosDiag d *ᵥ (posProj d *ᵥ (T⁻¹ *ᵥ u)) := by
  rw [reducedPosCharFactor_def, mulVec_mulVec, mulVec_mulVec]

theorem reducedNegCharFactor_mulVec (d : ι → ℝ) (T : Matrix ι ι ℝ) (u : ι → ℝ) :
    reducedNegCharFactor d T *ᵥ u = sqrtAbsReducedNegDiag d *ᵥ (negProj d *ᵥ (T⁻¹ *ᵥ u)) := by
  rw [reducedNegCharFactor_def, mulVec_mulVec, mulVec_mulVec]

@[simp, grind =] theorem posCharFactor_mulVec_apply (d : ι → ℝ) (T : Matrix ι ι ℝ) (u : ι → ℝ)
    (i : ι) :
    (posCharFactor d T *ᵥ u) i = √(max (d i) 0) * (T⁻¹ *ᵥ u) i := by
  rw [posCharFactor_mulVec, sqrtPosDiag_mulVec]

@[simp, grind =] theorem negCharFactor_mulVec_apply (d : ι → ℝ) (T : Matrix ι ι ℝ) (u : ι → ℝ)
    (i : ι) :
    (negCharFactor d T *ᵥ u) i = √(-min (d i) 0) * (T⁻¹ *ᵥ u) i := by
  rw [negCharFactor_mulVec, sqrtAbsNegDiag_mulVec]

@[simp, grind =] theorem reducedPosCharFactor_mulVec_apply (d : ι → ℝ) (T : Matrix ι ι ℝ)
    (u : ι → ℝ) (i : PosIndex d) :
    (reducedPosCharFactor d T *ᵥ u) i = √(d i.1) * (T⁻¹ *ᵥ u) i.1 := by
  rw [reducedPosCharFactor_mulVec, sqrtReducedPosDiag_mulVec, posProj_mulVec]

@[simp, grind =] theorem reducedNegCharFactor_mulVec_apply (d : ι → ℝ) (T : Matrix ι ι ℝ)
    (u : ι → ℝ) (i : NegIndex d) :
    (reducedNegCharFactor d T *ᵥ u) i = √(-d i.1) * (T⁻¹ *ᵥ u) i.1 := by
  rw [reducedNegCharFactor_mulVec, sqrtAbsReducedNegDiag_mulVec, negProj_mulVec]

/-- Projecting the full factor $A^+$ onto `Matrix.PosIndex d` yields the reduced factor
$A_{\mathrm{red}}^+$. -/
theorem posProj_mul_posCharFactor (d : ι → ℝ) (T : Matrix ι ι ℝ) :
    posProj d * posCharFactor d T = reducedPosCharFactor d T := by
  rw [posCharFactor_def, reducedPosCharFactor_def, ← Matrix.mul_assoc]
  congr 1
  ext i j
  rw [sqrtPosDiag_def, mul_diagonal, sqrtReducedPosDiag_def, diagonal_mul, posProj_apply]
  by_cases hij : (i : ι) = j
  · subst hij; simp [max_eq_left i.2]
  · simp [hij]

/-- Projecting the full factor $A^-$ onto `Matrix.NegIndex d` yields the reduced factor
$A_{\mathrm{red}}^-$. -/
theorem negProj_mul_negCharFactor (d : ι → ℝ) (T : Matrix ι ι ℝ) :
    negProj d * negCharFactor d T = reducedNegCharFactor d T := by
  rw [negCharFactor_def, reducedNegCharFactor_def, ← Matrix.mul_assoc]
  congr 1
  ext i j
  rw [sqrtAbsNegDiag_def, mul_diagonal, sqrtAbsReducedNegDiag_def, diagonal_mul, negProj_apply]
  by_cases hij : (i : ι) = j
  · subst hij; simp [min_eq_left i.2.le]
  · simp [hij]

/-- Lifting the reduced factor $A_{\mathrm{red}}^+$ via $(I^+)^{\mathrm{T}}$ recovers the full
factor $A^+$. -/
theorem transpose_posProj_mul_reducedPosCharFactor (d : ι → ℝ) (T : Matrix ι ι ℝ) :
    (posProj d)ᵀ * reducedPosCharFactor d T = posCharFactor d T := by
  rw [reducedPosCharFactor_def, posCharFactor_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    transpose_posProj_mul_sqrtReducedPosDiag_mul_posProj]

/-- Lifting the reduced factor $A_{\mathrm{red}}^-$ via $(I^-)^{\mathrm{T}}$ recovers the full
factor $A^-$. -/
theorem transpose_negProj_mul_reducedNegCharFactor (d : ι → ℝ) (T : Matrix ι ι ℝ) :
    (negProj d)ᵀ * reducedNegCharFactor d T = negCharFactor d T := by
  rw [reducedNegCharFactor_def, negCharFactor_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    transpose_negProj_mul_sqrtAbsReducedNegDiag_mul_negProj]

/-! ### 4. Congruence quadratic-form splittings and characteristic factorizations -/

/-- Under an invertible congruence diagonalization $T^{\mathrm{T}} \tilde{A} T = \mathrm{diag}(d)$,
the quadratic form $u^{\mathrm{T}} \tilde{A} u$ transforms to $w^{\mathrm{T}} \Lambda w$ in the
characteristic variables $w = T^{-1} u$. -/
theorem dotProduct_congrDiag_eq {A_tilde T : Matrix ι ι ℝ} {d : ι → ℝ}
    (hT : IsUnit T) (hdiag : Tᵀ * A_tilde * T = diagonal d) (u : ι → ℝ) :
    u ⬝ᵥ (A_tilde *ᵥ u) = (T⁻¹ *ᵥ u) ⬝ᵥ (diagonal d *ᵥ (T⁻¹ *ᵥ u)) := by
  have hdet : IsUnit T.det := (isUnit_iff_isUnit_det T).mp hT
  have hu : T *ᵥ (T⁻¹ *ᵥ u) = u := by
    rw [mulVec_mulVec, mul_nonsing_inv T hdet, one_mulVec]
  calc
    u ⬝ᵥ (A_tilde *ᵥ u)
      = (T *ᵥ (T⁻¹ *ᵥ u)) ⬝ᵥ (A_tilde *ᵥ (T *ᵥ (T⁻¹ *ᵥ u))) := by
          nth_rw 1 [← hu]; nth_rw 2 [← hu]
    _ = (T⁻¹ *ᵥ u) ⬝ᵥ (Tᵀ *ᵥ (A_tilde *ᵥ (T *ᵥ (T⁻¹ *ᵥ u)))) := by
          rw [← vecMul_transpose, ← dotProduct_mulVec]
    _ = (T⁻¹ *ᵥ u) ⬝ᵥ ((Tᵀ * A_tilde * T) *ᵥ (T⁻¹ *ᵥ u)) := by
          rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    _ = (T⁻¹ *ᵥ u) ⬝ᵥ (diagonal d *ᵥ (T⁻¹ *ᵥ u)) := by rw [hdiag]

/-- Under an invertible congruence diagonalization $T^{\mathrm{T}} \tilde{A} T = \mathrm{diag}(d)$,
$u^{\mathrm{T}} \tilde{A} u = w^{\mathrm{T}} \Lambda^+ w + w^{\mathrm{T}} \Lambda^- w$ for
$w = T^{-1} u$. -/
theorem dotProduct_congrDiag_eq_pos_add_neg {A_tilde T : Matrix ι ι ℝ} {d : ι → ℝ}
    (hT : IsUnit T) (hdiag : Tᵀ * A_tilde * T = diagonal d) (u : ι → ℝ) :
    u ⬝ᵥ (A_tilde *ᵥ u) =
      (T⁻¹ *ᵥ u) ⬝ᵥ (posPartDiag d *ᵥ (T⁻¹ *ᵥ u)) +
        (T⁻¹ *ᵥ u) ⬝ᵥ (negPartDiag d *ᵥ (T⁻¹ *ᵥ u)) := by
  rw [dotProduct_congrDiag_eq hT hdiag u, ← posPartDiag_add_negPartDiag d, add_mulVec,
    dotProduct_add]

private lemma mulVec_dotProduct_eq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_mulVec, vecMul_transpose]

/-- The quadratic form of the reduced nonnegative diagonal on $I^+ w$ equals the quadratic form of
the full nonnegative diagonal $\Lambda^+$ on $w$. -/
theorem dotProduct_reducedPosDiag_posProj_mulVec (d : ι → ℝ) (w : ι → ℝ) :
    (posProj d *ᵥ w) ⬝ᵥ (reducedPosDiag d *ᵥ (posProj d *ᵥ w)) =
      w ⬝ᵥ (posPartDiag d *ᵥ w) := by
  rw [mulVec_dotProduct_eq, mulVec_mulVec, mulVec_mulVec,
    transpose_posProj_mul_reducedPosDiag_mul_posProj]

/-- The quadratic form of the reduced negative diagonal on $I^- w$ equals the quadratic form of
the full negative diagonal $\Lambda^-$ on $w$. -/
theorem dotProduct_reducedNegDiag_negProj_mulVec (d : ι → ℝ) (w : ι → ℝ) :
    (negProj d *ᵥ w) ⬝ᵥ (reducedNegDiag d *ᵥ (negProj d *ᵥ w)) =
      w ⬝ᵥ (negPartDiag d *ᵥ w) := by
  rw [mulVec_dotProduct_eq, mulVec_mulVec, mulVec_mulVec,
    transpose_negProj_mul_reducedNegDiag_mul_negProj]

/-- Reduced characteristic splitting
$u^{\mathrm{T}} \tilde{A} u = (w^+)^{\mathrm{T}} \Lambda_{\mathrm{red}}^+ w^+ +
(w^-)^{\mathrm{T}} \Lambda_{\mathrm{red}}^- w^-$ for $w^+ = I^+ T^{-1} u$ and
$w^- = I^- T^{-1} u$. -/
theorem dotProduct_congrDiag_eq_reduced_pos_add_neg {A_tilde T : Matrix ι ι ℝ} {d : ι → ℝ}
    (hT : IsUnit T) (hdiag : Tᵀ * A_tilde * T = diagonal d) (u : ι → ℝ) :
    u ⬝ᵥ (A_tilde *ᵥ u) =
      (posProj d *ᵥ (T⁻¹ *ᵥ u)) ⬝ᵥ (reducedPosDiag d *ᵥ (posProj d *ᵥ (T⁻¹ *ᵥ u))) +
        (negProj d *ᵥ (T⁻¹ *ᵥ u)) ⬝ᵥ (reducedNegDiag d *ᵥ (negProj d *ᵥ (T⁻¹ *ᵥ u))) := by
  rw [dotProduct_reducedPosDiag_posProj_mulVec, dotProduct_reducedNegDiag_negProj_mulVec,
    dotProduct_congrDiag_eq_pos_add_neg hT hdiag u]

/-- Full characteristic square-root difference-of-squares factorization
$u^{\mathrm{T}} \tilde{A} u = (A^+ u)^{\mathrm{T}} (A^+ u) - (A^- u)^{\mathrm{T}} (A^- u)$. -/
theorem dotProduct_congrDiag_eq_charFactor_sub {A_tilde T : Matrix ι ι ℝ} {d : ι → ℝ}
    (hT : IsUnit T) (hdiag : Tᵀ * A_tilde * T = diagonal d) (u : ι → ℝ) :
    u ⬝ᵥ (A_tilde *ᵥ u) =
      (posCharFactor d T *ᵥ u) ⬝ᵥ (posCharFactor d T *ᵥ u) -
        (negCharFactor d T *ᵥ u) ⬝ᵥ (negCharFactor d T *ᵥ u) := by
  have hpos : (posCharFactor d T *ᵥ u) ⬝ᵥ (posCharFactor d T *ᵥ u) =
      (T⁻¹ *ᵥ u) ⬝ᵥ (posPartDiag d *ᵥ (T⁻¹ *ᵥ u)) := by
    rw [posCharFactor_mulVec, mulVec_dotProduct_eq, (isSymm_sqrtPosDiag d).eq,
      mulVec_mulVec, sqrtPosDiag_mul_self]
  have hneg : (negCharFactor d T *ᵥ u) ⬝ᵥ (negCharFactor d T *ᵥ u) =
      -((T⁻¹ *ᵥ u) ⬝ᵥ (negPartDiag d *ᵥ (T⁻¹ *ᵥ u))) := by
    rw [negCharFactor_mulVec, mulVec_dotProduct_eq, (isSymm_sqrtAbsNegDiag d).eq,
      mulVec_mulVec, sqrtAbsNegDiag_mul_self, neg_mulVec, dotProduct_neg]
  rw [hpos, hneg, sub_neg_eq_add, dotProduct_congrDiag_eq_pos_add_neg hT hdiag u]

/-- Reduced characteristic square-root difference-of-squares factorization
$u^{\mathrm{T}} \tilde{A} u = (A_{\mathrm{red}}^+ u)^{\mathrm{T}} (A_{\mathrm{red}}^+ u) -
(A_{\mathrm{red}}^- u)^{\mathrm{T}} (A_{\mathrm{red}}^- u)$. -/
theorem dotProduct_congrDiag_eq_reducedCharFactor_sub {A_tilde T : Matrix ι ι ℝ} {d : ι → ℝ}
    (hT : IsUnit T) (hdiag : Tᵀ * A_tilde * T = diagonal d) (u : ι → ℝ) :
    u ⬝ᵥ (A_tilde *ᵥ u) =
      (reducedPosCharFactor d T *ᵥ u) ⬝ᵥ (reducedPosCharFactor d T *ᵥ u) -
        (reducedNegCharFactor d T *ᵥ u) ⬝ᵥ (reducedNegCharFactor d T *ᵥ u) := by
  have hpos : (reducedPosCharFactor d T *ᵥ u) ⬝ᵥ (reducedPosCharFactor d T *ᵥ u) =
      (posProj d *ᵥ (T⁻¹ *ᵥ u)) ⬝ᵥ (reducedPosDiag d *ᵥ (posProj d *ᵥ (T⁻¹ *ᵥ u))) := by
    rw [reducedPosCharFactor_mulVec, mulVec_dotProduct_eq, (isSymm_sqrtReducedPosDiag d).eq,
      mulVec_mulVec _ (sqrtReducedPosDiag d) (sqrtReducedPosDiag d), sqrtReducedPosDiag_mul_self]
  have hneg : (reducedNegCharFactor d T *ᵥ u) ⬝ᵥ (reducedNegCharFactor d T *ᵥ u) =
      -((negProj d *ᵥ (T⁻¹ *ᵥ u)) ⬝ᵥ (reducedNegDiag d *ᵥ (negProj d *ᵥ (T⁻¹ *ᵥ u)))) := by
    rw [reducedNegCharFactor_mulVec, mulVec_dotProduct_eq, (isSymm_sqrtAbsReducedNegDiag d).eq,
      mulVec_mulVec _ (sqrtAbsReducedNegDiag d) (sqrtAbsReducedNegDiag d),
      sqrtAbsReducedNegDiag_mul_self, neg_mulVec, dotProduct_neg]
  rw [hpos, hneg, sub_neg_eq_add, dotProduct_congrDiag_eq_reduced_pos_add_neg hT hdiag u]

/-- Penalty-transpose identity $(I^- T^{-1})^{\mathrm{T}} \sqrt{|\Lambda_{\mathrm{red}}^-|} =
(A_{\mathrm{red}}^-)^{\mathrm{T}}$ identifying the lifted characteristic penalty factor with the
transpose of `Matrix.reducedNegCharFactor`. -/
theorem transpose_negProj_mul_inv_mul_sqrtAbsReducedNegDiag (d : ι → ℝ) (T : Matrix ι ι ℝ) :
    (negProj d * T⁻¹)ᵀ * sqrtAbsReducedNegDiag d = (reducedNegCharFactor d T)ᵀ := by
  rw [reducedNegCharFactor_def, Matrix.mul_assoc, transpose_mul (sqrtAbsReducedNegDiag d),
    (isSymm_sqrtAbsReducedNegDiag d).eq]

/-- Full-matrix penalty-transpose identity $(T^{-1})^{\mathrm{T}} \sqrt{|\Lambda^-|} =
(A^-)^{\mathrm{T}}$. -/
theorem transpose_inv_mul_sqrtAbsNegDiag (d : ι → ℝ) (T : Matrix ι ι ℝ) :
    (T⁻¹)ᵀ * sqrtAbsNegDiag d = (negCharFactor d T)ᵀ := by
  rw [negCharFactor_def, transpose_mul, (isSymm_sqrtAbsNegDiag d).eq]

/-- Nonnegative reduced transpose identity
$(I^+ T^{-1})^{\mathrm{T}} \sqrt{\Lambda_{\mathrm{red}}^+} = (A_{\mathrm{red}}^+)^{\mathrm{T}}$. -/
theorem transpose_posProj_mul_inv_mul_sqrtReducedPosDiag (d : ι → ℝ) (T : Matrix ι ι ℝ) :
    (posProj d * T⁻¹)ᵀ * sqrtReducedPosDiag d = (reducedPosCharFactor d T)ᵀ := by
  rw [reducedPosCharFactor_def, Matrix.mul_assoc, transpose_mul (sqrtReducedPosDiag d),
    (isSymm_sqrtReducedPosDiag d).eq]

/-- Full-matrix nonnegative transpose identity
$(T^{-1})^{\mathrm{T}} \sqrt{\Lambda^+} = (A^+)^{\mathrm{T}}$. -/
theorem transpose_inv_mul_sqrtPosDiag (d : ι → ℝ) (T : Matrix ι ι ℝ) :
    (T⁻¹)ᵀ * sqrtPosDiag d = (posCharFactor d T)ᵀ := by
  rw [posCharFactor_def, transpose_mul, (isSymm_sqrtPosDiag d).eq]

/-! ### 5. Sylvester's law of inertia for congruence diagonalizations -/

/-- Any real matrix congruent via an invertible matrix $T$ to a diagonal matrix is symmetric. -/
theorem isSymm_of_congrDiag {A_tilde T : Matrix ι ι ℝ} {d : ι → ℝ}
    (hT : IsUnit T) (hdiag : Tᵀ * A_tilde * T = diagonal d) : A_tilde.IsSymm := by
  have hdet : IsUnit T.det := (isUnit_iff_isUnit_det T).mp hT
  have hdet_tr : IsUnit Tᵀ.det := by simpa only [det_transpose] using hdet
  have htr : Tᵀ * A_tildeᵀ * T = Tᵀ * A_tilde * T := by
    calc
      Tᵀ * A_tildeᵀ * T = (Tᵀ * A_tilde * T)ᵀ := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = (diagonal d)ᵀ := by rw [hdiag]
      _ = Tᵀ * A_tilde * T := by rw [diagonal_transpose, hdiag]
  calc
    A_tildeᵀ = ((Tᵀ)⁻¹ * Tᵀ) * A_tildeᵀ * (T * T⁻¹) := by
      rw [nonsing_inv_mul Tᵀ hdet_tr, mul_nonsing_inv T hdet, Matrix.one_mul, Matrix.mul_one]
    _ = (Tᵀ)⁻¹ * (Tᵀ * A_tildeᵀ * T) * T⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (Tᵀ)⁻¹ * (Tᵀ * A_tilde * T) * T⁻¹ := by rw [htr]
    _ = ((Tᵀ)⁻¹ * Tᵀ) * A_tilde * (T * T⁻¹) := by simp only [Matrix.mul_assoc]
    _ = A_tilde := by
      rw [nonsing_inv_mul Tᵀ hdet_tr, mul_nonsing_inv T hdet, Matrix.one_mul, Matrix.mul_one]

namespace IsSymm

/-- Real eigenvalues of a real symmetric matrix $A$, indexed by $\iota$. -/
noncomputable def eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsSymm) : ι → ℝ :=
  (isHermitian_iff_isSymm.mpr hA).eigenvalues

/-- Orthogonal eigenvector matrix in `Matrix.unitaryGroup ι ℝ` whose columns form an orthonormal
eigenbasis of a real symmetric matrix $A$. -/
noncomputable def eigenvectorUnitary {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    Matrix.unitaryGroup ι ℝ :=
  (isHermitian_iff_isSymm.mpr hA).eigenvectorUnitary

theorem eigenvalues_def {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    eigenvalues hA = (isHermitian_iff_isSymm.mpr hA).eigenvalues := by rfl

theorem eigenvectorUnitary_def {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    eigenvectorUnitary hA = (isHermitian_iff_isSymm.mpr hA).eigenvectorUnitary := by rfl

/-- The orthogonal eigenvector matrix $U$ of a real symmetric matrix is invertible. -/
theorem isUnit_eigenvectorUnitary {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    IsUnit (eigenvectorUnitary hA : Matrix ι ι ℝ) :=
  Unitary.isUnit_coe

/-- For the orthogonal eigenvector matrix $U$ of a real symmetric matrix,
$U^{-1} = U^{\mathrm{T}}$. -/
theorem inv_eigenvectorUnitary {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (eigenvectorUnitary hA : Matrix ι ι ℝ)⁻¹ = (eigenvectorUnitary hA : Matrix ι ι ℝ)ᵀ := by
  have hmul : (eigenvectorUnitary hA : Matrix ι ι ℝ)ᵀ *
      (eigenvectorUnitary hA : Matrix ι ι ℝ) = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self (eigenvectorUnitary hA)
  exact inv_eq_left_inv hmul

/-- Orthogonal congruence diagonalization $U^{\mathrm{T}} A U = \mathrm{diag}(\lambda)$ of a real
symmetric matrix by its eigenvector matrix $U$. -/
theorem transpose_eigenvectorUnitary_mul_self_mul {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (eigenvectorUnitary hA : Matrix ι ι ℝ)ᵀ * A * (eigenvectorUnitary hA : Matrix ι ι ℝ) =
      diagonal (eigenvalues hA) := by
  rw [eigenvectorUnitary_def, eigenvalues_def]
  let hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, transpose_transpose, RCLike.ofReal_real_eq_id,
    Function.id_comp, Matrix.mul_assoc] using hH.conjStarAlgAut_star_eigenvectorUnitary

end IsSymm

private lemma equivalent_toQuadraticForm'_weightedSumSquares_of_congrDiag
    {A_tilde T : Matrix ι ι ℝ} {d : ι → ℝ} (hT : IsUnit T)
    (hdiag : Tᵀ * A_tilde * T = diagonal d) :
    A_tilde.toQuadraticForm'.Equivalent (weightedSumSquares ℝ d) := by
  have hdet : IsUnit Tᵀ.det := by
    rw [det_transpose]
    exact (isUnit_iff_isUnit_det T).mp hT
  have hcongr : (Tᵀ * A_tilde * Tᵀᵀ).toQuadraticForm'.Equivalent A_tilde.toQuadraticForm' :=
    ⟨isometryEquivCongr hdet A_tilde⟩
  rw [transpose_transpose, hdiag, toQuadraticForm'_diagonal] at hcongr
  exact hcongr.symm

/-- **Sylvester's law of inertia (positive index).** For any invertible congruence diagonalization
$T^{\mathrm{T}} \tilde{A} T = \mathrm{diag}(d)$, the number of strictly positive entries of $d$
equals the positive index of inertia `sigPos` of $\tilde{A}$. -/
theorem card_pos_congrDiag_eq_sigPos {A_tilde T : Matrix ι ι ℝ} {d : ι → ℝ}
    (hT : IsUnit T) (hdiag : Tᵀ * A_tilde * T = diagonal d) :
    Fintype.card {i : ι // 0 < d i} = sigPos A_tilde.toQuadraticForm' := by
  have hequiv := equivalent_toQuadraticForm'_weightedSumSquares_of_congrDiag hT hdiag
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares hequiv, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]
  rfl

/-- **Sylvester's law of inertia (negative index).** For any invertible congruence diagonalization
$T^{\mathrm{T}} \tilde{A} T = \mathrm{diag}(d)$, the number of strictly negative entries of $d$
equals the negative index of inertia `sigNeg` of $\tilde{A}$. -/
theorem card_neg_congrDiag_eq_sigNeg {A_tilde T : Matrix ι ι ℝ} {d : ι → ℝ}
    (hT : IsUnit T) (hdiag : Tᵀ * A_tilde * T = diagonal d) :
    Fintype.card {i : ι // d i < 0} = sigNeg A_tilde.toQuadraticForm' := by
  have hequiv := equivalent_toQuadraticForm'_weightedSumSquares_of_congrDiag hT hdiag
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hequiv, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]
  rfl

/-- The number of strictly positive eigenvalues of a real symmetric matrix equals the positive
index of inertia of its quadratic form. -/
theorem IsSymm.card_pos_eigenvalues_eq_sigPos {A_tilde : Matrix ι ι ℝ} (hA : A_tilde.IsSymm) :
    Fintype.card {i : ι // 0 < IsSymm.eigenvalues hA i} = sigPos A_tilde.toQuadraticForm' :=
  card_pos_congrDiag_eq_sigPos (IsSymm.isUnit_eigenvectorUnitary hA)
    (IsSymm.transpose_eigenvectorUnitary_mul_self_mul hA)

/-- The number of strictly negative eigenvalues of a real symmetric matrix equals the negative
index of inertia of its quadratic form. -/
theorem IsSymm.card_neg_eigenvalues_eq_sigNeg {A_tilde : Matrix ι ι ℝ} (hA : A_tilde.IsSymm) :
    Fintype.card {i : ι // IsSymm.eigenvalues hA i < 0} = sigNeg A_tilde.toQuadraticForm' :=
  card_neg_congrDiag_eq_sigNeg (IsSymm.isUnit_eigenvectorUnitary hA)
    (IsSymm.transpose_eigenvectorUnitary_mul_self_mul hA)

/-- **Sylvester's law of inertia (positive eigenvalue count).** For any symmetric matrix $\tilde{A}$
and invertible congruence $T^{\mathrm{T}} \tilde{A} T = \mathrm{diag}(d)$, the number of strictly
positive diagonal entries equals the number of strictly positive eigenvalues of $\tilde{A}$. -/
theorem card_pos_congrDiag_eq_card_pos_eigenvalues {A_tilde T : Matrix ι ι ℝ} {d : ι → ℝ}
    (hA : A_tilde.IsSymm) (hT : IsUnit T) (hdiag : Tᵀ * A_tilde * T = diagonal d) :
    Fintype.card {i : ι // 0 < d i} = Fintype.card {i : ι // 0 < IsSymm.eigenvalues hA i} := by
  rw [card_pos_congrDiag_eq_sigPos hT hdiag, IsSymm.card_pos_eigenvalues_eq_sigPos hA]

/-- **Sylvester's law of inertia (negative eigenvalue count).** For any symmetric matrix $\tilde{A}$
and invertible congruence $T^{\mathrm{T}} \tilde{A} T = \mathrm{diag}(d)$, the number of strictly
negative diagonal entries equals the number of strictly negative eigenvalues of $\tilde{A}$. -/
theorem card_neg_congrDiag_eq_card_neg_eigenvalues {A_tilde T : Matrix ι ι ℝ} {d : ι → ℝ}
    (hA : A_tilde.IsSymm) (hT : IsUnit T) (hdiag : Tᵀ * A_tilde * T = diagonal d) :
    Fintype.card {i : ι // d i < 0} = Fintype.card {i : ι // IsSymm.eigenvalues hA i < 0} := by
  rw [card_neg_congrDiag_eq_sigNeg hT hdiag, IsSymm.card_neg_eigenvalues_eq_sigNeg hA]

/-- **Sylvester's law of inertia (zero eigenvalue count).** For any symmetric matrix $\tilde{A}$
and invertible congruence $T^{\mathrm{T}} \tilde{A} T = \mathrm{diag}(d)$, the number of zero
diagonal entries equals the number of zero eigenvalues of $\tilde{A}$. -/
theorem card_zero_congrDiag_eq_card_zero_eigenvalues {A_tilde T : Matrix ι ι ℝ} {d : ι → ℝ}
    (hA : A_tilde.IsSymm) (hT : IsUnit T) (hdiag : Tᵀ * A_tilde * T = diagonal d) :
    Fintype.card {i : ι // d i = 0} = Fintype.card {i : ι // IsSymm.eigenvalues hA i = 0} := by
  have hd := card_pos_add_card_neg_add_card_zero d
  have he := card_pos_add_card_neg_add_card_zero (IsSymm.eigenvalues hA)
  have hp := card_pos_congrDiag_eq_card_pos_eigenvalues hA hT hdiag
  have hn := card_neg_congrDiag_eq_card_neg_eigenvalues hA hT hdiag
  omega

/-- **Sylvester's law of inertia (nonnegative characteristic count).** Including zero entries in
`PosIndex`, the cardinality of `PosIndex d` equals the number of nonnegative
eigenvalues of $\tilde{A}$ across all invertible congruence diagonalizations. -/
theorem card_posIndex_congrDiag_eq_card_nonneg_eigenvalues {A_tilde T : Matrix ι ι ℝ} {d : ι → ℝ}
    (hA : A_tilde.IsSymm) (hT : IsUnit T) (hdiag : Tᵀ * A_tilde * T = diagonal d) :
    Fintype.card (PosIndex d) = Fintype.card {i : ι // 0 ≤ IsSymm.eigenvalues hA i} := by
  have hd := card_nonneg_add_card_neg d
  have he := card_nonneg_add_card_neg (IsSymm.eigenvalues hA)
  have hn := card_neg_congrDiag_eq_card_neg_eigenvalues hA hT hdiag
  change Fintype.card {i : ι // 0 ≤ d i} = Fintype.card {i : ι // 0 ≤ IsSymm.eigenvalues hA i}
  omega

end DiagSplittingFintype

/-! ### 6. Concrete finite-dimensional non-vacuity and sharpness witnesses -/

/-- Non-orthogonal congruence diagonalization witness on `Fin 2`: there exist a symmetric $2 \times
2$ matrix $\tilde{A}$ and an invertible non-orthogonal matrix $T$ ($T^{-1} \neq T^{\mathrm{T}}$)
such that $T^{\mathrm{T}} \tilde{A} T = \mathrm{diag}(d)$ with one strictly positive and one
strictly negative diagonal entry. -/
theorem exists_nonOrthogonal_congruence_fin_two :
    ∃ (A_tilde T : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
      A_tilde.IsSymm ∧ IsUnit T ∧ T⁻¹ ≠ Tᵀ ∧
        Tᵀ * A_tilde * T = diagonal d ∧
        Fintype.card {i : Fin 2 // 0 < d i} = 1 ∧
        Fintype.card {i : Fin 2 // d i < 0} = 1 := by
  let A_tilde : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
  let d : Fin 2 → ℝ := ![2, -2]
  have hA : A_tilde.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdet : IsUnit T.det := by
    rw [det_fin_two_of, isUnit_iff_ne_zero]
    norm_num [T]
  have hT : IsUnit T := (isUnit_iff_isUnit_det T).mpr hdet
  have hnonortho : T⁻¹ ≠ Tᵀ := by
    intro h
    have hinv : (T⁻¹ * T) 0 0 = 1 := by
      rw [nonsing_inv_mul T hdet]
      rfl
    rw [h, Matrix.mul_apply, Fin.sum_univ_two] at hinv
    norm_num [T] at hinv
  have hdiag : Tᵀ * A_tilde * T = diagonal d := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A_tilde, T, d, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hpos : Fintype.card {i : Fin 2 // 0 < d i} = 1 := by
    rw [Fintype.card_subtype]
    have hset : Finset.univ.filter (fun i : Fin 2 ↦ 0 < d i) = {0} := by
      ext i
      fin_cases i <;> simp [d]
    rw [hset, Finset.card_singleton]
  have hneg : Fintype.card {i : Fin 2 // d i < 0} = 1 := by
    rw [Fintype.card_subtype]
    have hset : Finset.univ.filter (fun i : Fin 2 ↦ d i < 0) = {1} := by
      ext i
      fin_cases i <;> simp [d]
    rw [hset, Finset.card_singleton]
  exact ⟨A_tilde, T, d, hA, hT, hnonortho, hdiag, hpos, hneg⟩

/-- Sonic three-wave diagonal witness $d = (2, 0, -3)$ on `Fin 3`, confirming that `Matrix.PosIndex`
has cardinality $2$ (including the zero characteristic speed) whereas only $1$ entry is strictly
positive and `Matrix.NegIndex` has cardinality $1$. -/
theorem card_posIndex_and_negIndex_fin_three_sonic :
    let d : Fin 3 → ℝ := ![2, 0, -3]
    Fintype.card (PosIndex d) = 2 ∧
      Fintype.card {i : Fin 3 // 0 < d i} = 1 ∧
      Fintype.card (NegIndex d) = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · change Fintype.card {i : Fin 3 // 0 ≤ (![2, 0, -3] : Fin 3 → ℝ) i} = 2
    rw [Fintype.card_subtype]
    have hset : Finset.univ.filter (fun i : Fin 3 ↦ 0 ≤ (![2, 0, -3] : Fin 3 → ℝ) i) = {0, 1} := by
      ext i
      fin_cases i <;> simp
    rw [hset]
    decide
  · rw [Fintype.card_subtype]
    have hset : Finset.univ.filter (fun i : Fin 3 ↦ 0 < (![2, 0, -3] : Fin 3 → ℝ) i) = {0} := by
      ext i
      fin_cases i <;> simp
    rw [hset, Finset.card_singleton]
  · change Fintype.card {i : Fin 3 // (![2, 0, -3] : Fin 3 → ℝ) i < 0} = 1
    rw [Fintype.card_subtype]
    have hset : Finset.univ.filter (fun i : Fin 3 ↦ (![2, 0, -3] : Fin 3 → ℝ) i < 0) = {2} := by
      ext i
      fin_cases i <;> simp
    rw [hset, Finset.card_singleton]

end Papers.arxiv_2503_05883
