module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amita Amita, Akhil Prakash, Mamta Amol
   Wagh, Suman Kumar, "Rank Of bicomplex matrices and system of algebraic equations",
   arXiv:2505.12295, https://arxiv.org/abs/2505.12295. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12295.IdempotentLinearMap
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Modified Rank of Bicomplex Matrices and Bicomplex Linear Systems

This module formalizes Section 2 of `arXiv:2505.12295` (*Rank Of bicomplex matrices and system
of algebraic equations*), together with concrete bicomplex matrix witnesses and a counterexample
documenting the typographical misprint in Definition 1.11.

## Main declarations

- `Papers.arxiv_2505_12295.modifiedRank`: Definition 2.1, `ρ_{mr}(A)`.
- `Papers.arxiv_2505_12295.modifiedRank_le_two_mul_height`,
  `Papers.arxiv_2505_12295.modifiedRank_le_two_mul_width`: Remark 2.2.
- `Papers.arxiv_2505_12295.idemColRank_eq_rank_add_rank`: Theorem 2.3.
- `Papers.arxiv_2505_12295.idemRowRank_eq_rank_add_rank`: Corollary 2.4.
- `Papers.arxiv_2505_12295.idemRowRank_eq_idemColRank`,
  `Papers.arxiv_2505_12295.ranks_eq_modifiedRank`: Corollaries 2.5–2.6.
- `Papers.arxiv_2505_12295.colSpace_le_range_and_range_eq_idemColSpace`: Theorem 2.7.
- `Papers.arxiv_2505_12295.finrank_range_idemLinearMap`,
  `Papers.arxiv_2505_12295.ranks_eq_finrank_range`: Corollary 2.8.
- `Papers.arxiv_2505_12295.matLinearMap`,
  `Papers.arxiv_2505_12295.matLinearMap_apply_eq_mulVec`,
  `Papers.arxiv_2505_12295.idemMatrixRep_matLinearMap_eq`,
  `Papers.arxiv_2505_12295.range_matLinearMap_eq_idemColSpace`,
  `Papers.arxiv_2505_12295.finrank_range_matLinearMap_eq`: Definition 2.9 & Remark 2.10.
- `Papers.arxiv_2505_12295.augMatrix`,
  `Papers.arxiv_2505_12295.exists_mulVec_eq_iff_augRank`,
  `Papers.arxiv_2505_12295.augRank_components_iff_modifiedRank`,
  `Papers.arxiv_2505_12295.exists_mulVec_eq_tfae`: Theorems 2.11–2.12 & Corollary 2.13
  (`\label{311}`–`\label{313}`).
- `Papers.arxiv_2505_12295.hom_solution_tfae`,
  `Papers.arxiv_2505_12295.hom_solution_set_eq_ker`,
  `Papers.arxiv_2505_12295.hom_unique_or_infinite`: Remark 2.14.
- `Papers.arxiv_2505_12295.hom_unique_of_modifiedRank_eq`,
  `Papers.arxiv_2505_12295.hom_infinite_of_modifiedRank_ne`,
  `Papers.arxiv_2505_12295.hom_all_of_modifiedRank_eq_zero`,
- `Papers.arxiv_2505_12295.hom_example_three_by_five_infinite`: Example 2.16 (`3 × 5`
  homogeneous example).
- `Papers.arxiv_2505_12295.sol_iff_mem_ker_add`,
  `Papers.arxiv_2505_12295.sol_set_eq_ker_add`,
  `Papers.arxiv_2505_12295.kerEquivSolSet`: Theorem 2.17, Corollary 2.18, and Remark 2.19.
- `Papers.arxiv_2505_12295.nonhom_none_or_unique_of_rank_eq_two_mul_n`,
  `Papers.arxiv_2505_12295.nonhom_infinite_of_rank_eq_two_mul_m`,
  `Papers.arxiv_2505_12295.nonhom_unique_of_rank_eq_two_mul_m_eq`,
  `Papers.arxiv_2505_12295.nonhom_none_or_infinite_of_rank_ne`,
  `Papers.arxiv_2505_12295.nonhom_none_of_rank_zero`: the 5-case classification of Theorem 2.20
  for `A X = B` (branches (1)–(4) for general `B`, branch (5) for `B ≠ 0`).
- `Papers.arxiv_2505_12295.literalDef11Map_counterexample`: counterexample for the Definition 1.11
  misprint (`e₂` in place of `e₁`).

## Source correspondence

- `\label{31}` (Definition 2.1): `modifiedRank`.
- `\label{32}` (Remark 2.2): `modifiedRank_le_two_mul_height`, `modifiedRank_le_two_mul_width`.
- `\label{33}` (Theorem 2.3): `idemColRank_eq_rank_add_rank`.
- `\label{34}` (Corollary 2.4): `idemRowRank_eq_rank_add_rank`.
- `\label{35}`–`\label{36}` (Corollaries 2.5–2.6): `idemRowRank_eq_idemColRank`,
  `ranks_eq_modifiedRank`.
- `\label{37}` (Theorem 2.7): `colSpace_le_range_and_range_eq_idemColSpace`.
- `\label{38}` (Corollary 2.8): `finrank_range_idemLinearMap`, `ranks_eq_finrank_range`.
- `\label{310}` (Definition 2.9 & Remark 2.10): `matLinearMap`, `matLinearMap_apply_eq_mulVec`,
  `idemMatrixRep_matLinearMap_eq`, `range_matLinearMap_eq_idemColSpace`,
  `finrank_range_matLinearMap_eq`.
- `\label{311}`–`\label{313}` (Theorems 2.11–2.12 & Corollary 2.13):
  `exists_mulVec_eq_iff_augRank`, `augRank_components_iff_modifiedRank`,
  `exists_mulVec_eq_tfae`.
- `\label{314A}` (Remark 2.14): `hom_solution_tfae`, `hom_solution_set_eq_ker`,
  `hom_unique_or_infinite`.
- `\label{315A}` (Theorem 2.15) & Example 2.16: `hom_unique_of_modifiedRank_eq`,
  `hom_infinite_of_modifiedRank_ne`, `hom_all_of_modifiedRank_eq_zero`,
  `hom_example_three_by_five_infinite`.
- `\label{315}`, `\label{318}` (Theorem 2.17, Corollary 2.18, Remark 2.19):
  `sol_iff_mem_ker_add`, `sol_set_eq_ker_add`, `kerEquivSolSet`.
- Final Theorem (Theorem 2.20): `nonhom_none_or_unique_of_rank_eq_two_mul_n`,
  `nonhom_infinite_of_rank_eq_two_mul_m`, `nonhom_unique_of_rank_eq_two_mul_m_eq`,
  `nonhom_none_or_infinite_of_rank_ne`, `nonhom_none_of_rank_zero`.

## Formalization Notes

See `README.md#formalization-notes` and `literalDef11Map_counterexample` regarding the
typographical misprint in Definition 1.11.
-/

@[expose] public section

namespace Papers.arxiv_2505_12295

open Matrix

/-! ### Modified rank and equality of idempotent ranks -/

section ModifiedRank

variable {m n : Type*}

/-- Modified rank `ρ_{mr}(A) = rank(¹A) + rank(²A)` of a bicomplex matrix `A`. -/
noncomputable def modifiedRank [Fintype n] (A : Matrix m n Bicomplex) : ℕ :=
  (matComp1 A).rank + (matComp2 A).rank

/-- Definitional formula for `modifiedRank`. -/
theorem modifiedRank_def [Fintype n] (A : Matrix m n Bicomplex) :
    modifiedRank A = (matComp1 A).rank + (matComp2 A).rank := rfl

/-- Upper bound `ρ_{mr}(A) ≤ 2 * |m|` for a bicomplex matrix indexed by `m × n`. -/
theorem modifiedRank_le_two_mul_height [Fintype m] [Fintype n] (A : Matrix m n Bicomplex) :
    modifiedRank A ≤ 2 * Fintype.card m := by
  rw [modifiedRank_def]
  have h1 := (matComp1 A).rank_le_card_height
  have h2 := (matComp2 A).rank_le_card_height
  omega

/-- Upper bound `ρ_{mr}(A) ≤ 2 * |n|` for a bicomplex matrix indexed by `m × n`. -/
theorem modifiedRank_le_two_mul_width [Fintype n] (A : Matrix m n Bicomplex) :
    modifiedRank A ≤ 2 * Fintype.card n := by
  rw [modifiedRank_def]
  have h1 := (matComp1 A).rank_le_card_width
  have h2 := (matComp2 A).rank_le_card_width
  omega

private theorem finrank_map_embedE1_sup_map_embedE2 {ι : Type*}
    (S₁ S₂ : Submodule ℂ (ι → ℂ)) [Module.Finite ℂ S₁] [Module.Finite ℂ S₂] :
    Module.finrank ℂ (↥(S₁.map embedE1 ⊔ S₂.map embedE2)) =
      Module.finrank ℂ S₁ + Module.finrank ℂ S₂ := by
  have hdisj : Disjoint (S₁.map embedE1) (S₂.map embedE2) :=
    disjoint_range_embedE1_embedE2.mono (by rintro _ ⟨u, _, rfl⟩; exact ⟨u, rfl⟩)
      (by rintro _ ⟨u, _, rfl⟩; exact ⟨u, rfl⟩)
  have : Module.Finite ℂ (S₁.map embedE1) := Module.Finite.map S₁ embedE1
  have : Module.Finite ℂ (S₂.map embedE2) := Module.Finite.map S₂ embedE2
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (S₁.map embedE1) (S₂.map embedE2)
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hsup
  rw [hsup, (Submodule.equivMapOfInjective embedE1 embedE1_injective S₁).finrank_eq,
    (Submodule.equivMapOfInjective embedE2 embedE2_injective S₂).finrank_eq]

/-- The idempotent column rank equals the sum of the ranks of the two complex component matrices:
`ρ_{ic}(A) = rank(¹A) + rank(²A)`. -/
theorem idemColRank_eq_rank_add_rank [Fintype n] (A : Matrix m n Bicomplex) :
    idemColRank A = (matComp1 A).rank + (matComp2 A).rank := by
  have : Module.Finite ℂ (Submodule.span ℂ (Set.range (matComp1 A).col)) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have : Module.Finite ℂ (Submodule.span ℂ (Set.range (matComp2 A).col)) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range _)
  rw [idemColRank_def, idemColSpace_def, finrank_map_embedE1_sup_map_embedE2,
    Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]

/-- The idempotent row rank equals the sum of the ranks of the two complex component matrices:
`ρ_{ir}(A) = rank(¹A) + rank(²A)`. -/
theorem idemRowRank_eq_rank_add_rank [Finite m] [Fintype n] (A : Matrix m n Bicomplex) :
    idemRowRank A = (matComp1 A).rank + (matComp2 A).rank := by
  have : Module.Finite ℂ (Submodule.span ℂ (Set.range (matComp1 A).row)) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have : Module.Finite ℂ (Submodule.span ℂ (Set.range (matComp2 A).row)) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range _)
  rw [idemRowRank_def, idemRowSpace_def, finrank_map_embedE1_sup_map_embedE2,
    Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]

/-- Equality of idempotent row rank and idempotent column rank: `ρ_{ir}(A) = ρ_{ic}(A)`. -/
theorem idemRowRank_eq_idemColRank [Finite m] [Finite n] (A : Matrix m n Bicomplex) :
    idemRowRank A = idemColRank A := by
  have := Fintype.ofFinite n
  rw [idemRowRank_eq_rank_add_rank, idemColRank_eq_rank_add_rank]

/-- Equality chain `ρ_{ir}(A) = ρ_{ic}(A) = ρ_{mr}(A) = rank(¹A) + rank(²A)`. -/
theorem ranks_eq_modifiedRank [Finite m] [Fintype n] (A : Matrix m n Bicomplex) :
    idemRowRank A = idemColRank A ∧
      idemColRank A = modifiedRank A ∧
      modifiedRank A = (matComp1 A).rank + (matComp2 A).rank :=
  ⟨idemRowRank_eq_idemColRank A,
    (idemColRank_eq_rank_add_rank A).trans (modifiedRank_def A).symm,
    modifiedRank_def A⟩

end ModifiedRank

/-! ### Range and rank of idempotent linear maps -/

section RangeAndMatrixMap

variable {m n : Type*}

/-- If `A` is the idempotent matrix representation of `T = T₁ e₁ + T₂ e₂` in the standard bases of
`ℂⁿ` and `ℂᵐ`, then `colSpace A ≤ LinearMap.range T = idemColSpace A`. -/
theorem colSpace_le_range_and_range_eq_idemColSpace
    [Fintype n] [DecidableEq n] [Finite m]
    (T₁ T₂ : (n → ℂ) →ₗ[ℂ] (m → ℂ)) :
    let A := idemMatrixRep T₁ T₂ (Pi.basisFun ℂ n) (Pi.basisFun ℂ m)
    colSpace A ≤ LinearMap.range (idemLinearMap T₁ T₂) ∧
      LinearMap.range (idemLinearMap T₁ T₂) = idemColSpace A := by
  intro A
  have hr1 : LinearMap.range T₁ = Submodule.span ℂ (Set.range (matComp1 A).col) :=
    range_eq_colSpace_of_field T₁ (matComp1 A) (matComp1_idemMatrixRep T₁ T₂ _ _).symm
  have hr2 : LinearMap.range T₂ = Submodule.span ℂ (Set.range (matComp2 A).col) :=
    range_eq_colSpace_of_field T₂ (matComp2 A) (matComp2_idemMatrixRep T₁ T₂ _ _).symm
  have hrange : LinearMap.range (idemLinearMap T₁ T₂) = idemColSpace A := by
    rw [range_idemLinearMap, idemColSpace_def, hr1, hr2]
  exact ⟨hrange ▸ colSpace_le_idemColSpace A, hrange⟩

/-- For the standard-basis idempotent matrix `A` of `T₁ e₁ + T₂ e₂`,
`rank(T₁ e₁ + T₂ e₂) = ρ_{ic}(A)`. -/
theorem finrank_range_idemLinearMap
    [Fintype n] [DecidableEq n] [Finite m]
    (T₁ T₂ : (n → ℂ) →ₗ[ℂ] (m → ℂ)) :
    let A := idemMatrixRep T₁ T₂ (Pi.basisFun ℂ n) (Pi.basisFun ℂ m)
    Module.finrank ℂ (LinearMap.range (idemLinearMap T₁ T₂)) = idemColRank A := by
  intro A
  rw [(colSpace_le_range_and_range_eq_idemColSpace T₁ T₂).2, idemColRank_def]

/-- For the standard-basis idempotent matrix `A` of `T = T₁ e₁ + T₂ e₂`,
`ρ_{ir}(A) = ρ_{ic}(A) = ρ_{mr}(A) = rank(¹A) + rank(²A) = rank(T)`. -/
theorem ranks_eq_finrank_range
    [Fintype n] [DecidableEq n] [Finite m]
    (T₁ T₂ : (n → ℂ) →ₗ[ℂ] (m → ℂ)) :
    let A := idemMatrixRep T₁ T₂ (Pi.basisFun ℂ n) (Pi.basisFun ℂ m)
    idemRowRank A = idemColRank A ∧
      idemColRank A = modifiedRank A ∧
      modifiedRank A = (matComp1 A).rank + (matComp2 A).rank ∧
      (matComp1 A).rank + (matComp2 A).rank =
        Module.finrank ℂ (LinearMap.range (idemLinearMap T₁ T₂)) := by
  intro A
  have h1 := ranks_eq_modifiedRank A
  have h2 : (matComp1 A).rank + (matComp2 A).rank =
      Module.finrank ℂ (LinearMap.range (idemLinearMap T₁ T₂)) := by
    rw [finrank_range_idemLinearMap, idemColRank_eq_rank_add_rank]
  exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩

/-- For a bicomplex matrix `A`, `T_A := T_{¹A} e₁ + T_{²A} e₂` in `L₁^{nm} ×_e L₁^{nm}`. -/
noncomputable def matLinearMap [Fintype n] (A : Matrix m n Bicomplex) :
    (n → Bicomplex) →ₗ[ℂ] (m → Bicomplex) :=
  idemLinearMap (matComp1 A).mulVecLin (matComp2 A).mulVecLin

/-- Definitional formula for `matLinearMap`. -/
theorem matLinearMap_def [Fintype n] (A : Matrix m n Bicomplex) :
    matLinearMap A = idemLinearMap (matComp1 A).mulVecLin (matComp2 A).mulVecLin := rfl

/-- `matLinearMap A` lies in the idempotent product subspace `idemProductSpace n m`. -/
theorem matLinearMap_mem_idemProductSpace [Fintype n] (A : Matrix m n Bicomplex) :
    matLinearMap A ∈ idemProductSpace n m :=
  (mem_idemProductSpace_iff _).mpr ⟨(matComp1 A).mulVecLin, (matComp2 A).mulVecLin, rfl⟩

/-- `T_A` acts as matrix-vector multiplication `X ↦ A *ᵥ X`. -/
@[simp, grind =]
theorem matLinearMap_apply_eq_mulVec [Fintype n] (A : Matrix m n Bicomplex)
    (X : n → Bicomplex) : matLinearMap A X = A *ᵥ X := by
  rw [matLinearMap_def, idemLinearMap_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    mulVec_eq_idem]

/-- In the standard bases, the idempotent matrix representation of `T_A` is `A`. -/
theorem idemMatrixRep_matLinearMap_eq
    [Fintype n] [DecidableEq n] [Finite m]
    (A : Matrix m n Bicomplex) :
    idemMatrixRep (matComp1 A).mulVecLin (matComp2 A).mulVecLin
        (Pi.basisFun ℂ n) (Pi.basisFun ℂ m) = A := by
  rw [← (matIdemEquiv m n).injective.eq_iff, matIdemEquiv_apply, matIdemEquiv_apply,
    matComp1_idemMatrixRep, matComp2_idemMatrixRep]
  ext1
  · ext i j; simp [Matrix.mulVec_single]
  · ext i j; simp [Matrix.mulVec_single]

/-- The range of `T_A` equals the idempotent column space of `A`. -/
theorem range_matLinearMap_eq_idemColSpace [Fintype n] (A : Matrix m n Bicomplex) :
    LinearMap.range (matLinearMap A) = idemColSpace A := by
  rw [matLinearMap_def, range_idemLinearMap, idemColSpace_def,
    Matrix.range_mulVecLin, Matrix.range_mulVecLin]

/-- Rank chain for `T_A`: `rank(T_A) = rank(¹A) + rank(²A) = ρ_{ir}(A) = ρ_{ic}(A) = ρ_{mr}(A)`. -/
theorem finrank_range_matLinearMap_eq [Finite m] [Fintype n] (A : Matrix m n Bicomplex) :
    Module.finrank ℂ (LinearMap.range (matLinearMap A)) = (matComp1 A).rank + (matComp2 A).rank ∧
      (matComp1 A).rank + (matComp2 A).rank = idemRowRank A ∧
      idemRowRank A = idemColRank A ∧
      idemColRank A = modifiedRank A := by
  have h1 : Module.finrank ℂ (LinearMap.range (matLinearMap A)) =
      (matComp1 A).rank + (matComp2 A).rank := by
    rw [range_matLinearMap_eq_idemColSpace, ← idemColRank_def, idemColRank_eq_rank_add_rank]
  have hr := ranks_eq_modifiedRank A
  exact ⟨h1, (idemRowRank_eq_rank_add_rank A).symm, hr.1, hr.2.1⟩

end RangeAndMatrixMap

/-! ### Augmented matrices and solvability of `A X = B` -/

section Solvability

variable {m n : Type*}

/-- Augmented matrix `(A | B)` formed by appending `B` as an extra column. -/
def augMatrix {R : Type*} (A : Matrix m n R) (B : m → R) : Matrix m (n ⊕ Fin 1) R :=
  Matrix.fromCols A (Matrix.replicateCol (Fin 1) B)

/-- Definitional formula for `augMatrix`. -/
theorem augMatrix_def {R : Type*} (A : Matrix m n R) (B : m → R) :
    augMatrix A B = Matrix.fromCols A (Matrix.replicateCol (Fin 1) B) := rfl

@[simp]
theorem matComp1_augMatrix (A : Matrix m n Bicomplex) (B : m → Bicomplex) :
    matComp1 (augMatrix A B) = augMatrix (matComp1 A) (vecComp1 B) := by
  ext i (j | j) <;> simp [augMatrix_def]

@[simp]
theorem matComp2_augMatrix (A : Matrix m n Bicomplex) (B : m → Bicomplex) :
    matComp2 (augMatrix A B) = augMatrix (matComp2 A) (vecComp2 B) := by
  ext i (j | j) <;> simp [augMatrix_def]

private theorem span_col_augMatrix {F : Type*} [Field F]
    (M : Matrix m n F) (v : m → F) :
    Submodule.span F (Set.range (augMatrix M v).col) =
      Submodule.span F (Set.range M.col) ⊔ Submodule.span F {v} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j | _, rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, by ext i; simp [augMatrix_def]⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span (by ext i; simp [augMatrix_def]))
  · refine sup_le (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩
      exact ⟨Sum.inl j, by ext i; simp [augMatrix_def]⟩
    · rintro _ rfl
      exact Submodule.subset_span ⟨Sum.inr 0, by ext i; simp [augMatrix_def]⟩

private theorem rank_augMatrix_bounds {F : Type*} [Field F] [Fintype n]
    (M : Matrix m n F) (v : m → F) :
    M.rank ≤ (augMatrix M v).rank ∧ (augMatrix M v).rank ≤ M.rank + 1 := by
  have hle : Submodule.span F (Set.range M.col) ≤
      Submodule.span F (Set.range (augMatrix M v).col) := by
    rw [span_col_augMatrix]
    exact le_sup_left
  have hfin : Module.Finite F (Submodule.span F (Set.range (augMatrix M v).col)) :=
    Module.Finite.span_of_finite F (Set.finite_range _)
  have h1 : M.rank ≤ (augMatrix M v).rank := by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
    exact Submodule.finrank_mono hle
  have h2 : (augMatrix M v).rank ≤ M.rank + 1 := by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, span_col_augMatrix]
    have hfin1 : Module.Finite F (Submodule.span F (Set.range M.col)) :=
      Module.Finite.span_of_finite F (Set.finite_range _)
    have hfin2 : Module.Finite F (Submodule.span F ({v} : Set (m → F))) :=
      Module.Finite.span_of_finite F (Set.finite_singleton v)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span F (Set.range M.col)) (Submodule.span F {v})
    have hsing : Module.finrank F (Submodule.span F ({v} : Set (m → F))) ≤ 1 := by
      by_cases hv : v = 0
      · rw [hv, Submodule.span_zero_singleton, finrank_bot]
        exact zero_le_one
      · exact (finrank_span_singleton hv).le
    omega
  exact ⟨h1, h2⟩

private theorem exists_mulVec_eq_iff_augRank_of_field {F : Type*} [Field F] [Fintype n]
    (M : Matrix m n F) (v : m → F) :
    (∃ x : n → F, M *ᵥ x = v) ↔ (augMatrix M v).rank = M.rank := by
  have hle : Submodule.span F (Set.range M.col) ≤
      Submodule.span F (Set.range (augMatrix M v).col) := by
    rw [span_col_augMatrix]
    exact le_sup_left
  have hfin : Module.Finite F (Submodule.span F (Set.range (augMatrix M v).col)) :=
    Module.Finite.span_of_finite F (Set.finite_range _)
  have hmem : (∃ x : n → F, M *ᵥ x = v) ↔ v ∈ Submodule.span F (Set.range M.col) := by
    rw [← Matrix.range_mulVecLin]
    simp only [← Matrix.mulVecLin_apply]
    exact LinearMap.mem_range.symm
  rw [hmem, Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  refine ⟨fun hv ↦ ?_, fun heq ↦ ?_⟩
  · have hsub : Submodule.span F (Set.range (augMatrix M v).col) =
        Submodule.span F (Set.range M.col) := by
      rw [span_col_augMatrix, sup_eq_left, Submodule.span_le]
      rintro _ rfl
      exact hv
    rw [hsub]
  · have heq_sub : Submodule.span F (Set.range M.col) =
        Submodule.span F (Set.range (augMatrix M v).col) :=
      Submodule.eq_of_le_of_finrank_eq hle heq.symm
    rw [heq_sub, span_col_augMatrix]
    exact Submodule.mem_sup_right (Submodule.subset_span rfl)

/-- The bicomplex linear system `A *ᵥ X = B` has a solution iff
`rank(¹A | ¹B) = rank(¹A)` and `rank(²A | ²B) = rank(²A)`. -/
theorem exists_mulVec_eq_iff_augRank [Fintype n] (A : Matrix m n Bicomplex) (B : m → Bicomplex) :
    (∃ X : n → Bicomplex, A *ᵥ X = B) ↔
      (augMatrix (matComp1 A) (vecComp1 B)).rank = (matComp1 A).rank ∧
        (augMatrix (matComp2 A) (vecComp2 B)).rank = (matComp2 A).rank := by
  have hsol : (∃ X : n → Bicomplex, A *ᵥ X = B) ↔
      (∃ X₁ : n → ℂ, matComp1 A *ᵥ X₁ = vecComp1 B) ∧
        (∃ X₂ : n → ℂ, matComp2 A *ᵥ X₂ = vecComp2 B) := by
    refine ⟨fun ⟨X, hX⟩ ↦ ?_, fun ⟨⟨X₁, h1⟩, ⟨X₂, h2⟩⟩ ↦ ?_⟩
    · exact ⟨⟨vecComp1 X, by rw [← vecComp1_mulVec, hX]⟩,
        ⟨vecComp2 X, by rw [← vecComp2_mulVec, hX]⟩⟩
    · refine ⟨embedE1 X₁ + embedE2 X₂, ?_⟩
      rw [vec_ext_comp, vecComp1_mulVec, vecComp2_mulVec]
      simp [h1, h2]
  rw [hsol, exists_mulVec_eq_iff_augRank_of_field, exists_mulVec_eq_iff_augRank_of_field]

/-- Componentwise augmented rank equality holds iff `ρ_{mr}(A | B) = ρ_{mr}(A)`. -/
theorem augRank_components_iff_modifiedRank [Fintype n] (A : Matrix m n Bicomplex)
    (B : m → Bicomplex) :
    ((augMatrix (matComp1 A) (vecComp1 B)).rank = (matComp1 A).rank ∧
      (augMatrix (matComp2 A) (vecComp2 B)).rank = (matComp2 A).rank) ↔
      modifiedRank (augMatrix A B) = modifiedRank A := by
  rw [modifiedRank_def, modifiedRank_def, matComp1_augMatrix, matComp2_augMatrix]
  have hb1 := rank_augMatrix_bounds (matComp1 A) (vecComp1 B)
  have hb2 := rank_augMatrix_bounds (matComp2 A) (vecComp2 B)
  omega

/-- Equivalent conditions for solvability of `A *ᵥ X = B`: existence of a solution,
componentwise augmented rank equality, and `ρ_{mr}(A | B) = ρ_{mr}(A)`. -/
theorem exists_mulVec_eq_tfae [Fintype n] (A : Matrix m n Bicomplex) (B : m → Bicomplex) :
    [ ∃ X : n → Bicomplex, A *ᵥ X = B,
      (augMatrix (matComp1 A) (vecComp1 B)).rank = (matComp1 A).rank ∧
        (augMatrix (matComp2 A) (vecComp2 B)).rank = (matComp2 A).rank,
      modifiedRank (augMatrix A B) = modifiedRank A ].TFAE := by
  tfae_have 1 ↔ 2 := exists_mulVec_eq_iff_augRank A B
  tfae_have 2 ↔ 3 := augRank_components_iff_modifiedRank A B
  tfae_finish

end Solvability

/-! ### Homogeneous and inhomogeneous systems -/

section SolutionSpaces

variable {m n : Type*}

private theorem infinite_of_pos_finrank {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h : 0 < Module.finrank ℂ V) : Infinite V := by
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := by
    by_contra h0
    push Not at h0
    have hsub : Subsingleton V := ⟨fun a b ↦ sub_eq_zero.mp (h0 (a - b))⟩
    rw [Module.finrank_zero_of_subsingleton] at h
    omega
  refine Infinite.of_injective (fun k : ℕ ↦ (k : ℂ) • v) fun k₁ k₂ hk ↦ ?_
  dsimp only at hk
  by_contra hne
  have hsub : ((k₁ : ℂ) - (k₂ : ℂ)) • v = 0 := by rw [sub_smul, hk, sub_self]
  rcases smul_eq_zero.mp hsub with hc0 | hv0
  · exact hne (Nat.cast_injective (sub_eq_zero.mp hc0))
  · exact hv hv0

private theorem finrank_ker_matLinearMap [Fintype n] (A : Matrix m n Bicomplex) :
    modifiedRank A + Module.finrank ℂ (LinearMap.ker (matLinearMap A)) = 2 * Fintype.card n := by
  have hrk := (matLinearMap A).finrank_range_add_finrank_ker
  rw [finrank_bicomplex_fun, range_matLinearMap_eq_idemColSpace, ← idemColRank_def,
    idemColRank_eq_rank_add_rank, ← modifiedRank_def] at hrk
  exact hrk

/-- Equivalent conditions for `Y` to solve `A *ᵥ X = 0`: `A *ᵥ Y = 0`, `Y ∈ ker (T_A)`, and
`¹Y ∈ ker (T_{¹A})` with `²Y ∈ ker (T_{²A})`. -/
theorem hom_solution_tfae [Fintype n] (A : Matrix m n Bicomplex) (Y : n → Bicomplex) :
    [ A *ᵥ Y = 0,
      Y ∈ LinearMap.ker (matLinearMap A),
      vecComp1 Y ∈ LinearMap.ker (matComp1 A).mulVecLin ∧
        vecComp2 Y ∈ LinearMap.ker (matComp2 A).mulVecLin ].TFAE := by
  tfae_have 1 ↔ 2 := by
    rw [LinearMap.mem_ker, matLinearMap_apply_eq_mulVec]
  tfae_have 1 ↔ 3 := by
    rw [vec_ext_comp, vecComp1_mulVec, vecComp2_mulVec, vecComp1_zero, vecComp2_zero,
      LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  tfae_finish

/-- The solution set of `A *ᵥ X = 0` equals `ker (T_A) = ker (T_{¹A}) ×_e ker (T_{²A})`. -/
theorem hom_solution_set_eq_ker [Fintype n] (A : Matrix m n Bicomplex) :
    {Y : n → Bicomplex | A *ᵥ Y = 0} = (LinearMap.ker (matLinearMap A) : Set (n → Bicomplex)) ∧
      LinearMap.ker (matLinearMap A) =
        (LinearMap.ker (matComp1 A).mulVecLin).map embedE1 ⊔
          (LinearMap.ker (matComp2 A).mulVecLin).map embedE2 := by
  refine ⟨Set.ext fun Y ↦ ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, matLinearMap_apply_eq_mulVec]
  · rw [matLinearMap_def, ker_idemLinearMap]

/-- Every homogeneous bicomplex system `A *ᵥ X = 0` has either a unique solution or infinitely
many solutions. -/
theorem hom_unique_or_infinite [Fintype n] (A : Matrix m n Bicomplex) :
    (∃! X : n → Bicomplex, A *ᵥ X = 0) ∨ Infinite {X : n → Bicomplex // A *ᵥ X = 0} := by
  by_cases hk : Module.finrank ℂ (LinearMap.ker (matLinearMap A)) = 0
  · left
    refine ⟨0, Matrix.mulVec_zero A, fun X hX ↦ ?_⟩
    have hker : LinearMap.ker (matLinearMap A) = ⊥ :=
      Submodule.finrank_eq_zero.mp hk
    have hmem : X ∈ LinearMap.ker (matLinearMap A) := by
      rw [LinearMap.mem_ker, matLinearMap_apply_eq_mulVec, hX]
    rwa [hker, Submodule.mem_bot] at hmem
  · right
    have hinf : Infinite (LinearMap.ker (matLinearMap A)) :=
      infinite_of_pos_finrank (Nat.pos_of_ne_zero hk)
    let e : LinearMap.ker (matLinearMap A) ≃ {X : n → Bicomplex // A *ᵥ X = 0} :=
      { toFun := fun ⟨X, hX⟩ ↦ ⟨X, by simpa [LinearMap.mem_ker] using hX⟩
        invFun := fun ⟨X, hX⟩ ↦ ⟨X, by simpa [LinearMap.mem_ker] using hX⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact (Equiv.infinite_iff e).mp hinf

/-- If `ρ_{mr}(A) = 2 * |n|`, then `A *ᵥ X = 0` has the unique solution `0`. -/
theorem hom_unique_of_modifiedRank_eq [Fintype n] (A : Matrix m n Bicomplex)
    (h : modifiedRank A = 2 * Fintype.card n) :
    ∃! X : n → Bicomplex, A *ᵥ X = 0 := by
  have hrk := finrank_ker_matLinearMap A
  rw [h] at hrk
  have hk : Module.finrank ℂ (LinearMap.ker (matLinearMap A)) = 0 := by omega
  have hbot : LinearMap.ker (matLinearMap A) = ⊥ := Submodule.finrank_eq_zero.mp hk
  refine ⟨0, Matrix.mulVec_zero A, fun X hX ↦ ?_⟩
  have hmem : X ∈ LinearMap.ker (matLinearMap A) := by
    rw [LinearMap.mem_ker, matLinearMap_apply_eq_mulVec, hX]
  rwa [hbot, Submodule.mem_bot] at hmem

/-- If `ρ_{mr}(A) = k ≠ 2 * |n|`, then `A *ᵥ X = 0` has infinitely many solutions. -/
theorem hom_infinite_of_modifiedRank_ne [Fintype n] (A : Matrix m n Bicomplex) {k : ℕ}
    (hk : modifiedRank A = k) (hne : k ≠ 2 * Fintype.card n) :
    Infinite {X : n → Bicomplex // A *ᵥ X = 0} := by
  have hrk := finrank_ker_matLinearMap A
  rw [hk] at hrk
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker (matLinearMap A)) := by omega
  have hinf := infinite_of_pos_finrank hpos
  let e : LinearMap.ker (matLinearMap A) ≃ {X : n → Bicomplex // A *ᵥ X = 0} :=
    { toFun := fun ⟨X, hX⟩ ↦ ⟨X, by simpa [LinearMap.mem_ker] using hX⟩
      invFun := fun ⟨X, hX⟩ ↦ ⟨X, by simpa [LinearMap.mem_ker] using hX⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact (Equiv.infinite_iff e).mp hinf

/-- If `ρ_{mr}(A) = 0`, then every vector `X : n → Bicomplex` solves `A *ᵥ X = 0`. -/
theorem hom_all_of_modifiedRank_eq_zero [Fintype n] (A : Matrix m n Bicomplex)
    (h0 : modifiedRank A = 0) :
    ∀ X : n → Bicomplex, A *ᵥ X = 0 := by
  have hrk := finrank_ker_matLinearMap A
  rw [h0, zero_add] at hrk
  have htop : LinearMap.ker (matLinearMap A) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrk, finrank_bicomplex_fun])
  intro X
  have hmem : X ∈ LinearMap.ker (matLinearMap A) := by rw [htop]; trivial
  simpa [LinearMap.mem_ker] using hmem

/-- Any `3 × 5` homogeneous bicomplex system `A *ᵥ X = 0` has infinitely many solutions, since
`ρ_{mr}(A) ≤ 6 ≠ 10`. -/
theorem hom_example_three_by_five_infinite (A : Matrix (Fin 3) (Fin 5) Bicomplex) :
    Infinite {X : Fin 5 → Bicomplex // A *ᵥ X = 0} := by
  have hle : modifiedRank A ≤ 6 := by
    simpa using modifiedRank_le_two_mul_height A
  exact hom_infinite_of_modifiedRank_ne A rfl (by simp; omega)

/-- Given a particular solution `S` of `A *ᵥ X = B`, a vector `Y` solves `A *ᵥ X = B` iff
`Y ∈ ker (T_A) + S`. -/
theorem sol_iff_mem_ker_add [Fintype n] (A : Matrix m n Bicomplex) (B : m → Bicomplex)
    {S : n → Bicomplex} (hS : A *ᵥ S = B) (Y : n → Bicomplex) :
    A *ᵥ Y = B ↔
      Y ∈ (fun U ↦ U + S) '' (LinearMap.ker (matLinearMap A) : Set (n → Bicomplex)) := by
  refine ⟨fun hY ↦ ?_, ?_⟩
  · refine ⟨Y - S, ?_, sub_add_cancel Y S⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, matLinearMap_apply_eq_mulVec,
      matLinearMap_apply_eq_mulVec, hY, hS, sub_self]
  · rintro ⟨U, hU, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hU
    rw [← matLinearMap_apply_eq_mulVec, map_add, hU, zero_add, matLinearMap_apply_eq_mulVec, hS]

/-- Given a particular solution `S` of `A *ᵥ X = B`, the solution set equals `ker (T_A) + S`. -/
theorem sol_set_eq_ker_add [Fintype n] (A : Matrix m n Bicomplex) (B : m → Bicomplex)
    {S : n → Bicomplex} (hS : A *ᵥ S = B) :
    {Y : n → Bicomplex | A *ᵥ Y = B} =
      (fun U ↦ U + S) '' (LinearMap.ker (matLinearMap A) : Set (n → Bicomplex)) :=
  Set.ext (sol_iff_mem_ker_add A B hS)

/-- Translation `U ↦ U + S` is a bijection from `ker (T_A)` onto `{Y // A *ᵥ Y = B}`. -/
noncomputable def kerEquivSolSet [Fintype n] (A : Matrix m n Bicomplex) (B : m → Bicomplex)
    {S : n → Bicomplex} (hS : A *ᵥ S = B) :
    LinearMap.ker (matLinearMap A) ≃ {Y : n → Bicomplex // A *ᵥ Y = B} where
  toFun U := ⟨U.1 + S, (sol_iff_mem_ker_add A B hS _).mpr ⟨U.1, U.2, rfl⟩⟩
  invFun Y := ⟨Y.1 - S, by
    rw [LinearMap.mem_ker, map_sub, matLinearMap_apply_eq_mulVec,
      matLinearMap_apply_eq_mulVec, Y.2, hS, sub_self]⟩
  left_inv U := Subtype.ext (add_sub_cancel_right U.1 S)
  right_inv Y := Subtype.ext (sub_add_cancel Y.1 S)

@[simp, grind =]
theorem kerEquivSolSet_apply [Fintype n] (A : Matrix m n Bicomplex) (B : m → Bicomplex)
    {S : n → Bicomplex} (hS : A *ᵥ S = B) (U : LinearMap.ker (matLinearMap A)) :
    (kerEquivSolSet A B hS U : n → Bicomplex) = U.1 + S := rfl

@[simp, grind =]
theorem kerEquivSolSet_symm_apply [Fintype n] (A : Matrix m n Bicomplex) (B : m → Bicomplex)
    {S : n → Bicomplex} (hS : A *ᵥ S = B) (Y : {Y : n → Bicomplex // A *ᵥ Y = B}) :
    ((kerEquivSolSet A B hS).symm Y : n → Bicomplex) = Y.1 - S := rfl

private theorem matLinearMap_surjective_of_modifiedRank_eq_two_mul
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bicomplex) (h : modifiedRank A = 2 * m) :
    Function.Surjective (matLinearMap A) := by
  have h1 : (matComp1 A).rank ≤ m := (matComp1 A).rank_le_height
  have h2 : (matComp2 A).rank ≤ m := (matComp2 A).rank_le_height
  rw [modifiedRank_def] at h
  have hr1 : (matComp1 A).rank = Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  have hr2 : (matComp2 A).rank = Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  have hs1 := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr1
  have hs2 := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr2
  intro B
  obtain ⟨X₁, hX₁⟩ := hs1 (vecComp1 B)
  obtain ⟨X₂, hX₂⟩ := hs2 (vecComp2 B)
  refine ⟨embedE1 X₁ + embedE2 X₂, ?_⟩
  rw [matLinearMap_apply_eq_mulVec, vec_ext_comp, vecComp1_mulVec, vecComp2_mulVec]
  simp [hX₁, hX₂]

/-- For `A ∈ ℂ₂^{m × n}` and any right-hand side `B`, if `ρ_{mr}(A) = 2 * n`, then `A *ᵥ X = B`
has either no solution or a unique solution (in particular when `n < m` and `B ≠ 0`). -/
theorem nonhom_none_or_unique_of_rank_eq_two_mul_n {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Bicomplex) (B : Fin m → Bicomplex)
    (hr : modifiedRank A = 2 * n) :
    (¬ ∃ X : Fin n → Bicomplex, A *ᵥ X = B) ∨ (∃! X : Fin n → Bicomplex, A *ᵥ X = B) := by
  by_cases hex : ∃ S : Fin n → Bicomplex, A *ᵥ S = B
  · right
    obtain ⟨S, hS⟩ := hex
    have hrk := finrank_ker_matLinearMap A
    rw [Fintype.card_fin, hr] at hrk
    have hbot : LinearMap.ker (matLinearMap A) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    refine ⟨S, hS, fun Y hY ↦ ?_⟩
    obtain ⟨U, hU, hYU⟩ := (sol_iff_mem_ker_add A B hS Y).mp hY
    rw [SetLike.mem_coe, hbot, Submodule.mem_bot] at hU
    dsimp only at hYU
    rw [← hYU, hU, zero_add]
  · exact Or.inl hex

/-- For `A ∈ ℂ₂^{m × n}` and any right-hand side `B`, if `ρ_{mr}(A) = 2 * m` and `m < n`, then
`A *ᵥ X = B` has infinitely many solutions. -/
theorem nonhom_infinite_of_rank_eq_two_mul_m {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Bicomplex) (B : Fin m → Bicomplex)
    (hr : modifiedRank A = 2 * m) (hlt : m < n) :
    Infinite {X : Fin n → Bicomplex // A *ᵥ X = B} := by
  obtain ⟨S, hS⟩ := matLinearMap_surjective_of_modifiedRank_eq_two_mul A hr B
  rw [matLinearMap_apply_eq_mulVec] at hS
  have hrk := finrank_ker_matLinearMap A
  rw [Fintype.card_fin, hr] at hrk
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker (matLinearMap A)) := by omega
  exact (Equiv.infinite_iff (kerEquivSolSet A B hS)).mp (infinite_of_pos_finrank hpos)

/-- For `A ∈ ℂ₂^{m × n}` and any right-hand side `B`, if `ρ_{mr}(A) = 2 * m` and `m = n`, then
`A *ᵥ X = B` has a unique solution. -/
theorem nonhom_unique_of_rank_eq_two_mul_m_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Bicomplex) (B : Fin m → Bicomplex)
    (hr : modifiedRank A = 2 * m) (heq : m = n) :
    ∃! X : Fin n → Bicomplex, A *ᵥ X = B := by
  subst heq
  obtain ⟨S, hS⟩ := matLinearMap_surjective_of_modifiedRank_eq_two_mul A hr B
  rw [matLinearMap_apply_eq_mulVec] at hS
  have hrk := finrank_ker_matLinearMap A
  rw [Fintype.card_fin, hr] at hrk
  have hbot : LinearMap.ker (matLinearMap A) = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  refine ⟨S, hS, fun Y hY ↦ ?_⟩
  obtain ⟨U, hU, hYU⟩ := (sol_iff_mem_ker_add A B hS Y).mp hY
  rw [SetLike.mem_coe, hbot, Submodule.mem_bot] at hU
  dsimp only at hYU
  rw [← hYU, hU, zero_add]

/-- For `A ∈ ℂ₂^{m × n}` and any right-hand side `B`, if `ρ_{mr}(A) = k` with `k ≠ 2 * n`, then
`A *ᵥ X = B` has either no solution or infinitely many solutions (in particular when `k ≠ 2 * m`
and `B ≠ 0`). -/
theorem nonhom_none_or_infinite_of_rank_ne {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Bicomplex) (B : Fin m → Bicomplex)
    {k : ℕ} (hk : modifiedRank A = k) (hkn : k ≠ 2 * n) :
    (¬ ∃ X : Fin n → Bicomplex, A *ᵥ X = B) ∨
      Infinite {X : Fin n → Bicomplex // A *ᵥ X = B} := by
  by_cases hex : ∃ S : Fin n → Bicomplex, A *ᵥ S = B
  · right
    obtain ⟨S, hS⟩ := hex
    have hrk := finrank_ker_matLinearMap A
    rw [Fintype.card_fin, hk] at hrk
    have hpos : 0 < Module.finrank ℂ (LinearMap.ker (matLinearMap A)) := by omega
    exact (Equiv.infinite_iff (kerEquivSolSet A B hS)).mp (infinite_of_pos_finrank hpos)
  · exact Or.inl hex

/-- For `A ∈ ℂ₂^{m × n}` and `B ≠ 0`, if `ρ_{mr}(A) = 0`, then `A *ᵥ X = B` has no solution. -/
theorem nonhom_none_of_rank_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Bicomplex) {B : Fin m → Bicomplex} (hB : B ≠ 0)
    (h0 : modifiedRank A = 0) :
    ¬ ∃ X : Fin n → Bicomplex, A *ᵥ X = B := by
  rintro ⟨X, hX⟩
  apply hB
  rw [← hX, hom_all_of_modifiedRank_eq_zero A h0 X]

end SolutionSpaces

/-! ### Non-vacuity witnesses and erratum counterexample -/

section Witnesses

/-- Concrete `2 × 2` bicomplex zero-divisor matrix `diag(e₁, e₂)` having `modifiedRank = 2`
while each component matrix has rank `1`. -/
noncomputable def witnessDiagIdem : Matrix (Fin 2) (Fin 2) Bicomplex :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then e₁ else e₂) else 0

/-- The modified rank of `witnessDiagIdem` equals `2`. -/
theorem witnessDiagIdem_modifiedRank : modifiedRank witnessDiagIdem = 2 := by
  have hm1 : matComp1 witnessDiagIdem = Matrix.diagonal ![1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessDiagIdem]
  have hm2 : matComp2 witnessDiagIdem = Matrix.diagonal ![0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessDiagIdem]
  rw [modifiedRank_def, hm1, hm2, Matrix.rank_diagonal, Matrix.rank_diagonal]
  have h1 : Fintype.card {i : Fin 2 // (![1, 0] : Fin 2 → ℂ) i ≠ 0} = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨⟨0, by simp⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    fin_cases i
    · rfl
    · simp at hi
  have h2 : Fintype.card {i : Fin 2 // (![0, 1] : Fin 2 → ℂ) i ≠ 0} = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨⟨1, by simp⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    fin_cases i
    · simp at hi
    · rfl
  rw [h1, h2]

/-- Joint non-vacuity witness for the intermediate-rank branch (`k ≠ 2 * n, 2 * m`):
`witnessDiagIdem *ᵥ X = ![e₁, e₂]` is solvable with infinitely many solutions, whereas
`witnessDiagIdem *ᵥ X = ![e₂, 0]` has none. -/
theorem witnessDiagIdem_solvable_and_unsolvable :
    Infinite {X : Fin 2 → Bicomplex // witnessDiagIdem *ᵥ X = ![e₁, e₂]} ∧
      ¬ ∃ X : Fin 2 → Bicomplex, witnessDiagIdem *ᵥ X = ![e₂, 0] := by
  refine ⟨?_, ?_⟩
  · have hex : ∃ X : Fin 2 → Bicomplex, witnessDiagIdem *ᵥ X = ![e₁, e₂] := by
      refine ⟨![e₁, e₂], ?_⟩
      ext1 i
      fin_cases i <;> simp [witnessDiagIdem, Matrix.mulVec, dotProduct]
    have h4 := nonhom_none_or_infinite_of_rank_ne witnessDiagIdem ![e₁, e₂]
      witnessDiagIdem_modifiedRank (by decide)
    exact h4.resolve_left (not_not.mpr hex)
  · rintro ⟨X, hX⟩
    have h0 := congrArg (fun v : Fin 2 → Bicomplex ↦ comp2 (v 0)) hX
    have hlhs : comp2 ((witnessDiagIdem *ᵥ X) 0) = 0 := by
      simp [witnessDiagIdem, Matrix.mulVec, dotProduct]
    rw [hlhs] at h0
    simp at h0

/-- Concrete `2 × 2` full-rank bicomplex witness `diag(e₁ + 2 e₂, 3 e₁ + e₂)` having
`modifiedRank = 4 = 2 * 2`, so every right-hand side yields a unique solution. -/
noncomputable def witnessFullSquare : Matrix (Fin 2) (Fin 2) Bicomplex :=
  Matrix.of fun i j ↦
    if i = j then (if i = 0 then e₁ + (2 : ℂ) • e₂ else (3 : ℂ) • e₁ + e₂) else 0

/-- Unique solvability of `witnessFullSquare *ᵥ X = ![e₁, e₂]`. -/
theorem witnessFullSquare_unique :
    ∃! X : Fin 2 → Bicomplex, witnessFullSquare *ᵥ X = ![e₁, e₂] := by
  have hm1 : matComp1 witnessFullSquare = Matrix.diagonal ![1, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessFullSquare]
  have hm2 : matComp2 witnessFullSquare = Matrix.diagonal ![2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessFullSquare]
  have hr : modifiedRank witnessFullSquare = 2 * 2 := by
    rw [modifiedRank_def, hm1, hm2, Matrix.rank_diagonal, Matrix.rank_diagonal]
    have h1 : Fintype.card {i : Fin 2 // (![1, 3] : Fin 2 → ℂ) i ≠ 0} = 2 := by
      simpa using Fintype.card_congr
        ⟨fun x : {i : Fin 2 // (![1, 3] : Fin 2 → ℂ) i ≠ 0} ↦ x.1,
         fun i ↦ ⟨i, by fin_cases i <;> norm_num⟩,
         fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    have h2 : Fintype.card {i : Fin 2 // (![2, 1] : Fin 2 → ℂ) i ≠ 0} = 2 := by
      simpa using Fintype.card_congr
        ⟨fun x : {i : Fin 2 // (![2, 1] : Fin 2 → ℂ) i ≠ 0} ↦ x.1,
         fun i ↦ ⟨i, by fin_cases i <;> norm_num⟩,
         fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    rw [h1, h2]
  exact nonhom_unique_of_rank_eq_two_mul_m_eq witnessFullSquare ![e₁, e₂] hr rfl

private theorem rank_pos_of_ne_zero {m n : Type*} [Fintype n]
    (M : Matrix m n ℂ) {i : m} {j : n} (h : M i j ≠ 0) : 0 < M.rank := by
  by_contra h0
  have h0' : M.rank = 0 := by omega
  have : Module.Finite ℂ (Submodule.span ℂ (Set.range M.col)) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have hbot : Submodule.span ℂ (Set.range M.col) = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rwa [Matrix.rank_eq_finrank_span_cols] at h0')
  have hcol : M.col j = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.subset_span ⟨j, rfl⟩)
  exact h (congrFun hcol i)

/-- Concrete `2 × 1` full-column-rank bicomplex matrix `[1; e₁]` with `modifiedRank = 2`. -/
noncomputable def witnessTallFullCol : Matrix (Fin 2) (Fin 1) Bicomplex :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else e₁

/-- Non-vacuity witness for the tall full-column-rank branch (`n < m`, `modifiedRank A = 2 * n`):
`witnessTallFullCol *ᵥ X = ![1, e₁]` has a unique solution, while `![0, e₂]` has none. -/
theorem witnessTallFullCol_unique_and_none :
    (∃! X : Fin 1 → Bicomplex, witnessTallFullCol *ᵥ X = ![1, e₁]) ∧
      ¬ ∃ X : Fin 1 → Bicomplex, witnessTallFullCol *ᵥ X = ![0, e₂] := by
  have hr : modifiedRank witnessTallFullCol = 2 * 1 := by
    have hle := modifiedRank_le_two_mul_width witnessTallFullCol
    have hr1 : 0 < (matComp1 witnessTallFullCol).rank :=
      rank_pos_of_ne_zero _ (i := 0) (j := 0) (by simp [witnessTallFullCol])
    have hr2 : 0 < (matComp2 witnessTallFullCol).rank :=
      rank_pos_of_ne_zero _ (i := 0) (j := 0) (by simp [witnessTallFullCol])
    rw [modifiedRank_def] at hle ⊢
    rw [Fintype.card_fin] at hle
    omega
  refine ⟨?_, ?_⟩
  · have hex : ∃ X : Fin 1 → Bicomplex, witnessTallFullCol *ᵥ X = ![1, e₁] := by
      refine ⟨fun _ ↦ 1, ?_⟩
      ext1 i
      fin_cases i <;> simp [witnessTallFullCol, Matrix.mulVec, dotProduct]
    exact (nonhom_none_or_unique_of_rank_eq_two_mul_n witnessTallFullCol ![1, e₁] hr).resolve_left
      (not_not.mpr hex)
  · rintro ⟨X, hX⟩
    have h1 := congrArg (fun v : Fin 2 → Bicomplex ↦ comp2 (v 1)) hX
    have hlhs : comp2 ((witnessTallFullCol *ᵥ X) 1) = 0 := by
      simp [witnessTallFullCol, Matrix.mulVec, dotProduct]
    rw [hlhs] at h1
    simp at h1

/-- Concrete `1 × 2` full-row-rank bicomplex row matrix `[e₁ + 2 e₂, i₂]` with
`modifiedRank = 2`. -/
noncomputable def witnessWideFullRow : Matrix (Fin 1) (Fin 2) Bicomplex :=
  Matrix.of fun _ j ↦ if j = 0 then e₁ + (2 : ℂ) • e₂ else i₂

/-- Non-vacuity witness for the wide full-row-rank branch (`m < n`, `modifiedRank A = 2 * m`):
`witnessWideFullRow *ᵥ X = ![e₁ + 2 e₂]` has infinitely many solutions. -/
theorem witnessWideFullRow_infinite :
    Infinite {X : Fin 2 → Bicomplex // witnessWideFullRow *ᵥ X = ![e₁ + (2 : ℂ) • e₂]} := by
  have hr : modifiedRank witnessWideFullRow = 2 * 1 := by
    have hle := modifiedRank_le_two_mul_height witnessWideFullRow
    have hr1 : 0 < (matComp1 witnessWideFullRow).rank :=
      rank_pos_of_ne_zero _ (i := 0) (j := 0) (by simp [witnessWideFullRow])
    have hr2 : 0 < (matComp2 witnessWideFullRow).rank :=
      rank_pos_of_ne_zero _ (i := 0) (j := 0) (by simp [witnessWideFullRow])
    rw [modifiedRank_def] at hle ⊢
    rw [Fintype.card_fin] at hle
    omega
  exact nonhom_infinite_of_rank_eq_two_mul_m witnessWideFullRow ![e₁ + (2 : ℂ) • e₂] hr (by decide)

/-- Non-vacuity and sharpness witness for the rank-zero branch: `(0 : Matrix (Fin 2) (Fin 2) ℂ₂)`
has `modifiedRank = 0`, no solution for `B = ![e₁, 0] ≠ 0`, and solvable (`X = 0`) when `B = 0`. -/
theorem witnessZeroMatrix_none_and_sharp :
    (¬ ∃ X : Fin 2 → Bicomplex, (0 : Matrix (Fin 2) (Fin 2) Bicomplex) *ᵥ X = ![e₁, 0]) ∧
      ∃ X : Fin 2 → Bicomplex, (0 : Matrix (Fin 2) (Fin 2) Bicomplex) *ᵥ X = 0 := by
  have h0 : modifiedRank (0 : Matrix (Fin 2) (Fin 2) Bicomplex) = 0 := by
    simp [modifiedRank_def]
  have hB : (![e₁, 0] : Fin 2 → Bicomplex) ≠ 0 := by
    intro h
    exact e₁_ne_zero (congrFun h 0)
  exact ⟨nonhom_none_of_rank_zero (0 : Matrix (Fin 2) (Fin 2) Bicomplex) hB h0,
    ⟨0, Matrix.zero_mulVec 0⟩⟩

/-- Variant of the idempotent linear map using `e₂` in both terms:
`x ↦ T₁(¹x) e₂ + T₂(²x) e₂`. -/
noncomputable def literalDef11Map {n m : Type*} (T₁ T₂ : (n → ℂ) →ₗ[ℂ] (m → ℂ))
    (x : n → Bicomplex) : m → Bicomplex :=
  embedE2 (T₁ (vecComp1 x)) + embedE2 (T₂ (vecComp2 x))

/-- Counterexample showing that the literal `e₂ + e₂` formula fails range splitting for
`n = m = 1`, `T₁ = id`, `T₂ = 0`, whereas `idemLinearMap` (`T₁ e₁ + T₂ e₂`) satisfies it. -/
theorem literalDef11Map_counterexample :
    let T₁ : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) := LinearMap.id
    let T₂ : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) := 0
    let y : Fin 1 → Bicomplex := embedE1 (fun _ ↦ 1)
    y ∈ (LinearMap.range T₁).map embedE1 ⊔ (LinearMap.range T₂).map embedE2 ∧
      y ∉ Set.range (literalDef11Map T₁ T₂) := by
  refine ⟨?_, ?_⟩
  · exact Submodule.mem_sup_left ⟨fun _ ↦ 1, ⟨fun _ ↦ 1, rfl⟩, rfl⟩
  · rintro ⟨x, hx⟩
    have h0 := congrArg (fun v : Fin 1 → Bicomplex ↦ comp1 (v 0)) hx
    simp [literalDef11Map] at h0

end Witnesses

end Papers.arxiv_2505_12295
