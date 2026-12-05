module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexis Montoison, François Pacaud, Michael Saunders, Sungho Shin, and Dominique Orban,
"MadNCL: A GPU Implementation of Algorithm NCL for Large-Scale, Degenerate Nonlinear Programs",
arXiv:2510.05885, https://arxiv.org/abs/2510.05885.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
public import PaperLib.LinearAlgebra.QuadraticForm.Signature
public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized
public import TauCeti.LinearAlgebra.Matrix.LDU

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm

/-!
# Saddle-Point Inertia, Symmetric Quasi-Definite Matrices, and Regularized KKT Systems

Formalization of the symmetric quasi-definiteness, strong factorizability, and KKT matrix inertia
analysis from Sections 3–4 of Montoison, Pacaud, Saunders, Shin, and Orban
("MadNCL: A GPU Implementation of Algorithm NCL for Large-Scale, Degenerate Nonlinear Programs",
`arXiv:2510.05885`):

1. **Three-part matrix inertia (`matrixInertia`)**: positive, negative, and zero inertia counts
   `(n₊, n₋, n₀) : ℕ × ℕ × ℕ` attached to a real square matrix, congruence and reindexing
   invariance, two- and three-block diagonal additivity, diagonal and scaled-identity inertia,
   definiteness characterizations, and Haynsworth inertia additivity around invertible `(1,1)` and
   `(2,2)` blocks.
2. **Vanderbei symmetric quasi-definite (SQD) matrices (`IsSQD`)**: symmetry, invertibility, exact
   inertia `(card ι, card κ, 0)`, invertibility of all principal submatrices, and strong
   factorizability (`IsSQD.existsUnique_blockLDU_of_rank` for any block ranking and
   `IsSQD.existsUnique_ldlt_of_perm` for any symmetric permutation).
3. **KKT block matrices, Sylvester inertia equivalences, Gould's theorem, and regularization**:
   the augmented-Lagrangian `K₂`, stabilized `K₂ᵣ`, condensed `K₁`, and NCO condensed `K₁ₛ`
   matrices (`k2Matrix`, `k2rMatrix`, `k1Matrix`, `omegaReg`, `k1sRegMatrix`), the Sylvester
   inertia chain relating `K₂`, `K₂ᵣ`, `K₁`, and `K₁ₛ`, Gould's (1985) saddle-point inertia
   characterization (`matrixInertia_saddle_zero_iff`), unregularized `K₂` nullity and inertia
   equivalence, and existence of sufficiently large primal regularization `δ₀ > 0` guaranteeing
   `K₁ ≻ 0`, SQD `K₂ᵣ`, and target inertia for `K₂ᵣ` and `K₂`.

## Main declarations

- **Matrix inertia (`matrixInertia`)**: `Papers.«arxiv-2510.05885».matrixInertia`,
  `Papers.«arxiv-2510.05885».matrixInertia_def`, `Papers.«arxiv-2510.05885».matrixInertia_fst`,
  `Papers.«arxiv-2510.05885».matrixInertia_snd`, `Papers.«arxiv-2510.05885».matrixInertia_thd`,
  `Papers.«arxiv-2510.05885».matrixInertia_sum_eq_card`,
  `Papers.«arxiv-2510.05885».matrixInertia_submatrix_equiv_self`,
  `Papers.«arxiv-2510.05885».matrixInertia_congr`,
  `Papers.«arxiv-2510.05885».matrixInertia_fromBlocks_zero`,
  `Papers.«arxiv-2510.05885».matrixInertia_fromBlocks3_diagonal`,
  `Papers.«arxiv-2510.05885».matrixInertia_diagonal`,
  `Papers.«arxiv-2510.05885».matrixInertia_smul_one_of_pos`,
  `Papers.«arxiv-2510.05885».matrixInertia_smul_one_neg_of_pos`,
  `Papers.«arxiv-2510.05885».matrixInertia_eq_card_zero_zero_iff_posDef`,
  `Papers.«arxiv-2510.05885».matrixInertia_eq_zero_card_zero_iff_neg_posDef`,
  `Papers.«arxiv-2510.05885».matrixInertia_fromBlocks_of_isUnit₁₁`,
  `Papers.«arxiv-2510.05885».matrixInertia_fromBlocks_of_isUnit₂₂`.
- **SQD matrices and strong factorizability (`IsSQD`)**: `Papers.«arxiv-2510.05885».IsSQD`,
  `Papers.«arxiv-2510.05885».isSQD_def`, `Papers.«arxiv-2510.05885».isSQD_iff`,
  `Papers.«arxiv-2510.05885».isSQD_fromBlocks_iff`, `Papers.«arxiv-2510.05885».IsSQD.isSymm`,
  `Papers.«arxiv-2510.05885».IsSQD.isUnit`, `Papers.«arxiv-2510.05885».IsSQD.matrixInertia`,
  `Papers.«arxiv-2510.05885».IsSQD.isUnit_toSquareBlockProp`,
  `Papers.«arxiv-2510.05885».IsSQD.existsUnique_blockLDU_of_rank`,
  `Papers.«arxiv-2510.05885».IsSQD.existsUnique_ldlt_of_perm`.
- **KKT systems, Gould characterization, and regularization**: `Papers.«arxiv-2510.05885».k2Matrix`,
  `Papers.«arxiv-2510.05885».k2rMatrix`, `Papers.«arxiv-2510.05885».k1Matrix`,
  `Papers.«arxiv-2510.05885».isSQD_k2rMatrix_of_posDef`,
  `Papers.«arxiv-2510.05885».matrixInertia_k2Matrix_eq_add_k2rMatrix`,
  `Papers.«arxiv-2510.05885».matrixInertia_k2rMatrix_eq_add_k1Matrix`,
  `Papers.«arxiv-2510.05885».k2Matrix_inertia_iff_k2r_iff_k1`,
  `Papers.«arxiv-2510.05885».matrixInertia_saddle_zero_iff`,
  `Papers.«arxiv-2510.05885».matrixInertia_k2Matrix_unreg_iff`,
  `Papers.«arxiv-2510.05885».omegaReg`, `Papers.«arxiv-2510.05885».k1sRegMatrix`,
  `Papers.«arxiv-2510.05885».matrixInertia_k1Matrix_nco_eq_add_k1sRegMatrix`,
  `Papers.«arxiv-2510.05885».matrixInertia_k1Matrix_nco_iff_k1sRegMatrix`,
  `Papers.«arxiv-2510.05885».matrixInertia_k1Matrix_nco_iff_posDef`,
  `Papers.«arxiv-2510.05885».exists_posDef_k1Matrix_of_isSymm`,
  `Papers.«arxiv-2510.05885».exists_inertia_k2rMatrix_and_k2Matrix_of_isSymm`,
  `Papers.«arxiv-2510.05885».exists_sqd_and_regularization_witness_fin2`.

## Source correspondence

Corresponds to `arxiv.tex`:
- Section 3.1 (`\eqref{eq:K2unreg}`, `\eqref{eq:K2}`, Gould 1985):
  `matrixInertia_saddle_zero_iff`, `matrixInertia_k2Matrix_unreg_iff`.
- Section 3.2 (`\eqref{eq:K2r}`, Vanderbei 1995 SQD strong factorizability): `IsSQD`,
  `IsSQD.isSymm`, `IsSQD.isUnit`, `IsSQD.matrixInertia`, `IsSQD.isUnit_toSquareBlockProp`,
  `IsSQD.existsUnique_blockLDU_of_rank`, `IsSQD.existsUnique_ldlt_of_perm`,
  `isSQD_k2rMatrix_of_posDef`, `exists_posDef_k1Matrix_of_isSymm`.
- Section 3.3 (`\eqref{eq:K1}`, `\eqref{eq:K1s}`): `k1Matrix`, `omegaReg`, `k1sRegMatrix`,
  `matrixInertia_k1Matrix_nco_eq_add_k1sRegMatrix`,
  `matrixInertia_k1Matrix_nco_iff_k1sRegMatrix`, `matrixInertia_k1Matrix_nco_iff_posDef`.
- Section 3.4 (`\label{sec:inertia}`, Proposition `\label{prop:inertia}`):
  `matrixInertia_k2Matrix_eq_add_k2rMatrix`, `matrixInertia_k2rMatrix_eq_add_k1Matrix`,
  `k2Matrix_inertia_iff_k2r_iff_k1`, `exists_inertia_k2rMatrix_and_k2Matrix_of_isSymm`,
  `exists_sqd_and_regularization_witness_fin2`.

## Formalization notes

See `README.md#formalization-notes` for the missing $(\Sigma_s + \hat{\rho}_k I)^{-1}$ factor
in the right-hand side of Proposition 3.1 (`\eqref{eq:K1s}`).
-/

@[expose] public section

namespace Papers.arxiv_2510_05885

open Matrix OrderDual

/-! ### 1. Three-Part Matrix Inertia and Haynsworth Additivity -/

section MatrixInertia

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]

/-- Three-part inertia `(n₊, n₋, n₀)` of a real square matrix `A`: the positive index of inertia
`sigPos A.toQuadraticForm'`, negative index `sigNeg A.toQuadraticForm'`, and nullity
`Module.finrank ℝ A.toQuadraticForm'.radical`. -/
noncomputable def matrixInertia (A : Matrix ι ι ℝ) : ℕ × ℕ × ℕ :=
  (_root_.sigPos A.toQuadraticForm', _root_.sigNeg A.toQuadraticForm',
    Module.finrank ℝ A.toQuadraticForm'.radical)

/-- Definitional unfolding of `matrixInertia`. -/
theorem matrixInertia_def (A : Matrix ι ι ℝ) :
    matrixInertia A = (_root_.sigPos A.toQuadraticForm', _root_.sigNeg A.toQuadraticForm',
      Module.finrank ℝ A.toQuadraticForm'.radical) :=
  rfl

@[simp, grind =]
theorem matrixInertia_fst (A : Matrix ι ι ℝ) :
    (matrixInertia A).1 = _root_.sigPos A.toQuadraticForm' :=
  rfl

@[simp, grind =]
theorem matrixInertia_snd (A : Matrix ι ι ℝ) :
    (matrixInertia A).2.1 = _root_.sigNeg A.toQuadraticForm' :=
  rfl

@[simp, grind =]
theorem matrixInertia_thd (A : Matrix ι ι ℝ) :
    (matrixInertia A).2.2 = Module.finrank ℝ A.toQuadraticForm'.radical :=
  rfl

/-- The three components of `matrixInertia A` sum to `Fintype.card ι`. -/
theorem matrixInertia_sum_eq_card (A : Matrix ι ι ℝ) :
    (matrixInertia A).1 + (matrixInertia A).2.1 + (matrixInertia A).2.2 = Fintype.card ι := by
  have hsum := _root_.QuadraticForm.sigPos_add_sigNeg_add_radical (Q := A.toQuadraticForm')
  simpa [matrixInertia_def, Module.finrank_pi] using hsum

/-- Isometric matrix quadratic forms have identical three-part inertia. -/
private theorem matrixInertia_eq_of_equivalent [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (h : A.toQuadraticForm'.Equivalent B.toQuadraticForm') :
    matrixInertia A = matrixInertia B := by
  rw [matrixInertia_def, matrixInertia_def, h.sigPos_eq, h.sigNeg_eq, h.rank_radical_eq]

/-- Reindexing both rows and columns of a matrix along an equivalence preserves `matrixInertia`. -/
@[simp]
theorem matrixInertia_submatrix_equiv_self [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    matrixInertia (A.submatrix e.symm e.symm) = matrixInertia A :=
  matrixInertia_eq_of_equivalent ⟨Matrix.isometryEquivReindex e A⟩

/-- **Sylvester's law of inertia for matrices**: congruence `A ↦ P * A * Pᵀ` by an invertible
matrix `P` preserves `matrixInertia`. -/
theorem matrixInertia_congr {P : Matrix ι ι ℝ} (hP : IsUnit P.det) (A : Matrix ι ι ℝ) :
    matrixInertia (P * A * Pᵀ) = matrixInertia A :=
  matrixInertia_eq_of_equivalent ⟨Matrix.isometryEquivCongr hP A⟩

/-- Transposing a matrix preserves `matrixInertia`. -/
@[simp]
theorem matrixInertia_transpose (A : Matrix ι ι ℝ) :
    matrixInertia Aᵀ = matrixInertia A := by
  rw [matrixInertia_def, matrixInertia_def, toQuadraticForm'_transpose]

/-- Negating a matrix swaps the positive and negative inertia indices and fixes the nullity. -/
@[simp]
theorem matrixInertia_neg (A : Matrix ι ι ℝ) :
    matrixInertia (-A) = ((matrixInertia A).2.1, (matrixInertia A).1, (matrixInertia A).2.2) := by
  rw [matrixInertia_def, matrixInertia_snd, matrixInertia_fst, matrixInertia_thd,
    toQuadraticForm'_neg, _root_.sigPos_neg, _root_.sigNeg_neg, QuadraticMap.radical_neg]

/-- The three-part inertia of the zero matrix is `(0, 0, Fintype.card ι)`. -/
@[simp]
theorem matrixInertia_zero :
    matrixInertia (0 : Matrix ι ι ℝ) = (0, 0, Fintype.card ι) := by
  have h0 : (0 : Matrix ι ι ℝ).toQuadraticForm' = 0 := by
    ext x
    simp [toQuadraticForm'_apply]
  have hrad : (0 : Matrix ι ι ℝ).toQuadraticForm'.radical = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [QuadraticMap.mem_radical_iff']
    simp [toQuadraticForm'_apply]
  have hpos : _root_.sigPos (0 : Matrix ι ι ℝ).toQuadraticForm' = 0 := by
    rw [h0]
    exact (QuadraticForm.forall_nonpos_iff_sigPos_eq_zero _).mp fun _ ↦ le_rfl
  have hneg : _root_.sigNeg (0 : Matrix ι ι ℝ).toQuadraticForm' = 0 := by
    rw [h0]
    exact (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).mp fun _ ↦ le_rfl
  rw [matrixInertia_def, hpos, hneg, hrad, finrank_top, Module.finrank_fintype_fun_eq_card]

section BlockAdditivity

variable [Fintype κ] [DecidableEq κ]

/-- Additivity of `matrixInertia` along a two-block diagonal matrix `fromBlocks A 0 0 B`. -/
@[simp]
theorem matrixInertia_fromBlocks_zero (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) :
    matrixInertia (fromBlocks A 0 0 B) =
      ((matrixInertia A).1 + (matrixInertia B).1,
       (matrixInertia A).2.1 + (matrixInertia B).2.1,
       (matrixInertia A).2.2 + (matrixInertia B).2.2) := by
  have heq : (fromBlocks A 0 0 B).toQuadraticForm'.Equivalent
      (A.toQuadraticForm'.prod B.toQuadraticForm') := ⟨Matrix.isometryEquivFromBlocks A B⟩
  have hrad : Module.finrank ℝ (fromBlocks A 0 0 B).toQuadraticForm'.radical =
      Module.finrank ℝ A.toQuadraticForm'.radical +
        Module.finrank ℝ B.toQuadraticForm'.radical := by
    have _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    rw [heq.rank_radical_eq, QuadraticMap.radical_prod,
      ← LinearEquiv.finrank_eq
        (Submodule.prodEquiv A.toQuadraticForm'.radical B.toQuadraticForm'.radical).symm,
      Module.finrank_prod]
  rw [matrixInertia_def, Matrix.sigPos_fromBlocks_zero, Matrix.sigNeg_fromBlocks_zero, hrad]
  rfl

/-- Additivity of `matrixInertia` along a three-block diagonal matrix
`fromBlocks3 A 0 0 0 B 0 0 0 C`. -/
@[simp]
theorem matrixInertia_fromBlocks3_diagonal [Fintype μ] [DecidableEq μ]
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (C : Matrix μ μ ℝ) :
    matrixInertia (fromBlocks3 A 0 0 0 B 0 0 0 C) =
      ((matrixInertia A).1 + (matrixInertia B).1 + (matrixInertia C).1,
       (matrixInertia A).2.1 + (matrixInertia B).2.1 + (matrixInertia C).2.1,
       (matrixInertia A).2.2 + (matrixInertia B).2.2 + (matrixInertia C).2.2) := by
  rw [fromBlocks3_def, fromRows_zero, fromCols_zero, matrixInertia_fromBlocks_zero,
    matrixInertia_fromBlocks_zero]

end BlockAdditivity

/-- Three-part inertia of a diagonal matrix counts strictly positive, strictly negative, and zero
entries. -/
@[simp]
theorem matrixInertia_diagonal (d : ι → ℝ) :
    matrixInertia (diagonal d) =
      (Fintype.card {i | 0 < d i}, Fintype.card {i | d i < 0}, Fintype.card {i | d i = 0}) := by
  classical
  have hpos : _root_.sigPos (diagonal d).toQuadraticForm' = Fintype.card {i | 0 < d i} := by
    rw [toQuadraticForm'_diagonal, QuadraticForm.sigPos_weightedSumSquares,
      Set.ncard_eq_toFinset_card', Fintype.card_subtype]
    congr 1
    ext i
    simp
  have hneg : _root_.sigNeg (diagonal d).toQuadraticForm' = Fintype.card {i | d i < 0} := by
    rw [toQuadraticForm'_diagonal, QuadraticForm.sigNeg_weightedSumSquares,
      Set.ncard_eq_toFinset_card', Fintype.card_subtype]
    congr 1
    ext i
    simp
  have hzero : Module.finrank ℝ (diagonal d).toQuadraticForm'.radical =
      Fintype.card {i | d i = 0} := by
    rw [toQuadraticForm'_diagonal, QuadraticForm.radical_weightedSumSquares,
      _root_.Pi.dim_spanSubset, Set.ncard_eq_toFinset_card', Fintype.card_subtype]
    congr 1
    ext i
    simp
  rw [matrixInertia_def, hpos, hneg, hzero]

/-- A positive scalar multiple `c • 1` (`0 < c`) has inertia `(Fintype.card ι, 0, 0)`. -/
@[simp]
theorem matrixInertia_smul_one_of_pos {c : ℝ} (hc : 0 < c) :
    matrixInertia (c • (1 : Matrix ι ι ℝ)) = (Fintype.card ι, 0, 0) := by
  have heq : c • (1 : Matrix ι ι ℝ) = diagonal (fun _ ↦ c) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [heq, matrixInertia_diagonal]
  simp [hc, hc.not_gt, hc.ne']

/-- The identity matrix has inertia `(Fintype.card ι, 0, 0)`. -/
@[simp]
theorem matrixInertia_one :
    matrixInertia (1 : Matrix ι ι ℝ) = (Fintype.card ι, 0, 0) := by
  simpa only [one_smul] using matrixInertia_smul_one_of_pos (ι := ι) zero_lt_one

/-- A negative scalar multiple `-(c • 1)` (`0 < c`) has inertia `(0, Fintype.card ι, 0)`. -/
theorem matrixInertia_smul_one_neg_of_pos {c : ℝ} (hc : 0 < c) :
    matrixInertia (-(c • (1 : Matrix ι ι ℝ))) = (0, Fintype.card ι, 0) := by
  rw [matrixInertia_neg, matrixInertia_smul_one_of_pos hc]

/-- For a real symmetric matrix `A`, `matrixInertia A = (Fintype.card ι, 0, 0)` holds if and only
if `A` is positive definite. -/
theorem matrixInertia_eq_card_zero_zero_iff_posDef {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    matrixInertia A = (Fintype.card ι, 0, 0) ↔ A.PosDef := by
  have hQ_iff : A.toQuadraticForm'.PosDef ↔ A.PosDef := by
    refine ⟨fun hQ ↦ Matrix.PosDef.of_dotProduct_mulVec_pos
        (Matrix.isHermitian_iff_isSymm.mpr hA) fun x hx ↦ ?_,
      fun hPos x hx ↦ ?_⟩
    · simpa only [star_trivial, ← toQuadraticForm'_apply] using hQ x hx
    · simpa only [toQuadraticForm'_apply, star_trivial] using hPos.dotProduct_mulVec_pos hx
  rw [← hQ_iff, QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot]
  have hsum := matrixInertia_sum_eq_card A
  constructor
  · intro hin
    have h1 : (matrixInertia A).1 = Fintype.card ι := congrArg Prod.fst hin
    have h2 : (matrixInertia A).2.1 = 0 := congrArg (fun p ↦ p.2.1) hin
    have h3 : (matrixInertia A).2.2 = 0 := congrArg (fun p ↦ p.2.2) hin
    rw [matrixInertia_snd] at h2
    rw [matrixInertia_thd, Submodule.finrank_eq_zero] at h3
    exact ⟨h2, h3⟩
  · rintro ⟨hneg, hrad⟩
    have hrad0 : Module.finrank ℝ A.toQuadraticForm'.radical = 0 := by rw [hrad, finrank_bot]
    rw [matrixInertia_def]
    rw [matrixInertia_fst, matrixInertia_snd, matrixInertia_thd] at hsum
    ext <;> dsimp only <;> omega

/-- Positive definiteness determines the inertia `(Fintype.card ι, 0, 0)`. -/
theorem matrixInertia_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    matrixInertia A = (Fintype.card ι, 0, 0) :=
  (matrixInertia_eq_card_zero_zero_iff_posDef
    (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)).mpr hA

/-- For a real symmetric matrix `A`, `matrixInertia A = (0, Fintype.card ι, 0)` holds if and only
if `-A` is positive definite. -/
theorem matrixInertia_eq_zero_card_zero_iff_neg_posDef {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    matrixInertia A = (0, Fintype.card ι, 0) ↔ (-A).PosDef := by
  rw [← matrixInertia_eq_card_zero_zero_iff_posDef hA.neg, matrixInertia_neg]
  constructor <;> intro h
  · rcases Prod.mk.inj h with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    exact Prod.ext h2 (Prod.ext h1 h3)
  · rcases Prod.mk.inj h with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    exact Prod.ext h2 (Prod.ext h1 h3)

/-- **Haynsworth inertia additivity around an invertible symmetric `(1,1)` block**:
`matrixInertia (fromBlocks A B Bᵀ D)` is the componentwise sum of `matrixInertia A` and
`matrixInertia (D - Bᵀ * A⁻¹ * B)`. -/
theorem matrixInertia_fromBlocks_of_isUnit₁₁ [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (B : Matrix ι κ ℝ) (D : Matrix κ κ ℝ) (hA : A.IsSymm) (hu : IsUnit A) :
    matrixInertia (fromBlocks A B Bᵀ D) =
      ((matrixInertia A).1 + (matrixInertia (D - Bᵀ * A⁻¹ * B)).1,
       (matrixInertia A).2.1 + (matrixInertia (D - Bᵀ * A⁻¹ * B)).2.1,
       (matrixInertia A).2.2 + (matrixInertia (D - Bᵀ * A⁻¹ * B)).2.2) := by
  let P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := blockLowerShear (-(Bᵀ * A⁻¹))
  have hP : IsUnit P.det := by
    rw [det_blockLowerShear]
    exact isUnit_one
  have hAdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hu
  have hC : Bᵀ * A⁻¹ * A = Bᵀ := nonsing_inv_mul_cancel_right A Bᵀ hAdet
  have hAGB : A * (A⁻¹ * B) = B := mul_nonsing_inv_cancel_left A B hAdet
  have hcongr : P * fromBlocks A B Bᵀ D * Pᵀ = fromBlocks A 0 0 (D - Bᵀ * A⁻¹ * B) := by
    have hPT : Pᵀ = blockUpperShear (-(A⁻¹ * B)) := by
      simp [P, transpose_mul, hA.inv.eq]
    rw [blockLowerShear_mul_fromBlocks_of_mul_eq B D hC, hPT]
    simp [blockUpperShear_def, fromBlocks_multiply, hAGB, genSchurComplement₁₁_def]
  rw [← matrixInertia_congr hP (fromBlocks A B Bᵀ D), hcongr, matrixInertia_fromBlocks_zero]

/-- **Dual `(2,2)` Haynsworth inertia additivity around an invertible symmetric `(2,2)` block**:
`matrixInertia (fromBlocks A B Bᵀ D)` is the componentwise sum of `matrixInertia D` and
`matrixInertia (A - B * D⁻¹ * Bᵀ)`. -/
theorem matrixInertia_fromBlocks_of_isUnit₂₂ [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) {D : Matrix κ κ ℝ} (hD : D.IsSymm) (hu : IsUnit D) :
    matrixInertia (fromBlocks A B Bᵀ D) =
      ((matrixInertia D).1 + (matrixInertia (A - B * D⁻¹ * Bᵀ)).1,
       (matrixInertia D).2.1 + (matrixInertia (A - B * D⁻¹ * Bᵀ)).2.1,
       (matrixInertia D).2.2 + (matrixInertia (A - B * D⁻¹ * Bᵀ)).2.2) := by
  have hre : (fromBlocks D Bᵀ (Bᵀ)ᵀ A).submatrix (Equiv.sumComm κ ι).symm
      (Equiv.sumComm κ ι).symm = fromBlocks A B Bᵀ D := by
    rw [Equiv.sumComm_symm, Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_sum_swap,
      transpose_transpose]
  rw [← hre, matrixInertia_submatrix_equiv_self (Equiv.sumComm κ ι),
    matrixInertia_fromBlocks_of_isUnit₁₁ Bᵀ A hD hu, transpose_transpose]

end MatrixInertia

/-! ### 2. Vanderbei Symmetric Quasi-Definite (SQD) Matrices and Strong Factorizability -/

section SQD

section General

variable {ι κ : Type*}

/-- A real `2 × 2` partitioned matrix `M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ` is **symmetric
quasi-definite (SQD)** in the sense of Vanderbei (1995) if its `(1,1)` block is positive definite,
its off-diagonal blocks are transposes (`M₂₁ = M₁₂ᵀ`), and the negation of its `(2,2)` block is
positive definite. -/
def IsSQD (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : Prop :=
  M.toBlocks₁₁.PosDef ∧ M.toBlocks₂₁ = M.toBlocks₁₂ᵀ ∧ (-M.toBlocks₂₂).PosDef

/-- Definitional unfolding of `IsSQD`. -/
theorem isSQD_def (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    IsSQD M = (M.toBlocks₁₁.PosDef ∧ M.toBlocks₂₁ = M.toBlocks₁₂ᵀ ∧ (-M.toBlocks₂₂).PosDef) :=
  rfl

@[simp, grind =]
theorem isSQD_iff (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    IsSQD M ↔ M.toBlocks₁₁.PosDef ∧ M.toBlocks₂₁ = M.toBlocks₁₂ᵀ ∧ (-M.toBlocks₂₂).PosDef :=
  Iff.rfl

@[grind =]
theorem isSQD_fromBlocks_iff (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ) :
    IsSQD (fromBlocks A B C D) ↔ A.PosDef ∧ C = Bᵀ ∧ (-D).PosDef := by
  rw [isSQD_iff, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]

/-- Every SQD matrix is symmetric. -/
theorem IsSQD.isSymm {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hM : IsSQD M) : M.IsSymm := by
  obtain ⟨h11, h21, h22⟩ := (isSQD_iff M).mp hM
  have hs11 : M.toBlocks₁₁.IsSymm := Matrix.isHermitian_iff_isSymm.mp h11.isHermitian
  have hs22 : M.toBlocks₂₂.IsSymm := by
    have hneg : (-M.toBlocks₂₂).IsSymm := Matrix.isHermitian_iff_isSymm.mp h22.isHermitian
    simpa only [IsSymm.neg, neg_neg] using hneg.neg
  rw [← fromBlocks_toBlocks M, Matrix.IsSymm, fromBlocks_transpose, hs11.eq, hs22.eq, h21,
    transpose_transpose]

/-- Equivalence splitting `{x : ι ⊕ κ // p x}` into
`{i : ι // p (.inl i)} ⊕ {k : κ // p (.inr k)}`. -/
private def subtypeSumEquiv (p : ι ⊕ κ → Prop) :
    {i : ι // p (.inl i)} ⊕ {k : κ // p (.inr k)} ≃ {x : ι ⊕ κ // p x} where
  toFun := Sum.elim (fun i ↦ ⟨.inl i.1, i.2⟩) (fun k ↦ ⟨.inr k.1, k.2⟩)
  invFun x := match x with
    | ⟨.inl i, hi⟩ => .inl ⟨i, hi⟩
    | ⟨.inr k, hk⟩ => .inr ⟨k, hk⟩
  left_inv x := by rcases x with ⟨i, hi⟩ | ⟨k, hk⟩ <;> rfl
  right_inv x := by rcases x with ⟨i | k, h⟩ <;> rfl

end General

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Every SQD matrix is invertible (`IsUnit`). -/
theorem IsSQD.isUnit {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hM : IsSQD M) : IsUnit M := by
  obtain ⟨h11, h21, h22⟩ := (isSQD_iff M).mp hM
  have hMeq : M = stabilizedSaddleMatrix M.toBlocks₁₁ M.toBlocks₁₂ᵀ (-M.toBlocks₂₂) := by
    rw [stabilizedSaddleMatrix_def, transpose_transpose, neg_neg, ← h21, fromBlocks_toBlocks]
  rw [hMeq, isUnit_stabilizedSaddleMatrix_iff _ _ h11.isUnit]
  have hschur : (stabilizedSchur M.toBlocks₁₁ M.toBlocks₁₂ᵀ (-M.toBlocks₂₂)).PosDef := by
    rw [stabilizedSchur_def, transpose_transpose, add_comm]
    have hquad : (M.toBlocks₁₂ᵀ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        h11.inv.posSemidef.conjTranspose_mul_mul_same M.toBlocks₁₂
    exact h22.add_posSemidef hquad
  exact hschur.isUnit

/-- Every SQD matrix has inertia `(Fintype.card ι, Fintype.card κ, 0)`. -/
theorem IsSQD.matrixInertia {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hM : IsSQD M) :
    Papers.arxiv_2510_05885.matrixInertia M = (Fintype.card ι, Fintype.card κ, 0) := by
  obtain ⟨h11, h21, h22⟩ := (isSQD_iff M).mp hM
  have hs11 : M.toBlocks₁₁.IsSymm := Matrix.isHermitian_iff_isSymm.mp h11.isHermitian
  have hMeq : M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᵀ M.toBlocks₂₂ := by
    rw [← h21, fromBlocks_toBlocks]
  have hschur_neg : (-(M.toBlocks₂₂ - M.toBlocks₁₂ᵀ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂)).PosDef := by
    have hquad : (M.toBlocks₁₂ᵀ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        h11.inv.posSemidef.conjTranspose_mul_mul_same M.toBlocks₁₂
    rw [show -(M.toBlocks₂₂ - M.toBlocks₁₂ᵀ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂) =
        (-M.toBlocks₂₂) + M.toBlocks₁₂ᵀ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂ by abel]
    exact h22.add_posSemidef hquad
  have hsin : Papers.arxiv_2510_05885.matrixInertia
      (M.toBlocks₂₂ - M.toBlocks₁₂ᵀ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂) =
      (0, Fintype.card κ, 0) := by
    rw [← neg_neg (M.toBlocks₂₂ - M.toBlocks₁₂ᵀ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂),
      matrixInertia_neg, matrixInertia_of_posDef hschur_neg]
  rw [hMeq, matrixInertia_fromBlocks_of_isUnit₁₁ _ _ hs11 h11.isUnit,
    matrixInertia_of_posDef h11, hsin]
  simp

/-- Every principal submatrix of an SQD matrix is invertible (`IsUnit`), because each principal
submatrix restricts to another SQD matrix on `{i | p (.inl i)} ⊕ {k | p (.inr k)}`. -/
theorem IsSQD.isUnit_toSquareBlockProp {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hM : IsSQD M)
    (p : ι ⊕ κ → Prop) [DecidablePred p] :
    IsUnit (M.toSquareBlockProp p) := by
  obtain ⟨h11, h21, h22⟩ := (isSQD_iff M).mp hM
  let e := subtypeSumEquiv p
  let B := (M.toSquareBlockProp p).submatrix e e
  have hB11 : B.toBlocks₁₁ = M.toBlocks₁₁.submatrix Subtype.val Subtype.val := by
    ext i j
    rfl
  have hB21 : B.toBlocks₂₁ = B.toBlocks₁₂ᵀ := by
    ext k i
    exact congrFun₂ h21 k.1 i.1
  have hB22 : -B.toBlocks₂₂ = (-M.toBlocks₂₂).submatrix Subtype.val Subtype.val := by
    ext k l
    rfl
  have hBsqd : IsSQD B := by
    rw [isSQD_iff]
    exact ⟨hB11 ▸ h11.submatrix Subtype.val_injective, hB21,
      hB22 ▸ h22.submatrix Subtype.val_injective⟩
  have hBdet : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hBsqd.isUnit
  have hMdet : IsUnit (M.toSquareBlockProp p).det := by
    have hre : B = reindex e.symm e.symm (M.toSquareBlockProp p) := rfl
    rwa [hre, det_reindex_self] at hBdet
  exact (isUnit_iff_isUnit_det _).mpr hMdet

/-- **Strong block-`LDLT` factorizability of SQD matrices**: for any linear ranking `b` of its
index set `ι ⊕ κ`, an SQD matrix `M` admits a unique factorization `M = L * D * Lᵀ` with `L` block
lower unitriangular and `D` invertible symmetric block diagonal. -/
theorem IsSQD.existsUnique_blockLDU_of_rank {α : Type*} [LinearOrder α]
    {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hM : IsSQD M) (b : (ι ⊕ κ) → α) :
    ∃! LD : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ × Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ,
      LD.1.BlockUnitriangular (toDual ∘ b) ∧
        LD.2.BlockTriangular b ∧
        LD.2.BlockTriangular (toDual ∘ b) ∧
        LD.2.IsSymm ∧
        IsUnit LD.2.det ∧
        M = LD.1 * LD.2 * LD.1ᵀ := by
  have hminors : ∀ i : ι ⊕ κ, IsUnit (M.toSquareBlockProp fun j ↦ b j ≤ b i).det :=
    fun i ↦ (isUnit_iff_isUnit_det _).mp (hM.isUnit_toSquareBlockProp fun j ↦ b j ≤ b i)
  obtain ⟨L, D, U, hL, hD, hD', hU, hDdet, hMfact⟩ := (exists_blockLDU_iff M).mp hminors
  have hUt : Uᵀ.BlockUnitriangular (toDual ∘ b) := blockUnitriangular_transpose_iff.mpr hU
  have hDt : Dᵀ.BlockTriangular b := by
    intro i j hij
    exact hD' (toDual_lt_toDual.mpr hij)
  have hDt' : Dᵀ.BlockTriangular (toDual ∘ b) := hD.transpose
  have hLt : Lᵀ.BlockUnitriangular b :=
    blockUnitriangular_transpose_iff.mp (by rwa [transpose_transpose])
  have hMt : M = Uᵀ * Dᵀ * Lᵀ := by
    conv_lhs => rw [← hM.isSymm.eq, hMfact, transpose_mul, transpose_mul, ← Matrix.mul_assoc]
  have hsym := eq_of_blockLDU_eq hL hD hD' hU hUt hDt hDt' hLt hDdet (hMfact.symm.trans hMt)
  have hDsymm : D.IsSymm := hsym.2.1.symm
  have hUeq : U = Lᵀ := hsym.2.2
  refine ⟨(L, D), ⟨hL, hD, hD', hDsymm, hDdet, hUeq ▸ hMfact⟩, ?_⟩
  rintro ⟨L', D'⟩ ⟨hL', hD'', hD''', _, _, hM'⟩
  have hL't : L'ᵀ.BlockUnitriangular b :=
    blockUnitriangular_transpose_iff.mp (by rwa [transpose_transpose])
  have heq := eq_of_blockLDU_eq hL hD hD' (hUeq ▸ hU) hL' hD'' hD''' hL't hDdet
    ((hUeq ▸ hMfact).symm.trans hM')
  exact Prod.ext heq.1.symm heq.2.1.symm

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Strong `LDLT` factorizability of SQD matrices (Vanderbei 1995)**: for any permutation
`π : (ι ⊕ κ) ≃ Fin N`, the symmetrically permuted matrix `M.submatrix π.symm π.symm` admits a
unique `LDLT` factorization `L * diagonal d * Lᵀ` with `L` unit lower triangular, nonzero pivots
`d k ≠ 0`, `Fintype.card ι` positive pivots, and `Fintype.card κ` negative pivots. -/
theorem IsSQD.existsUnique_ldlt_of_perm {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hM : IsSQD M)
    {N : ℕ} (π : (ι ⊕ κ) ≃ Fin N) :
    ∃! Ld : Matrix (Fin N) (Fin N) ℝ × (Fin N → ℝ),
      Ld.1.IsUnitLowerTriangular ∧
        M.submatrix π.symm π.symm = Ld.1 * diagonal Ld.2 * Ld.1ᵀ ∧
        (∀ k, Ld.2 k ≠ 0) ∧
        Fintype.card {k | 0 < Ld.2 k} = Fintype.card ι ∧
        Fintype.card {k | Ld.2 k < 0} = Fintype.card κ := by
  classical
  let Mπ : Matrix (Fin N) (Fin N) ℝ := M.submatrix π.symm π.symm
  have hminors : ∀ i : Fin N, IsUnit (Mπ.toSquareBlockProp fun j ↦ j ≤ i).det := by
    intro i
    let q : (ι ⊕ κ) → Prop := fun x ↦ π x ≤ i
    let e : {x // q x} ≃ {j : Fin N // j ≤ i} :=
      { toFun := fun x ↦ ⟨π x.1, x.2⟩
        invFun := fun j ↦ ⟨π.symm j.1, by simpa [q] using j.2⟩
        left_inv := fun x ↦ Subtype.ext (π.symm_apply_apply x.1)
        right_inv := fun j ↦ Subtype.ext (π.apply_symm_apply j.1) }
    have hsub : (Mπ.toSquareBlockProp fun j ↦ j ≤ i).submatrix e e = M.toSquareBlockProp q := by
      ext a b
      simp [Mπ, e, toSquareBlockProp_def]
    have hu : IsUnit (M.toSquareBlockProp q).det :=
      (isUnit_iff_isUnit_det _).mp (hM.isUnit_toSquareBlockProp q)
    rwa [← hsub, det_submatrix_equiv_self e] at hu
  obtain ⟨L, D, U, hL, hD, hD', hU, hDdet, hMπfact⟩ := (exists_blockLDU_iff Mπ).mp hminors
  have hMπsymm : Mπ.IsSymm := by
    ext i j
    exact (hM.isSymm.apply (π.symm j) (π.symm i)).symm
  have hUt : Uᵀ.BlockUnitriangular (toDual ∘ id) := blockUnitriangular_transpose_iff.mpr hU
  have hDt : Dᵀ.BlockTriangular id := fun _ _ hij ↦ hD' (toDual_lt_toDual.mpr hij)
  have hDt' : Dᵀ.BlockTriangular (toDual ∘ id) := hD.transpose
  have hLt : Lᵀ.BlockUnitriangular id :=
    blockUnitriangular_transpose_iff.mp (by rwa [transpose_transpose])
  have hMπt : Mπ = Uᵀ * Dᵀ * Lᵀ := by
    conv_lhs => rw [← hMπsymm.eq, hMπfact, transpose_mul, transpose_mul, ← Matrix.mul_assoc]
  have hsym := eq_of_blockLDU_eq hL hD hD' hU hUt hDt hDt' hLt hDdet (hMπfact.symm.trans hMπt)
  have hUeq : U = Lᵀ := hsym.2.2
  have hDdiag : D = diagonal (fun k ↦ D k k) := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [hD' (toDual_lt_toDual.mpr hij), diagonal_apply_ne _ hij.ne]
    · rw [diagonal_apply_eq]
    · rw [hD hij, diagonal_apply_ne _ hij.ne']
  let d : Fin N → ℝ := fun k ↦ D k k
  have hLtri : L.IsUnitLowerTriangular := by
    rw [isUnitLowerTriangular_def]
    exact ⟨hL.blockTriangular, fun i ↦ by simpa using hL.apply_of_eq (i := i) (j := i) rfl⟩
  have hdne : ∀ k, d k ≠ 0 := by
    have hprod : IsUnit (∏ k : Fin N, d k) := by
      have hdet : D.det = ∏ k : Fin N, d k := by
        rw [hDdiag, det_diagonal]
      rwa [hdet] at hDdet
    exact fun k ↦ (IsUnit.prod_univ_iff.mp hprod k).ne_zero
  have hin : Papers.arxiv_2510_05885.matrixInertia (diagonal d) =
      (Fintype.card ι, Fintype.card κ, 0) := by
    have hLdet : IsUnit L.det := hLtri.isUnit_det
    have hfact : Mπ = L * diagonal d * Lᵀ := hDdiag ▸ hUeq ▸ hMπfact
    rw [← matrixInertia_congr hLdet (diagonal d), ← hfact]
    have hsub : Mπ = M.submatrix π.symm π.symm := rfl
    rw [hsub, matrixInertia_submatrix_equiv_self π M, IsSQD.matrixInertia hM]
  rw [matrixInertia_diagonal] at hin
  have hpos_card : Fintype.card {k | 0 < d k} = Fintype.card ι := congrArg Prod.fst hin
  have hneg_card : Fintype.card {k | d k < 0} = Fintype.card κ := congrArg (fun p ↦ p.2.1) hin
  refine ⟨(L, d), ⟨hLtri, hDdiag ▸ hUeq ▸ hMπfact, hdne, hpos_card, hneg_card⟩, ?_⟩
  rintro ⟨L', d'⟩ ⟨hL'tri, hMπ', -, -, -⟩
  dsimp only at hL'tri hMπ'
  have hL' : L'.BlockUnitriangular (toDual ∘ id) := by
    rw [blockUnitriangular_iff]
    exact ⟨hL'tri.isLowerTriangular, fun i j hij ↦ by
      obtain rfl : i = j := toDual_inj.mp hij
      rw [Matrix.one_apply_eq]
      exact hL'tri.apply_diag i⟩
  have hD'' : (diagonal d').BlockTriangular id := blockTriangular_diagonal d'
  have hD''' : (diagonal d').BlockTriangular (toDual ∘ id) := blockTriangular_diagonal d'
  have hL't : L'ᵀ.BlockUnitriangular id :=
    blockUnitriangular_transpose_iff.mp (by rwa [transpose_transpose])
  have heq := eq_of_blockLDU_eq hL hD hD' (hUeq ▸ hU) hL' hD'' hD''' hL't hDdet
    ((hUeq ▸ hMπfact).symm.trans hMπ')
  have hd_eq : d' = d := funext fun k ↦ by
    have hkk := congrFun₂ heq.2.1 k k
    exact (diagonal_apply_eq d' k).symm.trans hkk.symm
  exact Prod.ext heq.1.symm hd_eq

end SQD

/-! ### 3. KKT Systems, Gould Characterization, NCO Condensation, and Regularization -/

section KKTMatrices

variable {ι κ : Type*}

/-- The augmented-Lagrangian `3 × 3` Newton KKT matrix
`fromBlocks3 (Hhat + δ • 1) 0 Jᵀ 0 (ρHat • 1) 1 J 1 0`. -/
def k2Matrix [DecidableEq ι] [DecidableEq κ] (Hhat : Matrix ι ι ℝ) (J : Matrix κ ι ℝ)
    (δ ρHat : ℝ) : Matrix ((ι ⊕ κ) ⊕ κ) ((ι ⊕ κ) ⊕ κ) ℝ :=
  fromBlocks3 (Hhat + δ • 1) 0 Jᵀ 0 (ρHat • 1) 1 J 1 0

/-- Definitional unfolding of `k2Matrix`. -/
theorem k2Matrix_def [DecidableEq ι] [DecidableEq κ] (Hhat : Matrix ι ι ℝ) (J : Matrix κ ι ℝ)
    (δ ρHat : ℝ) :
    k2Matrix Hhat J δ ρHat = fromBlocks3 (Hhat + δ • 1) 0 Jᵀ 0 (ρHat • 1) 1 J 1 0 :=
  rfl

/-- Symmetry of `k2Matrix` when `Hhat` is symmetric. -/
theorem isSymm_k2Matrix [DecidableEq ι] [DecidableEq κ] {Hhat : Matrix ι ι ℝ}
    (hH : Hhat.IsSymm) (J : Matrix κ ι ℝ) (δ ρHat : ℝ) :
    (k2Matrix Hhat J δ ρHat).IsSymm := by
  simp only [k2Matrix_def, Matrix.IsSymm, fromBlocks3_transpose, transpose_add, transpose_smul,
    transpose_one, hH.eq, transpose_transpose, transpose_zero]

/-- The stabilized `2 × 2` KKT matrix `stabilizedSaddleMatrix (Hhat + δ • 1) J (θ • 1)`. -/
def k2rMatrix [DecidableEq ι] [DecidableEq κ] (Hhat : Matrix ι ι ℝ) (J : Matrix κ ι ℝ)
    (δ θ : ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  stabilizedSaddleMatrix (Hhat + δ • 1) J (θ • 1)

/-- Definitional unfolding of `k2rMatrix`. -/
theorem k2rMatrix_def [DecidableEq ι] [DecidableEq κ] (Hhat : Matrix ι ι ℝ) (J : Matrix κ ι ℝ)
    (δ θ : ℝ) :
    k2rMatrix Hhat J δ θ = stabilizedSaddleMatrix (Hhat + δ • 1) J (θ • 1) :=
  rfl

/-- Symmetry of `k2rMatrix` when `Hhat` is symmetric. -/
theorem isSymm_k2rMatrix [DecidableEq ι] [DecidableEq κ] {Hhat : Matrix ι ι ℝ}
    (hH : Hhat.IsSymm) (J : Matrix κ ι ℝ) (δ θ : ℝ) :
    (k2rMatrix Hhat J δ θ).IsSymm := by
  rw [k2rMatrix_def]
  exact isSymm_stabilizedSaddleMatrix (hH.add (isSymm_one.smul δ)) (isSymm_one.smul θ) J

/-- The condensed `1 × 1` KKT matrix `Hhat + δ • 1 + ρHat • (Jᵀ * J)`. -/
def k1Matrix [DecidableEq ι] [Fintype κ] (Hhat : Matrix ι ι ℝ) (J : Matrix κ ι ℝ)
    (δ ρHat : ℝ) : Matrix ι ι ℝ :=
  Hhat + δ • 1 + ρHat • (Jᵀ * J)

/-- Definitional unfolding of `k1Matrix`. -/
theorem k1Matrix_def [DecidableEq ι] [Fintype κ] (Hhat : Matrix ι ι ℝ) (J : Matrix κ ι ℝ)
    (δ ρHat : ℝ) :
    k1Matrix Hhat J δ ρHat = Hhat + δ • 1 + ρHat • (Jᵀ * J) :=
  rfl

/-- Symmetry of `k1Matrix` when `Hhat` is symmetric. -/
theorem isSymm_k1Matrix [DecidableEq ι] [Fintype κ] {Hhat : Matrix ι ι ℝ} (hH : Hhat.IsSymm)
    (J : Matrix κ ι ℝ) (δ ρHat : ℝ) :
    (k1Matrix Hhat J δ ρHat).IsSymm := by
  rw [k1Matrix_def, Matrix.IsSymm, transpose_add, transpose_add, transpose_smul, transpose_one,
    hH.eq, transpose_smul, transpose_mul, transpose_transpose]

/-- When `(Hhat + δ • 1).PosDef` and `0 < θ`, `k2rMatrix Hhat J δ θ` is SQD. -/
theorem isSQD_k2rMatrix_of_posDef [DecidableEq ι] [DecidableEq κ]
    {Hhat : Matrix ι ι ℝ} (J : Matrix κ ι ℝ) {δ θ : ℝ}
    (hH : (Hhat + δ • 1).PosDef) (hθ : 0 < θ) :
    IsSQD (k2rMatrix Hhat J δ θ) := by
  rw [k2rMatrix_def, stabilizedSaddleMatrix_def, isSQD_fromBlocks_iff, neg_neg]
  refine ⟨hH, rfl, ?_⟩
  have heq : θ • (1 : Matrix κ κ ℝ) = diagonal (fun _ ↦ θ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [heq]
  exact PosDef.diagonal fun _ ↦ hθ

end KKTMatrices

section InertiaEquivalences

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Equivalence reordering `(ι ⊕ κ) ⊕ κ` as `κ ⊕ (ι ⊕ κ)` to isolate the `(2,2)` block of `K₂`. -/
private def k2SwapEquiv (ι κ : Type*) : κ ⊕ (ι ⊕ κ) ≃ (ι ⊕ κ) ⊕ κ where
  toFun := Sum.elim (fun k ↦ .inl (.inr k)) (Sum.elim (fun i ↦ .inl (.inl i)) (fun k ↦ .inr k))
  invFun := Sum.elim (Sum.elim (fun i ↦ .inr (.inl i)) (fun k ↦ .inl k)) (fun k ↦ .inr (.inr k))
  left_inv x := by rcases x with k | (i | k) <;> rfl
  right_inv x := by rcases x with (i | k) | k <;> rfl

/-- **Sylvester inertia relation between `K₂` and `K₂ᵣ`**: for `0 < ρHat`, the inertia of
`k2Matrix Hhat J δ ρHat` equals `(card κ, 0, 0) + matrixInertia (k2rMatrix Hhat J δ ρHat⁻¹)`. -/
theorem matrixInertia_k2Matrix_eq_add_k2rMatrix (Hhat : Matrix ι ι ℝ) (J : Matrix κ ι ℝ)
    (δ : ℝ) {ρHat : ℝ} (hρ : 0 < ρHat) :
    matrixInertia (k2Matrix Hhat J δ ρHat) =
      (Fintype.card κ + (matrixInertia (k2rMatrix Hhat J δ ρHat⁻¹)).1,
       (matrixInertia (k2rMatrix Hhat J δ ρHat⁻¹)).2.1,
       (matrixInertia (k2rMatrix Hhat J δ ρHat⁻¹)).2.2) := by
  let e := k2SwapEquiv ι κ
  let C : Matrix (ι ⊕ κ) κ ℝ := fromRows 0 1
  let D : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fromBlocks (Hhat + δ • 1) Jᵀ J 0
  have hsub : (k2Matrix Hhat J δ ρHat).submatrix e e = fromBlocks (ρHat • 1) Cᵀ C D := by
    ext (k | (i | k)) (l | (j | l)) <;>
      simp [e, k2SwapEquiv, k2Matrix_def, C, D, fromBlocks3_def, Matrix.one_apply, eq_comm]
  have hre : (fromBlocks (ρHat • 1) Cᵀ C D).submatrix e.symm e.symm =
      k2Matrix Hhat J δ ρHat := by
    rw [← hsub, submatrix_submatrix]
    ext x y
    simp
  have hρsym : (ρHat • (1 : Matrix κ κ ℝ)).IsSymm := isSymm_one.smul ρHat
  have hρunit : IsUnit (ρHat • (1 : Matrix κ κ ℝ)) :=
    ⟨⟨ρHat • 1, ρHat⁻¹ • 1, by simp [smul_smul, hρ.ne'], by simp [smul_smul, hρ.ne']⟩, rfl⟩
  have hinv : (ρHat • (1 : Matrix κ κ ℝ))⁻¹ = ρHat⁻¹ • 1 :=
    inv_eq_right_inv (by simp [smul_smul, hρ.ne'])
  have hschur : D - C * (ρHat • (1 : Matrix κ κ ℝ))⁻¹ * Cᵀ = k2rMatrix Hhat J δ ρHat⁻¹ := by
    have hCT : Cᵀ = fromCols (0 : Matrix κ ι ℝ) (1 : Matrix κ κ ℝ) := by
      ext k (i | l) <;> simp [C, Matrix.one_apply, eq_comm]
    have hprod : C * (ρHat⁻¹ • (1 : Matrix κ κ ℝ)) * Cᵀ =
        fromBlocks 0 0 0 (ρHat⁻¹ • (1 : Matrix κ κ ℝ)) := by
      rw [hCT]
      ext (i | k) (j | l)
      · simp [C, Matrix.mul_apply]
      · simp [C, Matrix.mul_apply]
      · simp [C, Matrix.mul_apply]
      · simp [C, Matrix.mul_apply, Matrix.one_apply]
    rw [hinv, hprod]
    ext (i | k) (j | l) <;> simp [D, k2rMatrix_def]
  have hblk : fromBlocks (ρHat • 1) Cᵀ C D = fromBlocks (ρHat • 1) Cᵀ Cᵀᵀ D := by
    rw [transpose_transpose]
  rw [← hre, matrixInertia_submatrix_equiv_self e, hblk,
    matrixInertia_fromBlocks_of_isUnit₁₁ Cᵀ D hρsym hρunit, transpose_transpose, hschur,
    matrixInertia_smul_one_of_pos hρ]
  simp

/-- **Sylvester inertia relation between `K₂ᵣ` and `K₁`**: for `0 < θ`, the inertia of
`k2rMatrix Hhat J δ θ` equals `(0, card κ, 0) + matrixInertia (k1Matrix Hhat J δ θ⁻¹)`. -/
theorem matrixInertia_k2rMatrix_eq_add_k1Matrix (Hhat : Matrix ι ι ℝ) (J : Matrix κ ι ℝ)
    (δ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    matrixInertia (k2rMatrix Hhat J δ θ) =
      ((matrixInertia (k1Matrix Hhat J δ θ⁻¹)).1,
       Fintype.card κ + (matrixInertia (k1Matrix Hhat J δ θ⁻¹)).2.1,
       (matrixInertia (k1Matrix Hhat J δ θ⁻¹)).2.2) := by
  have hS_symm : (-(θ • (1 : Matrix κ κ ℝ))).IsSymm := (isSymm_one.smul θ).neg
  have hS_unit : IsUnit (-(θ • (1 : Matrix κ κ ℝ))) :=
    ⟨⟨-(θ • 1), -(θ⁻¹ • 1), by simp [smul_smul, hθ.ne'], by simp [smul_smul, hθ.ne']⟩, rfl⟩
  have hS_inv : (-(θ • (1 : Matrix κ κ ℝ)))⁻¹ = -(θ⁻¹ • 1) :=
    inv_eq_right_inv (by simp [smul_smul, hθ.ne'])
  have hschur : (Hhat + δ • 1) - Jᵀ * (-(θ • (1 : Matrix κ κ ℝ)))⁻¹ * J =
      k1Matrix Hhat J δ θ⁻¹ := by
    rw [hS_inv, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, k1Matrix_def]
  have hMeq : k2rMatrix Hhat J δ θ = fromBlocks (Hhat + δ • 1) Jᵀ (Jᵀ)ᵀ (-(θ • 1)) := by
    rw [k2rMatrix_def, stabilizedSaddleMatrix_def, transpose_transpose]
  rw [hMeq, matrixInertia_fromBlocks_of_isUnit₂₂ (Hhat + δ • 1) Jᵀ hS_symm hS_unit,
    transpose_transpose, hschur, matrixInertia_smul_one_neg_of_pos hθ]
  simp

/-- **Sylvester inertia equivalence for `K₂`, `K₂ᵣ`, and `K₁`**: for `0 < ρHat` and symmetric
`Hhat`, target inertia for `K₂`, target inertia for `K₂ᵣ`, target inertia for `K₁`, and
positive definiteness of `K₁` are all equivalent. -/
theorem k2Matrix_inertia_iff_k2r_iff_k1 {Hhat : Matrix ι ι ℝ} (hH : Hhat.IsSymm)
    (J : Matrix κ ι ℝ) (δ : ℝ) {ρHat : ℝ} (hρ : 0 < ρHat) :
    (matrixInertia (k2Matrix Hhat J δ ρHat) = (Fintype.card ι + Fintype.card κ, Fintype.card κ, 0) ↔
      matrixInertia (k2rMatrix Hhat J δ ρHat⁻¹) = (Fintype.card ι, Fintype.card κ, 0)) ∧
    (matrixInertia (k2rMatrix Hhat J δ ρHat⁻¹) = (Fintype.card ι, Fintype.card κ, 0) ↔
      matrixInertia (k1Matrix Hhat J δ ρHat) = (Fintype.card ι, 0, 0)) ∧
    (matrixInertia (k1Matrix Hhat J δ ρHat) = (Fintype.card ι, 0, 0) ↔
      (k1Matrix Hhat J δ ρHat).PosDef) := by
  have hk2 := matrixInertia_k2Matrix_eq_add_k2rMatrix Hhat J δ hρ
  have hk2r := matrixInertia_k2rMatrix_eq_add_k1Matrix Hhat J δ (inv_pos.mpr hρ)
  rw [inv_inv] at hk2r
  refine ⟨?_, ?_, matrixInertia_eq_card_zero_zero_iff_posDef (isSymm_k1Matrix hH J δ ρHat)⟩
  · rw [hk2]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 : Fintype.card κ + (matrixInertia (k2rMatrix Hhat J δ ρHat⁻¹)).1 =
          Fintype.card ι + Fintype.card κ := congrArg Prod.fst h
      have h2 : (matrixInertia (k2rMatrix Hhat J δ ρHat⁻¹)).2.1 = Fintype.card κ :=
        congrArg (fun p ↦ p.2.1) h
      have h3 : (matrixInertia (k2rMatrix Hhat J δ ρHat⁻¹)).2.2 = 0 :=
        congrArg (fun p ↦ p.2.2) h
      exact Prod.ext (by omega) (Prod.ext h2 h3)
    · rw [h]
      exact Prod.ext (by dsimp only; omega) (Prod.ext rfl rfl)
  · rw [hk2r]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 : (matrixInertia (k1Matrix Hhat J δ ρHat)).1 = Fintype.card ι :=
        congrArg Prod.fst h
      have h2 : Fintype.card κ + (matrixInertia (k1Matrix Hhat J δ ρHat)).2.1 = Fintype.card κ :=
        congrArg (fun p ↦ p.2.1) h
      have h3 : (matrixInertia (k1Matrix Hhat J δ ρHat)).2.2 = 0 :=
        congrArg (fun p ↦ p.2.2) h
      exact Prod.ext h1 (Prod.ext (by dsimp only; omega) h3)
    · rw [h]
      simp

end InertiaEquivalences

section GouldAndRegularization

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Gould's (1985) saddle-point inertia theorem**: for symmetric `A : Matrix ι ι ℝ` and
`B : Matrix κ ι ℝ`, `fromBlocks A Bᵀ B 0` has inertia `(Fintype.card ι, Fintype.card κ, 0)` if and
only if `B` has full row rank and `A` is strictly positive definite on `ker B \ {0}`. -/
theorem matrixInertia_saddle_zero_iff {A : Matrix ι ι ℝ} (hA : A.IsSymm) (B : Matrix κ ι ℝ) :
    matrixInertia (fromBlocks A Bᵀ B 0) = (Fintype.card ι, Fintype.card κ, 0) ↔
      B.HasFullRowRank ∧ ∀ d : ι → ℝ, d ≠ 0 → B *ᵥ d = 0 → 0 < d ⬝ᵥ (A *ᵥ d) := by
  constructor
  · intro hin
    let M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fromBlocks A Bᵀ B 0
    have hMsymm : M.IsSymm := by
      rw [Matrix.IsSymm, fromBlocks_transpose, hA.eq, transpose_transpose, transpose_zero]
    have hrad : M.toQuadraticForm'.radical = ⊥ := by
      rw [← Submodule.finrank_eq_zero (R := ℝ), ← matrixInertia_thd M, hin]
    have hMinj : ∀ z : ι ⊕ κ → ℝ, M *ᵥ z = 0 → z = 0 := by
      intro z hz
      have hzrad : z ∈ M.toQuadraticForm'.radical := by
        rw [QuadraticMap.mem_radical_iff']
        refine ⟨by simp [toQuadraticForm'_apply, hz], fun w ↦ ?_⟩
        have hzw : z ⬝ᵥ (M *ᵥ w) = 0 := by
          rw [dotProduct_mulVec, ← mulVec_transpose, hMsymm.eq, hz, zero_dotProduct]
        rw [toQuadraticForm'_apply, toQuadraticForm'_apply, mulVec_add, add_dotProduct,
          dotProduct_add, dotProduct_add, hz, dotProduct_zero, zero_add, hzw, zero_add,
          dotProduct_zero, zero_add]
      rwa [hrad, Submodule.mem_bot] at hzrad
    have hBfull : B.HasFullRowRank := by
      rw [hasFullRowRank_iff_transpose_mulVec_injective]
      intro y₁ y₂ hy
      have hsub : Bᵀ *ᵥ (y₁ - y₂) = 0 := by rw [mulVec_sub, hy, sub_self]
      have hz : M *ᵥ Sum.elim (0 : ι → ℝ) (y₁ - y₂) = 0 := by
        rw [fromBlocks_mulVec]
        simp [hsub]
      have hz0 := hMinj _ hz
      exact sub_eq_zero.mp (funext fun k ↦ congrFun hz0 (.inr k))
    refine ⟨hBfull, fun d hd hBd ↦ ?_⟩
    by_contra hle
    rw [not_lt] at hle
    let T : ℝ × (κ → ℝ) →ₗ[ℝ] (ι ⊕ κ → ℝ) :=
      { toFun := fun p ↦ Sum.elim (p.1 • d) p.2
        map_add' := fun p q ↦ by ext (i | k) <;> simp [add_smul]
        map_smul' := fun r p ↦ by ext (i | k) <;> simp [mul_assoc] }
    have hTinj : Function.Injective T := by
      intro p q hpq
      have hfst : p.1 • d = q.1 • d := funext fun i ↦ congrFun hpq (.inl i)
      have hsnd : p.2 = q.2 := funext fun k ↦ congrFun hpq (.inr k)
      have hsm : (p.1 - q.1) • d = 0 := by rw [sub_smul, hfst, sub_self]
      rcases smul_eq_zero.mp hsm with hc | hd0
      · exact Prod.ext (sub_eq_zero.mp hc) hsnd
      · exact False.elim (hd hd0)
    have hnonpos : ∀ v ∈ LinearMap.range T, M.toQuadraticForm' v ≤ 0 := by
      rintro _ ⟨⟨c, y⟩, rfl⟩
      rw [toQuadraticForm'_apply]
      have hBcd : B *ᵥ (c • d) = 0 := by rw [mulVec_smul, hBd, smul_zero]
      have hBTy : (c • d) ⬝ᵥ (Bᵀ *ᵥ y) = 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, hBcd, zero_dotProduct]
      have hquad : Sum.elim (c • d) y ⬝ᵥ (M *ᵥ Sum.elim (c • d) y) =
          c ^ 2 * (d ⬝ᵥ (A *ᵥ d)) := by
        rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr,
          dotProduct_add, hBTy, add_zero, hBcd, zero_mulVec, add_zero, dotProduct_zero, add_zero,
          mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
          ← sq]
      change Sum.elim (c • d) y ⬝ᵥ (M *ᵥ Sum.elim (c • d) y) ≤ 0
      rw [hquad]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hle
    have hbound := QuadraticForm.sigPos_add_finrank_le_of_nonpos hnonpos
    have hpos_eq : _root_.sigPos M.toQuadraticForm' = Fintype.card ι := by
      rw [← matrixInertia_fst M, hin]
    have hWdim : Module.finrank ℝ (LinearMap.range T) = 1 + Fintype.card κ := by
      rw [LinearMap.finrank_range_of_inj hTinj, Module.finrank_prod, Module.finrank_self,
        Module.finrank_pi]
    have htot : Module.finrank ℝ (ι ⊕ κ → ℝ) = Fintype.card ι + Fintype.card κ := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum]
    omega
  · rintro ⟨hBfull, hpos⟩
    obtain ⟨ρ, -, hA'pos⟩ := Optimization.exists_posDef_add_smul_mul_transpose_of_pos_on_ker hA
      fun d hd hker ↦ hpos d hd (by rw [transpose_transpose] at hker; exact hker)
    let A' : Matrix ι ι ℝ := A + ρ • (Bᵀ * B)
    have hA'pd : A'.PosDef := by
      simpa only [A', transpose_transpose] using hA'pos ρ le_rfl
    have hA'sym : A'.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA'pd.isHermitian
    let U : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := blockUpperShear ((ρ / 2) • Bᵀ)
    have hU : IsUnit U.det := by
      rw [det_blockUpperShear]
      exact isUnit_one
    have hcongr : U * fromBlocks A Bᵀ B 0 * Uᵀ = fromBlocks A' Bᵀ B 0 := by
      have hUT : Uᵀ = blockLowerShear ((ρ / 2) • B) := by
        simp [U, transpose_smul]
      rw [hUT]
      simp only [U, blockUpperShear_def, blockLowerShear_def, fromBlocks_multiply, Matrix.one_mul,
        Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.smul_mul,
        Matrix.mul_smul, smul_zero]
      rw [fromBlocks_inj]
      refine ⟨?_, rfl, rfl, rfl⟩
      have hhalf : (ρ / 2) • (Bᵀ * B) + (ρ / 2) • (Bᵀ * B) = ρ • (Bᵀ * B) := by
        rw [← add_smul]
        congr 1
        ring
      rw [add_assoc, hhalf]
    have hschur_pd : (B * A'⁻¹ * Bᵀ).PosDef :=
      hBfull.posDef_mul_inv_mul_transpose hA'pd
    have hschur_in : matrixInertia (0 - B * A'⁻¹ * Bᵀ) = (0, Fintype.card κ, 0) := by
      rw [zero_sub, matrixInertia_neg, matrixInertia_of_posDef hschur_pd]
    have hblk : fromBlocks A' Bᵀ B 0 = fromBlocks A' Bᵀ (Bᵀ)ᵀ 0 := by rw [transpose_transpose]
    rw [← matrixInertia_congr hU (fromBlocks A Bᵀ B 0), hcongr, hblk,
      matrixInertia_fromBlocks_of_isUnit₁₁ Bᵀ 0 hA'sym hA'pd.isUnit, matrixInertia_of_posDef hA'pd,
      transpose_transpose, hschur_in]
    simp

/-- **Unregularized `K₂` inertia equivalence and zero-eigenvalue absence**: for symmetric `Hhat`
and `0 < ρk`, `(k2Matrix Hhat J 0 ρk)` has the same nullity as `Hhat + ρk • (Jᵀ * J)` (so it has
no zero eigenvalues whenever `Hhat + ρk • (Jᵀ * J)` is positive definite), and its inertia equals
`(card ι + card κ, card κ, 0)` if and only if `(Hhat + ρk • (Jᵀ * J)).PosDef`. -/
theorem matrixInertia_k2Matrix_unreg_iff {Hhat : Matrix ι ι ℝ} (hH : Hhat.IsSymm)
    (J : Matrix κ ι ℝ) {ρk : ℝ} (hρ : 0 < ρk) :
    (matrixInertia (k2Matrix Hhat J 0 ρk)).2.2 =
        (matrixInertia (Hhat + ρk • (Jᵀ * J))).2.2 ∧
      (matrixInertia (k2Matrix Hhat J 0 ρk) =
          (Fintype.card ι + Fintype.card κ, Fintype.card κ, 0) ↔
        (Hhat + ρk • (Jᵀ * J)).PosDef) := by
  have h1 : k1Matrix Hhat J 0 ρk = Hhat + ρk • (Jᵀ * J) := by
    rw [k1Matrix_def, zero_smul, add_zero]
  have hk2 := matrixInertia_k2Matrix_eq_add_k2rMatrix Hhat J 0 hρ
  have hk2r := matrixInertia_k2rMatrix_eq_add_k1Matrix Hhat J 0 (inv_pos.mpr hρ)
  rw [inv_inv, h1] at hk2r
  have hthd : (matrixInertia (k2Matrix Hhat J 0 ρk)).2.2 =
      (matrixInertia (Hhat + ρk • (Jᵀ * J))).2.2 := by
    rw [hk2, hk2r]
  have ⟨hiff1, hiff2, hiff3⟩ := k2Matrix_inertia_iff_k2r_iff_k1 hH J 0 hρ
  rw [h1] at hiff2 hiff3
  exact ⟨hthd, hiff1.trans (hiff2.trans hiff3)⟩

end GouldAndRegularization

section NCOCondensation

section OmegaDef

variable {κI : Type*} [DecidableEq κI]

/-- Diagonal damping matrix `Ω(σ_s, δ, ρHat)` with `(j, j)` entry
`(σ_s j + δ) / (σ_s j + ρHat + δ)` arising from eliminating slack steps in the NCO KKT system. -/
noncomputable def omegaReg (σ_s : κI → ℝ) (δ ρHat : ℝ) : Matrix κI κI ℝ :=
  diagonal (fun j ↦ (σ_s j + δ) / (σ_s j + ρHat + δ))

/-- Definitional unfolding of `omegaReg`. -/
theorem omegaReg_def (σ_s : κI → ℝ) (δ ρHat : ℝ) :
    omegaReg σ_s δ ρHat = diagonal (fun j ↦ (σ_s j + δ) / (σ_s j + ρHat + δ)) :=
  rfl

@[simp, grind =]
theorem omegaReg_apply_eq (σ_s : κI → ℝ) (δ ρHat : ℝ) (j : κI) :
    omegaReg σ_s δ ρHat j j = (σ_s j + δ) / (σ_s j + ρHat + δ) := by
  simp [omegaReg_def]

@[simp, grind =]
theorem omegaReg_apply_ne (σ_s : κI → ℝ) (δ ρHat : ℝ) {i j : κI} (hij : i ≠ j) :
    omegaReg σ_s δ ρHat i j = 0 := by
  simp [omegaReg_def, hij]

end OmegaDef

section K1sDef

variable {ι κE κI : Type*} [DecidableEq ι] [Fintype κE] [Fintype κI] [DecidableEq κI]

/-- Regularized NCO condensed Schur KKT matrix
`W_t + diagonal σ_t + δ • 1 + ρHat • (J_Eᵀ * J_E) + ρHat • (J_Iᵀ * omegaReg σ_s δ ρHat * J_I)`. -/
noncomputable def k1sRegMatrix (W_t : Matrix ι ι ℝ) (J_E : Matrix κE ι ℝ) (J_I : Matrix κI ι ℝ)
    (σ_t : ι → ℝ) (σ_s : κI → ℝ) (δ ρHat : ℝ) : Matrix ι ι ℝ :=
  W_t + diagonal σ_t + δ • 1 + ρHat • (J_Eᵀ * J_E) +
    ρHat • (J_Iᵀ * omegaReg σ_s δ ρHat * J_I)

/-- Definitional unfolding of `k1sRegMatrix`. -/
theorem k1sRegMatrix_def (W_t : Matrix ι ι ℝ) (J_E : Matrix κE ι ℝ) (J_I : Matrix κI ι ℝ)
    (σ_t : ι → ℝ) (σ_s : κI → ℝ) (δ ρHat : ℝ) :
    k1sRegMatrix W_t J_E J_I σ_t σ_s δ ρHat =
      W_t + diagonal σ_t + δ • 1 + ρHat • (J_Eᵀ * J_E) +
        ρHat • (J_Iᵀ * omegaReg σ_s δ ρHat * J_I) :=
  rfl

/-- Symmetry of `k1sRegMatrix` when `W_t` is symmetric. -/
theorem isSymm_k1sRegMatrix {W_t : Matrix ι ι ℝ} (hW : W_t.IsSymm)
    (J_E : Matrix κE ι ℝ) (J_I : Matrix κI ι ℝ)
    (σ_t : ι → ℝ) (σ_s : κI → ℝ) (δ ρHat : ℝ) :
    (k1sRegMatrix W_t J_E J_I σ_t σ_s δ ρHat).IsSymm := by
  rw [k1sRegMatrix_def, Matrix.IsSymm, transpose_add, transpose_add, transpose_add, transpose_add,
    transpose_smul, transpose_one, hW.eq, diagonal_transpose, transpose_smul, transpose_mul,
    transpose_transpose, transpose_smul, transpose_mul, transpose_mul, transpose_transpose,
    omegaReg_def, diagonal_transpose, Matrix.mul_assoc]

end K1sDef

variable {ι κE κI : Type*} [Fintype ι] [DecidableEq ι] [Fintype κE] [Fintype κI] [DecidableEq κI]

/-- **NCO condensed Schur inertia identity**: when `∀ j, 0 < σ_s j + ρHat + δ`, eliminating the
slack block in `k1Matrix` adds `(Fintype.card κI, 0, 0)` to the inertia of `k1sRegMatrix`. -/
theorem matrixInertia_k1Matrix_nco_eq_add_k1sRegMatrix
    (W_t : Matrix ι ι ℝ) (J_E : Matrix κE ι ℝ) (J_I : Matrix κI ι ℝ)
    (σ_t : ι → ℝ) (σ_s : κI → ℝ) (δ ρHat : ℝ)
    (hpos : ∀ j : κI, 0 < σ_s j + ρHat + δ) :
    matrixInertia (k1Matrix (fromBlocks (W_t + diagonal σ_t) 0 0 (diagonal σ_s))
        (fromBlocks J_E 0 J_I (-1)) δ ρHat) =
      (Fintype.card κI + (matrixInertia (k1sRegMatrix W_t J_E J_I σ_t σ_s δ ρHat)).1,
       (matrixInertia (k1sRegMatrix W_t J_E J_I σ_t σ_s δ ρHat)).2.1,
       (matrixInertia (k1sRegMatrix W_t J_E J_I σ_t σ_s δ ρHat)).2.2) := by
  classical
  let A : Matrix ι ι ℝ := W_t + diagonal σ_t + δ • 1 + ρHat • (J_Eᵀ * J_E + J_Iᵀ * J_I)
  let B : Matrix ι κI ℝ := -(ρHat • J_Iᵀ)
  let D : Matrix κI κI ℝ := diagonal (fun j ↦ σ_s j + ρHat + δ)
  have hK1_eq : k1Matrix (fromBlocks (W_t + diagonal σ_t) 0 0 (diagonal σ_s))
      (fromBlocks J_E 0 J_I (-1)) δ ρHat = fromBlocks A B Bᵀ D := by
    rw [k1Matrix_def]
    have hJtJ : (fromBlocks J_E (0 : Matrix κE κI ℝ) J_I (-1))ᵀ *
        fromBlocks J_E (0 : Matrix κE κI ℝ) J_I (-1) =
        fromBlocks (J_Eᵀ * J_E + J_Iᵀ * J_I) (-J_Iᵀ) (-J_I) 1 := by
      rw [fromBlocks_transpose, fromBlocks_multiply]
      simp [add_comm]
    rw [hJtJ, ← fromBlocks_one, fromBlocks_smul, fromBlocks_smul, fromBlocks_add, fromBlocks_add,
      fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      simp [A, add_assoc]
    · ext i j
      simp [B]
    · ext i j
      simp [B]
    · ext i j
      by_cases hij : i = j
      · subst hij
        simp [D]
        ring
      · simp [D, hij]
  have hDsym : D.IsSymm := isSymm_diagonal _
  have hDinv_eq : D⁻¹ = diagonal (fun j ↦ (σ_s j + ρHat + δ)⁻¹) := by
    refine inv_eq_right_inv ?_
    rw [show D = diagonal (fun j ↦ σ_s j + ρHat + δ) from rfl, diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.one_apply_eq, (hpos i).ne']
    · simp [Matrix.one_apply_ne hij, hij]
  have hDunit : IsUnit D := by
    refine ⟨⟨D, diagonal (fun j ↦ (σ_s j + ρHat + δ)⁻¹), ?_, ?_⟩, rfl⟩
    · rw [← hDinv_eq, show D * D⁻¹ = 1 from by
        rw [show D = diagonal (fun j ↦ σ_s j + ρHat + δ) from rfl, hDinv_eq,
          diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij; simp [Matrix.one_apply_eq, (hpos i).ne']
        · simp [Matrix.one_apply_ne hij, hij]]
    · rw [← hDinv_eq, show D⁻¹ * D = 1 from by
        rw [show D = diagonal (fun j ↦ σ_s j + ρHat + δ) from rfl, hDinv_eq,
          diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij; simp [Matrix.one_apply_eq, (hpos i).ne']
        · simp [Matrix.one_apply_ne hij, hij]]
  have hDpos : D.PosDef := PosDef.diagonal hpos
  have hschur : A - B * D⁻¹ * Bᵀ = k1sRegMatrix W_t J_E J_I σ_t σ_s δ ρHat := by
    rw [hDinv_eq]
    ext i j
    simp only [A, B, k1sRegMatrix_def, omegaReg_def, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.neg_apply, Matrix.diagonal_apply]
    have hsum :
        ρHat * (∑ k : κI, J_I k i * J_I k j) -
          ∑ x : κI, (∑ x₁ : κI, -(ρHat * J_I x₁ i) *
            if x₁ = x then (σ_s x₁ + ρHat + δ)⁻¹ else 0) * -(ρHat * J_I x j) =
          ρHat * ∑ x : κI, (∑ x₁ : κI, J_I x₁ i *
            if x₁ = x then (σ_s x₁ + δ) / (σ_s x₁ + ρHat + δ) else 0) * J_I x j := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h]) (by simp),
        Finset.sum_eq_single k (fun _ _ h ↦ by simp [h]) (by simp)]
      simp only [↓reduceIte]
      have hk := (hpos k).ne'
      field_simp [hk]
      ring
    linarith
  rw [hK1_eq, matrixInertia_fromBlocks_of_isUnit₂₂ A B hDsym hDunit,
    matrixInertia_of_posDef hDpos, hschur]
  simp

/-- **NCO condensed Schur inertia equivalence**: when `∀ j, 0 < σ_s j + ρHat + δ`, the condensed
system `K₁` has inertia `(card ι + card κI, 0, 0)` if and only if `k1sRegMatrix` has inertia
`(card ι, 0, 0)`. -/
theorem matrixInertia_k1Matrix_nco_iff_k1sRegMatrix
    (W_t : Matrix ι ι ℝ) (J_E : Matrix κE ι ℝ) (J_I : Matrix κI ι ℝ)
    (σ_t : ι → ℝ) (σ_s : κI → ℝ) (δ ρHat : ℝ)
    (hpos : ∀ j : κI, 0 < σ_s j + ρHat + δ) :
    matrixInertia (k1Matrix (fromBlocks (W_t + diagonal σ_t) 0 0 (diagonal σ_s))
        (fromBlocks J_E 0 J_I (-1)) δ ρHat) = (Fintype.card ι + Fintype.card κI, 0, 0) ↔
      matrixInertia (k1sRegMatrix W_t J_E J_I σ_t σ_s δ ρHat) = (Fintype.card ι, 0, 0) := by
  rw [matrixInertia_k1Matrix_nco_eq_add_k1sRegMatrix W_t J_E J_I σ_t σ_s δ ρHat hpos]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p ↦ p.2.1) h
    have h3 := congrArg (fun p ↦ p.2.2) h
    dsimp only at h1 h2 h3
    exact Prod.ext (by omega) (Prod.ext h2 h3)
  · rw [h]
    exact Prod.ext (by dsimp only; omega) (Prod.ext rfl rfl)

/-- **NCO condensed Schur positive-definiteness equivalence**: when `W_t` is symmetric and
`∀ j, 0 < σ_s j + ρHat + δ`, `k1Matrix` has inertia `(card ι + card κI, 0, 0)` if and only if
`k1sRegMatrix` is positive definite. -/
theorem matrixInertia_k1Matrix_nco_iff_posDef
    {W_t : Matrix ι ι ℝ} (hW : W_t.IsSymm) (J_E : Matrix κE ι ℝ) (J_I : Matrix κI ι ℝ)
    (σ_t : ι → ℝ) (σ_s : κI → ℝ) (δ ρHat : ℝ)
    (hpos : ∀ j : κI, 0 < σ_s j + ρHat + δ) :
    matrixInertia (k1Matrix (fromBlocks (W_t + diagonal σ_t) 0 0 (diagonal σ_s))
        (fromBlocks J_E 0 J_I (-1)) δ ρHat) = (Fintype.card ι + Fintype.card κI, 0, 0) ↔
      (k1sRegMatrix W_t J_E J_I σ_t σ_s δ ρHat).PosDef :=
  (matrixInertia_k1Matrix_nco_iff_k1sRegMatrix W_t J_E J_I σ_t σ_s δ ρHat hpos).trans
    (matrixInertia_eq_card_zero_zero_iff_posDef
      (isSymm_k1sRegMatrix hW J_E J_I σ_t σ_s δ ρHat))

end NCOCondensation

section RegularizationExistence

/-- Quadratic-form lower bound for any real square matrix `Hhat`:
`-(∑ i, ∑ j, |Hhat i j|) * (d ⬝ᵥ d) ≤ d ⬝ᵥ (Hhat *ᵥ d)`. -/
private theorem neg_entrySum_mul_dotProduct_le_dotProduct_mulVec {ι : Type*} [Fintype ι]
    (Hhat : Matrix ι ι ℝ) (d : ι → ℝ) :
    -(∑ a : ι, ∑ b : ι, |Hhat a b|) * (d ⬝ᵥ d) ≤ d ⬝ᵥ (Hhat *ᵥ d) := by
  let S : ℝ := ∑ a : ι, ∑ b : ι, |Hhat a b|
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hrow_le : ∀ i : ι, (∑ j : ι, |Hhat i j|) ≤ S := fun i ↦
    Finset.single_le_sum (f := fun a ↦ ∑ b : ι, |Hhat a b|)
      (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hcol_le : ∀ j : ι, (∑ i : ι, |Hhat i j|) ≤ S := fun j ↦
    Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (f := fun b ↦ |Hhat i b|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  have hterm : ∀ i j : ι, -(|Hhat i j| * (d i ^ 2 + d j ^ 2)) ≤ 2 * (d i * (Hhat i j * d j)) :=
    fun i j ↦ by
      have h1 : -(d i ^ 2 + d j ^ 2) ≤ 2 * (d i * d j) := by nlinarith [sq_nonneg (d i + d j)]
      have h2 : 2 * (d i * d j) ≤ d i ^ 2 + d j ^ 2 := by nlinarith [sq_nonneg (d i - d j)]
      rcases le_total 0 (Hhat i j) with hH | hH
      · rw [abs_of_nonneg hH]
        nlinarith
      · rw [abs_of_nonpos hH]
        nlinarith
  have hsum_ij :
      -(∑ i : ι, ∑ j : ι, |Hhat i j| * (d i ^ 2 + d j ^ 2)) ≤ 2 * (d ⬝ᵥ (Hhat *ᵥ d)) := by
    have hexp : 2 * (d ⬝ᵥ (Hhat *ᵥ d)) = ∑ i : ι, ∑ j : ι, 2 * (d i * (Hhat i j * d j)) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [hexp, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ ↦ hterm i j
  have hbound_sq : ∑ i : ι, ∑ j : ι, |Hhat i j| * (d i ^ 2 + d j ^ 2) ≤ 2 * (S * (d ⬝ᵥ d)) := by
    have hsplit : ∑ i : ι, ∑ j : ι, |Hhat i j| * (d i ^ 2 + d j ^ 2) =
        (∑ i : ι, (∑ j : ι, |Hhat i j|) * d i ^ 2) +
          (∑ j : ι, (∑ i : ι, |Hhat i j|) * d j ^ 2) := by
      have h1 : ∀ i : ι, ∑ j : ι, |Hhat i j| * (d i ^ 2 + d j ^ 2) =
          (∑ j : ι, |Hhat i j|) * d i ^ 2 + ∑ j : ι, |Hhat i j| * d j ^ 2 := fun i ↦ by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
    have hA : ∑ i : ι, (∑ j : ι, |Hhat i j|) * d i ^ 2 ≤ S * (d ⬝ᵥ d) := by
      calc ∑ i : ι, (∑ j : ι, |Hhat i j|) * d i ^ 2
          ≤ ∑ i : ι, S * d i ^ 2 := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (hrow_le i) (sq_nonneg _)
        _ = S * (d ⬝ᵥ d) := by
              rw [← Finset.mul_sum]
              congr 1
              exact Finset.sum_congr rfl fun i _ ↦ by rw [sq]
    have hB : ∑ j : ι, (∑ i : ι, |Hhat i j|) * d j ^ 2 ≤ S * (d ⬝ᵥ d) := by
      calc ∑ j : ι, (∑ i : ι, |Hhat i j|) * d j ^ 2
          ≤ ∑ j : ι, S * d j ^ 2 := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (hcol_le j) (sq_nonneg _)
        _ = S * (d ⬝ᵥ d) := by
              rw [← Finset.mul_sum]
              congr 1
              exact Finset.sum_congr rfl fun j _ ↦ by rw [sq]
    linarith
  linarith

/-- **Existence of sufficiently large regularization**: for any real symmetric matrix
`Hhat : Matrix ι ι ℝ` and coupling Jacobian `J : Matrix κ ι ℝ`, there exists `δ₀ > 0` such that
`k1Matrix Hhat J δ ρHat` is positive definite for all `δ ≥ δ₀` and all `ρHat ≥ 0`. -/
theorem exists_posDef_k1Matrix_of_isSymm {ι κ : Type*} [Finite ι] [DecidableEq ι] [Fintype κ]
    {Hhat : Matrix ι ι ℝ} (hH : Hhat.IsSymm) (J : Matrix κ ι ℝ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ≥ δ₀, ∀ ρHat ≥ 0, (k1Matrix Hhat J δ ρHat).PosDef := by
  have _ : Fintype ι := Fintype.ofFinite ι
  let S : ℝ := ∑ i : ι, ∑ j : ι, |Hhat i j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨S + 1, by positivity, fun δ hδ ρHat hρ ↦ ?_⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_k1Matrix hH J δ ρHat)) fun d hd ↦ ?_
  have hJtJ : 0 ≤ d ⬝ᵥ ((ρHat • (Jᵀ * J)) *ᵥ d) := by
    have hpsd : (Jᵀ * J).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self J
    simpa only [star_trivial] using (hpsd.smul hρ).dotProduct_mulVec_nonneg d
  have hdd_pos : 0 < d ⬝ᵥ d := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hd
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _)
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have hH_lb := neg_entrySum_mul_dotProduct_le_dotProduct_mulVec Hhat d
  rw [star_trivial, k1Matrix_def, add_mulVec, add_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hδS : 1 * (d ⬝ᵥ d) ≤ -S * (d ⬝ᵥ d) + δ * (d ⬝ᵥ d) := by
    nlinarith [hδ, hdd_pos]
  linarith

/-- **Corollary on sufficient regularization for `K₂ᵣ` and `K₂`**: for any real symmetric matrix
`Hhat` and coupling Jacobian `J`, there exists `δ₀ > 0` such that for all `δ ≥ δ₀` and all
`ρHat > 0`, `k2rMatrix Hhat J δ ρHat⁻¹` is SQD with inertia `(Fintype.card ι, Fintype.card κ, 0)`
and `k2Matrix Hhat J δ ρHat` has inertia `(Fintype.card ι + Fintype.card κ, Fintype.card κ, 0)`. -/
theorem exists_inertia_k2rMatrix_and_k2Matrix_of_isSymm
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Hhat : Matrix ι ι ℝ} (hH : Hhat.IsSymm) (J : Matrix κ ι ℝ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ≥ δ₀, ∀ ρHat > 0,
      IsSQD (k2rMatrix Hhat J δ ρHat⁻¹) ∧
      matrixInertia (k2rMatrix Hhat J δ ρHat⁻¹) = (Fintype.card ι, Fintype.card κ, 0) ∧
      matrixInertia (k2Matrix Hhat J δ ρHat) =
        (Fintype.card ι + Fintype.card κ, Fintype.card κ, 0) := by
  obtain ⟨δ₀, hδ₀, hreg⟩ := exists_posDef_k1Matrix_of_isSymm hH J
  refine ⟨δ₀, hδ₀, fun δ hδ ρHat hρ ↦ ?_⟩
  have hpd0 : (Hhat + δ • 1).PosDef := by
    simpa only [k1Matrix_def, zero_smul, add_zero] using hreg δ hδ 0 le_rfl
  have hsqd : IsSQD (k2rMatrix Hhat J δ ρHat⁻¹) :=
    isSQD_k2rMatrix_of_posDef J hpd0 (inv_pos.mpr hρ)
  have hk2r := hsqd.matrixInertia
  have hk2 := (k2Matrix_inertia_iff_k2r_iff_k1 hH J δ hρ).1.mpr hk2r
  exact ⟨hsqd, hk2r, hk2⟩

/-- **Concrete `Fin 2`/`Fin 1` non-vacuity and regularization-sharpness witness**: for the
indefinite symmetric Hessian `Hhat = diag(1, -1)`, coupling Jacobian `J = [1, 1]`, and `ρHat = 1`,
the unregularized system (`δ = 0`) fails SQD, `k1Matrix.PosDef`, and target inertia `(3, 1, 0)`,
whereas primal regularization `δ = 2` makes `k1Matrix` positive definite, `k2rMatrix` SQD with
inertia `(2, 1, 0)`, and `k2Matrix` have inertia `(3, 1, 0)`. -/
theorem exists_sqd_and_regularization_witness_fin2 :
    ∃ (Hhat : Matrix (Fin 2) (Fin 2) ℝ) (J : Matrix (Fin 1) (Fin 2) ℝ),
      Hhat.IsSymm ∧
      ¬ IsSQD (k2rMatrix Hhat J 0 1) ∧
      ¬ (k1Matrix Hhat J 0 1).PosDef ∧
      matrixInertia (k2Matrix Hhat J 0 1) ≠ (3, 1, 0) ∧
      IsSQD (k2rMatrix Hhat J 2 1) ∧
      (k1Matrix Hhat J 2 1).PosDef ∧
      matrixInertia (k2rMatrix Hhat J 2 1) = (2, 1, 0) ∧
      matrixInertia (k2Matrix Hhat J 2 1) = (3, 1, 0) := by
  let Hhat : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
  let J : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hH : Hhat.IsSymm := isSymm_diagonal _
  have hnot_sqd0 : ¬ IsSQD (k2rMatrix Hhat J 0 1) := by
    intro hsqd
    have h11 : (k2rMatrix Hhat J 0 1).toBlocks₁₁.PosDef := (isSQD_iff _).mp hsqd |>.1
    have hpos := h11.dotProduct_mulVec_pos (x := ![0, 1]) fun h ↦ by
      have h1 := congrFun h 1
      norm_num at h1
    have hval : star (![(0 : ℝ), 1]) ⬝ᵥ
        ((k2rMatrix Hhat J 0 1).toBlocks₁₁ *ᵥ ![0, 1]) = -1 := by
      simp [Hhat, k2rMatrix_def, stabilizedSaddleMatrix_def, dotProduct, mulVec_diagonal,
        Fin.sum_univ_two]
    linarith
  have hnot_pd0 : ¬ (k1Matrix Hhat J 0 1).PosDef := by
    intro hpd
    have hpos := hpd.dotProduct_mulVec_pos (x := ![0, 1]) fun h ↦ by
      have h1 := congrFun h 1
      norm_num at h1
    have hval : star (![(0 : ℝ), 1]) ⬝ᵥ (k1Matrix Hhat J 0 1 *ᵥ ![0, 1]) = 0 := by
      simp [Hhat, J, k1Matrix_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.mul_apply]
    linarith
  have hnot_in0 : matrixInertia (k2Matrix Hhat J 0 1) ≠ (3, 1, 0) := by
    have hiff := k2Matrix_inertia_iff_k2r_iff_k1 hH J 0 zero_lt_one
    intro hin
    exact hnot_pd0 (hiff.2.2.mp (hiff.2.1.mp (hiff.1.mp (by simpa using hin))))
  have hH2 : (Hhat + (2 : ℝ) • 1).PosDef := by
    have heq : Hhat + (2 : ℝ) • 1 = diagonal ![3, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Hhat] <;> norm_num
    rw [heq]
    exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hsqd2 : IsSQD (k2rMatrix Hhat J 2 1) := isSQD_k2rMatrix_of_posDef J hH2 zero_lt_one
  have hk2r2 : matrixInertia (k2rMatrix Hhat J 2 1) = (2, 1, 0) := by
    simpa using hsqd2.matrixInertia
  have hiff2 := k2Matrix_inertia_iff_k2r_iff_k1 hH J 2 zero_lt_one
  have hk2_2 : matrixInertia (k2Matrix Hhat J 2 1) = (3, 1, 0) := by
    have hk2r_eq : matrixInertia (k2rMatrix Hhat J 2 (1 : ℝ)⁻¹) = (2, 1, 0) := by
      simpa only [inv_one] using hk2r2
    simpa using hiff2.1.mpr hk2r_eq
  have hpd2 : (k1Matrix Hhat J 2 1).PosDef := by
    have hk2r_eq : matrixInertia (k2rMatrix Hhat J 2 (1 : ℝ)⁻¹) =
        (Fintype.card (Fin 2), Fintype.card (Fin 1), 0) := by
      simpa only [inv_one, Fintype.card_fin] using hk2r2
    exact hiff2.2.2.mp (hiff2.2.1.mp hk2r_eq)
  exact ⟨Hhat, J, hH, hnot_sqd0, hnot_pd0, hnot_in0, hsqd2, hpd2, hk2r2, hk2_2⟩

end RegularizationExistence

end Papers.arxiv_2510_05885

