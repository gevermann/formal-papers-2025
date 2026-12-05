module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Anh Nguyen, Arnold Reusken,
   "Discretization error analysis for a radially symmetric harmonic map heat flow problem",
   arXiv:2503.03525v2, https://arxiv.org/abs/2503.03525, DOI:
   https://doi.org/10.1093/imanum/draf078. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.InverseMMatrix

import PaperLib.LinearAlgebra.Matrix.SmallGain
import TauCeti.LinearAlgebra.Matrix.ZMatrix

/-!
# M-Matrix Inverse Positivity, Stieltjes Bridge, and Resolvent Contraction

This module formalizes the general Fintype-indexed M-matrix and `ℓ_∞` resolvent contraction theory
underlying Section 3 (Lemmas 3.1 and 3.2) of
Nam Anh Nguyen and Arnold Reusken, *Discretization error analysis for a radially symmetric harmonic
map heat flow problem* (`arXiv:2503.03525v2`,
`HMHFdiscreteRevision.tex`), built on the canonical matrix classes in
`PaperLib.LinearAlgebra.Matrix.{MMatrix,InverseMMatrix,DiagDominant,SmallGain}` and
`TauCeti.LinearAlgebra.Matrix.ZMatrix`:

1. **Fiedler's characterization and positive diagonal scaling (Lemma 3.1)**: six-way
   equivalence (`isNonsingularMMatrix_tfae`) for a real Z-matrix `A` between
   `A.IsNonsingularMMatrix`, `A.IsPMatrix`, `IsUnit A ∧ A⁻¹.IsEntrywiseNonneg`,
   `A.det ≠ 0 ∧ A⁻¹.IsEntrywiseNonneg`, existence of `x > 0` with `A *ᵥ x > 0`, and inverse
   monotonicity (`0 ≤ A *ᵥ x → 0 ≤ x`), together with closure under left and right diagonal scaling.
2. **Symmetric nonsingular M-matrices and Stieltjes matrices**: for arbitrary finite index types,
   every symmetric nonsingular M-matrix is positive definite and Stieltjes
   (`posDef_of_isNonsingularMMatrix_of_isSymm`, `isStieltjes_of_isNonsingularMMatrix_of_isSymm`,
   `isNonsingularMMatrix_iff_posDef_of_isZMatrix_of_isSymm`,
   `isNonsingularMMatrix_iff_isStieltjes_of_isSymm`).
3. **Resolvent invertibility and `ℓ_∞` contraction (Lemma 3.2)**: characterization of weak
   row diagonal dominance via `0 ≤ A *ᵥ 1` (`isRowDiagDominant_iff_mulVec_one_nonneg_of_isZMatrix`),
   identity `‖B‖ = ‖B *ᵥ 1‖` for entrywise nonnegative matrices
   (`linfty_opNorm_eq_norm_mulVec_one_of_isEntrywiseNonneg`), and unconditional nonsingular M-matrix
   status, invertibility, entrywise inverse nonnegativity, and `ℓ_∞` contraction of `(1 + δ • A)⁻¹`
   for `δ ≥ 0` (`isNonsingularMMatrix_one_add_smul_of_isZMatrix_of_isRowDiagDominant`,
   `linfty_opNorm_inv_one_add_smul_le_one_of_isZMatrix_of_isRowDiagDominant`,
   `norm_inv_one_add_smul_mulVec_le`), plus `2 × 2` sharpness witnesses.

## Main declarations (in `Papers.arxiv_2503_03525`)

* `isZMatrix_diagonal_mul_of_nonneg`, `isZMatrix_mul_diagonal_of_nonneg`,
  `isNonsingularMMatrix_tfae`, `isNonsingularMMatrix_iff_isUnit_and_inv_isEntrywiseNonneg`,
  `isNonsingularMMatrix_iff_det_ne_zero_and_inv_isEntrywiseNonneg`,
  `isNonsingularMMatrix_iff_exists_pos_mulVec_pos`,
  `isNonsingularMMatrix_iff_nonneg_of_mulVec_nonneg`,
  `isNonsingularMMatrix_of_isZMatrix_of_exists_pos_mulVec_pos`,
  `isNonsingularMMatrix_diagonal_mul_of_pos`, `isNonsingularMMatrix_mul_diagonal_of_pos`,
  `isNonsingularMMatrix_diagonal_mul_iff_of_pos`, `isNonsingularMMatrix_mul_diagonal_iff_of_pos`.
* `posDef_of_isNonsingularMMatrix_of_isSymm`, `isStieltjes_of_isNonsingularMMatrix_of_isSymm`,
  `isNonsingularMMatrix_iff_posDef_of_isZMatrix_of_isSymm`,
  `isNonsingularMMatrix_iff_isStieltjes_of_isSymm`.
* `isRowDiagDominant_iff_mulVec_one_nonneg_of_isZMatrix`,
  `isNonsingularMMatrix_one_add_smul_of_isZMatrix_of_isRowDiagDominant`,
  `isUnit_one_add_smul_of_isZMatrix_of_isRowDiagDominant`,
  `det_one_add_smul_pos_of_isZMatrix_of_isRowDiagDominant`,
  `det_one_add_smul_ne_zero_of_isZMatrix_of_isRowDiagDominant`,
  `inv_one_add_smul_isEntrywiseNonneg_of_isZMatrix_of_isRowDiagDominant`,
  `linfty_opNorm_eq_norm_mulVec_one_of_isEntrywiseNonneg`,
  `linfty_opNorm_inv_le_one_of_isZMatrix_of_mulVec_one_ge_one`,
  `linfty_opNorm_inv_one_add_smul_le_one_of_isZMatrix_of_isRowDiagDominant`,
  `norm_inv_one_add_smul_mulVec_le`.
* `exists_singular_isRowDiagDominant_resolvent_opNorm_eq_one_finTwo`,
  `exists_isZMatrix_isRowDiagDominant_not_isUnit_one_add_smul_finTwo`.

## Source correspondence

`HMHFdiscreteRevision.tex`:
* Section 3 (Lemma 3.1, lines 233–236):
  `isNonsingularMMatrix_tfae`, `isNonsingularMMatrix_iff_det_ne_zero_and_inv_isEntrywiseNonneg`,
  `isNonsingularMMatrix_iff_exists_pos_mulVec_pos`,
  `isNonsingularMMatrix_iff_posDef_of_isZMatrix_of_isSymm`.
* Section 3 (Lemma 3.2, lines 237–244):
  `isRowDiagDominant_iff_mulVec_one_nonneg_of_isZMatrix`,
  `isNonsingularMMatrix_one_add_smul_of_isZMatrix_of_isRowDiagDominant`,
  `det_one_add_smul_ne_zero_of_isZMatrix_of_isRowDiagDominant`,
  `linfty_opNorm_inv_one_add_smul_le_one_of_isZMatrix_of_isRowDiagDominant`,
  `norm_inv_one_add_smul_mulVec_le`,
  `exists_singular_isRowDiagDominant_resolvent_opNorm_eq_one_finTwo`,
  `exists_isZMatrix_isRowDiagDominant_not_isUnit_one_add_smul_finTwo`.
-/

@[expose] public section

open scoped Matrix NNReal

namespace Papers.arxiv_2503_03525

open Matrix

/-! ### 1. Fiedler's nonsingular M-matrix characterization and diagonal scaling -/

section ZMatrixDiagonalScaling

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R] [PartialOrder R]
  [IsOrderedRing R]

/-- Left multiplication by a nonnegative diagonal matrix preserves `Matrix.IsZMatrix`. -/
theorem isZMatrix_diagonal_mul_of_nonneg {A : Matrix ι ι R} (hA : A.IsZMatrix) {d : ι → R}
    (hd : ∀ i, 0 ≤ d i) : (diagonal d * A).IsZMatrix := by
  rw [isZMatrix_iff]
  intro i j hij
  rw [Matrix.diagonal_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (hd i) (hA.offDiag_nonpos hij)

/-- Right multiplication by a nonnegative diagonal matrix preserves `Matrix.IsZMatrix`. -/
theorem isZMatrix_mul_diagonal_of_nonneg {A : Matrix ι ι R} (hA : A.IsZMatrix) {d : ι → R}
    (hd : ∀ i, 0 ≤ d i) : (A * diagonal d).IsZMatrix := by
  rw [isZMatrix_iff]
  intro i j hij
  rw [Matrix.mul_diagonal]
  exact mul_nonpos_of_nonpos_of_nonneg (hA.offDiag_nonpos hij) (hd j)

end ZMatrixDiagonalScaling

section FiedlerTFAE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fiedler's nonsingular M-matrix characterization: for a real Z-matrix `A : Matrix ι ι ℝ`,
the following six conditions are equivalent:
1. `A.IsNonsingularMMatrix`;
2. `A.IsPMatrix`;
3. `IsUnit A ∧ A⁻¹.IsEntrywiseNonneg`;
4. `A.det ≠ 0 ∧ A⁻¹.IsEntrywiseNonneg`;
5. `∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (A *ᵥ x) i`;
6. `∀ x : ι → ℝ, (∀ i, 0 ≤ (A *ᵥ x) i) → ∀ i, 0 ≤ x i`. -/
theorem isNonsingularMMatrix_tfae {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    List.TFAE
      [ A.IsNonsingularMMatrix,
        A.IsPMatrix,
        IsUnit A ∧ A⁻¹.IsEntrywiseNonneg,
        A.det ≠ 0 ∧ A⁻¹.IsEntrywiseNonneg,
        ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (A *ᵥ x) i,
        ∀ x : ι → ℝ, (∀ i, 0 ≤ (A *ᵥ x) i) → ∀ i, 0 ≤ x i ] := by
  let γ : ℝ := 1 + ∑ i : ι, max (A i i) 0
  have hγ : 0 < γ := by
    have hsum : 0 ≤ ∑ i : ι, max (A i i) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    linarith
  have hγ_gt : ∀ i : ι, A i i < γ := fun i ↦ by
    have hle : A i i ≤ ∑ j : ι, max (A j j) 0 :=
      (le_max_left (A i i) 0).trans <|
        Finset.single_le_sum (fun j _ ↦ le_max_right (A j j) 0) (Finset.mem_univ i)
    linarith
  let L : Matrix ι ι ℝ := γ • (1 : Matrix ι ι ℝ) - A
  have hL : L.IsEntrywiseNonneg := by
    rw [isEntrywiseNonneg_iff]
    intro i j
    change 0 ≤ γ * (1 : Matrix ι ι ℝ) i j - A i j
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, mul_one]; exact (sub_pos.mpr (hγ_gt i)).le
    · rw [Matrix.one_apply_ne hij, mul_zero, zero_sub, neg_nonneg]; exact hZ.offDiag_nonpos hij
  have hAL : γ • (1 : Matrix ι ι ℝ) - L = A := by simp [L]
  have hSG := tfae_perronRoot_lt hL hγ
  tfae_have 1 ↔ 2 :=
    ⟨IsNonsingularMMatrix.isPMatrix, fun hP ↦
      isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ, hP⟩⟩
  tfae_have 1 ↔ 3 := by
    have h23 : (γ • (1 : Matrix ι ι ℝ) - L).IsNonsingularMMatrix ↔
        IsUnit (γ • (1 : Matrix ι ι ℝ) - L) ∧
          (γ • (1 : Matrix ι ι ℝ) - L)⁻¹.IsEntrywiseNonneg := hSG.out 2 3
    rwa [hAL] at h23
  tfae_have 3 ↔ 4 := by
    rw [A.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  tfae_have 1 ↔ 5 := by
    have h24 : (γ • (1 : Matrix ι ι ℝ) - L).IsNonsingularMMatrix ↔
        ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ i, (L *ᵥ w) i < γ * w i := hSG.out 2 4
    rw [hAL] at h24
    refine h24.trans (exists_congr fun x ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_)
    have hLx : (L *ᵥ x) i = γ * x i - (A *ᵥ x) i := by
      simp [L, sub_mulVec, smul_mulVec, one_mulVec]
    rw [hLx]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  tfae_have 3 → 6 := by
    rintro ⟨hu, hinv⟩ x hx i
    have hmul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hu)
    have hxeq : x = A⁻¹ *ᵥ (A *ᵥ x) := by rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    rw [hxeq]
    exact hinv.mulVec_nonneg hx i
  tfae_have 6 → 3 := by
    intro hmono
    have hinj : Function.Injective A.mulVec := fun u v huv ↦ by
      ext i
      have h1 : 0 ≤ (u - v) i := hmono (u - v) (fun j ↦ by simp [mulVec_sub, huv]) i
      have h2 : 0 ≤ (v - u) i := hmono (v - u) (fun j ↦ by simp [mulVec_sub, huv]) i
      simp only [Pi.sub_apply] at h1 h2
      linarith
    have hu : IsUnit A := mulVec_injective_iff_isUnit.mp hinj
    have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hu)
    refine ⟨hu, (isEntrywiseNonneg_iff_forall_mulVec_nonneg A⁻¹).mpr fun y hy i ↦ ?_⟩
    exact hmono (A⁻¹ *ᵥ y)
      (fun j ↦ by rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]; exact hy j) i
  tfae_finish

/-- A real Z-matrix `A` is a nonsingular M-matrix iff `A` is a unit with entrywise nonnegative
inverse. -/
theorem isNonsingularMMatrix_iff_isUnit_and_inv_isEntrywiseNonneg {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) :
    A.IsNonsingularMMatrix ↔ IsUnit A ∧ A⁻¹.IsEntrywiseNonneg :=
  (isNonsingularMMatrix_tfae hZ).out 1 3

/-- A real Z-matrix `A` is a nonsingular M-matrix iff `A.det ≠ 0` and `A⁻¹` is entrywise
nonnegative. -/
theorem isNonsingularMMatrix_iff_det_ne_zero_and_inv_isEntrywiseNonneg {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) :
    A.IsNonsingularMMatrix ↔ A.det ≠ 0 ∧ A⁻¹.IsEntrywiseNonneg :=
  (isNonsingularMMatrix_tfae hZ).out 1 4

/-- A real Z-matrix `A` is a nonsingular M-matrix iff there exists a strictly positive vector `x`
with `A *ᵥ x` strictly positive in every coordinate. -/
theorem isNonsingularMMatrix_iff_exists_pos_mulVec_pos {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    A.IsNonsingularMMatrix ↔ ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (A *ᵥ x) i :=
  (isNonsingularMMatrix_tfae hZ).out 1 5

/-- A real Z-matrix `A` is a nonsingular M-matrix iff `A` is inverse-monotone (`0 ≤ A *ᵥ x`
coordinatewise implies `0 ≤ x` coordinatewise). -/
theorem isNonsingularMMatrix_iff_nonneg_of_mulVec_nonneg {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    A.IsNonsingularMMatrix ↔ ∀ x : ι → ℝ, (∀ i, 0 ≤ (A *ᵥ x) i) → ∀ i, 0 ≤ x i :=
  (isNonsingularMMatrix_tfae hZ).out 1 6

/-- A real Z-matrix admitting a strictly positive vector `x` with `A *ᵥ x > 0` coordinatewise is a
nonsingular M-matrix. -/
theorem isNonsingularMMatrix_of_isZMatrix_of_exists_pos_mulVec_pos {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hpos : ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (A *ᵥ x) i) :
    A.IsNonsingularMMatrix :=
  (isNonsingularMMatrix_iff_exists_pos_mulVec_pos hZ).mpr hpos

/-- Left multiplication by a strictly positive diagonal matrix preserves nonsingular M-matrices. -/
theorem isNonsingularMMatrix_diagonal_mul_of_pos {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    (diagonal d * A).IsNonsingularMMatrix :=
  isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨isZMatrix_diagonal_mul_of_nonneg hA.isZMatrix fun i ↦ (hd i).le, hA.isPMatrix.diagonal_mul hd⟩

/-- Right multiplication by a strictly positive diagonal matrix preserves nonsingular M-matrices. -/
theorem isNonsingularMMatrix_mul_diagonal_of_pos {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    (A * diagonal d).IsNonsingularMMatrix :=
  isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨isZMatrix_mul_diagonal_of_nonneg hA.isZMatrix fun i ↦ (hd i).le, hA.isPMatrix.mul_diagonal hd⟩

/-- Left multiplication by a strictly positive diagonal matrix preserves and reflects nonsingular
M-matrices. -/
theorem isNonsingularMMatrix_diagonal_mul_iff_of_pos {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) : (diagonal d * A).IsNonsingularMMatrix ↔ A.IsNonsingularMMatrix := by
  refine ⟨fun h ↦ ?_, fun h ↦ isNonsingularMMatrix_diagonal_mul_of_pos h hd⟩
  have hinv := isNonsingularMMatrix_diagonal_mul_of_pos h (d := fun i ↦ (d i)⁻¹) fun i ↦
    inv_pos.mpr (hd i)
  have hmul : diagonal (fun i ↦ (d i)⁻¹) * (diagonal d * A) = A := by
    rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
    have hone : (fun i ↦ (d i)⁻¹ * d i) = fun _ ↦ 1 := funext fun i ↦ inv_mul_cancel₀ (hd i).ne'
    rw [hone, diagonal_one, Matrix.one_mul]
  rwa [hmul] at hinv

/-- Right multiplication by a strictly positive diagonal matrix preserves and reflects nonsingular
M-matrices. -/
theorem isNonsingularMMatrix_mul_diagonal_iff_of_pos {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) : (A * diagonal d).IsNonsingularMMatrix ↔ A.IsNonsingularMMatrix := by
  refine ⟨fun h ↦ ?_, fun h ↦ isNonsingularMMatrix_mul_diagonal_of_pos h hd⟩
  have hinv := isNonsingularMMatrix_mul_diagonal_of_pos h (d := fun i ↦ (d i)⁻¹) fun i ↦
    inv_pos.mpr (hd i)
  have hmul : A * diagonal d * diagonal (fun i ↦ (d i)⁻¹) = A := by
    rw [Matrix.mul_assoc, diagonal_mul_diagonal]
    have hone : (fun i ↦ d i * (d i)⁻¹) = fun _ ↦ 1 := funext fun i ↦ mul_inv_cancel₀ (hd i).ne'
    rw [hone, diagonal_one, Matrix.mul_one]
  rwa [hmul] at hinv

end FiedlerTFAE

/-! ### 2. Bridge between symmetric nonsingular M-matrices and Stieltjes matrices -/

section StieltjesBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every symmetric real nonsingular M-matrix of arbitrary finite size is positive definite. -/
theorem posDef_of_isNonsingularMMatrix_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix)
    (hsym : A.IsSymm) : A.PosDef := by
  by_contra hnot
  obtain ⟨δ, hδ0, hδne, hAδ⟩ :=
    exists_nonneg_mulVec_nonpos_of_not_posDef hsym (fun _ _ hij ↦ hA.isZMatrix.offDiag_nonpos hij)
      hnot
  have hneg : ∀ i, 0 ≤ (-δ) i :=
    hA.nonneg_of_mulVec_nonneg fun i ↦ by
      rw [mulVec_neg, Pi.neg_apply, neg_nonneg]
      exact hAδ i
  exact hδne (funext fun i ↦ le_antisymm (neg_nonneg.mp (hneg i)) (hδ0 i))

/-- Every symmetric real nonsingular M-matrix is a Stieltjes matrix. -/
theorem isStieltjes_of_isNonsingularMMatrix_of_isSymm {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) (hsym : A.IsSymm) : A.IsStieltjes :=
  isStieltjes_iff_posDef.mpr ⟨hA.isZMatrix, posDef_of_isNonsingularMMatrix_of_isSymm hA hsym⟩

/-- A symmetric real Z-matrix is a nonsingular M-matrix if and only if it is positive definite. -/
theorem isNonsingularMMatrix_iff_posDef_of_isZMatrix_of_isSymm {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hsym : A.IsSymm) : A.IsNonsingularMMatrix ↔ A.PosDef :=
  ⟨fun hA ↦ posDef_of_isNonsingularMMatrix_of_isSymm hA hsym,
    fun hP ↦ isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ, isPMatrix_of_posDef hP⟩⟩

/-- A symmetric real square matrix is a nonsingular M-matrix if and only if it is a Stieltjes
matrix. -/
theorem isNonsingularMMatrix_iff_isStieltjes_of_isSymm {A : Matrix ι ι ℝ} (hsym : A.IsSymm) :
    A.IsNonsingularMMatrix ↔ A.IsStieltjes :=
  ⟨fun hA ↦ isStieltjes_of_isNonsingularMMatrix_of_isSymm hA hsym, fun hS ↦
    (isNonsingularMMatrix_iff_posDef_of_isZMatrix_of_isSymm hS.isZMatrix hsym).mpr hS.posDef⟩

end StieltjesBridge

/-! ### 3. Weakly row diagonally dominant Z-matrices and resolvent `ℓ_∞` contraction -/

section ResolventBasic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a real Z-matrix `A` with nonnegative diagonal entries, weak row diagonal dominance is
equivalent to coordinatewise nonnegativity of `A *ᵥ 1`. -/
theorem isRowDiagDominant_iff_mulVec_one_nonneg_of_isZMatrix {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hdiag : ∀ i, 0 ≤ A i i) :
    A.IsRowDiagDominant ↔ ∀ i, 0 ≤ (A *ᵥ 1) i := by
  rw [isRowDiagDominant_iff_rowDomMargin_nonneg]
  refine forall_congr' fun i ↦ ?_
  have hrow : (A *ᵥ (1 : ι → ℝ)) i = A.rowDomMargin i := by
    have hsplit : (A *ᵥ (1 : ι → ℝ)) i = A i i + ∑ j ∈ Finset.univ.erase i, A i j := by
      simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
      exact (Finset.add_sum_erase Finset.univ (fun j ↦ A i j) (Finset.mem_univ i)).symm
    have hoff : A.offDiagRowSum i = -∑ j ∈ Finset.univ.erase i, A i j := by
      rw [offDiagRowSum_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [Real.norm_eq_abs, abs_of_nonpos (hZ.offDiag_nonpos hij)]
    rw [rowDomMargin_def, Real.norm_of_nonneg (hdiag i), hoff, hsplit, sub_neg_eq_add]
  rw [hrow]

/-- For a weakly row diagonally dominant real Z-matrix `A` with nonnegative diagonal entries and any
`δ ≥ 0`, `1 + δ • A` is a nonsingular M-matrix. -/
theorem isNonsingularMMatrix_one_add_smul_of_isZMatrix_of_isRowDiagDominant {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hdom : A.IsRowDiagDominant) (hdiag : ∀ i, 0 ≤ A i i) {δ : ℝ}
    (hδ : 0 ≤ δ) : ((1 : Matrix ι ι ℝ) + δ • A).IsNonsingularMMatrix := by
  have h1Z : (1 : Matrix ι ι ℝ).IsZMatrix := diagonal_one (n := ι) (α := ℝ) ▸ isZMatrix_diagonal 1
  have hBZ : ((1 : Matrix ι ι ℝ) + δ • A).IsZMatrix := h1Z.add (hZ.smul_of_nonneg hδ)
  have hA1 : ∀ i, 0 ≤ (A *ᵥ 1) i :=
    (isRowDiagDominant_iff_mulVec_one_nonneg_of_isZMatrix hZ hdiag).mp hdom
  refine isNonsingularMMatrix_of_isZMatrix_of_exists_pos_mulVec_pos hBZ
    ⟨1, fun _ ↦ zero_lt_one, fun i ↦ ?_⟩
  rw [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
  linarith [mul_nonneg hδ (hA1 i)]

/-- For a weakly row diagonally dominant real Z-matrix `A` with nonnegative diagonal entries and any
`δ ≥ 0`, `1 + δ • A` is invertible as a matrix unit. -/
theorem isUnit_one_add_smul_of_isZMatrix_of_isRowDiagDominant {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hdom : A.IsRowDiagDominant) (hdiag : ∀ i, 0 ≤ A i i) {δ : ℝ}
    (hδ : 0 ≤ δ) : IsUnit ((1 : Matrix ι ι ℝ) + δ • A) :=
  (isNonsingularMMatrix_one_add_smul_of_isZMatrix_of_isRowDiagDominant hZ hdom hdiag hδ).isUnit

/-- For a weakly row diagonally dominant real Z-matrix `A` with nonnegative diagonal entries and any
`δ ≥ 0`, `(1 + δ • A).det` is strictly positive. -/
theorem det_one_add_smul_pos_of_isZMatrix_of_isRowDiagDominant {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hdom : A.IsRowDiagDominant) (hdiag : ∀ i, 0 ≤ A i i) {δ : ℝ}
    (hδ : 0 ≤ δ) : 0 < ((1 : Matrix ι ι ℝ) + δ • A).det :=
  (isNonsingularMMatrix_one_add_smul_of_isZMatrix_of_isRowDiagDominant hZ hdom hdiag hδ).det_pos

/-- For a weakly row diagonally dominant real Z-matrix `A` with nonnegative diagonal entries and any
`δ ≥ 0`, `(1 + δ • A).det` is nonzero. -/
theorem det_one_add_smul_ne_zero_of_isZMatrix_of_isRowDiagDominant {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hdom : A.IsRowDiagDominant) (hdiag : ∀ i, 0 ≤ A i i) {δ : ℝ}
    (hδ : 0 ≤ δ) : ((1 : Matrix ι ι ℝ) + δ • A).det ≠ 0 :=
  (det_one_add_smul_pos_of_isZMatrix_of_isRowDiagDominant hZ hdom hdiag hδ).ne'

/-- For a weakly row diagonally dominant real Z-matrix `A` with nonnegative diagonal entries and any
`δ ≥ 0`, `(1 + δ • A)⁻¹` is entrywise nonnegative. -/
theorem inv_one_add_smul_isEntrywiseNonneg_of_isZMatrix_of_isRowDiagDominant {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hdom : A.IsRowDiagDominant) (hdiag : ∀ i, 0 ≤ A i i) {δ : ℝ}
    (hδ : 0 ≤ δ) : ((1 : Matrix ι ι ℝ) + δ • A)⁻¹.IsEntrywiseNonneg := by
  have hns := isNonsingularMMatrix_one_add_smul_of_isZMatrix_of_isRowDiagDominant hZ hdom hdiag hδ
  exact isEntrywiseNonneg_iff.mpr hns.inv_nonneg

end ResolventBasic

section ResolventOperatorNorm

open scoped Matrix.Norms.Operator

/-- Under the `ℓ_∞` matrix operator norm, the norm of any entrywise nonnegative real matrix `B`
equals `‖B *ᵥ 1‖`. -/
theorem linfty_opNorm_eq_norm_mulVec_one_of_isEntrywiseNonneg {ι : Type*} [Fintype ι]
    {B : Matrix ι ι ℝ} (hB : B.IsEntrywiseNonneg) : ‖B‖ = ‖B *ᵥ (1 : ι → ℝ)‖ := by
  rw [linfty_opNorm_def, Pi.norm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ NNReal.eq ?_
  rw [NNReal.coe_sum, coe_nnNorm]
  have hsum_nn : 0 ≤ ∑ j : ι, B i j := Finset.sum_nonneg fun j _ ↦ hB.apply i j
  have hmv : (B *ᵥ (1 : ι → ℝ)) i = ∑ j : ι, B i j := by simp [mulVec, dotProduct]
  rw [hmv, Real.norm_of_nonneg hsum_nn]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [coe_nnNorm, Real.norm_of_nonneg (hB.apply i j)]

section DecidableIndex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `B` is a real Z-matrix satisfying `1 ≤ (B *ᵥ 1) i` for all `i`, then `‖B⁻¹‖ ≤ 1` in the
`ℓ_∞` matrix operator norm. -/
theorem linfty_opNorm_inv_le_one_of_isZMatrix_of_mulVec_one_ge_one {B : Matrix ι ι ℝ}
    (hZ : B.IsZMatrix) (h1 : ∀ i, 1 ≤ (B *ᵥ 1) i) : ‖B⁻¹‖ ≤ 1 := by
  have hB : B.IsNonsingularMMatrix :=
    isNonsingularMMatrix_of_isZMatrix_of_exists_pos_mulVec_pos hZ
      ⟨1, fun _ ↦ zero_lt_one, fun i ↦ zero_lt_one.trans_le (h1 i)⟩
  have hBinv : B⁻¹.IsEntrywiseNonneg := isEntrywiseNonneg_iff.mpr hB.inv_nonneg
  rw [linfty_opNorm_eq_norm_mulVec_one_of_isEntrywiseNonneg hBinv]
  set w : ι → ℝ := B⁻¹ *ᵥ (1 : ι → ℝ)
  have hw0 : ∀ i, 0 ≤ w i := hBinv.mulVec_nonneg (fun _ ↦ zero_le_one)
  have hmul : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (B.isUnit_iff_isUnit_det.mp hB.isUnit)
  have hw1 : ∀ i, w i ≤ 1 := by
    have hBw : ∀ i, (B *ᵥ w) i ≤ (B *ᵥ 1) i := fun i ↦ by
      rw [show B *ᵥ w = (1 : ι → ℝ) by rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]]
      exact h1 i
    exact fun i ↦ hB.le_of_mulVec_le hBw i
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i ↦ by rw [Real.norm_of_nonneg (hw0 i)]; exact hw1 i

/-- Resolvent `ℓ_∞` operator-norm contraction: for a weakly row diagonally dominant real Z-matrix
`A` with nonnegative diagonal entries and any `δ ≥ 0`, `‖(1 + δ • A)⁻¹‖ ≤ 1` in the `ℓ_∞` matrix
operator norm. -/
theorem linfty_opNorm_inv_one_add_smul_le_one_of_isZMatrix_of_isRowDiagDominant {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hdom : A.IsRowDiagDominant) (hdiag : ∀ i, 0 ≤ A i i) {δ : ℝ}
    (hδ : 0 ≤ δ) : ‖((1 : Matrix ι ι ℝ) + δ • A)⁻¹‖ ≤ 1 := by
  have h1Z : (1 : Matrix ι ι ℝ).IsZMatrix := diagonal_one (n := ι) (α := ℝ) ▸ isZMatrix_diagonal 1
  have hA1 : ∀ i, 0 ≤ (A *ᵥ 1) i :=
    (isRowDiagDominant_iff_mulVec_one_nonneg_of_isZMatrix hZ hdiag).mp hdom
  refine linfty_opNorm_inv_le_one_of_isZMatrix_of_mulVec_one_ge_one
    (h1Z.add (hZ.smul_of_nonneg hδ)) fun i ↦ ?_
  rw [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
  linarith [mul_nonneg hδ (hA1 i)]

/-- Resolvent vector `ℓ_∞` contraction: for a weakly row diagonally dominant real Z-matrix `A` with
nonnegative diagonal entries, any `δ ≥ 0`, and any `v : ι → ℝ`, `‖(1 + δ • A)⁻¹ *ᵥ v‖ ≤ ‖v‖` in the
supremum norm. -/
theorem norm_inv_one_add_smul_mulVec_le {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hdom : A.IsRowDiagDominant) (hdiag : ∀ i, 0 ≤ A i i) {δ : ℝ}
    (hδ : 0 ≤ δ) (v : ι → ℝ) : ‖((1 : Matrix ι ι ℝ) + δ • A)⁻¹ *ᵥ v‖ ≤ ‖v‖ := by
  calc ‖((1 : Matrix ι ι ℝ) + δ • A)⁻¹ *ᵥ v‖
      ≤ ‖((1 : Matrix ι ι ℝ) + δ • A)⁻¹‖ * ‖v‖ := linfty_opNorm_mulVec _ v
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right
        (linfty_opNorm_inv_one_add_smul_le_one_of_isZMatrix_of_isRowDiagDominant hZ hdom hdiag hδ)
        (norm_nonneg v)
    _ = ‖v‖ := one_mul _

end DecidableIndex

end ResolventOperatorNorm

/-! ### 4. Concrete `Fin 2` non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

open scoped Matrix.Norms.Operator

private lemma isZMatrix_finTwo_of_offDiag {M : Matrix (Fin 2) (Fin 2) ℝ} (h01 : M 0 1 ≤ 0)
    (h10 : M 1 0 ≤ 0) : M.IsZMatrix := by
  rw [isZMatrix_iff]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01
  · exact h10
  · exact absurd rfl hij

/-- Singular weakly diagonally dominant resolvent witness: `Matrix.of ![![1, -1], ![-1, 1]]` is a
singular, weakly (but not strictly) row diagonally dominant symmetric Z-matrix with nonnegative
diagonal whose resolvent `(1 + δ • A)⁻¹` is Stieltjes and attains `‖(1 + δ • A)⁻¹‖ = 1` in the
`ℓ_∞` operator norm for every `δ ≥ 0`. -/
theorem exists_singular_isRowDiagDominant_resolvent_opNorm_eq_one_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsZMatrix ∧ A.IsSymm ∧ (∀ i, 0 ≤ A i i) ∧ A.IsRowDiagDominant ∧
        ¬ A.IsStrictlyRowDiagDominant ∧ A.det = 0 ∧
        ∀ δ : ℝ, 0 ≤ δ →
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) + δ • A).IsStieltjes ∧
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) + δ • A).IsNonsingularMMatrix ∧
          ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) + δ • A)⁻¹‖ = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![-1, 1]]
  have hZ : A.IsZMatrix := isZMatrix_finTwo_of_offDiag (by norm_num [A]) (by norm_num [A])
  have hsym : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdiag : ∀ i : Fin 2, 0 ≤ A i i := fun i ↦ by fin_cases i <;> norm_num [A]
  have hA1 : A *ᵥ (1 : Fin 2 → ℝ) = 0 := by
    ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hdom : A.IsRowDiagDominant :=
    (isRowDiagDominant_iff_mulVec_one_nonneg_of_isZMatrix hZ hdiag).mpr fun i ↦ by simp [hA1]
  have hnot_strict : ¬ A.IsStrictlyRowDiagDominant := by
    rw [isStrictlyRowDiagDominant_iff]
    intro h
    have h0 := h 0
    have hoff0 : A.offDiagRowSum 0 = 1 := by
      rw [offDiagRowSum_def]
      have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      rw [herase, Finset.sum_singleton]
      norm_num [A]
    rw [hoff0] at h0
    norm_num [A] at h0
  have hdet : A.det = 0 := by rw [det_fin_two]; norm_num [A]
  refine ⟨A, hZ, hsym, hdiag, hdom, hnot_strict, hdet, fun δ hδ ↦ ?_⟩
  let B : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ) + δ • A
  have hBns : B.IsNonsingularMMatrix :=
    isNonsingularMMatrix_one_add_smul_of_isZMatrix_of_isRowDiagDominant hZ hdom hdiag hδ
  have hBsym : B.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, A]
  have hB1 : B *ᵥ (1 : Fin 2 → ℝ) = 1 := by
    simp [B, add_mulVec, one_mulVec, smul_mulVec, hA1]
  have hinv1 : B⁻¹ *ᵥ (1 : Fin 2 → ℝ) = 1 := by
    have hmul : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (B.isUnit_iff_isUnit_det.mp hBns.isUnit)
    calc B⁻¹ *ᵥ (1 : Fin 2 → ℝ) = B⁻¹ *ᵥ (B *ᵥ (1 : Fin 2 → ℝ)) := by rw [hB1]
      _ = (B⁻¹ * B) *ᵥ (1 : Fin 2 → ℝ) := Matrix.mulVec_mulVec (1 : Fin 2 → ℝ) B⁻¹ B
      _ = 1 := by rw [hmul, Matrix.one_mulVec]
  have hnorm : ‖B⁻¹‖ = 1 := by
    rw [linfty_opNorm_eq_norm_mulVec_one_of_isEntrywiseNonneg
      (isEntrywiseNonneg_iff.mpr hBns.inv_nonneg), hinv1, norm_one]
  exact ⟨isStieltjes_of_isNonsingularMMatrix_of_isSymm hBns hBsym, hBns, hnorm⟩

/-- Hypothesis-sharpness witness for `0 ≤ A i i`: `A = -1` on `Fin 2` is a weakly row diagonally
dominant Z-matrix violating `0 ≤ A i i`, and at `δ = 1 ≥ 0` the matrix `1 + δ • A` is singular and
neither a unit nor a nonsingular M-matrix. -/
theorem exists_isZMatrix_isRowDiagDominant_not_isUnit_one_add_smul_finTwo :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ),
      A.IsZMatrix ∧ A.IsRowDiagDominant ∧ ¬ (∀ i, 0 ≤ A i i) ∧ 0 ≤ δ ∧
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) + δ • A).det = 0 ∧
        ¬ IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) + δ • A) ∧
        ¬ ((1 : Matrix (Fin 2) (Fin 2) ℝ) + δ • A).IsNonsingularMMatrix := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hZ : A.IsZMatrix :=
    isZMatrix_finTwo_of_offDiag (by simp [A]) (by simp [A])
  have hdom : A.IsRowDiagDominant := by
    have hdiag_eq : A = diagonal (fun _ : Fin 2 ↦ (-1 : ℝ)) := by
      ext i j; by_cases hij : i = j <;> simp [A, hij]
    rw [hdiag_eq]
    exact isRowDiagDominant_diagonal _
  have hnot_diag : ¬ ∀ i : Fin 2, 0 ≤ A i i := fun h ↦ by
    have h0 := h 0
    norm_num [A] at h0
  have hsum : (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 : ℝ) • A = 0 := by simp [A]
  refine ⟨A, 1, hZ, hdom, hnot_diag, zero_le_one, ?_, ?_, ?_⟩
  · rw [hsum, det_zero]
  · rw [hsum]
    intro hu
    have hd : IsUnit (0 : Matrix (Fin 2) (Fin 2) ℝ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hu
    rw [det_zero] at hd
    exact not_isUnit_zero hd
  · rw [hsum]
    exact fun hns ↦ hns.det_ne_zero det_zero

end Witnesses

end Papers.arxiv_2503_03525
