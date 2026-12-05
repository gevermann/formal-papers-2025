module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Updike, Nicholas Bohlsen, Hong Qin,
   Nathaniel Fisch, "On Minimizing Phase Space Energies", arXiv:2503.07965 (v1),
   https://arxiv.org/abs/2503.07965v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SymplecticEigenvalues
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2503_07965.Basic

import PaperLib.Analysis.Convex.Majorization
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Williamson Normal Form, Descending Symplectic Spectrum, and `SO(2)ⁿ` Symmetries

This module formalizes the symplectic linear-algebra setup of Section 2.2 of Updike, Bohlsen, Qin,
and Fisch (`arXiv:2503.07965v1`, *On Minimizing Phase Space Energies*), bridging the nonincreasing
symplectic eigenvalue convention `λ₁ᴹ ≥ ⋯ ≥ λₙᴹ > 0` to `PaperLib`'s Williamson normal form.

## Main declarations

* `Papers.arxiv_2503_07965.symplecticRevPerm`: canonical-pair order-reversal matrix relabeling
  `xᵢ ↦ x_{n+1-i}` and `pᵢ ↦ p_{n+1-i}`, together with `symplecticRevPerm_mem_symplecticGroup`.
* `Papers.arxiv_2503_07965.symplecticEigenvaluesDesc` and
  `Papers.arxiv_2503_07965.williamsonMatrixDesc`: nonincreasing symplectic eigenvalues
  `λ₁ᴹ ≥ ⋯ ≥ λₙᴹ > 0` and symplectic diagonalizer satisfying
  `(williamsonMatrixDesc hM)ᵀ * M * williamsonMatrixDesc hM =
    Matrix.williamsonDiag (symplecticEigenvaluesDesc hM)`.
* `Papers.arxiv_2503_07965.charpoly_symplecticJ_mul` and
  `Papers.arxiv_2503_07965.exists_symplecticEigenvaluesDesc_eq_iff_mem_spectrum_symplecticJ_mul`:
  characterization of symplectic eigenvalues of `M` via the purely imaginary eigenvalues `± i λ` of
  `J M`.
* `Papers.arxiv_2503_07965.trace_williamson_congruence` and
  `Papers.arxiv_2503_07965.iInf_trace_eq_iInf_williamsonDiag`: symplectic congruence reduction of
  `tr(V A H Aᵀ)` to Williamson diagonal matrices.
* `Papers.arxiv_2503_07965.iInf_trace_symplecticGroup_le`: upper bound on
  `inf_{A ∈ Sp(2n)} tr(V A H Aᵀ)` attained at `symplecticRevPerm n`.
* `Papers.arxiv_2503_07965.symplecticRotation` and
  `Papers.arxiv_2503_07965.trace_symplecticRotation_mul_williamsonDiag`: `SO(2)ⁿ` torus of
  symplectic phase-plane rotations leaving the Williamson trace objective invariant.

## Source correspondence

* Section 2.2 (`2nd_draft.tex`, lines 146–150): `symplecticEigenvaluesDesc`,
  `williamsonMatrixDesc`, `transpose_williamsonMatrixDesc_mul_mul`,
  `charpoly_symplecticJ_mul`, and
  `exists_symplecticEigenvaluesDesc_eq_iff_mem_spectrum_symplecticJ_mul`.
* Section 2.2 (`2nd_draft.tex`, lines 150–153, Eq. `\ref{eqn10}`):
  `trace_williamson_congruence` and `iInf_trace_eq_iInf_williamsonDiag`.
* Section 2.2 (`2nd_draft.tex`, lines 155–158, Eq. `\ref{optimal}`):
  `symplecticRevPerm`, `trace_symplecticRevPerm_williamsonDiag`, and
  `iInf_trace_symplecticGroup_le`.
* Section 2.2 (`2nd_draft.tex`, lines 163–166): `symplecticRotation`,
  `symplecticRotation_mem_symplecticGroup`, `symplecticRotation_mem_specialOrthogonalGroup`, and
  `trace_symplecticRotation_mul_williamsonDiag`.

## Formalization Notes

None.
-/

public section

open Matrix Polynomial
open scoped BigOperators

namespace Papers.arxiv_2503_07965

/-! ### 1. Canonical Pair Order-Reversal Matrix -/

/-- The `2n × 2n` block permutation matrix relabeling canonical pairs by `xᵢ ↦ x_{n+1-i}` and
`pᵢ ↦ p_{n+1-i}` (`Sum.inl i ↦ Sum.inl i.rev`, `Sum.inr i ↦ Sum.inr i.rev`). -/
def symplecticRevPerm (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix Fin.revPerm id) 0 0
    ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix Fin.revPerm id)

lemma symplecticRevPerm_def (n : ℕ) :
    symplecticRevPerm n =
      Matrix.fromBlocks ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix Fin.revPerm id) 0 0
        ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix Fin.revPerm id) := by rfl

private lemma revPermBlock_transpose (n : ℕ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix Fin.revPerm id)ᵀ =
      (1 : Matrix (Fin n) (Fin n) ℝ).submatrix Fin.revPerm id := by
  ext i j
  simp only [transpose_apply, submatrix_apply, id_eq, Matrix.one_apply, Fin.revPerm_apply]
  by_cases h : j.rev = i
  · subst h; simp
  · have h' : i.rev ≠ j := fun h2 ↦ h (by rw [← h2, Fin.rev_rev])
    simp [h, h']

private lemma revPermBlock_mul_self (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℝ).submatrix Fin.revPerm id *
      (1 : Matrix (Fin n) (Fin n) ℝ).submatrix Fin.revPerm id = 1 := by
  ext i j
  simp only [Matrix.mul_apply, submatrix_apply, id_eq, Matrix.one_apply, Fin.revPerm_apply]
  rw [Finset.sum_eq_single i.rev]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · intro k _ hk
    simp [hk.symm]
  · simp

/-- The canonical-pair reversal matrix is symmetric
(`(symplecticRevPerm n)ᵀ = symplecticRevPerm n`). -/
@[simp]
theorem transpose_symplecticRevPerm (n : ℕ) :
    (symplecticRevPerm n)ᵀ = symplecticRevPerm n := by
  rw [symplecticRevPerm_def, fromBlocks_transpose, transpose_zero, revPermBlock_transpose]

/-- The canonical-pair reversal matrix is an involution
(`symplecticRevPerm n * symplecticRevPerm n = 1`). -/
@[simp]
theorem symplecticRevPerm_mul_self (n : ℕ) :
    symplecticRevPerm n * symplecticRevPerm n = 1 := by
  rw [symplecticRevPerm_def, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, revPermBlock_mul_self,
    fromBlocks_one]

@[simp]
lemma symplecticRevPerm_mulVec_inl {n : ℕ} (z : PhaseSpace n) (i : Fin n) :
    (symplecticRevPerm n *ᵥ z) (Sum.inl i) = z (Sum.inl i.rev) := by
  simp only [symplecticRevPerm_def, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    submatrix_apply, id_eq, Matrix.one_apply, Fin.revPerm_apply]
  rw [Finset.sum_eq_single i.rev]
  · simp
  · intro k _ hk
    simp [hk.symm]
  · simp

@[simp]
lemma symplecticRevPerm_mulVec_inr {n : ℕ} (z : PhaseSpace n) (i : Fin n) :
    (symplecticRevPerm n *ᵥ z) (Sum.inr i) = z (Sum.inr i.rev) := by
  simp only [symplecticRevPerm_def, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
    submatrix_apply, id_eq, Matrix.one_apply, Fin.revPerm_apply]
  rw [Finset.sum_eq_single i.rev]
  · simp
  · intro k _ hk
    simp [hk.symm]
  · simp

/-- The canonical-pair reversal matrix is orthogonal (`O(2n)`). -/
theorem symplecticRevPerm_mem_orthogonalGroup (n : ℕ) :
    symplecticRevPerm n ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff, transpose_symplecticRevPerm, symplecticRevPerm_mul_self]

/-- The canonical-pair reversal matrix is symplectic (`Sp(2n)`). -/
theorem symplecticRevPerm_mem_symplecticGroup (n : ℕ) :
    symplecticRevPerm n ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul, transpose_symplecticRevPerm,
    symplecticRevPerm_def, symplecticJ_def, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    add_zero, zero_add, neg_zero, revPermBlock_mul_self]

/-- Conjugating `Matrix.williamsonDiag d` by `symplecticRevPerm n` reverses the diagonal entries
`i ↦ d i.rev`. -/
theorem transpose_symplecticRevPerm_mul_williamsonDiag_mul {n : ℕ} (d : Fin n → ℝ) :
    (symplecticRevPerm n)ᵀ * Matrix.williamsonDiag d * symplecticRevPerm n =
      Matrix.williamsonDiag (fun i ↦ d i.rev) := by
  have hblk :
      (1 : Matrix (Fin n) (Fin n) ℝ).submatrix Fin.revPerm id * Matrix.diagonal d *
        (1 : Matrix (Fin n) (Fin n) ℝ).submatrix Fin.revPerm id =
        Matrix.diagonal (fun i ↦ d i.rev) := by
    ext i j
    simp only [Matrix.mul_apply, submatrix_apply, id_eq, Matrix.one_apply, diagonal_apply,
      Fin.revPerm_apply]
    rw [Finset.sum_eq_single j.rev]
    · rw [Finset.sum_eq_single i.rev]
      · by_cases hij : i = j
        · subst hij; simp
        · have hne : i.rev ≠ j.rev := Fin.rev_inj.not.mpr hij
          simp [hij, hne]
      · intro k _ hk
        simp [hk.symm]
      · simp
    · intro l _ hl
      have hne : l.rev ≠ j := fun h ↦ hl (by rw [← h, Fin.rev_rev])
      simp [hne]
    · simp
  rw [transpose_symplecticRevPerm, symplecticRevPerm_def, williamsonDiag_def,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hblk, williamsonDiag_def]

/-! ### 2. Descending Symplectic Eigenvalues Bridge -/

/-- Symplectic eigenvalues of a `2n × 2n` real symmetric positive-definite matrix `M` indexed in
nonincreasing order `d₀ ≥ d₁ ≥ ⋯ ≥ d_{n-1} > 0`. -/
noncomputable def symplecticEigenvaluesDesc {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) : Fin n → ℝ :=
  fun i ↦ hM.symplecticEigenvalues i.rev

lemma symplecticEigenvaluesDesc_def {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) :
    symplecticEigenvaluesDesc hM = fun i ↦ hM.symplecticEigenvalues i.rev := by rfl

@[simp]
lemma symplecticEigenvaluesDesc_apply {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) (i : Fin n) :
    symplecticEigenvaluesDesc hM i = hM.symplecticEigenvalues i.rev := by rfl

/-- `symplecticEigenvaluesDesc hM` coincides with `TauCeti.decSort hM.symplecticEigenvalues`. -/
theorem symplecticEigenvaluesDesc_eq_decSort {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) :
    symplecticEigenvaluesDesc hM = TauCeti.decSort hM.symplecticEigenvalues := by
  rw [TauCeti.decSort_def, TauCeti.incSort_eq_self_of_monotone hM.symplecticEigenvalues_mono]
  rfl

/-- Reversing `symplecticEigenvaluesDesc hM` recovers the nondecreasing
`hM.symplecticEigenvalues`. -/
theorem symplecticEigenvalues_eq_rev_symplecticEigenvaluesDesc {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) (i : Fin n) :
    hM.symplecticEigenvalues i = symplecticEigenvaluesDesc hM i.rev := by
  simp

/-- Every symplectic eigenvalue in `symplecticEigenvaluesDesc hM` is strictly positive. -/
theorem symplecticEigenvaluesDesc_pos {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) (i : Fin n) :
    0 < symplecticEigenvaluesDesc hM i :=
  hM.symplecticEigenvalues_pos i.rev

/-- Every symplectic eigenvalue in `symplecticEigenvaluesDesc hM` is nonnegative. -/
theorem symplecticEigenvaluesDesc_nonneg {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) (i : Fin n) :
    0 ≤ symplecticEigenvaluesDesc hM i :=
  (symplecticEigenvaluesDesc_pos hM i).le

/-- Every symplectic eigenvalue in `symplecticEigenvaluesDesc hM` is nonzero. -/
theorem symplecticEigenvaluesDesc_ne_zero {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) (i : Fin n) :
    symplecticEigenvaluesDesc hM i ≠ 0 :=
  (symplecticEigenvaluesDesc_pos hM i).ne'

/-- `symplecticEigenvaluesDesc hM` is antitone (`λ₁ᴹ ≥ ⋯ ≥ λₙᴹ`). -/
theorem antitone_symplecticEigenvaluesDesc {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) :
    Antitone (symplecticEigenvaluesDesc hM) :=
  fun _ _ hij ↦ hM.symplecticEigenvalues_mono (Fin.rev_le_rev.mpr hij)

/-- Symplectic Williamson diagonalizer of `M` ordering the diagonal blocks in nonincreasing order
`symplecticEigenvaluesDesc hM`. -/
noncomputable def williamsonMatrixDesc {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  hM.williamsonMatrix * symplecticRevPerm n

lemma williamsonMatrixDesc_def {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) :
    williamsonMatrixDesc hM = hM.williamsonMatrix * symplecticRevPerm n := by rfl

/-- `williamsonMatrixDesc hM` lies in `Matrix.symplecticGroup (Fin n) ℝ`. -/
theorem williamsonMatrixDesc_mem_symplecticGroup {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) :
    williamsonMatrixDesc hM ∈ Matrix.symplecticGroup (Fin n) ℝ :=
  (Matrix.symplecticGroup (Fin n) ℝ).mul_mem hM.williamsonMatrix_mem_symplecticGroup
    (symplecticRevPerm_mem_symplecticGroup n)

/-- Williamson normal form in nonincreasing order:
`(williamsonMatrixDesc hM)ᵀ * M * williamsonMatrixDesc hM =
  Matrix.williamsonDiag (symplecticEigenvaluesDesc hM)`. -/
theorem transpose_williamsonMatrixDesc_mul_mul {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) :
    (williamsonMatrixDesc hM)ᵀ * M * williamsonMatrixDesc hM =
      Matrix.williamsonDiag (symplecticEigenvaluesDesc hM) := by
  rw [williamsonMatrixDesc_def, transpose_mul]
  calc (symplecticRevPerm n)ᵀ * hM.williamsonMatrixᵀ * M *
        (hM.williamsonMatrix * symplecticRevPerm n)
      = (symplecticRevPerm n)ᵀ * (hM.williamsonMatrixᵀ * M * hM.williamsonMatrix) *
          symplecticRevPerm n := by simp only [Matrix.mul_assoc]
    _ = (symplecticRevPerm n)ᵀ * Matrix.williamsonDiag hM.symplecticEigenvalues *
          symplecticRevPerm n := by rw [hM.transpose_williamsonMatrix_mul_mul]
    _ = Matrix.williamsonDiag (symplecticEigenvaluesDesc hM) := by
          rw [transpose_symplecticRevPerm_mul_williamsonDiag_mul]; rfl

/-- Uniqueness of nonincreasing Williamson diagonalization: any `S ∈ Sp(2n)` reducing `M` to
`Matrix.williamsonDiag d` with `d > 0` antitone forces `symplecticEigenvaluesDesc hM = d`. -/
theorem symplecticEigenvaluesDesc_eq_of_williamson {n : ℕ}
    {M S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {d : Fin n → ℝ}
    (hM : M.PosDef) (hS : S ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (hd : ∀ i, 0 < d i) (hanti : Antitone d)
    (heq : Sᵀ * M * S = Matrix.williamsonDiag d) :
    symplecticEigenvaluesDesc hM = d := by
  have hSR : S * symplecticRevPerm n ∈ Matrix.symplecticGroup (Fin n) ℝ :=
    (Matrix.symplecticGroup (Fin n) ℝ).mul_mem hS (symplecticRevPerm_mem_symplecticGroup n)
  have hmono : Monotone (fun i : Fin n ↦ d i.rev) :=
    fun _ _ hij ↦ hanti (Fin.rev_le_rev.mpr hij)
  have hconj : (S * symplecticRevPerm n)ᵀ * M * (S * symplecticRevPerm n) =
      Matrix.williamsonDiag (fun i ↦ d i.rev) := by
    calc (S * symplecticRevPerm n)ᵀ * M * (S * symplecticRevPerm n)
        = (symplecticRevPerm n)ᵀ * (Sᵀ * M * S) * symplecticRevPerm n := by
            simp only [transpose_mul, Matrix.mul_assoc]
      _ = Matrix.williamsonDiag (fun i ↦ d i.rev) := by
            rw [heq, transpose_symplecticRevPerm_mul_williamsonDiag_mul]
  have hasc := hM.symplecticEigenvalues_eq_of_williamson hSR (fun i ↦ hd i.rev) hmono hconj
  ext i
  have hi := congrFun hasc i.rev
  simpa using hi

/-- The determinant of a symmetric positive-definite matrix equals the product of squares of its
descending symplectic eigenvalues. -/
theorem det_eq_prod_symplecticEigenvaluesDesc_sq {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) :
    M.det = ∏ i : Fin n, symplecticEigenvaluesDesc hM i ^ 2 := by
  rw [hM.det_eq_prod_symplecticEigenvalues_sq]
  exact (Equiv.prod_comp Fin.revPerm (fun i : Fin n ↦ hM.symplecticEigenvalues i ^ 2)).symm

/-- Descending symplectic eigenvalues of `M⁻¹` are the reversed reciprocals of those of `M`. -/
theorem symplecticEigenvaluesDesc_inv {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) (hM_inv : M⁻¹.PosDef) :
    symplecticEigenvaluesDesc hM_inv = fun i ↦ (symplecticEigenvaluesDesc hM i.rev)⁻¹ := by
  ext i
  simp [hM.symplecticEigenvalues_inv hM_inv]

/-- Anti-sorted pairing identity between descending and ascending symplectic eigenvalues. -/
theorem sum_symplecticEigenvaluesDesc_mul_rev {n : ℕ}
    {H V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hH : H.PosDef) (hV : V.PosDef) :
    (∑ i : Fin n, symplecticEigenvaluesDesc hH i * symplecticEigenvaluesDesc hV i.rev) =
      ∑ i : Fin n, hH.symplecticEigenvalues i.rev * hV.symplecticEigenvalues i := by
  simp

/-- Symmetry of the anti-sorted symplectic eigenvalue pairing under swapping `H` and `V`. -/
theorem sum_symplecticEigenvaluesDesc_mul_rev_comm {n : ℕ}
    {H V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hH : H.PosDef) (hV : V.PosDef) :
    (∑ i : Fin n, symplecticEigenvaluesDesc hH i * symplecticEigenvaluesDesc hV i.rev) =
      ∑ i : Fin n, symplecticEigenvaluesDesc hV i * symplecticEigenvaluesDesc hH i.rev := by
  calc (∑ i : Fin n, symplecticEigenvaluesDesc hH i * symplecticEigenvaluesDesc hV i.rev)
      = ∑ i : Fin n, symplecticEigenvaluesDesc hH i.rev *
          symplecticEigenvaluesDesc hV i.rev.rev := by
          exact (Equiv.sum_comp Fin.revPerm
            (fun i : Fin n ↦ symplecticEigenvaluesDesc hH i *
              symplecticEigenvaluesDesc hV i.rev)).symm
    _ = ∑ i : Fin n, symplecticEigenvaluesDesc hV i * symplecticEigenvaluesDesc hH i.rev := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fin.rev_rev, mul_comm]

/-! ### 3. Purely Imaginary Spectrum of `J M` -/

private lemma charpoly_conj_of_mul_eq_one {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {P Pinv B : Matrix ι ι R} (hP : P * Pinv = 1) :
    (Pinv * B * P).charpoly = B.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hP, Matrix.one_mul]

private lemma map_ofReal_mul {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℝ) :
    (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℝ).map Complex.ofReal = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Characteristic polynomial of `J M` over `ℂ`: its `2n` roots are `± i λₖᴹ` where `λₖᴹ` are the
descending symplectic eigenvalues of `M`. -/
theorem charpoly_symplecticJ_mul {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) :
    ((Matrix.symplecticJ n * M).map Complex.ofReal).charpoly =
      ∏ k : Fin n, (X - C (Complex.I * (symplecticEigenvaluesDesc hM k : ℂ))) *
        (X + C (Complex.I * (symplecticEigenvaluesDesc hM k : ℂ))) := by
  set S := williamsonMatrixDesc hM
  set d := symplecticEigenvaluesDesc hM
  have hS : S ∈ Matrix.symplecticGroup (Fin n) ℝ := williamsonMatrixDesc_mem_symplecticGroup hM
  have huS : IsUnit S.det := by simp [SymplecticGroup.det_eq_one hS]
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S huS
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S huS
  have hSinvJ : S⁻¹ * Matrix.symplecticJ n = Matrix.symplecticJ n * Sᵀ := by
    have hSJSt : S * Matrix.symplecticJ n * Sᵀ = Matrix.symplecticJ n :=
      mem_symplecticGroup_iff_mul_symplecticJ_mul_transpose.mp hS
    calc S⁻¹ * Matrix.symplecticJ n
        = S⁻¹ * (S * Matrix.symplecticJ n * Sᵀ) := by rw [hSJSt]
      _ = (S⁻¹ * S) * Matrix.symplecticJ n * Sᵀ := by simp only [Matrix.mul_assoc]
      _ = Matrix.symplecticJ n * Sᵀ := by rw [hSinvS, Matrix.one_mul]
  have hreal_sim : S⁻¹ * (Matrix.symplecticJ n * M) * S =
      Matrix.fromBlocks 0 (Matrix.diagonal d) (-Matrix.diagonal d) 0 := by
    calc S⁻¹ * (Matrix.symplecticJ n * M) * S
        = (S⁻¹ * Matrix.symplecticJ n) * M * S := by simp only [Matrix.mul_assoc]
      _ = Matrix.symplecticJ n * (Sᵀ * M * S) := by rw [hSinvJ]; simp only [Matrix.mul_assoc]
      _ = Matrix.symplecticJ n * Matrix.williamsonDiag d := by
            rw [transpose_williamsonMatrixDesc_mul_mul]
      _ = Matrix.fromBlocks 0 (Matrix.diagonal d) (-Matrix.diagonal d) 0 := by
            rw [symplecticJ_def, williamsonDiag_def, fromBlocks_multiply]
            simp [diagonal_neg]
  set Dc : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun k ↦ (d k : ℂ))
  set B₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 0 Dc (-Dc) 0
  have hSc_mul : S.map Complex.ofReal * S⁻¹.map Complex.ofReal = 1 := by
    rw [← map_ofReal_mul, hSS, map_ofReal_one]
  have hchar₁ : ((Matrix.symplecticJ n * M).map Complex.ofReal).charpoly = B₀.charpoly := by
    rw [← charpoly_conj_of_mul_eq_one hSc_mul]
    congr 1
    have hmap : S⁻¹.map Complex.ofReal * (Matrix.symplecticJ n * M).map Complex.ofReal *
        S.map Complex.ofReal = (S⁻¹ * (Matrix.symplecticJ n * M) * S).map Complex.ofReal := by
      simp only [map_ofReal_mul]
    rw [hmap, hreal_sim]
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [B₀, Dc, hij]
  set U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 1 1 (Complex.I • 1) ((-Complex.I) • 1)
  set Uinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    (2 : ℂ)⁻¹ • Matrix.fromBlocks 1 ((-Complex.I) • 1) 1 (Complex.I • 1)
  have h2 : (1 : Matrix (Fin n) (Fin n) ℂ) + 1 = (2 : ℂ) • 1 := by
    ext i j; simp [two_mul]
  have hUU : U * Uinv = 1 := by
    rw [Matrix.mul_smul]
    simp only [U, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_smul,
      smul_smul, Complex.I_mul_I, neg_mul, mul_neg, neg_neg, one_smul]
    simp [add_neg_cancel, neg_add_cancel, h2, fromBlocks_smul, smul_smul, fromBlocks_one]
  have hUinvU : Uinv * U = 1 := by
    rw [Matrix.smul_mul]
    simp only [U, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_smul,
      smul_smul, Complex.I_mul_I, neg_mul, mul_neg, neg_neg, one_smul]
    simp [add_neg_cancel, h2, fromBlocks_smul, smul_smul, fromBlocks_one]
  have hBU : B₀ * U = U * Matrix.fromBlocks (Complex.I • Dc) 0 0 ((-Complex.I) • Dc) := by
    simp [B₀, U, fromBlocks_multiply, smul_smul]
  have hUBU : Uinv * B₀ * U =
      Matrix.diagonal (Sum.elim (fun k ↦ Complex.I * (d k : ℂ))
        (fun k ↦ -(Complex.I * (d k : ℂ)))) := by
    calc Uinv * B₀ * U = Uinv * (B₀ * U) := by rw [Matrix.mul_assoc]
      _ = (Uinv * U) * Matrix.fromBlocks (Complex.I • Dc) 0 0 ((-Complex.I) • Dc) := by
            rw [hBU, ← Matrix.mul_assoc]
      _ = Matrix.diagonal (Sum.elim (fun k ↦ Complex.I * (d k : ℂ))
            (fun k ↦ -(Complex.I * (d k : ℂ)))) := by
            rw [hUinvU, Matrix.one_mul]
            ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [Dc, hij]
  rw [hchar₁, ← charpoly_conj_of_mul_eq_one hUU, hUBU, Matrix.charpoly_diagonal,
    Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, map_neg, sub_neg_eq_add]
  rw [← Finset.prod_mul_distrib]

/-- For `μ > 0`, `μ` is a symplectic eigenvalue of `M` if and only if both `+i μ` and `-i μ` belong
to the complex eigenvalue spectrum of `J M` (`∃ v ≠ 0, (J M) v = (± i μ) v`). -/
theorem exists_symplecticEigenvaluesDesc_eq_iff_mem_spectrum_symplecticJ_mul {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) {μ : ℝ} (hμ : 0 < μ) :
    (∃ k : Fin n, symplecticEigenvaluesDesc hM k = μ) ↔
      Complex.I * (μ : ℂ) ∈ spectrum ℂ ((Matrix.symplecticJ n * M).map Complex.ofReal) ∧
        -(Complex.I * (μ : ℂ)) ∈ spectrum ℂ ((Matrix.symplecticJ n * M).map Complex.ofReal) := by
  have hroot : ∀ z : ℂ,
      z ∈ spectrum ℂ ((Matrix.symplecticJ n * M).map Complex.ofReal) ↔
        ∃ k : Fin n, z = Complex.I * (symplecticEigenvaluesDesc hM k : ℂ) ∨
          z = -(Complex.I * (symplecticEigenvaluesDesc hM k : ℂ)) := by
    intro z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_symplecticJ_mul hM,
      Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero,
      add_eq_zero_iff_eq_neg]
  rw [hroot, hroot]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨⟨k, Or.inl rfl⟩, ⟨k, Or.inr rfl⟩⟩
  · rintro ⟨⟨k, hk | hk⟩, _⟩
    · refine ⟨k, Complex.ofReal_injective ?_⟩
      exact mul_left_cancel₀ Complex.I_ne_zero hk.symm
    · exfalso
      have him := congrArg Complex.im hk
      simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, one_mul, Complex.ofReal_im, mul_zero] at him
      have hdk : 0 < symplecticEigenvaluesDesc hM k := symplecticEigenvaluesDesc_pos hM k
      linarith

/-! ### 4. Symplectic Congruence Reduction of the Trace Objective -/

/-- Two-sided multiplication `(P, Q) : B ↦ P * B * Q` as an equivalence on `Sp(2n)`. -/
noncomputable def symplecticCongruenceEquiv {n : ℕ}
    (P Q : Matrix.symplecticGroup (Fin n) ℝ) :
    Matrix.symplecticGroup (Fin n) ℝ ≃ Matrix.symplecticGroup (Fin n) ℝ where
  toFun B := P * B * Q
  invFun A := P⁻¹ * A * Q⁻¹
  left_inv B := by simp [mul_assoc]
  right_inv A := by simp [mul_assoc]

@[simp]
lemma coe_symplecticCongruenceEquiv_apply {n : ℕ}
    (P Q B : Matrix.symplecticGroup (Fin n) ℝ) :
    (symplecticCongruenceEquiv P Q B).1 = P.1 * B.1 * Q.1 := by rfl

@[simp]
lemma coe_symplecticCongruenceEquiv_symm_apply {n : ℕ}
    (P Q A : Matrix.symplecticGroup (Fin n) ℝ) :
    ((symplecticCongruenceEquiv P Q).symm A).1 =
      (P⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1 * A.1 *
        (Q⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1 := by rfl

private lemma iInf_symplecticCongruence {n : ℕ}
    (P Q : Matrix.symplecticGroup (Fin n) ℝ)
    (f : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ → ℝ) :
    (⨅ A : Matrix.symplecticGroup (Fin n) ℝ, f A.1) =
      ⨅ B : Matrix.symplecticGroup (Fin n) ℝ, f (P.1 * B.1 * Q.1) := by
  rw [← Equiv.iInf_comp (symplecticCongruenceEquiv P Q)]
  rfl

/-- Pointwise trace identity under the Williamson substitution `A = S_V * B * S_Hᵀ`:
`tr(V A H Aᵀ) = tr(Bᵀ (𝒟_V ⊕ 𝒟_V) B (𝒟_H ⊕ 𝒟_H))`. -/
theorem trace_williamson_congruence {n : ℕ}
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef)
    (B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    (V * (williamsonMatrixDesc hV * B * (williamsonMatrixDesc hH)ᵀ) * H *
      (williamsonMatrixDesc hV * B * (williamsonMatrixDesc hH)ᵀ)ᵀ).trace =
      (Bᵀ * Matrix.williamsonDiag (symplecticEigenvaluesDesc hV) * B *
        Matrix.williamsonDiag (symplecticEigenvaluesDesc hH)).trace := by
  set SV := williamsonMatrixDesc hV
  set SH := williamsonMatrixDesc hH
  have ht : (SV * B * SHᵀ)ᵀ = SH * Bᵀ * SVᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [ht]
  calc (V * (SV * B * SHᵀ) * H * (SH * Bᵀ * SVᵀ)).trace
      = ((V * (SV * B * SHᵀ) * H * (SH * Bᵀ)) * SVᵀ).trace := by
          simp only [Matrix.mul_assoc]
    _ = (SVᵀ * (V * (SV * B * SHᵀ) * H * (SH * Bᵀ))).trace :=
          Matrix.trace_mul_comm _ SVᵀ
    _ = (((SVᵀ * V * SV) * B * (SHᵀ * H * SH)) * Bᵀ).trace := by
          simp only [Matrix.mul_assoc]
    _ = (Bᵀ * ((SVᵀ * V * SV) * B * (SHᵀ * H * SH))).trace :=
          Matrix.trace_mul_comm _ Bᵀ
    _ = (Bᵀ * Matrix.williamsonDiag (symplecticEigenvaluesDesc hV) * B *
          Matrix.williamsonDiag (symplecticEigenvaluesDesc hH)).trace := by
          rw [transpose_williamsonMatrixDesc_mul_mul hV,
            transpose_williamsonMatrixDesc_mul_mul hH]
          simp only [Matrix.mul_assoc]

/-- Symplectic congruence reduces `inf_{A ∈ Sp(2n)} tr(V A H Aᵀ)` to minimizing
`tr(Bᵀ (𝒟_V ⊕ 𝒟_V) B (𝒟_H ⊕ 𝒟_H))` over `B ∈ Sp(2n)`. -/
theorem iInf_trace_eq_iInf_williamsonDiag {n : ℕ}
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef) :
    (⨅ A : Matrix.symplecticGroup (Fin n) ℝ,
      (V * (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * H *
        (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ᵀ).trace) =
      ⨅ B : Matrix.symplecticGroup (Fin n) ℝ,
        ((B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ᵀ *
          Matrix.williamsonDiag (symplecticEigenvaluesDesc hV) *
          (B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *
          Matrix.williamsonDiag (symplecticEigenvaluesDesc hH)).trace := by
  let P : Matrix.symplecticGroup (Fin n) ℝ :=
    ⟨williamsonMatrixDesc hV, williamsonMatrixDesc_mem_symplecticGroup hV⟩
  let Q : Matrix.symplecticGroup (Fin n) ℝ :=
    ⟨(williamsonMatrixDesc hH)ᵀ,
      SymplecticGroup.transpose_mem (williamsonMatrixDesc_mem_symplecticGroup hH)⟩
  have h1 := iInf_symplecticCongruence P Q (fun M ↦ (V * M * H * Mᵀ).trace)
  exact h1.trans (iInf_congr fun B ↦ trace_williamson_congruence hV hH B.1)

/-- Equivalence between the two cyclic trace infima `inf_{A ∈ Sp(2n)} tr(V A H Aᵀ)` and
`inf_{S ∈ Sp(2n)} tr(S V Sᵀ H)`. -/
theorem iInf_trace_mul_transpose_eq_iInf_trace {n : ℕ}
    (V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    (⨅ S : Matrix.symplecticGroup (Fin n) ℝ,
      ((S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * V *
        (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ᵀ * H).trace) =
      ⨅ A : Matrix.symplecticGroup (Fin n) ℝ,
        (V * (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * H *
          (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ᵀ).trace := by
  let eT : Matrix.symplecticGroup (Fin n) ℝ ≃ Matrix.symplecticGroup (Fin n) ℝ :=
    { toFun := fun A ↦ ⟨A.1ᵀ, SymplecticGroup.transpose_mem A.2⟩
      invFun := fun S ↦ ⟨S.1ᵀ, SymplecticGroup.transpose_mem S.2⟩
      left_inv := fun A ↦ Subtype.ext (transpose_transpose A.1)
      right_inv := fun S ↦ Subtype.ext (transpose_transpose S.1) }
  rw [← Equiv.iInf_comp eT]
  refine iInf_congr fun A ↦ ?_
  dsimp only [eT, Equiv.coe_fn_mk]
  rw [transpose_transpose]
  calc (A.1ᵀ * V * A.1 * H).trace
      = (A.1ᵀ * (V * A.1 * H)).trace := by simp only [Matrix.mul_assoc]
    _ = (V * A.1 * H * A.1ᵀ).trace := Matrix.trace_mul_comm A.1ᵀ (V * A.1 * H)

/-! ### 5. Canonical-Pair Reversal Upper Bound -/

/-- Evaluating the Williamson trace objective at `B = symplecticRevPerm n` yields the anti-sorted
pairing `2 ∑ᵢ dHᵢ dV_{n-1-i}`. -/
theorem trace_symplecticRevPerm_williamsonDiag {n : ℕ} (dV dH : Fin n → ℝ) :
    ((symplecticRevPerm n)ᵀ * Matrix.williamsonDiag dV * symplecticRevPerm n *
      Matrix.williamsonDiag dH).trace =
      2 * ∑ i : Fin n, dH i * dV i.rev := by
  rw [transpose_symplecticRevPerm_mul_williamsonDiag_mul, williamsonDiag_mul, trace_williamsonDiag]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (dV i.rev) (dH i)

/-- Every Williamson diagonal trace `(Bᵀ * williamsonDiag dV * B * williamsonDiag dH).trace` is
nonnegative when `dV ≥ 0` and `dH ≥ 0`. -/
theorem trace_williamsonDiag_nonneg {n : ℕ} {dV dH : Fin n → ℝ}
    (hdV : ∀ i, 0 ≤ dV i) (hdH : ∀ i, 0 ≤ dH i)
    (B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    0 ≤ (Bᵀ * Matrix.williamsonDiag dV * B * Matrix.williamsonDiag dH).trace := by
  rw [williamsonDiag_eq_diagonal_sumElim dV, williamsonDiag_eq_diagonal_sumElim dH]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply, diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_nonneg fun α _ ↦ mul_nonneg ?_ (by cases α <;> exact hdH _)
  refine Finset.sum_nonneg fun β _ ↦ ?_
  have hβ : 0 ≤ Sum.elim dV dV β := by cases β <;> exact hdV _
  have hsq : 0 ≤ B β α * B β α := mul_self_nonneg (B β α)
  linarith [mul_nonneg hβ hsq]

private lemma bddBelow_range_symplecticCongruence {n : ℕ}
    (P Q : Matrix.symplecticGroup (Fin n) ℝ)
    (f : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ → ℝ)
    (hf : ∀ B : Matrix.symplecticGroup (Fin n) ℝ, 0 ≤ f (P.1 * B.1 * Q.1)) :
    BddBelow (Set.range fun A : Matrix.symplecticGroup (Fin n) ℝ ↦ f A.1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨A, rfl⟩
  let B := (symplecticCongruenceEquiv P Q).symm A
  have hA : A.1 = P.1 * B.1 * Q.1 :=
    (congrArg Subtype.val ((symplecticCongruenceEquiv P Q).apply_symm_apply A)).symm
  dsimp only
  rw [hA]
  exact hf B

/-- The symplectic trace family `A ↦ tr(V A H Aᵀ)` is bounded below by `0` when `V` and `H` are
positive definite. -/
theorem bddBelow_range_trace_symplecticGroup {n : ℕ}
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef) :
    BddBelow (Set.range fun A : Matrix.symplecticGroup (Fin n) ℝ ↦
      (V * (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * H *
        (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ᵀ).trace) := by
  refine bddBelow_range_symplecticCongruence
    ⟨williamsonMatrixDesc hV, williamsonMatrixDesc_mem_symplecticGroup hV⟩
    ⟨(williamsonMatrixDesc hH)ᵀ,
      SymplecticGroup.transpose_mem (williamsonMatrixDesc_mem_symplecticGroup hH)⟩
    (fun M ↦ (V * M * H * Mᵀ).trace)
    fun B ↦ ?_
  dsimp only
  rw [trace_williamson_congruence hV hH B.1]
  exact trace_williamsonDiag_nonneg (symplecticEigenvaluesDesc_nonneg hV)
    (symplecticEigenvaluesDesc_nonneg hH) B.1

private lemma iInf_williamsonDiag_le_rev {n : ℕ} {dV dH : Fin n → ℝ}
    (hdV : ∀ i, 0 ≤ dV i) (hdH : ∀ i, 0 ≤ dH i) :
    (⨅ B : Matrix.symplecticGroup (Fin n) ℝ,
      (B.1ᵀ * Matrix.williamsonDiag dV * B.1 * Matrix.williamsonDiag dH).trace) ≤
      2 * ∑ i : Fin n, dH i * dV i.rev := by
  have hbdd : BddBelow (Set.range fun B : Matrix.symplecticGroup (Fin n) ℝ ↦
      (B.1ᵀ * Matrix.williamsonDiag dV * B.1 * Matrix.williamsonDiag dH).trace) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨B, rfl⟩
    exact trace_williamsonDiag_nonneg hdV hdH B.1
  let B₀ : Matrix.symplecticGroup (Fin n) ℝ :=
    ⟨symplecticRevPerm n, symplecticRevPerm_mem_symplecticGroup n⟩
  exact ciInf_le_of_le hbdd B₀ (trace_symplecticRevPerm_williamsonDiag dV dH).le

/-- Choosing `B = symplecticRevPerm n` yields the upper bound
`inf_{A ∈ Sp(2n)} tr(V A H Aᵀ) ≤ 2 ∑ᵢ λᵢᴴ λ_{n+1-i}ⱽ`. -/
theorem iInf_trace_symplecticGroup_le {n : ℕ}
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef) :
    (⨅ A : Matrix.symplecticGroup (Fin n) ℝ,
      (V * (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * H *
        (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ᵀ).trace) ≤
      2 * ∑ i : Fin n, symplecticEigenvaluesDesc hH i * symplecticEigenvaluesDesc hV i.rev := by
  rw [iInf_trace_eq_iInf_williamsonDiag hV hH]
  exact iInf_williamsonDiag_le_rev (symplecticEigenvaluesDesc_nonneg hV)
    (symplecticEigenvaluesDesc_nonneg hH)

/-! ### 6. Symplectic Rotation Torus `SO(2)ⁿ` -/

/-- Direct product of `n` canonical-plane `SO(2)` rotations acting on `(xᵢ, pᵢ)` by angle `θ i`. -/
noncomputable def symplecticRotation {n : ℕ} (θ : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal fun i ↦ Real.cos (θ i))
    (Matrix.diagonal fun i ↦ Real.sin (θ i))
    (-Matrix.diagonal fun i ↦ Real.sin (θ i))
    (Matrix.diagonal fun i ↦ Real.cos (θ i))

lemma symplecticRotation_def {n : ℕ} (θ : Fin n → ℝ) :
    symplecticRotation θ =
      Matrix.fromBlocks (Matrix.diagonal fun i ↦ Real.cos (θ i))
        (Matrix.diagonal fun i ↦ Real.sin (θ i))
        (-Matrix.diagonal fun i ↦ Real.sin (θ i))
        (Matrix.diagonal fun i ↦ Real.cos (θ i)) := by rfl

@[simp]
lemma symplecticRotation_mulVec_inl {n : ℕ} (θ : Fin n → ℝ) (z : PhaseSpace n) (i : Fin n) :
    (symplecticRotation θ *ᵥ z) (Sum.inl i) =
      Real.cos (θ i) * z (Sum.inl i) + Real.sin (θ i) * z (Sum.inr i) := by
  simp [symplecticRotation_def, mulVec, dotProduct, diagonal_apply]

@[simp]
lemma symplecticRotation_mulVec_inr {n : ℕ} (θ : Fin n → ℝ) (z : PhaseSpace n) (i : Fin n) :
    (symplecticRotation θ *ᵥ z) (Sum.inr i) =
      -(Real.sin (θ i) * z (Sum.inl i)) + Real.cos (θ i) * z (Sum.inr i) := by
  simp [symplecticRotation_def, mulVec, dotProduct, diagonal_apply]

@[simp]
theorem symplecticRotation_zero (n : ℕ) :
    symplecticRotation (0 : Fin n → ℝ) = 1 := by
  simp [symplecticRotation_def, fromBlocks_one]

theorem transpose_symplecticRotation {n : ℕ} (θ : Fin n → ℝ) :
    (symplecticRotation θ)ᵀ = symplecticRotation (-θ) := by
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    simp [symplecticRotation_def, hij, eq_comm]

theorem symplecticRotation_add {n : ℕ} (θ₁ θ₂ : Fin n → ℝ) :
    symplecticRotation (θ₁ + θ₂) = symplecticRotation θ₁ * symplecticRotation θ₂ := by
  rw [symplecticRotation_def, symplecticRotation_def, symplecticRotation_def, fromBlocks_multiply]
  simp only [Pi.add_apply, diagonal_neg, diagonal_mul_diagonal]
  ext (i | i) (j | j) <;> by_cases hij : i = j
  · subst hij; simp [Real.cos_add, sub_eq_add_neg]
  · simp [hij]
  · subst hij; simp [Real.sin_add, add_comm]
  · simp [hij]
  · subst hij; simp [Real.sin_add]; ring
  · simp [hij]
  · subst hij; simp [Real.cos_add, mul_comm, sub_eq_add_neg, add_comm]
  · simp [hij]

/-- Every `symplecticRotation θ` lies in the orthogonal group `O(2n)`. -/
theorem symplecticRotation_mem_orthogonalGroup {n : ℕ} (θ : Fin n → ℝ) :
    symplecticRotation θ ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff, transpose_symplecticRotation, ← symplecticRotation_add,
    add_neg_cancel, symplecticRotation_zero]

/-- `symplecticRotation θ` commutes with `Matrix.symplecticJ n`. -/
theorem commute_symplecticRotation_symplecticJ {n : ℕ} (θ : Fin n → ℝ) :
    Commute (symplecticRotation θ) (Matrix.symplecticJ n) := by
  rw [Commute, SemiconjBy, symplecticRotation_def, symplecticJ_def,
    fromBlocks_multiply, fromBlocks_multiply]
  simp

/-- Every `symplecticRotation θ` lies in the symplectic group `Sp(2n)`. -/
theorem symplecticRotation_mem_symplecticGroup {n : ℕ} (θ : Fin n → ℝ) :
    symplecticRotation θ ∈ Matrix.symplecticGroup (Fin n) ℝ :=
  (mem_symplecticGroup_iff_mem_orthogonalGroup_of_commute_symplecticJ
    (commute_symplecticRotation_symplecticJ θ)).mpr (symplecticRotation_mem_orthogonalGroup θ)

/-- Every `symplecticRotation θ` has unit determinant and lies in `SO(2n)`. -/
theorem symplecticRotation_mem_specialOrthogonalGroup {n : ℕ} (θ : Fin n → ℝ) :
    symplecticRotation θ ∈ Matrix.specialOrthogonalGroup (Fin n ⊕ Fin n) ℝ :=
  ⟨symplecticRotation_mem_orthogonalGroup θ,
    SymplecticGroup.det_eq_one (symplecticRotation_mem_symplecticGroup θ)⟩

/-- `symplecticRotation θ` commutes with every `Matrix.williamsonDiag d`. -/
theorem commute_symplecticRotation_williamsonDiag {n : ℕ} (θ d : Fin n → ℝ) :
    Commute (symplecticRotation θ) (Matrix.williamsonDiag d) := by
  rw [Commute, SemiconjBy, symplecticRotation_def, williamsonDiag_def,
    fromBlocks_multiply, fromBlocks_multiply]
  simp [diagonal_mul_diagonal, mul_comm]

/-- Symplectic congruence of `Matrix.williamsonDiag d` by `symplecticRotation θ` leaves it
unchanged. -/
theorem transpose_symplecticRotation_mul_williamsonDiag_mul {n : ℕ} (θ d : Fin n → ℝ) :
    (symplecticRotation θ)ᵀ * Matrix.williamsonDiag d * symplecticRotation θ =
      Matrix.williamsonDiag d := by
  have horth : (symplecticRotation θ)ᵀ * symplecticRotation θ = 1 := by
    rw [transpose_symplecticRotation, ← symplecticRotation_add, neg_add_cancel,
      symplecticRotation_zero]
  calc (symplecticRotation θ)ᵀ * Matrix.williamsonDiag d * symplecticRotation θ
      = (symplecticRotation θ)ᵀ * (Matrix.williamsonDiag d * symplecticRotation θ) := by
          rw [Matrix.mul_assoc]
    _ = (symplecticRotation θ)ᵀ * (symplecticRotation θ * Matrix.williamsonDiag d) := by
          rw [(commute_symplecticRotation_williamsonDiag θ d).symm.eq]
    _ = ((symplecticRotation θ)ᵀ * symplecticRotation θ) * Matrix.williamsonDiag d := by
          rw [Matrix.mul_assoc]
    _ = Matrix.williamsonDiag d := by rw [horth, Matrix.one_mul]

/-- Left-multiplying `B` by `symplecticRotation θ` leaves the Williamson trace objective
`tr(Bᵀ (𝒟_V ⊕ 𝒟_V) B (𝒟_H ⊕ 𝒟_H))` invariant, yielding an `SO(2)ⁿ` family of minimizers. -/
theorem trace_symplecticRotation_mul_williamsonDiag {n : ℕ} (θ dV dH : Fin n → ℝ)
    (B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    ((symplecticRotation θ * B)ᵀ * Matrix.williamsonDiag dV * (symplecticRotation θ * B) *
      Matrix.williamsonDiag dH).trace =
      (Bᵀ * Matrix.williamsonDiag dV * B * Matrix.williamsonDiag dH).trace := by
  have h1 :
      (symplecticRotation θ * B)ᵀ * Matrix.williamsonDiag dV * (symplecticRotation θ * B) =
        Bᵀ * Matrix.williamsonDiag dV * B := by
    calc (symplecticRotation θ * B)ᵀ * Matrix.williamsonDiag dV * (symplecticRotation θ * B)
        = Bᵀ * ((symplecticRotation θ)ᵀ * Matrix.williamsonDiag dV * symplecticRotation θ) * B := by
            simp only [transpose_mul, Matrix.mul_assoc]
      _ = Bᵀ * Matrix.williamsonDiag dV * B := by
            rw [transpose_symplecticRotation_mul_williamsonDiag_mul]
  rw [h1]

end Papers.arxiv_2503_07965
