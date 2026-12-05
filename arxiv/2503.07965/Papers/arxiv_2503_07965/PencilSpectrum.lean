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

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.HermitianSignature.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.CongruenceDiag
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Indefinite Signature Matrices and Canonical Pencil Eigenvalues

This module formalizes the canonical indefinite signature matrix `indefiniteJ`, simultaneous
`indefiniteJ`-congruence diagonalization, and canonical ordered eigenvalues for Hermitian matrix
pencils `A - λ B` in Section 2.6 of Updike, Bohlsen, Qin, and Fisch (`arXiv:2503.07965v1`,
*On Minimizing Phase Space Energies*), proven under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_07965.indefiniteJ` and `Papers.arxiv_2503_07965.indefiniteBlockDiag`:
  canonical `(kPos, kNeg)` signature matrix and block-diagonal weight matrix.
* `Papers.arxiv_2503_07965.exists_pencil_congruence_of_posDef`,
  `Papers.arxiv_2503_07965.exists_pencil_congruence_sum_of_posDef`, and
  `Papers.arxiv_2503_07965.nonempty_conjTranspose_mul_eq_indefiniteJ`: simultaneous `indefiniteJ`
  congruence diagonalization of a Hermitian pair `(A, B)` with `(A - lam₀ • B).PosDef` and
  nonemptiness of the feasible congruence manifold.
* `Papers.arxiv_2503_07965.pencilReducedMatrix`,
  `Papers.arxiv_2503_07965.pencilEigenvaluesPos`,
  `Papers.arxiv_2503_07965.pencilEigenvaluesNeg`,
  `Papers.arxiv_2503_07965.eigenvalues₀_cast_eq_of_unitary_diagonal`,
  `Papers.arxiv_2503_07965.pencilEigenvaluesPos_eq_of_congruence`,
  `Papers.arxiv_2503_07965.pencilEigenvaluesNeg_eq_of_congruence`,
  `Papers.arxiv_2503_07965.lt_pencilEigenvaluesPos_of_posDef`, and
  `Papers.arxiv_2503_07965.pencilEigenvaluesNeg_lt_of_posDef`: canonical ordered pencil
  eigenvalues and their uniqueness and strict separation under `indefiniteJ`-congruence.

## Source correspondence

* Section 2.6 (`2nd_draft.tex`, lines 259–268, Theorem `\ref{GTM}`, citing Liang, Bai, and Li):
  `indefiniteJ`, `indefiniteBlockDiag`, `exists_pencil_congruence_of_posDef`,
  `pencilEigenvaluesPos`, and `pencilEigenvaluesNeg`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_2503_07965

/-! ### 1. Canonical Indefinite Signature and Block-Diagonal Matrices -/

/-- Canonical `(kPos, kNeg)` indefinite signature matrix `diag(I_{kPos}, -I_{kNeg})` on
`Fin kPos ⊕ Fin kNeg`. -/
def indefiniteJ (kPos kNeg : ℕ) :
    Matrix (Fin kPos ⊕ Fin kNeg) (Fin kPos ⊕ Fin kNeg) ℂ :=
  Matrix.fromBlocks 1 0 0 (-1)

lemma indefiniteJ_def (kPos kNeg : ℕ) :
    indefiniteJ kPos kNeg = Matrix.fromBlocks 1 0 0 (-1) := by rfl

private lemma indefiniteJ_eq_diagonal (kPos kNeg : ℕ) :
    indefiniteJ kPos kNeg =
      diagonal (Sum.elim (fun _ : Fin kPos ↦ (1 : ℂ)) (fun _ : Fin kNeg ↦ (-1 : ℂ))) := by
  ext (i | i) (j | j)
  · by_cases h : i = j <;> simp [indefiniteJ_def, h]
  · simp [indefiniteJ_def]
  · simp [indefiniteJ_def]
  · by_cases h : i = j <;> simp [indefiniteJ_def, h]

/-- `indefiniteJ kPos kNeg` is Hermitian. -/
@[simp]
theorem isHermitian_indefiniteJ (kPos kNeg : ℕ) : (indefiniteJ kPos kNeg).IsHermitian := by
  rw [IsHermitian, indefiniteJ_def, fromBlocks_conjTranspose]; simp

@[simp]
theorem conjTranspose_indefiniteJ (kPos kNeg : ℕ) :
    (indefiniteJ kPos kNeg)ᴴ = indefiniteJ kPos kNeg :=
  (isHermitian_indefiniteJ kPos kNeg).eq

/-- `indefiniteJ kPos kNeg` is an involution (`J_k * J_k = 1`). -/
@[simp]
theorem indefiniteJ_mul_self (kPos kNeg : ℕ) :
    indefiniteJ kPos kNeg * indefiniteJ kPos kNeg = 1 := by
  rw [indefiniteJ_def, fromBlocks_multiply]; simp [fromBlocks_one]

/-- `indefiniteJ kPos kNeg` is invertible as a square matrix. -/
theorem isUnit_indefiniteJ (kPos kNeg : ℕ) : IsUnit (indefiniteJ kPos kNeg) :=
  ⟨⟨indefiniteJ kPos kNeg, indefiniteJ kPos kNeg,
      indefiniteJ_mul_self kPos kNeg, indefiniteJ_mul_self kPos kNeg⟩, rfl⟩

/-- `indefiniteJ kPos kNeg` has unit determinant. -/
theorem isUnit_det_indefiniteJ (kPos kNeg : ℕ) : IsUnit (indefiniteJ kPos kNeg).det :=
  (isUnit_iff_isUnit_det _).mp (isUnit_indefiniteJ kPos kNeg)

/-- The Hermitian signature of `indefiniteJ kPos kNeg` is `kPos - kNeg`. -/
theorem signature_indefiniteJ (kPos kNeg : ℕ) :
    (isHermitian_indefiniteJ kPos kNeg).signature = (kPos : ℤ) - kNeg := by
  let d : Fin kPos ⊕ Fin kNeg → ℝ := Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ))
  have hcongr : (1 : Matrix (Fin kPos ⊕ Fin kNeg) (Fin kPos ⊕ Fin kNeg) ℂ) *
      indefiniteJ kPos kNeg * (1 : Matrix (Fin kPos ⊕ Fin kNeg) (Fin kPos ⊕ Fin kNeg) ℂ)ᴴ =
      (diagonal d).map ((↑) : ℝ → ℂ) := by
    ext (i | i) (j | j)
    · by_cases h : i = j <;> simp [indefiniteJ_def, d, h]
    · simp [indefiniteJ_def, d]
    · simp [indefiniteJ_def, d]
    · by_cases h : i = j <;> simp [indefiniteJ_def, d, h]
  rw [(isHermitian_indefiniteJ kPos kNeg).signature_eq_of_congr_diagonal (by simp) hcongr,
    Fintype.sum_sum_type]
  simp [d, sub_eq_add_neg]

/-- Block-diagonal matrix `diag(DPos, DNeg)` on `Fin kPos ⊕ Fin kNeg`. -/
def indefiniteBlockDiag {kPos kNeg : ℕ}
    (DPos : Matrix (Fin kPos) (Fin kPos) ℂ) (DNeg : Matrix (Fin kNeg) (Fin kNeg) ℂ) :
    Matrix (Fin kPos ⊕ Fin kNeg) (Fin kPos ⊕ Fin kNeg) ℂ :=
  Matrix.fromBlocks DPos 0 0 DNeg

lemma indefiniteBlockDiag_def {kPos kNeg : ℕ}
    (DPos : Matrix (Fin kPos) (Fin kPos) ℂ) (DNeg : Matrix (Fin kNeg) (Fin kNeg) ℂ) :
    indefiniteBlockDiag DPos DNeg = Matrix.fromBlocks DPos 0 0 DNeg := by rfl

/-- `indefiniteBlockDiag DPos DNeg` is Hermitian when `DPos` and `DNeg` are Hermitian. -/
theorem isHermitian_indefiniteBlockDiag {kPos kNeg : ℕ}
    {DPos : Matrix (Fin kPos) (Fin kPos) ℂ} {DNeg : Matrix (Fin kNeg) (Fin kNeg) ℂ}
    (hDPos : DPos.IsHermitian) (hDNeg : DNeg.IsHermitian) :
    (indefiniteBlockDiag DPos DNeg).IsHermitian :=
  hDPos.fromBlocks conjTranspose_zero hDNeg

/-- `indefiniteBlockDiag DPos DNeg` is positive semidefinite when `DPos` and `DNeg` are positive
semidefinite. -/
theorem posSemidef_indefiniteBlockDiag {kPos kNeg : ℕ}
    {DPos : Matrix (Fin kPos) (Fin kPos) ℂ} {DNeg : Matrix (Fin kNeg) (Fin kNeg) ℂ}
    (hDPos : DPos.PosSemidef) (hDNeg : DNeg.PosSemidef) :
    (indefiniteBlockDiag DPos DNeg).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_indefiniteBlockDiag hDPos.isHermitian hDNeg.isHermitian, fun x ↦ ?_⟩
  let x₁ : Fin kPos → ℂ := x ∘ Sum.inl
  let x₂ : Fin kNeg → ℂ := x ∘ Sum.inr
  have hx : x = Sum.elim x₁ x₂ := by ext (i | j) <;> rfl
  have heq : star x ⬝ᵥ (indefiniteBlockDiag DPos DNeg *ᵥ x) =
      star x₁ ⬝ᵥ (DPos *ᵥ x₁) + star x₂ ⬝ᵥ (DNeg *ᵥ x₂) := by
    conv_lhs => rw [hx, indefiniteBlockDiag_def, fromBlocks_mulVec]
    simp [dotProduct, Fintype.sum_sum_type, x₁, x₂]
  rw [heq]
  exact add_nonneg ((posSemidef_iff_dotProduct_mulVec.mp hDPos).2 x₁)
    ((posSemidef_iff_dotProduct_mulVec.mp hDNeg).2 x₂)

@[simp]
theorem trace_indefiniteBlockDiag_mul_fromBlocks {kPos kNeg : ℕ}
    (DPos : Matrix (Fin kPos) (Fin kPos) ℂ) (DNeg : Matrix (Fin kNeg) (Fin kNeg) ℂ)
    (M₁₁ : Matrix (Fin kPos) (Fin kPos) ℂ) (M₁₂ : Matrix (Fin kPos) (Fin kNeg) ℂ)
    (M₂₁ : Matrix (Fin kNeg) (Fin kPos) ℂ) (M₂₂ : Matrix (Fin kNeg) (Fin kNeg) ℂ) :
    (indefiniteBlockDiag DPos DNeg * Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).trace =
      (DPos * M₁₁).trace + (DNeg * M₂₂).trace := by
  rw [indefiniteBlockDiag_def, fromBlocks_multiply]
  simp [Matrix.trace, Fintype.sum_sum_type]

@[simp]
theorem trace_indefiniteBlockDiag_mul_indefiniteJ {kPos kNeg : ℕ}
    (DPos : Matrix (Fin kPos) (Fin kPos) ℂ) (DNeg : Matrix (Fin kNeg) (Fin kNeg) ℂ) :
    (indefiniteBlockDiag DPos DNeg * indefiniteJ kPos kNeg).trace = DPos.trace - DNeg.trace := by
  rw [indefiniteJ_def, trace_indefiniteBlockDiag_mul_fromBlocks]; simp [sub_eq_add_neg]

/-! ### 2. Simultaneous `indefiniteJ`-Congruence Diagonalization -/

private lemma inv_sqrt_mul_self_inv_sqrt {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹ = 1 := by
  have h1 : (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹ = (Real.sqrt x * Real.sqrt x)⁻¹ * x := by ring
  rw [h1, Real.mul_self_sqrt hx.le, inv_mul_cancel₀ hx.ne']

private lemma inv_sqrt_mul_inv_sqrt {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹ = x⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hx.le]

/-- Column reindexing by an equivalence preserves `Mᴴ * M = 1`. -/
lemma conjTranspose_submatrix_mul_self {α β γ : Type*} [Fintype α] [DecidableEq β]
    [DecidableEq γ] (M : Matrix α β ℂ) (e : γ ≃ β) (hM : Mᴴ * M = 1) :
    (M.submatrix id e)ᴴ * M.submatrix id e = 1 := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using
    congr_arg (fun X : Matrix β β ℂ ↦ X (e i) (e j)) hM

/-- Conjugate-transpose congruence commutes with column submatrix reindexing. -/
lemma conjTranspose_submatrix_mul_mul {α β γ : Type*} [Fintype α]
    (M : Matrix α β ℂ) (A : Matrix α α ℂ) (e : γ ≃ β) :
    (M.submatrix id e)ᴴ * A * M.submatrix id e = (Mᴴ * A * M).submatrix e e := by
  ext i j; simp [Matrix.mul_apply]

private lemma mul_right_inv_of_left_inv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (hcard : Fintype.card α = Fintype.card β)
    {M : Matrix α β ℂ} {N : Matrix β α ℂ} (hNM : N * M = 1) : M * N = 1 := by
  let e : α ≃ β := Fintype.equivOfCardEq hcard
  have hN'M' : N.submatrix e id * M.submatrix id e = 1 := by
    ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congr_arg (fun X : Matrix β β ℂ ↦ X (e i) (e j)) hNM
  have hM'N' : M.submatrix id e * N.submatrix e id = 1 := mul_eq_one_comm.mp hN'M'
  ext i j; rw [Matrix.mul_apply, ← e.sum_comp (fun b ↦ M i b * N b j)]
  exact congr_arg (fun X : Matrix α α ℂ ↦ X i j) hM'N'

/-- Two-sided inverse of `X` constructed from `Xᴴ * B * X = indefiniteJ kPos kNeg`. -/
lemma inv_of_conjTranspose_mul_eq_indefiniteJ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} {kPos kNeg : ℕ} (hcard : Fintype.card ι = kPos + kNeg)
    {X : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ} (hX : Xᴴ * B * X = indefiniteJ kPos kNeg) :
    (indefiniteJ kPos kNeg * Xᴴ * B) * X = 1 ∧ X * (indefiniteJ kPos kNeg * Xᴴ * B) = 1 := by
  have hleft : (indefiniteJ kPos kNeg * Xᴴ * B) * X = 1 := by
    calc (indefiniteJ kPos kNeg * Xᴴ * B) * X
        = indefiniteJ kPos kNeg * (Xᴴ * B * X) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hX, indefiniteJ_mul_self]
  exact ⟨hleft, mul_right_inv_of_left_inv (by simp [hcard]) hleft⟩

/-- Simultaneous `indefiniteJ`-congruence diagonalization for a Hermitian matrix pencil `A - λ B`
that is positive definite at `lam₀`. -/
theorem exists_pencil_congruence_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hB : B.IsHermitian) (hB_det : IsUnit B.det)
    {kPos kNeg : ℕ} (hcard : Fintype.card ι = kPos + kNeg)
    (hsig : hB.signature = (kPos : ℤ) - kNeg) {lam₀ : ℝ} (hP : (A - (lam₀ : ℂ) • B).PosDef) :
    ∃ (U₀ : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ) (U₀_inv : Matrix (Fin kPos ⊕ Fin kNeg) ι ℂ)
      (lamPos : Fin kPos → ℝ) (lamNeg : Fin kNeg → ℝ),
      U₀ * U₀_inv = 1 ∧ U₀_inv * U₀ = 1 ∧
      Monotone lamPos ∧ (∀ i, lam₀ < lamPos i) ∧ Antitone lamNeg ∧ (∀ j, lamNeg j < lam₀) ∧
      U₀ᴴ * B * U₀ = indefiniteJ kPos kNeg ∧
      U₀ᴴ * A * U₀ = Matrix.fromBlocks (diagonal fun i ↦ (lamPos i : ℂ)) 0 0
        (diagonal fun j ↦ -(lamNeg j : ℂ)) ∧
      (∀ μ : ℂ, (A - μ • B).det = 0 ↔ (∃ i, μ = lamPos i) ∨ (∃ j, μ = lamNeg j)) := by
  let S : Matrix ι ι ℂ := A - (lam₀ : ℂ) • B
  obtain ⟨P, b, hP_unit, hPSP, hPBP⟩ := hP.exists_simultaneous_conjTranspose_congruence_diag hB
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP_unit
  have hPh_det : IsUnit Pᴴ.det := by rw [det_conjTranspose]; exact hP_det.star
  have hb_ne : ∀ i, b i ≠ 0 := by
    have hdet : IsUnit (Pᴴ * B * P).det := by
      rw [det_mul, det_mul]; exact (hPh_det.mul hB_det).mul hP_det
    rw [hPBP, det_diagonal] at hdet
    exact fun i hi ↦ hdet.ne_zero (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]))
  have hPBP_map : Pᴴ * B * (Pᴴ)ᴴ = (diagonal b).map ((↑) : ℝ → ℂ) := by
    rw [conjTranspose_conjTranspose, hPBP]; ext i j; by_cases hij : i = j <;> simp [hij]
  have hsig_eq := hB.signature_eq_of_congr_diagonal hPh_det hPBP_map
  let sPos : Finset ι := Finset.univ.filter (fun i ↦ 0 < b i)
  let sNeg : Finset ι := Finset.univ.filter (fun i ↦ b i < 0)
  have hdisj : Disjoint sPos sNeg :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (lt_asymm h1 h2).elim
  have hunion : sPos ∪ sNeg = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sPos, sNeg]
    exact ⟨fun _ ↦ trivial, fun _ ↦ (lt_or_gt_of_ne (hb_ne i)).symm⟩
  have hcard_sum : sPos.card + sNeg.card = kPos + kNeg := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcard]
  have hcard_diff : (sPos.card : ℤ) - (sNeg.card : ℤ) = (kPos : ℤ) - kNeg := by
    rw [← hsig, hsig_eq, ← hunion, Finset.sum_union hdisj]
    have h1 : (∑ i ∈ sPos, if 0 < b i then (1 : ℤ) else if b i < 0 then -1 else 0) =
        (sPos.card : ℤ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℤ)) fun i hi ↦ by
        simp [(Finset.mem_filter.mp hi).2]]; simp [sPos]
    have h2 : (∑ i ∈ sNeg, if 0 < b i then (1 : ℤ) else if b i < 0 then -1 else 0) =
        -(sNeg.card : ℤ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℤ)) fun i hi ↦ by
        have hlt := (Finset.mem_filter.mp hi).2; simp [not_lt_of_gt hlt, hlt]]; simp [sNeg]
    rw [h1, h2, sub_eq_add_neg]
  let ePos₀ : Fin kPos ≃ sPos :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_fin]; omega)).symm
  let eNeg₀ : Fin kNeg ≃ sNeg :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_fin]; omega)).symm
  let rawPos : Fin kPos → ℝ := fun i ↦ lam₀ + (b (ePos₀ i).1)⁻¹
  let rawNeg : Fin kNeg → ℝ := fun j ↦ lam₀ + (b (eNeg₀ j).1)⁻¹
  let σPos : Equiv.Perm (Fin kPos) := Tuple.sort rawPos
  let σNeg : Equiv.Perm (Fin kNeg) := Tuple.sort (fun j ↦ -rawNeg j)
  let ePos : Fin kPos ≃ sPos := σPos.trans ePos₀
  let eNeg : Fin kNeg ≃ sNeg := σNeg.trans eNeg₀
  have hinj_sum : Function.Injective (Sum.elim (fun i ↦ (ePos i).1) (fun j ↦ (eNeg j).1)) := by
    rintro (i₁ | j₁) (i₂ | j₂) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (ePos.injective (Subtype.ext h))
    · linarith [h ▸ (Finset.mem_filter.mp (ePos i₁).2).2, (Finset.mem_filter.mp (eNeg j₂).2).2]
    · linarith [h ▸ (Finset.mem_filter.mp (eNeg j₁).2).2, (Finset.mem_filter.mp (ePos i₂).2).2]
    · exact congrArg Sum.inr (eNeg.injective (Subtype.ext h))
  let eSum : Fin kPos ⊕ Fin kNeg ≃ ι :=
    Equiv.ofBijective (Sum.elim (fun i ↦ (ePos i).1) (fun j ↦ (eNeg j).1))
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj_sum, by simp [hcard]⟩)
  let lamPos : Fin kPos → ℝ := rawPos ∘ σPos
  let lamNeg : Fin kNeg → ℝ := rawNeg ∘ σNeg
  have hmonoPos : Monotone lamPos := Tuple.monotone_sort rawPos
  have hantiNeg : Antitone lamNeg := fun j₁ j₂ hj ↦ by
    have h := Tuple.monotone_sort (fun j ↦ -rawNeg j) hj; dsimp [lamNeg] at h ⊢; linarith
  have hltPos : ∀ i, lam₀ < lamPos i := fun i ↦ by
    dsimp [lamPos, rawPos]; linarith [inv_pos.mpr (Finset.mem_filter.mp (ePos₀ (σPos i)).2).2]
  have hltNeg : ∀ j, lamNeg j < lam₀ := fun j ↦ by
    dsimp [lamNeg, rawNeg]; linarith [inv_lt_zero.mpr (Finset.mem_filter.mp (eNeg₀ (σNeg j)).2).2]
  let scale : Fin kPos ⊕ Fin kNeg → ℂ :=
    Sum.elim (fun i ↦ (((Real.sqrt (b (ePos i).1))⁻¹ : ℝ) : ℂ))
      (fun j ↦ (((Real.sqrt (-b (eNeg j).1))⁻¹ : ℝ) : ℂ))
  let U₀ : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ := P.submatrix id eSum * diagonal scale
  have heSum_inl : ∀ i, eSum (Sum.inl i) = (ePos i).1 := fun _ ↦ rfl
  have heSum_inr : ∀ j, eSum (Sum.inr j) = (eNeg j).1 := fun _ ↦ rfl
  have hU₀B : U₀ᴴ * B * U₀ = indefiniteJ kPos kNeg := by
    have hsub : (P.submatrix id eSum)ᴴ * B * P.submatrix id eSum =
        diagonal (fun x ↦ (b (eSum x) : ℂ)) := by
      rw [conjTranspose_submatrix_mul_mul, hPBP]
      ext x y; by_cases hxy : x = y <;> simp [hxy, eSum.injective.eq_iff]
    calc U₀ᴴ * B * U₀
        = (diagonal scale)ᴴ * ((P.submatrix id eSum)ᴴ * B * P.submatrix id eSum) *
            diagonal scale := by simp only [U₀, conjTranspose_mul, Matrix.mul_assoc]
      _ = indefiniteJ kPos kNeg := by
          rw [hsub, indefiniteJ_eq_diagonal, diagonal_conjTranspose, diagonal_mul_diagonal,
            diagonal_mul_diagonal]
          congr 1; ext (i | j)
          · simp only [Pi.star_apply, scale, Sum.elim_inl, heSum_inl, RCLike.star_def,
              Complex.conj_ofReal]
            exact_mod_cast inv_sqrt_mul_self_inv_sqrt (Finset.mem_filter.mp (ePos i).2).2
          · have hpos : 0 < -b (eNeg j).1 := neg_pos.mpr (Finset.mem_filter.mp (eNeg j).2).2
            have hr : (Real.sqrt (-b (eNeg j).1))⁻¹ * b (eNeg j).1 *
                (Real.sqrt (-b (eNeg j).1))⁻¹ = -1 := by
              linear_combination -inv_sqrt_mul_self_inv_sqrt hpos
            simp only [Pi.star_apply, scale, Sum.elim_inr, heSum_inr, RCLike.star_def,
              Complex.conj_ofReal]
            exact_mod_cast hr
  have hU₀S : U₀ᴴ * S * U₀ =
      diagonal (Sum.elim (fun i ↦ (((b (ePos i).1)⁻¹ : ℝ) : ℂ))
        (fun j ↦ (((-b (eNeg j).1)⁻¹ : ℝ) : ℂ))) := by
    have hsub : (P.submatrix id eSum)ᴴ * S * P.submatrix id eSum = 1 := by
      rw [conjTranspose_submatrix_mul_mul, hPSP, submatrix_one_equiv]
    calc U₀ᴴ * S * U₀
        = (diagonal scale)ᴴ * ((P.submatrix id eSum)ᴴ * S * P.submatrix id eSum) *
            diagonal scale := by simp only [U₀, conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [hsub, Matrix.mul_one, diagonal_conjTranspose, diagonal_mul_diagonal]
          congr 1; ext (i | j)
          · simp only [Pi.star_apply, scale, Sum.elim_inl, RCLike.star_def, Complex.conj_ofReal]
            exact_mod_cast inv_sqrt_mul_inv_sqrt (Finset.mem_filter.mp (ePos i).2).2
          · simp only [Pi.star_apply, scale, Sum.elim_inr, RCLike.star_def, Complex.conj_ofReal]
            exact_mod_cast inv_sqrt_mul_inv_sqrt (neg_pos.mpr (Finset.mem_filter.mp (eNeg j).2).2)
  have hU₀A : U₀ᴴ * A * U₀ = Matrix.fromBlocks (diagonal fun i ↦ (lamPos i : ℂ)) 0 0
      (diagonal fun j ↦ -(lamNeg j : ℂ)) := by
    have hA_eq : A = S + (lam₀ : ℂ) • B := by simp [S]
    rw [hA_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hU₀S, hU₀B,
      indefiniteJ_eq_diagonal]
    ext (i | j) (i' | j')
    · by_cases h : i = i'
      · subst h; simp [lamPos, rawPos, ePos]; ring
      · simp [h]
    · simp
    · simp
    · by_cases h : j = j'
      · subst h; simp [lamNeg, rawNeg, eNeg]
      · simp [h]
  obtain ⟨hinvL, hinvR⟩ := inv_of_conjTranspose_mul_eq_indefiniteJ hcard hU₀B
  let U₀_inv : Matrix (Fin kPos ⊕ Fin kNeg) ι ℂ := indefiniteJ kPos kNeg * U₀ᴴ * B
  refine ⟨U₀, U₀_inv, lamPos, lamNeg, hinvR, hinvL, hmonoPos, hltPos, hantiNeg, hltNeg,
    hU₀B, hU₀A, fun μ ↦ ?_⟩
  let V : Matrix (Fin kPos ⊕ Fin kNeg) (Fin kPos ⊕ Fin kNeg) ℂ := U₀.submatrix eSum id
  let V_inv : Matrix (Fin kPos ⊕ Fin kNeg) (Fin kPos ⊕ Fin kNeg) ℂ := U₀_inv.submatrix id eSum
  have hVV : V * V_inv = 1 := by
    ext x y
    simpa [V, V_inv, U₀_inv, Matrix.mul_apply, Matrix.one_apply, eSum.injective.eq_iff] using
      congr_arg (fun X : Matrix ι ι ℂ ↦ X (eSum x) (eSum y)) hinvR
  have hV_det : IsUnit V.det := isUnit_det_of_left_inverse (mul_eq_one_comm.mp hVV)
  have hVh_det : IsUnit Vᴴ.det := by rw [det_conjTranspose]; exact hV_det.star
  have hcongr_μ : Vᴴ * (A - μ • B).submatrix eSum eSum * V =
      Matrix.fromBlocks (diagonal fun i ↦ (lamPos i : ℂ) - μ) 0 0
        (diagonal fun j ↦ -(lamNeg j : ℂ) + μ) := by
    have hsub_eq : Vᴴ * (A - μ • B).submatrix eSum eSum * V = U₀ᴴ * (A - μ • B) * U₀ := by
      ext x y
      simp only [V, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        (eSum.sum_comp (fun b ↦ (∑ a : ι, star (U₀ a x) * (A - μ • B) a b) * U₀ b y))
      rw [eSum.sum_comp (fun a ↦ star (U₀ a x) * (A - μ • B) a (eSum j))]
    rw [hsub_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hU₀A, hU₀B,
      indefiniteJ_def]
    ext (i | j) (i' | j') <;> first | (by_cases h : i = i' <;> simp [h]) |
      (by_cases h : j = j' <;> simp [h]) | simp
  have hdet_rel : Vᴴ.det * (A - μ • B).det * V.det =
      (∏ i : Fin kPos, ((lamPos i : ℂ) - μ)) * (∏ j : Fin kNeg, (-(lamNeg j : ℂ) + μ)) := by
    calc Vᴴ.det * (A - μ • B).det * V.det
        = (Vᴴ * (A - μ • B).submatrix eSum eSum * V).det := by
            rw [← det_submatrix_equiv_self eSum, det_mul, det_mul]
      _ = _ := by rw [hcongr_μ, det_fromBlocks_zero₂₁, det_diagonal, det_diagonal]
  have hdet_zero_iff : (A - μ • B).det = 0 ↔
      (∏ i : Fin kPos, ((lamPos i : ℂ) - μ)) *
        (∏ j : Fin kNeg, (-(lamNeg j : ℂ) + μ)) = 0 := by
    rw [← hdet_rel]; refine ⟨fun h0 ↦ by simp [h0], fun h0 ↦ ?_⟩
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact (mul_eq_zero.mp h1).resolve_left hVh_det.ne_zero
    · exact (hV_det.ne_zero h2).elim
  rw [hdet_zero_iff, mul_eq_zero, Finset.prod_eq_zero_iff, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero, neg_add_eq_zero]
  exact or_congr (exists_congr fun _ ↦ eq_comm) (exists_congr fun _ ↦ eq_comm)

/-- Square specialization of `exists_pencil_congruence_of_posDef` on `Fin kPos ⊕ Fin kNeg`,
yielding `IsUnit U₀` directly. -/
theorem exists_pencil_congruence_sum_of_posDef {kPos kNeg : ℕ}
    {A B : Matrix (Fin kPos ⊕ Fin kNeg) (Fin kPos ⊕ Fin kNeg) ℂ}
    (hB : B.IsHermitian) (hB_det : IsUnit B.det)
    (hsig : hB.signature = (kPos : ℤ) - kNeg) {lam₀ : ℝ} (hP : (A - (lam₀ : ℂ) • B).PosDef) :
    ∃ (U₀ : Matrix (Fin kPos ⊕ Fin kNeg) (Fin kPos ⊕ Fin kNeg) ℂ)
      (lamPos : Fin kPos → ℝ) (lamNeg : Fin kNeg → ℝ),
      IsUnit U₀ ∧ Monotone lamPos ∧ (∀ i, lam₀ < lamPos i) ∧
      Antitone lamNeg ∧ (∀ j, lamNeg j < lam₀) ∧
      U₀ᴴ * B * U₀ = indefiniteJ kPos kNeg ∧
      U₀ᴴ * A * U₀ = Matrix.fromBlocks (diagonal fun i ↦ (lamPos i : ℂ)) 0 0
        (diagonal fun j ↦ -(lamNeg j : ℂ)) ∧
      (∀ μ : ℂ, (A - μ • B).det = 0 ↔ (∃ i, μ = lamPos i) ∨ (∃ j, μ = lamNeg j)) := by
  obtain ⟨U₀, U₀_inv, lamPos, lamNeg, hR, hL, hmono, hltP, hanti, hltN, hUB, hUA, hdet⟩ :=
    exists_pencil_congruence_of_posDef hB hB_det (by simp) hsig hP
  exact ⟨U₀, lamPos, lamNeg, ⟨⟨U₀, U₀_inv, hR, hL⟩, rfl⟩,
    hmono, hltP, hanti, hltN, hUB, hUA, hdet⟩

/-- For any nonsingular Hermitian matrix `B` of signature `kPos - kNeg` and size `kPos + kNeg`, the
feasible congruence manifold `{ X // Xᴴ * B * X = indefiniteJ kPos kNeg }` is nonempty. -/
theorem nonempty_conjTranspose_mul_eq_indefiniteJ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (hB_det : IsUnit B.det)
    {kPos kNeg : ℕ} (hcard : Fintype.card ι = kPos + kNeg)
    (hsig : hB.signature = (kPos : ℤ) - kNeg) :
    Nonempty { X : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ // Xᴴ * B * X = indefiniteJ kPos kNeg } := by
  have h1 : ((1 : Matrix ι ι ℂ) - ((0 : ℝ) : ℂ) • B).PosDef := by
    simpa using (Matrix.PosDef.one : (1 : Matrix ι ι ℂ).PosDef)
  obtain ⟨U₀, -, -, -, -, -, -, -, -, -, hU₀B, -, -⟩ :=
    exists_pencil_congruence_of_posDef hB hB_det hcard hsig h1
  exact ⟨⟨U₀, hU₀B⟩⟩

/-! ### 3. Canonical Pencil Eigenvalues and `indefiniteJ`-Congruence Uniqueness -/

/-- Hermitian sandwich `(A - lam₀ • B)^{1/2} * B⁻¹ * (A - lam₀ • B)^{1/2}` whose sorted eigenvalues
shift by `lam₀` to the eigenvalues of the pencil `A - λ B`. -/
noncomputable def pencilReducedMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (lam₀ : ℝ) : Matrix ι ι ℂ :=
  CFC.sqrt (A - (lam₀ : ℂ) • B) * B⁻¹ * CFC.sqrt (A - (lam₀ : ℂ) • B)

lemma pencilReducedMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (lam₀ : ℝ) :
    pencilReducedMatrix A B lam₀ =
      CFC.sqrt (A - (lam₀ : ℂ) • B) * B⁻¹ * CFC.sqrt (A - (lam₀ : ℂ) • B) := by rfl

/-- `pencilReducedMatrix A B lam₀` is Hermitian whenever `B` is Hermitian. -/
theorem isHermitian_pencilReducedMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (lam₀ : ℝ) :
    (pencilReducedMatrix A B lam₀).IsHermitian := by
  have hB_inv : B⁻¹.IsHermitian := by rw [IsHermitian, conjTranspose_nonsing_inv, hB.eq]
  exact isHermitian_sqrt_mul_mul_sqrt (A - (lam₀ : ℂ) • B) hB_inv

/-- Nondecreasing positive-type eigenvalues `λ₁⁺ ≤ ⋯ ≤ λ_{kPos}⁺` of a Hermitian pencil `A - λ B`
relative to separating parameter `lam₀`. -/
noncomputable def pencilEigenvaluesPos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ} (hB : B.IsHermitian)
    {kPos kNeg : ℕ} (hcard : Fintype.card ι = kPos + kNeg) (lam₀ : ℝ) (i : Fin kPos) : ℝ :=
  lam₀ + (isHermitian_pencilReducedMatrix A hB lam₀).eigenvalues₀
    ((Fin.castAdd kNeg i.rev).cast hcard.symm)

/-- Nonincreasing negative-type eigenvalues `λ₁⁻ ≥ ⋯ ≥ λ_{kNeg}⁻` of a Hermitian pencil `A - λ B`
relative to separating parameter `lam₀`. -/
noncomputable def pencilEigenvaluesNeg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ} (hB : B.IsHermitian)
    {kPos kNeg : ℕ} (hcard : Fintype.card ι = kPos + kNeg) (lam₀ : ℝ) (j : Fin kNeg) : ℝ :=
  lam₀ + (isHermitian_pencilReducedMatrix A hB lam₀).eigenvalues₀
    ((Fin.natAdd kPos j).cast hcard.symm)

lemma pencilEigenvaluesPos_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ} (hB : B.IsHermitian)
    {kPos kNeg : ℕ} (hcard : Fintype.card ι = kPos + kNeg) (lam₀ : ℝ) (i : Fin kPos) :
    pencilEigenvaluesPos A hB hcard lam₀ i =
      lam₀ + (isHermitian_pencilReducedMatrix A hB lam₀).eigenvalues₀
        ((Fin.castAdd kNeg i.rev).cast hcard.symm) := by rfl

lemma pencilEigenvaluesNeg_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ} (hB : B.IsHermitian)
    {kPos kNeg : ℕ} (hcard : Fintype.card ι = kPos + kNeg) (lam₀ : ℝ) (j : Fin kNeg) :
    pencilEigenvaluesNeg A hB hcard lam₀ j =
      lam₀ + (isHermitian_pencilReducedMatrix A hB lam₀).eigenvalues₀
        ((Fin.natAdd kPos j).cast hcard.symm) := by rfl

/-- `pencilEigenvaluesPos` is monotone (`λ₁⁺ ≤ ⋯ ≤ λ_{kPos}⁺`). -/
theorem monotone_pencilEigenvaluesPos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ} (hB : B.IsHermitian)
    {kPos kNeg : ℕ} (hcard : Fintype.card ι = kPos + kNeg) (lam₀ : ℝ) :
    Monotone (pencilEigenvaluesPos A hB hcard lam₀) := fun i₁ i₂ hi ↦ by
  rw [pencilEigenvaluesPos_def, pencilEigenvaluesPos_def]
  have hidx : ((Fin.castAdd kNeg i₂.rev).cast hcard.symm : Fin (Fintype.card ι)) ≤
      (Fin.castAdd kNeg i₁.rev).cast hcard.symm := by
    have hrev : i₂.rev ≤ i₁.rev := Fin.rev_anti hi
    simpa [Fin.le_iff_val_le_val] using hrev
  linarith [(isHermitian_pencilReducedMatrix A hB lam₀).eigenvalues₀_antitone hidx]

/-- `pencilEigenvaluesNeg` is antitone (`λ₁⁻ ≥ ⋯ ≥ λ_{kNeg}⁻`). -/
theorem antitone_pencilEigenvaluesNeg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ} (hB : B.IsHermitian)
    {kPos kNeg : ℕ} (hcard : Fintype.card ι = kPos + kNeg) (lam₀ : ℝ) :
    Antitone (pencilEigenvaluesNeg A hB hcard lam₀) := fun j₁ j₂ hj ↦ by
  rw [pencilEigenvaluesNeg_def, pencilEigenvaluesNeg_def]
  have hidx : ((Fin.natAdd kPos j₁).cast hcard.symm : Fin (Fintype.card ι)) ≤
      (Fin.natAdd kPos j₂).cast hcard.symm := by change kPos + (j₁ : ℕ) ≤ kPos + (j₂ : ℕ); omega
  linarith [(isHermitian_pencilReducedMatrix A hB lam₀).eigenvalues₀_antitone hidx]

private lemma norm_sq_eq_re_inner_complex {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) : ‖v‖ ^ 2 = RCLike.re ⟪v, v⟫_ℂ := by
  rw [inner_self_eq_norm_sq_to_K]; simp [sq]

private lemma eigenvalues₀_eq_of_unitary_cols {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {m : ℕ} (hm : Fintype.card ι = m)
    {W : Matrix ι (Fin m) ℂ} (hW : Wᴴ * W = 1) {μ : Fin m → ℝ} (hμ : Antitone μ)
    (hHW : H * W = W * diagonal (fun k ↦ (μ k : ℂ))) (k : Fin m) :
    hH.eigenvalues₀ (k.cast hm.symm) = μ k := by
  have hWW : W * Wᴴ = 1 := mul_right_inv_of_left_inv (by rw [hm, Fintype.card_fin]) hW
  let eL : EuclideanSpace ℂ (Fin m) ≃ₗ[ℂ] EuclideanSpace ℂ ι :=
    { toFun := W.toEuclideanLin, map_add' := map_add _, map_smul' := map_smul _,
      invFun := Wᴴ.toEuclideanLin,
      left_inv := fun x ↦ by ext k'; simp [toEuclideanLin, mulVec_mulVec, hW],
      right_inv := fun y ↦ by ext a; simp [toEuclideanLin, mulVec_mulVec, hWW] }
  have hnorm : ∀ x : EuclideanSpace ℂ (Fin m), ‖eL x‖ = ‖x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_re_inner_complex, norm_sq_eq_re_inner_complex]; congr 1
    have h1 : (1 : Matrix ι ι ℂ).toEuclideanLin (W.toEuclideanLin x) = W.toEuclideanLin x := by
      ext a; simp [toEuclideanLin]
    calc ⟪eL x, eL x⟫_ℂ
        = ⟪W.toEuclideanLin x, (1 : Matrix ι ι ℂ).toEuclideanLin (W.toEuclideanLin x)⟫_ℂ := by
            rw [h1]; rfl
      _ = ⟪x, (Wᴴ * (1 : Matrix ι ι ℂ) * W).toEuclideanLin x⟫_ℂ :=
            Matrix.inner_toEuclideanLin_toEuclideanLin W (1 : Matrix ι ι ℂ) x
      _ = ⟪x, x⟫_ℂ := by rw [Matrix.mul_one, hW]; congr 1; ext k'; simp [toEuclideanLin]
  let w : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ ι) :=
    (EuclideanSpace.basisFun (Fin m) ℂ).map { eL with norm_map' := hnorm }
  have hw_eig : ∀ j : Fin m, H.toEuclideanLin (w j) = (μ j : ℂ) • w j := fun j ↦ by
    ext a
    have hcol : (w j).ofLp = fun b ↦ W b j := by
      ext b; simp [w, eL, toEuclideanLin, EuclideanSpace.basisFun_apply]
    change (H *ᵥ (w j).ofLp) a = (μ j : ℂ) * (w j).ofLp a
    rw [hcol]
    have h := congr_arg (fun M ↦ M a j) hHW
    rw [Matrix.mul_apply, mul_diagonal] at h
    simpa only [mulVec, dotProduct, mul_comm (μ j : ℂ)] using h
  have hsymm : (toEuclideanLin H).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hH
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ ι) = m := finrank_euclideanSpace.trans hm
  exact (hsymm.eigenvalues_cast hfin finrank_euclideanSpace hm.symm k).symm.trans
    (congr_fun (hsymm.eigenvalues_eq_of_eigenbasis hfin w hμ hw_eig) k)

/-- If a Hermitian matrix `D : Matrix (Fin k) (Fin k) ℂ` is unitarily diagonalized as
`Uᴴ * D * U = diagonal (Complex.ofReal ∘ ω)` with `Uᴴ * U = 1` and `Antitone ω`, then its
canonical sorted eigenvalues equal `ω`. -/
theorem eigenvalues₀_cast_eq_of_unitary_diagonal {k : ℕ}
    {D U : Matrix (Fin k) (Fin k) ℂ} (hD : D.IsHermitian) (hU : Uᴴ * U = 1)
    {ω : Fin k → ℝ} (hω : Antitone ω)
    (hUD : Uᴴ * D * U = diagonal (fun i ↦ (ω i : ℂ))) (i : Fin k) :
    hD.eigenvalues₀ (i.cast (Fintype.card_fin k).symm) = ω i := by
  have hDU : D * U = U * diagonal (fun j ↦ (ω j : ℂ)) := by
    calc D * U = (U * Uᴴ) * (D * U) := by rw [mul_eq_one_comm.mp hU, Matrix.one_mul]
      _ = U * diagonal (fun j ↦ (ω j : ℂ)) := by rw [← hUD]; simp only [Matrix.mul_assoc]
  exact eigenvalues₀_eq_of_unitary_cols hD (Fintype.card_fin k) hU hω hDU i

private lemma pencilEigenvalues_eq_of_congruence_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hB : B.IsHermitian) {kPos kNeg : ℕ}
    (hcard : Fintype.card ι = kPos + kNeg) {lam₀ : ℝ}
    {U : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ} {lamPos : Fin kPos → ℝ} {lamNeg : Fin kNeg → ℝ}
    (hmonoPos : Monotone lamPos) (hltPos : ∀ i, lam₀ < lamPos i)
    (hantiNeg : Antitone lamNeg) (hltNeg : ∀ j, lamNeg j < lam₀)
    (hUB : Uᴴ * B * U = indefiniteJ kPos kNeg)
    (hUA : Uᴴ * A * U = Matrix.fromBlocks (diagonal fun i ↦ (lamPos i : ℂ)) 0 0
      (diagonal fun j ↦ -(lamNeg j : ℂ))) :
    pencilEigenvaluesPos A hB hcard lam₀ = lamPos ∧
      pencilEigenvaluesNeg A hB hcard lam₀ = lamNeg := by
  let S : Matrix ι ι ℂ := A - (lam₀ : ℂ) • B
  let δPos : Fin kPos → ℝ := fun i ↦ lamPos i - lam₀
  let δNeg : Fin kNeg → ℝ := fun j ↦ lam₀ - lamNeg j
  have hδPos : ∀ i, 0 < δPos i := fun i ↦ sub_pos.mpr (hltPos i)
  have hδNeg : ∀ j, 0 < δNeg j := fun j ↦ sub_pos.mpr (hltNeg j)
  obtain ⟨-, hU_invR⟩ := inv_of_conjTranspose_mul_eq_indefiniteJ hcard hUB
  let U_inv : Matrix (Fin kPos ⊕ Fin kNeg) ι ℂ := indefiniteJ kPos kNeg * Uᴴ * B
  have hUS : Uᴴ * S * U =
      diagonal (Sum.elim (fun i ↦ (δPos i : ℂ)) (fun j ↦ (δNeg j : ℂ))) := by
    rw [show S = A - (lam₀ : ℂ) • B from rfl, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, hUA, hUB, indefiniteJ_def]
    ext (i | j) (i' | j')
    · by_cases h : i = i' <;> simp [h, δPos]
    · simp
    · simp
    · by_cases h : j = j'
      · subst h; simp [δNeg]; ring
      · simp [h]
  have hS_psd : S.PosSemidef := by
    have hdiag_psd : (diagonal (Sum.elim (fun i ↦ (δPos i : ℂ))
        (fun j ↦ (δNeg j : ℂ)))).PosSemidef := by
      rw [posSemidef_diagonal_iff]; rintro (i | j) <;> simp [(hδPos _).le, (hδNeg _).le]
    have hS_eq : S = U_invᴴ * (Uᴴ * S * U) * U_inv := by
      calc S = (U * U_inv)ᴴ * S * (U * U_inv) := by rw [hU_invR]; simp
        _ = U_invᴴ * (Uᴴ * S * U) * U_inv := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [hS_eq, hUS]; exact hdiag_psd.conjTranspose_mul_mul_same U_inv
  let R : Matrix ι ι ℂ := CFC.sqrt S
  have hR_herm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S hS_psd.nonneg
  have hB_inv : B⁻¹ = U * indefiniteJ kPos kNeg * Uᴴ := by
    have hmul : (U * indefiniteJ kPos kNeg * Uᴴ) * B = 1 := by
      simpa only [Matrix.mul_assoc] using hU_invR
    calc B⁻¹ = ((U * indefiniteJ kPos kNeg * Uᴴ) * B) * B⁻¹ := by rw [hmul, Matrix.one_mul]
      _ = U * indefiniteJ kPos kNeg * Uᴴ := by
            rw [Matrix.mul_assoc, mul_nonsing_inv B (isUnit_det_of_left_inverse hmul),
              Matrix.mul_one]
  let dinv : Fin kPos ⊕ Fin kNeg → ℂ :=
    Sum.elim (fun i ↦ (((Real.sqrt (δPos i))⁻¹ : ℝ) : ℂ))
      (fun j ↦ (((Real.sqrt (δNeg j))⁻¹ : ℝ) : ℂ))
  let Wsum : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ := R * U * diagonal dinv
  have hWsum_unit : Wsumᴴ * Wsum = 1 := by
    calc Wsumᴴ * Wsum
        = (diagonal dinv)ᴴ * (Uᴴ * (R * R) * U) * diagonal dinv := by
            simp only [Wsum, conjTranspose_mul, hR_herm.eq, Matrix.mul_assoc]
      _ = 1 := by
            rw [hR_sq, hUS, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal,
              ← diagonal_one]
            congr 1; ext (i | j)
            · simp only [Pi.star_apply, dinv, Sum.elim_inl, RCLike.star_def, Complex.conj_ofReal]
              exact_mod_cast inv_sqrt_mul_self_inv_sqrt (hδPos i)
            · simp only [Pi.star_apply, dinv, Sum.elim_inr, RCLike.star_def, Complex.conj_ofReal]
              exact_mod_cast inv_sqrt_mul_self_inv_sqrt (hδNeg j)
  have hWsum_right : Wsum * Wsumᴴ = 1 :=
    mul_right_inv_of_left_inv (by simp [hcard]) hWsum_unit
  let dEig : Fin kPos ⊕ Fin kNeg → ℝ := Sum.elim (fun i ↦ δPos i) (fun j ↦ -δNeg j)
  have hH₀_eq : pencilReducedMatrix A B lam₀ = R * (U * indefiniteJ kPos kNeg * Uᴴ) * R := by
    rw [pencilReducedMatrix_def, hB_inv]
  have hWsum_H₀ : Wsumᴴ * pencilReducedMatrix A B lam₀ * Wsum =
      diagonal (fun x ↦ (dEig x : ℂ)) := by
    calc Wsumᴴ * pencilReducedMatrix A B lam₀ * Wsum
        = (diagonal dinv)ᴴ * (Uᴴ * (R * R) * U) * indefiniteJ kPos kNeg *
            (Uᴴ * (R * R) * U) * diagonal dinv := by
            rw [hH₀_eq]; simp only [Wsum, conjTranspose_mul, hR_herm.eq, Matrix.mul_assoc]
      _ = diagonal (fun x ↦ (dEig x : ℂ)) := by
            rw [hR_sq, hUS, indefiniteJ_eq_diagonal, diagonal_conjTranspose, diagonal_mul_diagonal,
              diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
            congr 1; ext (i | j)
            · have hr : (Real.sqrt (δPos i))⁻¹ * δPos i * 1 * δPos i *
                  (Real.sqrt (δPos i))⁻¹ = δPos i := by
                linear_combination δPos i * inv_sqrt_mul_self_inv_sqrt (hδPos i)
              simp only [Pi.star_apply, dinv, dEig, Sum.elim_inl, RCLike.star_def,
                Complex.conj_ofReal]
              exact_mod_cast hr
            · have hr : (Real.sqrt (δNeg j))⁻¹ * δNeg j * (-1) * δNeg j *
                  (Real.sqrt (δNeg j))⁻¹ = -δNeg j := by
                linear_combination -δNeg j * inv_sqrt_mul_self_inv_sqrt (hδNeg j)
              simp only [Pi.star_apply, dinv, dEig, Sum.elim_inr, RCLike.star_def,
                Complex.conj_ofReal]
              exact_mod_cast hr
  let eOrd : Fin (kPos + kNeg) ≃ Fin kPos ⊕ Fin kNeg :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr Fin.revPerm (Equiv.refl (Fin kNeg)))
  let W : Matrix ι (Fin (kPos + kNeg)) ℂ := Wsum.submatrix id eOrd
  let μ : Fin (kPos + kNeg) → ℝ := dEig ∘ eOrd
  have hW_unit : Wᴴ * W = 1 := conjTranspose_submatrix_mul_self Wsum eOrd hWsum_unit
  have hH₀Wsum : pencilReducedMatrix A B lam₀ * Wsum =
      Wsum * diagonal (fun x ↦ (dEig x : ℂ)) := by
    calc pencilReducedMatrix A B lam₀ * Wsum
        = (Wsum * Wsumᴴ) * (pencilReducedMatrix A B lam₀ * Wsum) := by
            rw [hWsum_right, Matrix.one_mul]
      _ = Wsum * diagonal (fun x ↦ (dEig x : ℂ)) := by
            rw [← hWsum_H₀]; simp only [Matrix.mul_assoc]
  have hH₀W : pencilReducedMatrix A B lam₀ * W = W * diagonal (fun k ↦ (μ k : ℂ)) := by
    ext a k; have h := congr_arg (fun M ↦ M a (eOrd k)) hH₀Wsum; rw [mul_diagonal] at h ⊢; exact h
  have hμ_inl : ∀ i : Fin kPos, μ (Fin.castAdd kNeg i) = δPos i.rev := fun i ↦ by
    simp [μ, eOrd, finSumFinEquiv_symm_apply_castAdd, dEig]
  have hμ_inr : ∀ j : Fin kNeg, μ (Fin.natAdd kPos j) = -δNeg j := fun j ↦ by
    simp [μ, eOrd, finSumFinEquiv_symm_apply_natAdd, dEig]
  have hμ_anti : Antitone μ := by
    intro k₁ k₂ hk
    obtain ⟨i₁ | j₁, rfl⟩ := finSumFinEquiv.surjective k₁ <;>
      obtain ⟨i₂ | j₂, rfl⟩ := finSumFinEquiv.surjective k₂ <;>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at hk ⊢
    · rw [hμ_inl, hμ_inl]; dsimp [δPos]
      linarith [hmonoPos (Fin.rev_anti (Fin.le_iff_val_le_val.mpr hk))]
    · rw [hμ_inl, hμ_inr]; linarith [hδPos i₁.rev, hδNeg j₂]
    · simp only [Fin.le_iff_val_le_val, Fin.val_natAdd, Fin.val_castAdd] at hk; omega
    · rw [hμ_inr, hμ_inr]; dsimp [δNeg]
      simp only [Fin.le_iff_val_le_val, Fin.val_natAdd] at hk
      have hj : j₁ ≤ j₂ := Fin.le_iff_val_le_val.mpr (by omega)
      linarith [hantiNeg hj]
  have heig := eigenvalues₀_eq_of_unitary_cols (isHermitian_pencilReducedMatrix A hB lam₀)
    hcard hW_unit hμ_anti hH₀W
  refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
  · rw [pencilEigenvaluesPos_def, heig (Fin.castAdd kNeg i.rev), hμ_inl, Fin.rev_rev]; simp [δPos]
  · rw [pencilEigenvaluesNeg_def, heig (Fin.natAdd kPos j), hμ_inr]; simp [δNeg]

/-- Any simultaneous `indefiniteJ`-congruence diagonalizer with monotone positive-type eigenvalues
`> lam₀` and antitone negative-type eigenvalues `< lam₀` computes `pencilEigenvaluesPos`. -/
theorem pencilEigenvaluesPos_eq_of_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hB : B.IsHermitian) {kPos kNeg : ℕ}
    (hcard : Fintype.card ι = kPos + kNeg) {lam₀ : ℝ}
    {U : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ} {lamPos : Fin kPos → ℝ} {lamNeg : Fin kNeg → ℝ}
    (hmonoPos : Monotone lamPos) (hltPos : ∀ i, lam₀ < lamPos i)
    (hantiNeg : Antitone lamNeg) (hltNeg : ∀ j, lamNeg j < lam₀)
    (hUB : Uᴴ * B * U = indefiniteJ kPos kNeg)
    (hUA : Uᴴ * A * U = Matrix.fromBlocks (diagonal fun i ↦ (lamPos i : ℂ)) 0 0
      (diagonal fun j ↦ -(lamNeg j : ℂ))) :
    pencilEigenvaluesPos A hB hcard lam₀ = lamPos :=
  (pencilEigenvalues_eq_of_congruence_aux hB hcard hmonoPos hltPos hantiNeg hltNeg hUB hUA).1

/-- Any simultaneous `indefiniteJ`-congruence diagonalizer with monotone positive-type eigenvalues
`> lam₀` and antitone negative-type eigenvalues `< lam₀` computes `pencilEigenvaluesNeg`. -/
theorem pencilEigenvaluesNeg_eq_of_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hB : B.IsHermitian) {kPos kNeg : ℕ}
    (hcard : Fintype.card ι = kPos + kNeg) {lam₀ : ℝ}
    {U : Matrix ι (Fin kPos ⊕ Fin kNeg) ℂ} {lamPos : Fin kPos → ℝ} {lamNeg : Fin kNeg → ℝ}
    (hmonoPos : Monotone lamPos) (hltPos : ∀ i, lam₀ < lamPos i)
    (hantiNeg : Antitone lamNeg) (hltNeg : ∀ j, lamNeg j < lam₀)
    (hUB : Uᴴ * B * U = indefiniteJ kPos kNeg)
    (hUA : Uᴴ * A * U = Matrix.fromBlocks (diagonal fun i ↦ (lamPos i : ℂ)) 0 0
      (diagonal fun j ↦ -(lamNeg j : ℂ))) :
    pencilEigenvaluesNeg A hB hcard lam₀ = lamNeg :=
  (pencilEigenvalues_eq_of_congruence_aux hB hcard hmonoPos hltPos hantiNeg hltNeg hUB hUA).2

/-- When `(A - lam₀ • B).PosDef`, every positive-type pencil eigenvalue strictly exceeds `lam₀`. -/
theorem lt_pencilEigenvaluesPos_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hB : B.IsHermitian) (hB_det : IsUnit B.det)
    {kPos kNeg : ℕ} (hcard : Fintype.card ι = kPos + kNeg)
    (hsig : hB.signature = (kPos : ℤ) - kNeg) {lam₀ : ℝ}
    (hP : (A - (lam₀ : ℂ) • B).PosDef) (i : Fin kPos) :
    lam₀ < pencilEigenvaluesPos A hB hcard lam₀ i := by
  obtain ⟨U₀, -, lamPos, lamNeg, -, -, hmonoPos, hltPos, hantiNeg, hltNeg, hUB, hUA, -⟩ :=
    exists_pencil_congruence_of_posDef hB hB_det hcard hsig hP
  rw [pencilEigenvaluesPos_eq_of_congruence hB hcard hmonoPos hltPos hantiNeg hltNeg hUB hUA]
  exact hltPos i

/-- When `(A - lam₀ • B).PosDef`, every negative-type pencil eigenvalue is strictly below `lam₀`. -/
theorem pencilEigenvaluesNeg_lt_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hB : B.IsHermitian) (hB_det : IsUnit B.det)
    {kPos kNeg : ℕ} (hcard : Fintype.card ι = kPos + kNeg)
    (hsig : hB.signature = (kPos : ℤ) - kNeg) {lam₀ : ℝ}
    (hP : (A - (lam₀ : ℂ) • B).PosDef) (j : Fin kNeg) :
    pencilEigenvaluesNeg A hB hcard lam₀ j < lam₀ := by
  obtain ⟨U₀, -, lamPos, lamNeg, -, -, hmonoPos, hltPos, hantiNeg, hltNeg, hUB, hUA, -⟩ :=
    exists_pencil_congruence_of_posDef hB hB_det hcard hsig hP
  rw [pencilEigenvaluesNeg_eq_of_congruence hB hcard hmonoPos hltPos hantiNeg hltNeg hUB hUA]
  exact hltNeg j

end Papers.arxiv_2503_07965
