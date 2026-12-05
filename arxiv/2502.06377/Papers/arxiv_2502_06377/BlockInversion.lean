module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ann Paterson, Jennifer Pestana, Victorita
   Dolean, "An Iterative Block Matrix Inversion (IBMI) Algorithm for Symmetric Positive Definite
   Matrices with Applications to Covariance Matrices", arXiv:2502.06377,
   https://arxiv.org/abs/2502.06377, DOI: https://doi.org/10.1137/25m1732076. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Topology.Algebra.Ring.Real

import PaperLib.NumericalAnalysis.LinearAlgebra.SchurMultigrid
import Mathlib.Algebra.Order.Star.Real

/-!
# Block Extraction, Exact Block Inversion, and Single IBMI Step (`arXiv:2502.06377`, Section 2.1)

Formalization of Section 2.1 of Paterson, Pestana, and Dolean (*An Iterative Block Matrix Inversion
(IBMI) Algorithm for Symmetric Positive Definite Matrices with Applications to Covariance
Matrices*, `arXiv:2502.06377`):
1. **Block extraction and partition permutation matrices**: `SubIn`, `SubOut`, `partEquiv`,
   `partMatrix`, `permEquiv` / `permEquivFin`, `permMatrix` / `permMatrixFin`, `subIn`, `subOut`,
   `subInOut`, `subOutIn`, and `schurOut`.
2. **Exact block matrix inversion** (`\eqref{BMIQ}`): positive definiteness of `subIn`, `subOut`,
   and `schurOut`, together with `posDef_inv_block_formula`, `subOut_inv`, `subIn_inv`,
   `subInOut_inv`, and `subOutIn_inv`.
3. **Single IBMI step** (`\eqref{eq:IBMI}`): `ibmiBlock` and `ibmiStep`, block extraction,
   continuity, exact reproduction at `subOut A⁻¹ I`, `isSymm_ibmiStep`, and `posDef_ibmiStep`.

## Main declarations

- Block extraction and permutations: `SubIn`, `SubOut`, `partEquiv`, `partMatrix`,
  `partMatrix_mul_transpose`, `transpose_mul_partMatrix`, `isUnit_partMatrix`, `blockOrderEquiv`,
  `permEquiv`, `permMatrix`, `isUnit_permMatrix`, `permEquivFin`, `permMatrixFin`,
  `isUnit_permMatrixFin`, `subIn`, `subOut`, `subInOut`, `subOutIn`, `schurOut`,
  `partMatrix_mul_mul_transpose`, `transpose_partMatrix_mul_fromBlocks_mul`,
  `permMatrixFin_mul_mul_transpose`.
- Exact block matrix inversion: `posDef_subIn`, `posDef_subOut`, `posDef_schurOut`, `subOut_inv`,
  `posDef_inv_block_formula`, `subIn_inv`, `subInOut_inv`, `subOutIn_inv`.
- Single IBMI step: `ibmiBlock`, `ibmiStep`, `ibmiStep_def`, `partMatrix_mul_ibmiStep`,
  `subIn_ibmiStep`, `subOut_ibmiStep`, `subInOut_ibmiStep`, `subOutIn_ibmiStep`,
  `continuous_ibmiBlock`, `continuous_ibmiStep`, `ibmiStep_subOut_inv`, `ibmiStep_schurOut_inv`,
  `isSymm_ibmiBlock`, `isSymm_ibmiStep`, `posDef_fromBlocks_diag`, `posDef_ibmiBlock`,
  `posDef_ibmiStep`.

## Source correspondence

- `Revised_IBMI_Paper.tex` (`arXiv:2502.06377`):
  - Section 2.1, Eq. (2.1) and `\eqref{BMIQ}` (lines 199--229): `partMatrix_mul_mul_transpose`,
    `permMatrixFin_mul_mul_transpose`, `posDef_schurOut`, `posDef_inv_block_formula`,
    `subOut_inv`, `subIn_inv`, `subInOut_inv`, `subOutIn_inv`.
  - Section 2.1, `\eqref{eq:IBMI}` (lines 238--248): `ibmiBlock`, `ibmiStep`, `isSymm_ibmiStep`,
    `posDef_ibmiStep`, `ibmiStep_subOut_inv`.

## Formalization Notes

None in Section 2.1.
-/

public section

namespace Papers.arxiv_2502_06377

open Matrix

/-! ### 1. Block extraction and partition permutation matrices -/

section PartitionBlocks

variable {ι : Type*}

/-- Subtype of indices belonging to `I : Finset ι`. -/
abbrev SubIn (I : Finset ι) := {i : ι // i ∈ I}

/-- Subtype of indices not belonging to `I : Finset ι`. -/
abbrev SubOut (I : Finset ι) := {i : ι // i ∉ I}

section PartitionEquiv
variable [DecidableEq ι]

/-- Canonical equivalence `SubIn I ⊕ SubOut I ≃ ι` splitting `ι` along membership in `I`. -/
def partEquiv (I : Finset ι) : SubIn I ⊕ SubOut I ≃ ι := Equiv.sumCompl (· ∈ I)

/-- Definitional formula for `partEquiv`. -/
theorem partEquiv_def (I : Finset ι) : partEquiv I = Equiv.sumCompl (· ∈ I) := by rfl

@[simp, grind =] theorem partEquiv_apply_inl (I : Finset ι) (i : SubIn I) :
    partEquiv I (Sum.inl i) = i.1 := by rfl

@[simp, grind =] theorem partEquiv_apply_inr (I : Finset ι) (i : SubOut I) :
    partEquiv I (Sum.inr i) = i.1 := by rfl

/-- Value of `(partEquiv I).symm i` when `i ∈ I`. -/
theorem partEquiv_symm_apply_of_mem {I : Finset ι} {i : ι} (hi : i ∈ I) :
    (partEquiv I).symm i = Sum.inl ⟨i, hi⟩ := Equiv.sumCompl_symm_apply_of_pos hi

/-- Value of `(partEquiv I).symm i` when `i ∉ I`. -/
theorem partEquiv_symm_apply_of_notMem {I : Finset ι} {i : ι} (hi : i ∉ I) :
    (partEquiv I).symm i = Sum.inr ⟨i, hi⟩ := Equiv.sumCompl_symm_apply_of_neg hi

@[simp, grind =] theorem partEquiv_symm_inl (I : Finset ι) (i : SubIn I) :
    (partEquiv I).symm i.1 = Sum.inl i := Equiv.sumCompl_symm_apply_pos i

@[simp, grind =] theorem partEquiv_symm_inr (I : Finset ι) (i : SubOut I) :
    (partEquiv I).symm i.1 = Sum.inr i := Equiv.sumCompl_symm_apply_neg i

/-- Orthogonal partition matrix `Matrix (SubIn I ⊕ SubOut I) ι ℝ` permuting rows so `I` precedes
`Iᶜ`. -/
def partMatrix (I : Finset ι) : Matrix (SubIn I ⊕ SubOut I) ι ℝ :=
  (partEquiv I).toPEquiv.toMatrix

/-- Definitional formula for `partMatrix`. -/
theorem partMatrix_def (I : Finset ι) : partMatrix I = (partEquiv I).toPEquiv.toMatrix := by rfl

@[simp, grind =] theorem partMatrix_apply (I : Finset ι) (i : SubIn I ⊕ SubOut I) (j : ι) :
    partMatrix I i j = if partEquiv I i = j then 1 else 0 := by
  simp [partMatrix_def, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- The transpose of `partMatrix I` is the `PEquiv` matrix of `(partEquiv I).symm`. -/
theorem transpose_partMatrix_eq_toMatrix (I : Finset ι) :
    (partMatrix I)ᵀ = (partEquiv I).symm.toPEquiv.toMatrix := by
  rw [partMatrix_def, ← PEquiv.toMatrix_symm, Equiv.toPEquiv_symm]

/-- Left multiplication by `partMatrix I` restricts rows along `partEquiv I`. -/
theorem partMatrix_mul_eq_submatrix [Fintype ι] {n : Type*} (I : Finset ι) (M : Matrix ι n ℝ) :
    partMatrix I * M = M.submatrix (partEquiv I) id := by
  rw [partMatrix_def, PEquiv.toMatrix_toPEquiv_mul]

/-- Right multiplication by `(partMatrix I)ᵀ` restricts columns along `partEquiv I`. -/
theorem mul_transpose_partMatrix_eq_submatrix [Fintype ι] {m : Type*} (I : Finset ι)
    (M : Matrix m ι ℝ) : M * (partMatrix I)ᵀ = M.submatrix id (partEquiv I) := by
  rw [transpose_partMatrix_eq_toMatrix, PEquiv.mul_toMatrix_toPEquiv, Equiv.symm_symm]

section FintypePartition
variable [Fintype ι]

/-- `partMatrix I * (partMatrix I)ᵀ = 1`. -/
@[simp, grind =] theorem partMatrix_mul_transpose (I : Finset ι) :
    partMatrix I * (partMatrix I)ᵀ = 1 := by
  rw [partMatrix_mul_eq_submatrix, transpose_partMatrix_eq_toMatrix]
  ext (i | i) (j | j) <;> simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Matrix.one_apply]

/-- `(partMatrix I)ᵀ * partMatrix I = 1`. -/
@[simp, grind =] theorem transpose_mul_partMatrix (I : Finset ι) :
    (partMatrix I)ᵀ * partMatrix I = 1 := by
  rw [transpose_partMatrix_eq_toMatrix, PEquiv.toMatrix_toPEquiv_mul]
  ext i j; simp [Matrix.one_apply]

/-- Conjugating `A` by `partMatrix I` reindexes both rows and columns by `partEquiv I`. -/
theorem partMatrix_mul_mul_transpose_eq_submatrix (I : Finset ι) (A : Matrix ι ι ℝ) :
    partMatrix I * A * (partMatrix I)ᵀ = A.submatrix (partEquiv I) (partEquiv I) := by
  rw [partMatrix_mul_eq_submatrix, mul_transpose_partMatrix_eq_submatrix,
    Matrix.submatrix_submatrix]
  rfl

/-- `(partMatrix I).mulVec` is injective. -/
theorem partMatrix_mulVec_injective (I : Finset ι) : Function.Injective (partMatrix I).mulVec := by
  intro x y h
  simpa only [mulVec_mulVec, transpose_mul_partMatrix, one_mulVec] using
    congr_arg ((partMatrix I)ᵀ *ᵥ ·) h

/-- `(partMatrix I)ᵀ.mulVec` is injective. -/
theorem transpose_partMatrix_mulVec_injective (I : Finset ι) :
    Function.Injective (partMatrix I)ᵀ.mulVec := by
  intro x y h
  simpa only [mulVec_mulVec, partMatrix_mul_transpose, one_mulVec] using
    congr_arg ((partMatrix I) *ᵥ ·) h

/-- `(partMatrix I).mulVec` is bijective. -/
theorem partMatrix_mulVec_bijective (I : Finset ι) : Function.Bijective (partMatrix I).mulVec :=
  ⟨partMatrix_mulVec_injective I, fun y ↦
    ⟨(partMatrix I)ᵀ *ᵥ y, by rw [mulVec_mulVec, partMatrix_mul_transpose, one_mulVec]⟩⟩

/-- `(partMatrix I).vecMul` is injective. -/
theorem partMatrix_vecMul_injective (I : Finset ι) : Function.Injective (partMatrix I).vecMul := by
  intro x y h
  simpa only [vecMul_vecMul, partMatrix_mul_transpose, vecMul_one] using
    congr_arg (· ᵥ* (partMatrix I)ᵀ) h

/-- Both `partMatrix I * (partMatrix I)ᵀ` and `(partMatrix I)ᵀ * partMatrix I` are units. -/
theorem isUnit_partMatrix (I : Finset ι) :
    IsUnit (partMatrix I * (partMatrix I)ᵀ) ∧ IsUnit ((partMatrix I)ᵀ * partMatrix I) := by
  rw [partMatrix_mul_transpose, transpose_mul_partMatrix]; exact ⟨isUnit_one, isUnit_one⟩

/-- `partMatrix I * A * (partMatrix I)ᵀ` is a unit if and only if `A` is a unit. -/
theorem isUnit_partMatrix_mul_mul_transpose_iff (I : Finset ι) (A : Matrix ι ι ℝ) :
    IsUnit (partMatrix I * A * (partMatrix I)ᵀ) ↔ IsUnit A := by
  rw [partMatrix_mul_mul_transpose_eq_submatrix, isUnit_submatrix_equiv]

/-- Inversion commutes with conjugation by `partMatrix I`. -/
theorem partMatrix_mul_inv_mul_transpose (I : Finset ι) (A : Matrix ι ι ℝ) :
    (partMatrix I * A * (partMatrix I)ᵀ)⁻¹ = partMatrix I * A⁻¹ * (partMatrix I)ᵀ := by
  rw [partMatrix_mul_mul_transpose_eq_submatrix, inv_submatrix_equiv,
    partMatrix_mul_mul_transpose_eq_submatrix]

/-- Conjugation by `partMatrix I` preserves matrix products. -/
theorem partMatrix_mul_mul_transpose_mul (I : Finset ι) (A B : Matrix ι ι ℝ) :
    partMatrix I * (A * B) * (partMatrix I)ᵀ =
      (partMatrix I * A * (partMatrix I)ᵀ) * (partMatrix I * B * (partMatrix I)ᵀ) := by
  calc
    partMatrix I * (A * B) * (partMatrix I)ᵀ
      = partMatrix I * (A * (1 : Matrix ι ι ℝ) * B) * (partMatrix I)ᵀ := by rw [Matrix.mul_one]
    _ = partMatrix I * (A * ((partMatrix I)ᵀ * partMatrix I) * B) * (partMatrix I)ᵀ := by
          rw [transpose_mul_partMatrix]
    _ = (partMatrix I * A * (partMatrix I)ᵀ) * (partMatrix I * B * (partMatrix I)ᵀ) := by
          simp only [Matrix.mul_assoc]

/-- `partMatrix I * A * (partMatrix I)ᵀ` is symmetric if and only if `A` is symmetric. -/
theorem isSymm_partMatrix_mul_mul_transpose_iff (I : Finset ι) (A : Matrix ι ι ℝ) :
    (partMatrix I * A * (partMatrix I)ᵀ).IsSymm ↔ A.IsSymm := by
  rw [partMatrix_mul_mul_transpose_eq_submatrix]
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix _⟩
  have h1 := congr_arg (submatrix · (partEquiv I).symm (partEquiv I).symm) h.eq
  ext i j; simpa [IsSymm] using congr_fun (congr_fun h1 i) j

/-- `partMatrix I * A * (partMatrix I)ᵀ` is positive definite if and only if `A` is positive
definite. -/
theorem posDef_partMatrix_mul_mul_transpose_iff (I : Finset ι) (A : Matrix ι ι ℝ) :
    (partMatrix I * A * (partMatrix I)ᵀ).PosDef ↔ A.PosDef := by
  rw [partMatrix_mul_mul_transpose_eq_submatrix]
  exact ⟨fun h ↦ by simpa using h.submatrix (partEquiv I).symm.injective,
    fun h ↦ h.submatrix (partEquiv I).injective⟩

/-- Conjugating `(partMatrix I)ᵀ * M * partMatrix I` by `partMatrix I` recovers `M`. -/
@[simp, grind =] theorem partMatrix_mul_transpose_partMatrix_mul (I : Finset ι)
    (M : Matrix (SubIn I ⊕ SubOut I) (SubIn I ⊕ SubOut I) ℝ) :
    partMatrix I * ((partMatrix I)ᵀ * M * partMatrix I) * (partMatrix I)ᵀ = M := by
  calc
    partMatrix I * ((partMatrix I)ᵀ * M * partMatrix I) * (partMatrix I)ᵀ
      = (partMatrix I * (partMatrix I)ᵀ) * M * (partMatrix I * (partMatrix I)ᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = M := by rw [partMatrix_mul_transpose, Matrix.one_mul, Matrix.mul_one]

/-- `(partMatrix I)ᵀ * M * partMatrix I` is positive definite if and only if `M` is positive
definite. -/
theorem posDef_transpose_partMatrix_mul_mul_iff (I : Finset ι)
    (M : Matrix (SubIn I ⊕ SubOut I) (SubIn I ⊕ SubOut I) ℝ) :
    ((partMatrix I)ᵀ * M * partMatrix I).PosDef ↔ M.PosDef := by
  rw [← posDef_partMatrix_mul_mul_transpose_iff I, partMatrix_mul_transpose_partMatrix_mul]

end FintypePartition
end PartitionEquiv

section LinearOrderPerm
variable [Fintype ι] [LinearOrder ι]

/-- Equivalence between `Fin (I.card + (Iᶜ).card)` and `SubIn I ⊕ SubOut I` ordering both parts
monotonically. -/
def blockOrderEquiv (I : Finset ι) : Fin (I.card + (Iᶜ).card) ≃ SubIn I ⊕ SubOut I :=
  finSumFinEquiv.symm.trans
    ((I.orderIsoOfFin rfl).toEquiv.sumCongr
      ((Iᶜ.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)))

/-- Definitional formula for `blockOrderEquiv`. -/
theorem blockOrderEquiv_def (I : Finset ι) :
    blockOrderEquiv I =
      finSumFinEquiv.symm.trans
        ((I.orderIsoOfFin rfl).toEquiv.sumCongr
          ((Iᶜ.orderIsoOfFin rfl).toEquiv.trans
            (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl))) := by rfl

/-- Permutation on `ι` placing the elements of `I` in increasing order before those of `Iᶜ`. -/
def permEquiv (I : Finset ι) : Equiv.Perm ι :=
  (((((Finset.univ : Finset ι).orderIsoOfFin Finset.card_univ).toEquiv.trans
    (Equiv.subtypeUnivEquiv Finset.mem_univ)).symm.trans
    (finCongr (Finset.card_add_card_compl I)).symm).trans
    (blockOrderEquiv I)).trans (partEquiv I)

/-- Definitional formula for `permEquiv`. -/
theorem permEquiv_def (I : Finset ι) :
    permEquiv I =
      (((((Finset.univ : Finset ι).orderIsoOfFin Finset.card_univ).toEquiv.trans
        (Equiv.subtypeUnivEquiv Finset.mem_univ)).symm.trans
        (finCongr (Finset.card_add_card_compl I)).symm).trans
        (blockOrderEquiv I)).trans (partEquiv I) := by rfl

/-- Square permutation matrix on `ι` ordering `I` before `Iᶜ`. -/
def permMatrix (I : Finset ι) : Matrix ι ι ℝ := (permEquiv I).permMatrix ℝ

/-- Definitional formula for `permMatrix`. -/
theorem permMatrix_def (I : Finset ι) : permMatrix I = (permEquiv I).permMatrix ℝ := by rfl

/-- `permMatrix I * (permMatrix I)ᵀ = 1`. -/
@[simp, grind =] theorem permMatrix_mul_transpose (I : Finset ι) :
    permMatrix I * (permMatrix I)ᵀ = 1 := by
  rw [permMatrix_def, transpose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- `(permMatrix I)ᵀ * permMatrix I = 1`. -/
@[simp, grind =] theorem transpose_mul_permMatrix (I : Finset ι) :
    (permMatrix I)ᵀ * permMatrix I = 1 := by
  rw [permMatrix_def, transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

/-- `permMatrix I` is a unit. -/
theorem isUnit_permMatrix (I : Finset ι) : IsUnit (permMatrix I) :=
  isUnit_iff_exists_inv.mpr ⟨(permMatrix I)ᵀ, permMatrix_mul_transpose I⟩

end LinearOrderPerm

section FinPerm

/-- Permutation on `Fin p` placing the elements of `I` in increasing order before `Iᶜ`. -/
def permEquivFin {p : ℕ} (I : Finset (Fin p)) : Equiv.Perm (Fin p) :=
  ((finCongr ((Finset.card_add_card_compl I).trans (Fintype.card_fin p))).symm.trans
    (blockOrderEquiv I)).trans (partEquiv I)

/-- Definitional formula for `permEquivFin`. -/
theorem permEquivFin_def {p : ℕ} (I : Finset (Fin p)) :
    permEquivFin I =
      ((finCongr ((Finset.card_add_card_compl I).trans (Fintype.card_fin p))).symm.trans
        (blockOrderEquiv I)).trans (partEquiv I) := by rfl

/-- `permEquivFin` coincides with `permEquiv` on `Fin p`. -/
theorem permEquivFin_eq_permEquiv {p : ℕ} (I : Finset (Fin p)) :
    permEquivFin I = permEquiv I := by
  have huniv :
      ∀ i : Fin (Fintype.card (Fin p)),
        ((Finset.univ : Finset (Fin p)).orderIsoOfFin Finset.card_univ i : Fin p) =
          finCongr (Fintype.card_fin p) i := by
    have hmono : StrictMono (finCongr (Fintype.card_fin p)) := fun _ _ h ↦ h
    have heq := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin p)))
      (k := Fintype.card (Fin p)) Finset.card_univ (fun _ ↦ Finset.mem_univ _) hmono
    intro i
    exact (Finset.coe_orderIsoOfFin_apply _ _ i).trans (congrFun heq i).symm
  refine Equiv.ext fun x ↦ ?_
  simp only [permEquivFin_def, permEquiv_def, Equiv.trans_apply]
  have h1 :
      (((Finset.univ : Finset (Fin p)).orderIsoOfFin Finset.card_univ).toEquiv.trans
        (Equiv.subtypeUnivEquiv Finset.mem_univ)).symm x =
        (finCongr (Fintype.card_fin p)).symm x := by
    apply ((Finset.univ : Finset (Fin p)).orderIsoOfFin Finset.card_univ).toEquiv.trans
      (Equiv.subtypeUnivEquiv Finset.mem_univ) |>.injective
    rw [Equiv.apply_symm_apply, Equiv.trans_apply]
    exact (huniv ((finCongr (Fintype.card_fin p)).symm x)).trans (by simp) |>.symm
  have h2 :
      (finCongr ((Finset.card_add_card_compl I).trans (Fintype.card_fin p))).symm x =
        (finCongr (Finset.card_add_card_compl I)).symm
          ((((Finset.univ : Finset (Fin p)).orderIsoOfFin Finset.card_univ).toEquiv.trans
            (Equiv.subtypeUnivEquiv Finset.mem_univ)).symm x) := by
    rw [h1]; ext; rfl
  rw [h2]

/-- For `k < I.card`, `permEquivFin I k` is the `k`-th smallest element of `I`. -/
theorem permEquivFin_apply_lt {p : ℕ} (I : Finset (Fin p)) {k : Fin p} (hk : k.val < I.card) :
    permEquivFin I k = I.orderEmbOfFin rfl ⟨k.val, hk⟩ := by
  have hcast :
      (finCongr ((Finset.card_add_card_compl I).trans (Fintype.card_fin p))).symm k =
        Fin.castAdd (Iᶜ).card ⟨k.val, hk⟩ := by ext; rfl
  simp only [permEquivFin_def, Equiv.trans_apply, hcast, blockOrderEquiv_def,
    finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl, RelIso.coe_fn_toEquiv,
    partEquiv_apply_inl, Finset.coe_orderIsoOfFin_apply]

/-- For `I.card ≤ k`, `permEquivFin I k` is the `(k - I.card)`-th smallest element of `Iᶜ`. -/
theorem permEquivFin_apply_ge {p : ℕ} (I : Finset (Fin p)) {k : Fin p} (hk : I.card ≤ k.val) :
    permEquivFin I k =
      Iᶜ.orderEmbOfFin rfl ⟨k.val - I.card, by
        have hp : I.card + (Iᶜ).card = p :=
          (Finset.card_add_card_compl I).trans (Fintype.card_fin p)
        omega⟩ := by
  have hp : I.card + (Iᶜ).card = p :=
    (Finset.card_add_card_compl I).trans (Fintype.card_fin p)
  have hlt : k.val - I.card < (Iᶜ).card := by omega
  have hcast :
      (finCongr ((Finset.card_add_card_compl I).trans (Fintype.card_fin p))).symm k =
        Fin.natAdd I.card ⟨k.val - I.card, hlt⟩ := by
    ext; simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
  simp only [permEquivFin_def, Equiv.trans_apply, hcast, blockOrderEquiv_def,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.subtypeEquivRight_apply, RelIso.coe_fn_toEquiv, partEquiv_apply_inr,
    Finset.coe_orderIsoOfFin_apply]

/-- Concrete `p × p` permutation matrix ordering `I` before `Iᶜ`. -/
def permMatrixFin {p : ℕ} (I : Finset (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  (permEquivFin I).permMatrix ℝ

/-- Definitional formula for `permMatrixFin`. -/
theorem permMatrixFin_def {p : ℕ} (I : Finset (Fin p)) :
    permMatrixFin I = (permEquivFin I).permMatrix ℝ := by rfl

/-- `permMatrixFin I` coincides with `permMatrix I`. -/
theorem permMatrixFin_eq_permMatrix {p : ℕ} (I : Finset (Fin p)) :
    permMatrixFin I = permMatrix I := by
  rw [permMatrixFin_def, permMatrix_def, permEquivFin_eq_permEquiv]

/-- `permMatrixFin I * (permMatrixFin I)ᵀ = 1`. -/
@[simp, grind =] theorem permMatrixFin_mul_transpose {p : ℕ} (I : Finset (Fin p)) :
    permMatrixFin I * (permMatrixFin I)ᵀ = 1 := by
  rw [permMatrixFin_eq_permMatrix, permMatrix_mul_transpose]

/-- `(permMatrixFin I)ᵀ * permMatrixFin I = 1`. -/
@[simp, grind =] theorem transpose_mul_permMatrixFin {p : ℕ} (I : Finset (Fin p)) :
    (permMatrixFin I)ᵀ * permMatrixFin I = 1 := by
  rw [permMatrixFin_eq_permMatrix, transpose_mul_permMatrix]

/-- `permMatrixFin I` is a unit. -/
theorem isUnit_permMatrixFin {p : ℕ} (I : Finset (Fin p)) : IsUnit (permMatrixFin I) := by
  rw [permMatrixFin_eq_permMatrix]; exact isUnit_permMatrix I

/-- `permMatrixFin I` factors as the ordering matrix on `SubIn I ⊕ SubOut I` times
`partMatrix I`. -/
theorem permMatrixFin_eq_mul_partMatrix {p : ℕ} (I : Finset (Fin p)) :
    permMatrixFin I =
      ((finCongr ((Finset.card_add_card_compl I).trans (Fintype.card_fin p))).symm.trans
        (blockOrderEquiv I)).toPEquiv.toMatrix * partMatrix I := by
  rw [permMatrixFin_def, Equiv.Perm.permMatrix, permEquivFin_def, Equiv.toPEquiv_trans,
    PEquiv.toMatrix_trans, partMatrix_def]

end FinPerm

section BlockExtractors
variable {R : Type*}

/-- Principal submatrix of `A` on index set `I`. -/
def subIn (A : Matrix ι ι R) (I : Finset ι) : Matrix (SubIn I) (SubIn I) R :=
  A.submatrix Subtype.val Subtype.val

/-- Principal submatrix of `A` on the complement of `I`. -/
def subOut (A : Matrix ι ι R) (I : Finset ι) : Matrix (SubOut I) (SubOut I) R :=
  A.submatrix Subtype.val Subtype.val

/-- Off-diagonal block of `A` with rows in `I` and columns outside `I`. -/
def subInOut (A : Matrix ι ι R) (I : Finset ι) : Matrix (SubIn I) (SubOut I) R :=
  A.submatrix Subtype.val Subtype.val

/-- Off-diagonal block of `A` with rows outside `I` and columns in `I`. -/
def subOutIn (A : Matrix ι ι R) (I : Finset ι) : Matrix (SubOut I) (SubIn I) R :=
  A.submatrix Subtype.val Subtype.val

/-- Schur complement of `subIn A I` in `A`:
`subOut A I - subOutIn A I * (subIn A I)⁻¹ * subInOut A I`. -/
noncomputable def schurOut [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (I : Finset ι) : Matrix (SubOut I) (SubOut I) R :=
  subOut A I - subOutIn A I * (subIn A I)⁻¹ * subInOut A I

/-- Definitional formula for `subIn`. -/
theorem subIn_def (A : Matrix ι ι R) (I : Finset ι) :
    subIn A I = A.submatrix Subtype.val Subtype.val := by rfl

/-- Definitional formula for `subOut`. -/
theorem subOut_def (A : Matrix ι ι R) (I : Finset ι) :
    subOut A I = A.submatrix Subtype.val Subtype.val := by rfl

/-- Definitional formula for `subInOut`. -/
theorem subInOut_def (A : Matrix ι ι R) (I : Finset ι) :
    subInOut A I = A.submatrix Subtype.val Subtype.val := by rfl

/-- Definitional formula for `subOutIn`. -/
theorem subOutIn_def (A : Matrix ι ι R) (I : Finset ι) :
    subOutIn A I = A.submatrix Subtype.val Subtype.val := by rfl

/-- Definitional formula for `schurOut`. -/
theorem schurOut_def [DecidableEq ι] [CommRing R] (A : Matrix ι ι R) (I : Finset ι) :
    schurOut A I = subOut A I - subOutIn A I * (subIn A I)⁻¹ * subInOut A I := by rfl

@[simp, grind =] theorem subIn_apply (A : Matrix ι ι R) (I : Finset ι) (i j : SubIn I) :
    subIn A I i j = A i.1 j.1 := by rfl

@[simp, grind =] theorem subOut_apply (A : Matrix ι ι R) (I : Finset ι) (i j : SubOut I) :
    subOut A I i j = A i.1 j.1 := by rfl

@[simp, grind =] theorem subInOut_apply (A : Matrix ι ι R) (I : Finset ι)
    (i : SubIn I) (j : SubOut I) : subInOut A I i j = A i.1 j.1 := by rfl

@[simp, grind =] theorem subOutIn_apply (A : Matrix ι ι R) (I : Finset ι)
    (i : SubOut I) (j : SubIn I) : subOutIn A I i j = A i.1 j.1 := by rfl

@[simp, grind =] theorem schurOut_apply [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (I : Finset ι) (i j : SubOut I) :
    schurOut A I i j = subOut A I i j - (subOutIn A I * (subIn A I)⁻¹ * subInOut A I) i j := by rfl

@[simp, grind =] theorem transpose_subIn (A : Matrix ι ι R) (I : Finset ι) :
    (subIn A I)ᵀ = subIn Aᵀ I := by rfl

@[simp, grind =] theorem transpose_subOut (A : Matrix ι ι R) (I : Finset ι) :
    (subOut A I)ᵀ = subOut Aᵀ I := by rfl

@[simp, grind =] theorem transpose_subInOut (A : Matrix ι ι R) (I : Finset ι) :
    (subInOut A I)ᵀ = subOutIn Aᵀ I := by rfl

@[simp, grind =] theorem transpose_subOutIn (A : Matrix ι ι R) (I : Finset ι) :
    (subOutIn A I)ᵀ = subInOut Aᵀ I := by rfl

@[simp, grind =] theorem transpose_schurOut [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (I : Finset ι) : (schurOut A I)ᵀ = schurOut Aᵀ I := by
  simp only [schurOut_def, transpose_sub, transpose_mul, transpose_subOut, transpose_subInOut,
    transpose_subOutIn, transpose_nonsing_inv, transpose_subIn, Matrix.mul_assoc]

@[simp, grind =] theorem conjTranspose_subIn [Star R] (A : Matrix ι ι R) (I : Finset ι) :
    (subIn A I)ᴴ = subIn Aᴴ I := by rfl

@[simp, grind =] theorem conjTranspose_subOut [Star R] (A : Matrix ι ι R) (I : Finset ι) :
    (subOut A I)ᴴ = subOut Aᴴ I := by rfl

@[simp, grind =] theorem conjTranspose_subInOut [Star R] (A : Matrix ι ι R) (I : Finset ι) :
    (subInOut A I)ᴴ = subOutIn Aᴴ I := by rfl

@[simp, grind =] theorem conjTranspose_subOutIn [Star R] (A : Matrix ι ι R) (I : Finset ι) :
    (subOutIn A I)ᴴ = subInOut Aᴴ I := by rfl

@[simp, grind =] theorem conjTranspose_schurOut [DecidableEq ι] [CommRing R]
    [StarRing R] (A : Matrix ι ι R) (I : Finset ι) : (schurOut A I)ᴴ = schurOut Aᴴ I := by
  simp only [schurOut_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_subOut,
    conjTranspose_subInOut, conjTranspose_subOutIn, conjTranspose_nonsing_inv,
    conjTranspose_subIn, Matrix.mul_assoc]

@[simp, grind =] theorem subIn_add [Add R] (A B : Matrix ι ι R) (I : Finset ι) :
    subIn (A + B) I = subIn A I + subIn B I := by rfl

@[simp, grind =] theorem subOut_add [Add R] (A B : Matrix ι ι R) (I : Finset ι) :
    subOut (A + B) I = subOut A I + subOut B I := by rfl

@[simp, grind =] theorem subInOut_add [Add R] (A B : Matrix ι ι R) (I : Finset ι) :
    subInOut (A + B) I = subInOut A I + subInOut B I := by rfl

@[simp, grind =] theorem subOutIn_add [Add R] (A B : Matrix ι ι R) (I : Finset ι) :
    subOutIn (A + B) I = subOutIn A I + subOutIn B I := by rfl

@[simp, grind =] theorem subIn_sub [Sub R] (A B : Matrix ι ι R) (I : Finset ι) :
    subIn (A - B) I = subIn A I - subIn B I := by rfl

@[simp, grind =] theorem subOut_sub [Sub R] (A B : Matrix ι ι R) (I : Finset ι) :
    subOut (A - B) I = subOut A I - subOut B I := by rfl

@[simp, grind =] theorem subInOut_sub [Sub R] (A B : Matrix ι ι R) (I : Finset ι) :
    subInOut (A - B) I = subInOut A I - subInOut B I := by rfl

@[simp, grind =] theorem subOutIn_sub [Sub R] (A B : Matrix ι ι R) (I : Finset ι) :
    subOutIn (A - B) I = subOutIn A I - subOutIn B I := by rfl

@[simp, grind =] theorem subIn_smul {α : Type*} [SMul α R] (c : α) (A : Matrix ι ι R)
    (I : Finset ι) : subIn (c • A) I = c • subIn A I := by rfl

@[simp, grind =] theorem subOut_smul {α : Type*} [SMul α R] (c : α) (A : Matrix ι ι R)
    (I : Finset ι) : subOut (c • A) I = c • subOut A I := by rfl

@[simp, grind =] theorem subInOut_smul {α : Type*} [SMul α R] (c : α) (A : Matrix ι ι R)
    (I : Finset ι) : subInOut (c • A) I = c • subInOut A I := by rfl

@[simp, grind =] theorem subOutIn_smul {α : Type*} [SMul α R] (c : α) (A : Matrix ι ι R)
    (I : Finset ι) : subOutIn (c • A) I = c • subOutIn A I := by rfl

@[simp, grind =] theorem subIn_zero [Zero R] (I : Finset ι) :
    subIn (0 : Matrix ι ι R) I = 0 := by rfl

@[simp, grind =] theorem subOut_zero [Zero R] (I : Finset ι) :
    subOut (0 : Matrix ι ι R) I = 0 := by rfl

@[simp, grind =] theorem subInOut_zero [Zero R] (I : Finset ι) :
    subInOut (0 : Matrix ι ι R) I = 0 := by rfl

@[simp, grind =] theorem subOutIn_zero [Zero R] (I : Finset ι) :
    subOutIn (0 : Matrix ι ι R) I = 0 := by rfl

@[simp, grind =] theorem subIn_one [DecidableEq ι] [Zero R] [One R] (I : Finset ι) :
    subIn (1 : Matrix ι ι R) I = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · rw [subIn_apply, Matrix.one_apply_ne (fun h ↦ hij (Subtype.ext h)), Matrix.one_apply_ne hij]

@[simp, grind =] theorem subOut_one [DecidableEq ι] [Zero R] [One R] (I : Finset ι) :
    subOut (1 : Matrix ι ι R) I = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · rw [subOut_apply, Matrix.one_apply_ne (fun h ↦ hij (Subtype.ext h)), Matrix.one_apply_ne hij]

@[simp, grind =] theorem subInOut_one [DecidableEq ι] [Zero R] [One R] (I : Finset ι) :
    subInOut (1 : Matrix ι ι R) I = 0 := by
  ext i j; have hne : (i : ι) ≠ j := fun h ↦ j.2 (h ▸ i.2)
  rw [subInOut_apply, Matrix.one_apply_ne hne, Matrix.zero_apply]

@[simp, grind =] theorem subOutIn_one [DecidableEq ι] [Zero R] [One R] (I : Finset ι) :
    subOutIn (1 : Matrix ι ι R) I = 0 := by
  ext i j; have hne : (i : ι) ≠ j := fun h ↦ i.2 (h ▸ j.2)
  rw [subOutIn_apply, Matrix.one_apply_ne hne, Matrix.zero_apply]

/-- Symmetry passes to `subIn`. -/
theorem isSymm_subIn {A : Matrix ι ι R} (hA : A.IsSymm) (I : Finset ι) :
    (subIn A I).IsSymm := by rw [IsSymm, transpose_subIn, hA.eq]

/-- Symmetry passes to `subOut`. -/
theorem isSymm_subOut {A : Matrix ι ι R} (hA : A.IsSymm) (I : Finset ι) :
    (subOut A I).IsSymm := by rw [IsSymm, transpose_subOut, hA.eq]

/-- Symmetry passes to `schurOut`. -/
theorem isSymm_schurOut [DecidableEq ι] [CommRing R]
    {A : Matrix ι ι R} (hA : A.IsSymm) (I : Finset ι) :
    (schurOut A I).IsSymm := by rw [IsSymm, transpose_schurOut, hA.eq]

/-- Continuity of `A ↦ subIn A I`. -/
theorem continuous_subIn [TopologicalSpace R] (I : Finset ι) :
    Continuous (fun A : Matrix ι ι R ↦ subIn A I) := by
  simp_rw [subIn_def]
  exact Continuous.matrix_submatrix (continuous_id : Continuous (fun A : Matrix ι ι R ↦ A))
    (Subtype.val : SubIn I → ι) (Subtype.val : SubIn I → ι)

/-- Continuity of `A ↦ subOut A I`. -/
theorem continuous_subOut [TopologicalSpace R] (I : Finset ι) :
    Continuous (fun A : Matrix ι ι R ↦ subOut A I) := by
  simp_rw [subOut_def]
  exact Continuous.matrix_submatrix (continuous_id : Continuous (fun A : Matrix ι ι R ↦ A))
    (Subtype.val : SubOut I → ι) (Subtype.val : SubOut I → ι)

/-- Continuity of `A ↦ subInOut A I`. -/
theorem continuous_subInOut [TopologicalSpace R] (I : Finset ι) :
    Continuous (fun A : Matrix ι ι R ↦ subInOut A I) := by
  simp_rw [subInOut_def]
  exact Continuous.matrix_submatrix (continuous_id : Continuous (fun A : Matrix ι ι R ↦ A))
    (Subtype.val : SubIn I → ι) (Subtype.val : SubOut I → ι)

/-- **Block partition identity**: conjugating `A` by `partMatrix I` yields
`fromBlocks (subIn A I) (subInOut A I) (subOutIn A I) (subOut A I)`. -/
theorem partMatrix_mul_mul_transpose [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (I : Finset ι) :
    partMatrix I * A * (partMatrix I)ᵀ =
      fromBlocks (subIn A I) (subInOut A I) (subOutIn A I) (subOut A I) := by
  rw [partMatrix_mul_mul_transpose_eq_submatrix]; ext (i | i) (j | j) <;> rfl

/-- **Inverse block reconstruction identity**: conjugating the `2 × 2` block form of `A` by
`(partMatrix I)ᵀ` recovers `A`. -/
theorem transpose_partMatrix_mul_fromBlocks_mul [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (I : Finset ι) :
    (partMatrix I)ᵀ * fromBlocks (subIn A I) (subInOut A I) (subOutIn A I) (subOut A I) *
        partMatrix I = A := by
  rw [← partMatrix_mul_mul_transpose]
  calc
    (partMatrix I)ᵀ * (partMatrix I * A * (partMatrix I)ᵀ) * partMatrix I
      = ((partMatrix I)ᵀ * partMatrix I) * A * ((partMatrix I)ᵀ * partMatrix I) := by
          simp only [Matrix.mul_assoc]
    _ = A := by rw [transpose_mul_partMatrix, Matrix.one_mul, Matrix.mul_one]

@[simp, grind =] theorem subIn_transpose_partMatrix_mul_fromBlocks_mul [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (B₁₁ : Matrix (SubIn I) (SubIn I) ℝ) (B₁₂ : Matrix (SubIn I) (SubOut I) ℝ)
    (B₂₁ : Matrix (SubOut I) (SubIn I) ℝ) (B₂₂ : Matrix (SubOut I) (SubOut I) ℝ) :
    subIn ((partMatrix I)ᵀ * fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ * partMatrix I) I = B₁₁ := by
  have h := congr_arg Matrix.toBlocks₁₁
    (partMatrix_mul_transpose_partMatrix_mul I (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂))
  rwa [partMatrix_mul_mul_transpose, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₁] at h

@[simp, grind =] theorem subOut_transpose_partMatrix_mul_fromBlocks_mul [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (B₁₁ : Matrix (SubIn I) (SubIn I) ℝ) (B₁₂ : Matrix (SubIn I) (SubOut I) ℝ)
    (B₂₁ : Matrix (SubOut I) (SubIn I) ℝ) (B₂₂ : Matrix (SubOut I) (SubOut I) ℝ) :
    subOut ((partMatrix I)ᵀ * fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ * partMatrix I) I = B₂₂ := by
  have h := congr_arg Matrix.toBlocks₂₂
    (partMatrix_mul_transpose_partMatrix_mul I (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂))
  rwa [partMatrix_mul_mul_transpose, toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₂₂] at h

@[simp, grind =] theorem subInOut_transpose_partMatrix_mul_fromBlocks_mul [Fintype ι]
    [DecidableEq ι] (I : Finset ι) (B₁₁ : Matrix (SubIn I) (SubIn I) ℝ)
    (B₁₂ : Matrix (SubIn I) (SubOut I) ℝ) (B₂₁ : Matrix (SubOut I) (SubIn I) ℝ)
    (B₂₂ : Matrix (SubOut I) (SubOut I) ℝ) :
    subInOut ((partMatrix I)ᵀ * fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ * partMatrix I) I = B₁₂ := by
  have h := congr_arg Matrix.toBlocks₁₂
    (partMatrix_mul_transpose_partMatrix_mul I (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂))
  rwa [partMatrix_mul_mul_transpose, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₁₂] at h

@[simp, grind =] theorem subOutIn_transpose_partMatrix_mul_fromBlocks_mul [Fintype ι]
    [DecidableEq ι] (I : Finset ι) (B₁₁ : Matrix (SubIn I) (SubIn I) ℝ)
    (B₁₂ : Matrix (SubIn I) (SubOut I) ℝ) (B₂₁ : Matrix (SubOut I) (SubIn I) ℝ)
    (B₂₂ : Matrix (SubOut I) (SubOut I) ℝ) :
    subOutIn ((partMatrix I)ᵀ * fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ * partMatrix I) I = B₂₁ := by
  have h := congr_arg Matrix.toBlocks₂₁
    (partMatrix_mul_transpose_partMatrix_mul I (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂))
  rwa [partMatrix_mul_mul_transpose, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₁] at h

/-- Conjugating `A` by `permMatrixFin I` produces the ordered `[I; Iᶜ]` reindexing of
`fromBlocks (subIn A I) (subInOut A I) (subOutIn A I) (subOut A I)`. -/
theorem permMatrixFin_mul_mul_transpose {p : ℕ} (I : Finset (Fin p))
    (A : Matrix (Fin p) (Fin p) ℝ) :
    permMatrixFin I * A * (permMatrixFin I)ᵀ =
      (fromBlocks (subIn A I) (subInOut A I) (subOutIn A I) (subOut A I)).submatrix
        ((finCongr ((Finset.card_add_card_compl I).trans (Fintype.card_fin p))).symm.trans
          (blockOrderEquiv I))
        ((finCongr ((Finset.card_add_card_compl I).trans (Fintype.card_fin p))).symm.trans
          (blockOrderEquiv I)) := by
  let E : Fin p ≃ SubIn I ⊕ SubOut I :=
    (finCongr ((Finset.card_add_card_compl I).trans (Fintype.card_fin p))).symm.trans
      (blockOrderEquiv I)
  have hPE : permMatrixFin I = E.toPEquiv.toMatrix * partMatrix I :=
    permMatrixFin_eq_mul_partMatrix I
  rw [hPE, transpose_mul, Matrix.mul_assoc (E.toPEquiv.toMatrix * partMatrix I) A,
    Matrix.mul_assoc E.toPEquiv.toMatrix (partMatrix I) (A * _),
    ← Matrix.mul_assoc (partMatrix I) A _, ← Matrix.mul_assoc (partMatrix I * A) (partMatrix I)ᵀ,
    partMatrix_mul_mul_transpose, ← Matrix.mul_assoc,
    PEquiv.toMatrix_toPEquiv_mul, ← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm,
    PEquiv.mul_toMatrix_toPEquiv, Equiv.symm_symm, Matrix.submatrix_submatrix]
  rfl

end BlockExtractors
end PartitionBlocks

/-! ### 2. Exact block matrix inversion -/

section ExactBlockInversion
variable {ι : Type*}

/-- The principal submatrix `subIn A I` of a positive-definite matrix is positive definite. -/
theorem posDef_subIn {R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    {A : Matrix ι ι R} (hA : A.PosDef) (I : Finset ι) : (subIn A I).PosDef :=
  hA.submatrix Subtype.val_injective

/-- The principal submatrix `subOut A I` of a positive-definite matrix is positive definite. -/
theorem posDef_subOut {R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    {A : Matrix ι ι R} (hA : A.PosDef) (I : Finset ι) : (subOut A I).PosDef :=
  hA.submatrix Subtype.val_injective

/-- The Schur complement `schurOut A I` of a real positive-definite matrix is positive
definite. -/
theorem posDef_schurOut [Finite ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (I : Finset ι) : (schurOut A I).PosDef := by
  have : Fintype ι := Fintype.ofFinite ι
  have hPA :
      (fromBlocks (subIn A I) (subInOut A I) (subOutIn A I) (subOut A I)).PosDef := by
    rw [← partMatrix_mul_mul_transpose]; exact (posDef_partMatrix_mul_mul_transpose_iff I A).mpr hA
  have hswap :
      (fromBlocks (subOut A I) (subOutIn A I) (subInOut A I) (subIn A I)).PosDef := by
    rw [← fromBlocks_submatrix_sum_swap_sum_swap]
    exact hPA.submatrix (Equiv.sumComm _ _).injective
  simpa only [schurOut_def, genSchurComplement₂₂_def] using hswap.schurComplement₂₂_posDef

variable [Fintype ι] [DecidableEq ι]

private theorem partMatrix_mul_inv_mul_transpose_eq_schurOut {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (I : Finset ι) :
    partMatrix I * A⁻¹ * (partMatrix I)ᵀ =
      fromBlocks
        ((subIn A I)⁻¹ + (subIn A I)⁻¹ * subInOut A I * (schurOut A I)⁻¹ *
          subOutIn A I * (subIn A I)⁻¹)
        (-(subIn A I)⁻¹ * subInOut A I * (schurOut A I)⁻¹)
        (-(schurOut A I)⁻¹ * subOutIn A I * (subIn A I)⁻¹)
        (schurOut A I)⁻¹ := by
  have hblk_pd : (fromBlocks (subIn A I) (subInOut A I) (subOutIn A I) (subOut A I)).PosDef := by
    rw [← partMatrix_mul_mul_transpose]; exact (posDef_partMatrix_mul_mul_transpose_iff I A).mpr hA
  let invIn : Invertible (subIn A I) := (posDef_subIn hA I).isUnit.invertible
  let invSchur : Invertible (subOut A I - subOutIn A I * ⅟(subIn A I) * subInOut A I) := by
    rw [invOf_eq_nonsing_inv, ← schurOut_def]; exact (posDef_schurOut hA I).isUnit.invertible
  let invBlk : Invertible (fromBlocks (subIn A I) (subInOut A I) (subOutIn A I) (subOut A I)) :=
    hblk_pd.isUnit.invertible
  rw [← partMatrix_mul_inv_mul_transpose, partMatrix_mul_mul_transpose]
  rw [← invOf_eq_nonsing_inv (fromBlocks (subIn A I) (subInOut A I) (subOutIn A I) (subOut A I))]
  have hformula := invOf_fromBlocks₁₁_eq (subIn A I) (subInOut A I) (subOutIn A I) (subOut A I)
  simpa only [invOf_eq_nonsing_inv, ← schurOut_def, ← Matrix.neg_mul] using hformula

/-- For `A.PosDef`, the `Iᶜ` principal block of `A⁻¹` equals `(schurOut A I)⁻¹`. -/
theorem subOut_inv {A : Matrix ι ι ℝ} (hA : A.PosDef) (I : Finset ι) :
    subOut A⁻¹ I = (schurOut A I)⁻¹ := by
  have h := congr_arg Matrix.toBlocks₂₂ (partMatrix_mul_inv_mul_transpose_eq_schurOut hA I)
  rwa [partMatrix_mul_mul_transpose, toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₂₂] at h

/-- **Exact block matrix inversion formula**: for `A.PosDef`,
`partMatrix I * A⁻¹ * (partMatrix I)ᵀ` equals the `2 × 2` Schur-complement block inverse expressed
via `subOut A⁻¹ I`. -/
theorem posDef_inv_block_formula {A : Matrix ι ι ℝ} (hA : A.PosDef) (I : Finset ι) :
    partMatrix I * A⁻¹ * (partMatrix I)ᵀ =
      fromBlocks
        ((subIn A I)⁻¹ + (subIn A I)⁻¹ * subInOut A I * subOut A⁻¹ I *
          subOutIn A I * (subIn A I)⁻¹)
        (-(subIn A I)⁻¹ * subInOut A I * subOut A⁻¹ I)
        (-subOut A⁻¹ I * subOutIn A I * (subIn A I)⁻¹)
        (subOut A⁻¹ I) := by
  simpa only [subOut_inv hA I] using partMatrix_mul_inv_mul_transpose_eq_schurOut hA I

/-- Exact `(1,1)` block formula for `A⁻¹` when `A.PosDef`. -/
theorem subIn_inv {A : Matrix ι ι ℝ} (hA : A.PosDef) (I : Finset ι) :
    subIn A⁻¹ I = (subIn A I)⁻¹ + (subIn A I)⁻¹ * subInOut A I * subOut A⁻¹ I *
      subOutIn A I * (subIn A I)⁻¹ := by
  have h := congr_arg Matrix.toBlocks₁₁ (posDef_inv_block_formula hA I)
  rwa [partMatrix_mul_mul_transpose, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₁] at h

/-- Exact `(1,2)` block formula for `A⁻¹` when `A.PosDef`. -/
theorem subInOut_inv {A : Matrix ι ι ℝ} (hA : A.PosDef) (I : Finset ι) :
    subInOut A⁻¹ I = -(subIn A I)⁻¹ * subInOut A I * subOut A⁻¹ I := by
  have h := congr_arg Matrix.toBlocks₁₂ (posDef_inv_block_formula hA I)
  rwa [partMatrix_mul_mul_transpose, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₁₂] at h

/-- Exact `(2,1)` block formula for `A⁻¹` when `A.PosDef`. -/
theorem subOutIn_inv {A : Matrix ι ι ℝ} (hA : A.PosDef) (I : Finset ι) :
    subOutIn A⁻¹ I = -subOut A⁻¹ I * subOutIn A I * (subIn A I)⁻¹ := by
  have h := congr_arg Matrix.toBlocks₂₁ (posDef_inv_block_formula hA I)
  rwa [partMatrix_mul_mul_transpose, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₁] at h

end ExactBlockInversion

/-! ### 3. Single IBMI step -/

section SingleIBMIStep
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `2 × 2` block matrix produced by one IBMI update on index set `I` using Schur-complement
inverse approximation `S`. -/
noncomputable def ibmiBlock (A : Matrix ι ι ℝ) (I : Finset ι)
    (S : Matrix (SubOut I) (SubOut I) ℝ) :
    Matrix (SubIn I ⊕ SubOut I) (SubIn I ⊕ SubOut I) ℝ :=
  fromBlocks
    ((subIn A I)⁻¹ + (subIn A I)⁻¹ * subInOut A I * S * subOutIn A I * (subIn A I)⁻¹)
    (-(subIn A I)⁻¹ * subInOut A I * S) (-S * subOutIn A I * (subIn A I)⁻¹) S

/-- Definitional formula for `ibmiBlock`. -/
theorem ibmiBlock_def (A : Matrix ι ι ℝ) (I : Finset ι)
    (S : Matrix (SubOut I) (SubOut I) ℝ) :
    ibmiBlock A I S =
      fromBlocks
        ((subIn A I)⁻¹ + (subIn A I)⁻¹ * subInOut A I * S * subOutIn A I * (subIn A I)⁻¹)
        (-(subIn A I)⁻¹ * subInOut A I * S) (-S * subOutIn A I * (subIn A I)⁻¹) S := by rfl

@[simp, grind =] theorem toBlocks₁₁_ibmiBlock (A : Matrix ι ι ℝ) (I : Finset ι)
    (S : Matrix (SubOut I) (SubOut I) ℝ) :
    (ibmiBlock A I S).toBlocks₁₁ =
      (subIn A I)⁻¹ + (subIn A I)⁻¹ * subInOut A I * S * subOutIn A I * (subIn A I)⁻¹ := by rfl

@[simp, grind =] theorem toBlocks₁₂_ibmiBlock (A : Matrix ι ι ℝ) (I : Finset ι)
    (S : Matrix (SubOut I) (SubOut I) ℝ) :
    (ibmiBlock A I S).toBlocks₁₂ = -(subIn A I)⁻¹ * subInOut A I * S := by rfl

@[simp, grind =] theorem toBlocks₂₁_ibmiBlock (A : Matrix ι ι ℝ) (I : Finset ι)
    (S : Matrix (SubOut I) (SubOut I) ℝ) :
    (ibmiBlock A I S).toBlocks₂₁ = -S * subOutIn A I * (subIn A I)⁻¹ := by rfl

@[simp, grind =] theorem toBlocks₂₂_ibmiBlock (A : Matrix ι ι ℝ) (I : Finset ι)
    (S : Matrix (SubOut I) (SubOut I) ℝ) :
    (ibmiBlock A I S).toBlocks₂₂ = S := by rfl

/-- Single IBMI update matrix `(partMatrix I)ᵀ * ibmiBlock A I S * partMatrix I`. -/
noncomputable def ibmiStep (A : Matrix ι ι ℝ) (I : Finset ι)
    (S : Matrix (SubOut I) (SubOut I) ℝ) : Matrix ι ι ℝ :=
  (partMatrix I)ᵀ * ibmiBlock A I S * partMatrix I

/-- Definitional formula for `ibmiStep`. -/
theorem ibmiStep_def (A : Matrix ι ι ℝ) (I : Finset ι) (S : Matrix (SubOut I) (SubOut I) ℝ) :
    ibmiStep A I S = (partMatrix I)ᵀ * ibmiBlock A I S * partMatrix I := by rfl

/-- Conjugating `ibmiStep A I S` by `partMatrix I` yields `ibmiBlock A I S`. -/
theorem partMatrix_mul_ibmiStep (A : Matrix ι ι ℝ) (I : Finset ι)
    (S : Matrix (SubOut I) (SubOut I) ℝ) :
    partMatrix I * ibmiStep A I S * (partMatrix I)ᵀ = ibmiBlock A I S := by
  rw [ibmiStep_def, partMatrix_mul_transpose_partMatrix_mul]

@[simp, grind =] theorem subIn_ibmiStep (A : Matrix ι ι ℝ) (I : Finset ι)
    (S : Matrix (SubOut I) (SubOut I) ℝ) :
    subIn (ibmiStep A I S) I =
      (subIn A I)⁻¹ + (subIn A I)⁻¹ * subInOut A I * S * subOutIn A I * (subIn A I)⁻¹ := by
  rw [ibmiStep_def, ibmiBlock_def, subIn_transpose_partMatrix_mul_fromBlocks_mul]

@[simp, grind =] theorem subOut_ibmiStep (A : Matrix ι ι ℝ) (I : Finset ι)
    (S : Matrix (SubOut I) (SubOut I) ℝ) :
    subOut (ibmiStep A I S) I = S := by
  rw [ibmiStep_def, ibmiBlock_def, subOut_transpose_partMatrix_mul_fromBlocks_mul]

@[simp, grind =] theorem subInOut_ibmiStep (A : Matrix ι ι ℝ) (I : Finset ι)
    (S : Matrix (SubOut I) (SubOut I) ℝ) :
    subInOut (ibmiStep A I S) I = -(subIn A I)⁻¹ * subInOut A I * S := by
  rw [ibmiStep_def, ibmiBlock_def, subInOut_transpose_partMatrix_mul_fromBlocks_mul]

@[simp, grind =] theorem subOutIn_ibmiStep (A : Matrix ι ι ℝ) (I : Finset ι)
    (S : Matrix (SubOut I) (SubOut I) ℝ) :
    subOutIn (ibmiStep A I S) I = -S * subOutIn A I * (subIn A I)⁻¹ := by
  rw [ibmiStep_def, ibmiBlock_def, subOutIn_transpose_partMatrix_mul_fromBlocks_mul]

/-- The block map `S ↦ ibmiBlock A I S` is continuous. -/
theorem continuous_ibmiBlock (A : Matrix ι ι ℝ) (I : Finset ι) : Continuous (ibmiBlock A I) := by
  change Continuous fun S ↦ ibmiBlock A I S; simp_rw [ibmiBlock_def]
  refine Continuous.matrix_fromBlocks ?_ ?_ ?_ continuous_id
  · exact continuous_const.add
      (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_mul
        continuous_const)
  · exact continuous_const.matrix_mul continuous_id
  · exact (continuous_id.neg.matrix_mul continuous_const).matrix_mul continuous_const

/-- The IBMI step `S ↦ ibmiStep A I S` is continuous. -/
theorem continuous_ibmiStep (A : Matrix ι ι ℝ) (I : Finset ι) : Continuous (ibmiStep A I) := by
  change Continuous fun S ↦ ibmiStep A I S; simp_rw [ibmiStep_def]
  exact (continuous_const.matrix_mul (continuous_ibmiBlock A I)).matrix_mul continuous_const

private lemma transpose_partMatrix_mul_conj (I : Finset ι) (X : Matrix ι ι ℝ) :
    (partMatrix I)ᵀ * (partMatrix I * X * (partMatrix I)ᵀ) * partMatrix I = X := by
  calc
    (partMatrix I)ᵀ * (partMatrix I * X * (partMatrix I)ᵀ) * partMatrix I
      = ((partMatrix I)ᵀ * partMatrix I) * X * ((partMatrix I)ᵀ * partMatrix I) := by
          simp only [Matrix.mul_assoc]
    _ = X := by rw [transpose_mul_partMatrix, Matrix.one_mul, Matrix.mul_one]

/-- Exact reproduction: evaluating `ibmiStep A I` at `subOut A⁻¹ I` yields `A⁻¹` when `A.PosDef`. -/
theorem ibmiStep_subOut_inv {A : Matrix ι ι ℝ} (hA : A.PosDef) (I : Finset ι) :
    ibmiStep A I (subOut A⁻¹ I) = A⁻¹ := by
  calc
    ibmiStep A I (subOut A⁻¹ I)
      = (partMatrix I)ᵀ * (partMatrix I * ibmiStep A I (subOut A⁻¹ I) * (partMatrix I)ᵀ) *
          partMatrix I := (transpose_partMatrix_mul_conj I _).symm
    _ = (partMatrix I)ᵀ * (partMatrix I * A⁻¹ * (partMatrix I)ᵀ) * partMatrix I := by
          rw [partMatrix_mul_ibmiStep, posDef_inv_block_formula hA I, ibmiBlock_def]
    _ = A⁻¹ := transpose_partMatrix_mul_conj I A⁻¹

/-- Exact reproduction at `(schurOut A I)⁻¹` when `A.PosDef`. -/
theorem ibmiStep_schurOut_inv {A : Matrix ι ι ℝ} (hA : A.PosDef) (I : Finset ι) :
    ibmiStep A I (schurOut A I)⁻¹ = A⁻¹ := by rw [← subOut_inv hA I, ibmiStep_subOut_inv hA I]

/-- Symmetry preservation for `ibmiBlock`. -/
theorem isSymm_ibmiBlock {A : Matrix ι ι ℝ} (hA : A.IsSymm) {I : Finset ι}
    {S : Matrix (SubOut I) (SubOut I) ℝ} (hS : S.IsSymm) : (ibmiBlock A I S).IsSymm := by
  rw [IsSymm, ibmiBlock_def, fromBlocks_transpose]
  have hIn : ((subIn A I)⁻¹)ᵀ = (subIn A I)⁻¹ := by
    rw [transpose_nonsing_inv, (isSymm_subIn hA I).eq]
  have hOutIn : (subOutIn A I)ᵀ = subInOut A I := by rw [transpose_subOutIn, hA.eq]
  have hInOut : (subInOut A I)ᵀ = subOutIn A I := by rw [transpose_subInOut, hA.eq]
  simp only [transpose_add, transpose_mul, transpose_neg, hIn, hOutIn, hInOut, hS.eq,
    Matrix.mul_assoc, Matrix.neg_mul]

/-- **Symmetry preservation**: if `A` and `S` are symmetric, then `ibmiStep A I S` is symmetric. -/
theorem isSymm_ibmiStep {A : Matrix ι ι ℝ} (hA : A.IsSymm) {I : Finset ι}
    {S : Matrix (SubOut I) (SubOut I) ℝ} (hS : S.IsSymm) : (ibmiStep A I S).IsSymm := by
  rw [IsSymm, ibmiStep_def, transpose_mul, transpose_mul, transpose_transpose,
    (isSymm_ibmiBlock hA hS).eq, Matrix.mul_assoc]

private lemma ibmiBlock_eq_congr {A : Matrix ι ι ℝ} (hA : A.IsSymm) (I : Finset ι)
    (S : Matrix (SubOut I) (SubOut I) ℝ) :
    let U : Matrix (SubIn I ⊕ SubOut I) (SubIn I ⊕ SubOut I) ℝ :=
      fromBlocks 1 0 (-subOutIn A I * (subIn A I)⁻¹) 1
    Uᵀ * fromBlocks (subIn A I)⁻¹ 0 0 S * U = ibmiBlock A I S := by
  have hIn : ((subIn A I)⁻¹)ᵀ = (subIn A I)⁻¹ := by
    rw [transpose_nonsing_inv, (isSymm_subIn hA I).eq]
  have hOutIn : (subOutIn A I)ᵀ = subInOut A I := by rw [transpose_subOutIn, hA.eq]
  dsimp only; simp only [fromBlocks_transpose, transpose_one, transpose_zero, transpose_neg,
    transpose_mul, hIn, hOutIn, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    ibmiBlock_def, Matrix.mul_assoc]

/-- A `2 × 2` block-diagonal real matrix with positive-definite diagonal blocks is positive
definite. -/
theorem posDef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {B₁ : Matrix m m ℝ} {B₂ : Matrix n n ℝ} (h₁ : B₁.PosDef) (h₂ : B₂.PosDef) :
    (fromBlocks B₁ (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) B₂).PosDef := by
  have hm : Fintype m := Fintype.ofFinite m
  have hn : Fintype n := Fintype.ofFinite n
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero,
      h₁.isHermitian.eq, h₂.isHermitian.eq]
  · have hxne : x ∘ Sum.inl ≠ 0 ∨ x ∘ Sum.inr ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ match i with
        | Sum.inl a => congrFun h.1 a | Sum.inr b => congrFun h.2 b)
    have hquad :
        star x ⬝ᵥ (fromBlocks B₁ (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) B₂ *ᵥ x) =
          star (x ∘ Sum.inl) ⬝ᵥ (B₁ *ᵥ (x ∘ Sum.inl)) +
            star (x ∘ Sum.inr) ⬝ᵥ (B₂ *ᵥ (x ∘ Sum.inr)) := by
      simp [dotProduct_block, fromBlocks_mulVec]
    rw [hquad]
    rcases hxne with h1 | h2
    · exact add_pos_of_pos_of_nonneg (h₁.dotProduct_mulVec_pos h1)
        (h₂.posSemidef.dotProduct_mulVec_nonneg _)
    · exact add_pos_of_nonneg_of_pos (h₁.posSemidef.dotProduct_mulVec_nonneg _)
        (h₂.dotProduct_mulVec_pos h2)

/-- **Positive-definiteness preservation for `ibmiBlock`**: if `A.PosDef` and `S.PosDef`, then
`(ibmiBlock A I S).PosDef`. -/
theorem posDef_ibmiBlock {A : Matrix ι ι ℝ} {I : Finset ι} (hA : A.PosDef)
    {S : Matrix (SubOut I) (SubOut I) ℝ} (hS : S.PosDef) :
    (ibmiBlock A I S).PosDef := by
  let L := -subOutIn A I * (subIn A I)⁻¹
  let U : Matrix (SubIn I ⊕ SubOut I) (SubIn I ⊕ SubOut I) ℝ := fromBlocks 1 0 L 1
  have hU : IsUnit U := (blockLowerShearUnit L).isUnit
  have hdiag := posDef_fromBlocks_diag (posDef_subIn hA I).inv hS
  have hcongr := ibmiBlock_eq_congr hA.isHermitian.isSymm I S
  dsimp only at hcongr
  rw [← hcongr, ← conjTranspose_eq_transpose_of_trivial U, ← star_eq_conjTranspose]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hU).mpr hdiag

/-- **Positive-definiteness preservation**: if `A.PosDef` and `S.PosDef`, then
`(ibmiStep A I S).PosDef`. -/
theorem posDef_ibmiStep {A : Matrix ι ι ℝ} {I : Finset ι} (hA : A.PosDef)
    {S : Matrix (SubOut I) (SubOut I) ℝ} (hS : S.PosDef) :
    (ibmiStep A I S).PosDef := by
  rw [ibmiStep_def, posDef_transpose_partMatrix_mul_mul_iff]
  exact posDef_ibmiBlock hA hS

end SingleIBMIStep

end Papers.arxiv_2502_06377
