module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Zabegaev, Inga Berre, Eirik
   Keilegavlen, Kundan Kumar, "An Efficient Preconditioner for Mixed-Dimensional Contact
   Poromechanics Based on the Fixed Stress Splitting Scheme", arXiv:2501.07441,
   https://arxiv.org/abs/2501.07441, DOI: https://doi.org/10.1137/25m1731253. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Block Preconditioner for Mixed-Dimensional Contact Poromechanics

This module formalizes the $2 \times 2$ block $\mathcal{LDU}$ decomposition, the preprocessing
right linear transformation $Q_r$, the three nested Schur complements $S^1, S^2, S^3$, and exact
Algorithm 2 backward-substitution application from Section 4 of Zabegaev et al.
(`arxiv-2501.07441`).

## Main declarations

* `Poromechanics.blockLDUL`, `Poromechanics.blockLDUD`, `Poromechanics.blockLDUU`,
  `Poromechanics.blockDU`, `Poromechanics.blockDUInv`, `Poromechanics.fromBlocks_eq_blockLDU`,
  `Poromechanics.fromBlocks_mul_blockDU_inv`, `Poromechanics.blockLDUL_sub_one_sq`,
  `Poromechanics.charpoly_blockLDUL`: $2 \times 2$ block $\mathcal{LDU}$ preconditioning.
* `Poromechanics.contactJacobian`, `Poromechanics.rightContactTransform`,
  `Poromechanics.rightContactTransformInv`, `Poromechanics.transformError₂₁`,
  `Poromechanics.transformError₂₁_def`, `Poromechanics.transformedPivot₁₁`,
  `Poromechanics.transformedPivot₁₁_def`,
  `Poromechanics.contactJacobian_mul_rightContactTransform`,
  `Poromechanics.firstSchurComplement`,
  `Poromechanics.firstSchurComplement_eq_genSchurComplement₁₁`,
  `Poromechanics.firstSchurComplement_row_eq_zero`: preprocessing transformation $Q_r$ and $S^1$.
* `Poromechanics.mechFlowCoupling`, `Poromechanics.flowMechCoupling`,
  `Poromechanics.secondSchurFlow`, `Poromechanics.thirdSchurPivot`,
  `Poromechanics.sequentialPrecond`, `Poromechanics.nestedPrecond`,
  `Poromechanics.applyPrecondExact`, `Poromechanics.nestedPrecond_mulVec_applyPrecondExact`:
  nested Schur complements $S^2, S^3$ and exact Algorithm 2 application.

## Source correspondence

- `main.tex`: Section 4 (`sec:preconditioner`,
  `sec:linear_transformation`, `sec:eliminating_contact_mechanics`,
  `sec:eliminating_force_balance`, `sec:eliminating_intf_flow`, `algorithm:construction`,
  `algorithm:application`, `eq:jac_contact`–`eq:S^3`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_07441.Poromechanics

open Matrix Polynomial

private theorem fromBlocks_sub_eq {l m n o R : Type*} [Sub R]
    (A₁ A₂ : Matrix n l R) (B₁ B₂ : Matrix n m R) (C₁ C₂ : Matrix o l R) (D₁ D₂ : Matrix o m R) :
    fromBlocks A₁ B₁ C₁ D₁ - fromBlocks A₂ B₂ C₂ D₂ =
      fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext i j; cases i <;> cases j <;> rfl

/-! ### 1. 2×2 Block LDU Decomposition and Right Preconditioning -/

section BlockLDUDefs

variable {m n R : Type*} [Ring R]

/-- The lower unitriangular factor `L = fromBlocks 1 0 (C * Ainv) 1` in the `2 × 2` block
`LDU` decomposition. -/
def blockLDUL [Fintype m] [DecidableEq m] [DecidableEq n] (C : Matrix n m R)
    (Ainv : Matrix m m R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  blockLowerShear (C * Ainv)

/-- Definitional equation for `blockLDUL`. -/
theorem blockLDUL_def [Fintype m] [DecidableEq m] [DecidableEq n] (C : Matrix n m R)
    (Ainv : Matrix m m R) : blockLDUL C Ainv = blockLowerShear (C * Ainv) := rfl

@[simp, grind =]
theorem blockLDUL_eq_fromBlocks [Fintype m] [DecidableEq m] [DecidableEq n] (C : Matrix n m R)
    (Ainv : Matrix m m R) : blockLDUL C Ainv = fromBlocks 1 0 (C * Ainv) 1 := rfl

/-- The block-diagonal factor `D = fromBlocks A 0 0 (D - C * Ainv * B)` in the `2 × 2` block
`LDU` decomposition. -/
def blockLDUD [Fintype m] (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) (Ainv : Matrix m m R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  fromBlocks A 0 0 (genSchurComplement₁₁ B C D Ainv)

/-- Definitional equation for `blockLDUD`. -/
theorem blockLDUD_def [Fintype m] (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) (Ainv : Matrix m m R) :
    blockLDUD A B C D Ainv = fromBlocks A 0 0 (genSchurComplement₁₁ B C D Ainv) := rfl

/-- The upper unitriangular factor `U = fromBlocks 1 (Ainv * B) 0 1` in the `2 × 2` block
`LDU` decomposition. -/
def blockLDUU [Fintype m] [DecidableEq m] [DecidableEq n] (Ainv : Matrix m m R)
    (B : Matrix m n R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  blockUpperShear (Ainv * B)

/-- Definitional equation for `blockLDUU`. -/
theorem blockLDUU_def [Fintype m] [DecidableEq m] [DecidableEq n] (Ainv : Matrix m m R)
    (B : Matrix m n R) : blockLDUU Ainv B = blockUpperShear (Ainv * B) := rfl

@[simp, grind =]
theorem blockLDUU_eq_fromBlocks [Fintype m] [DecidableEq m] [DecidableEq n] (Ainv : Matrix m m R)
    (B : Matrix m n R) : blockLDUU Ainv B = fromBlocks 1 (Ainv * B) 0 1 := rfl

/-- The upper block-triangular factor `DU = fromBlocks A B 0 S` used as a right preconditioner. -/
def blockDU (A : Matrix m m R) (B : Matrix m n R) (S : Matrix n n R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  fromBlocks A B 0 S

/-- Definitional equation for `blockDU`. -/
theorem blockDU_def (A : Matrix m m R) (B : Matrix m n R) (S : Matrix n n R) :
    blockDU A B S = fromBlocks A B 0 S := rfl

/-- The explicit inverse `(DU)⁻¹ = fromBlocks Ainv (-Ainv * B * Sinv) 0 Sinv` of `blockDU A B S`. -/
def blockDUInv [Fintype m] [Fintype n] (Ainv : Matrix m m R) (B : Matrix m n R)
    (Sinv : Matrix n n R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  fromBlocks Ainv (-(Ainv * B * Sinv)) 0 Sinv

/-- Definitional equation for `blockDUInv`. -/
theorem blockDUInv_def [Fintype m] [Fintype n] (Ainv : Matrix m m R) (B : Matrix m n R)
    (Sinv : Matrix n n R) :
    blockDUInv Ainv B Sinv = fromBlocks Ainv (-(Ainv * B * Sinv)) 0 Sinv := rfl

end BlockLDUDefs

section BlockLDUTheorems

variable {m n R : Type*} [Ring R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Product of `blockLDUD` and `blockLDUU` equals `blockDU` when `A * Ainv = 1`. -/
theorem blockLDUD_mul_U {A Ainv : Matrix m m R} (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) (hAA : A * Ainv = 1) :
    blockLDUD A B C D Ainv * blockLDUU Ainv B =
      blockDU A B (genSchurComplement₁₁ B C D Ainv) := by
  have hAB : A * (Ainv * B) = B := by rw [← Matrix.mul_assoc, hAA, Matrix.one_mul]
  simp [blockLDUD_def, blockLDUU_eq_fromBlocks, blockDU_def, fromBlocks_multiply, hAB]

/-- Right inverse identity `blockDU A B S * blockDUInv Ainv B Sinv = 1`. -/
theorem blockDU_mul_blockDUInv {A Ainv : Matrix m m R} (B : Matrix m n R) {S Sinv : Matrix n n R}
    (hAA : A * Ainv = 1) (hSS : S * Sinv = 1) :
    blockDU A B S * blockDUInv Ainv B Sinv = 1 := by
  have h12 : A * -(Ainv * B * Sinv) + B * Sinv = 0 := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAA, Matrix.one_mul,
      neg_add_cancel]
  rw [blockDU_def, blockDUInv_def, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [hAA, hSS, h12, fromBlocks_one]

/-- Left inverse identity `blockDUInv Ainv B Sinv * blockDU A B S = 1`. -/
theorem blockDUInv_mul_blockDU {A Ainv : Matrix m m R} (B : Matrix m n R) {S Sinv : Matrix n n R}
    (hAA : Ainv * A = 1) (hSS : Sinv * S = 1) :
    blockDUInv Ainv B Sinv * blockDU A B S = 1 := by
  have h12 : Ainv * B + -(Ainv * B * Sinv) * S = 0 := by
    rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, hSS, Matrix.mul_one, add_neg_cancel]
  rw [blockDUInv_def, blockDU_def, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [hAA, hSS, h12, fromBlocks_one]

/-- Exact `2 × 2` block `LDU` factorization: when `A * Ainv = 1` and `Ainv * A = 1`,
`fromBlocks A B C D = L * D_blk * U`. -/
theorem fromBlocks_eq_blockLDU {A Ainv : Matrix m m R} (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) (hAA : A * Ainv = 1) (hAA' : Ainv * A = 1) :
    fromBlocks A B C D =
      blockLDUL C Ainv * blockLDUD A B C D Ainv * blockLDUU Ainv B := by
  rw [blockLDUL_def, blockLDUD_def, blockLDUU_def]
  exact fromBlocks_eq_blockLowerShear_mul_blockUpperShear₁₁ D
    (by rw [Matrix.mul_assoc, hAA', Matrix.mul_one]) (by rw [hAA, Matrix.one_mul])

/-- Right-preconditioned identity: with exact Schur complement `S = D - C * Ainv * B` and
`S * Sinv = 1`, `fromBlocks A B C D * (DU)⁻¹ = L`. -/
theorem fromBlocks_mul_blockDU_inv {A Ainv : Matrix m m R} (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) {Sinv : Matrix n n R} (hAA : A * Ainv = 1)
    (hSS : genSchurComplement₁₁ B C D Ainv * Sinv = 1) :
    fromBlocks A B C D * blockDUInv Ainv B Sinv = blockLDUL C Ainv := by
  have h12 : A * -(Ainv * B * Sinv) + B * Sinv = 0 := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAA, Matrix.one_mul,
      neg_add_cancel]
  have h22 : C * -(Ainv * B * Sinv) + D * Sinv = 1 := by
    rw [← hSS, genSchurComplement₁₁_def, Matrix.sub_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, add_comm, sub_eq_add_neg]
  rw [blockDUInv_def, blockLDUL_eq_fromBlocks, fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero]; rw [hAA, h12, h22]

/-- The shifted lower factor `blockLDUL C Ainv - 1` is nilpotent of index at most `2`,
confirming 2-iteration exact GMRES convergence for a single `2 × 2` block `LDU` preconditioner. -/
theorem blockLDUL_sub_one_sq (C : Matrix n m R) (Ainv : Matrix m m R) :
    (blockLDUL C Ainv - 1) ^ 2 = 0 := by
  rw [sq, blockLDUL_eq_fromBlocks, ← fromBlocks_one, fromBlocks_sub_eq, fromBlocks_multiply]; simp

end BlockLDUTheorems

section BlockLDUComm

variable {m n R : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- All eigenvalues of `blockLDUL C Ainv` equal `1`: its characteristic polynomial is
`(X - 1) ^ (Fintype.card m + Fintype.card n)`. -/
theorem charpoly_blockLDUL (C : Matrix n m R) (Ainv : Matrix m m R) :
    (blockLDUL C Ainv).charpoly = (X - 1) ^ (Fintype.card m + Fintype.card n) := by
  rw [blockLDUL_eq_fromBlocks, charpoly_fromBlocks_zero₁₂, charpoly_one, charpoly_one, pow_add]

end BlockLDUComm

/-! ### 2. 3-Block Linear Transformation Q_r and First-Level Schur Complement S¹ -/

section BlockHelpers

variable {i₁ i₂ is R : Type*}

/-- Row-block matrix `[M, 0]` on `i₁ × (i₂ ⊕ is)`. -/
def rowBlockLeft [Zero R] (M : Matrix i₁ i₂ R) : Matrix i₁ (i₂ ⊕ is) R :=
  Matrix.of fun r ↦ Sum.elim (M r) (fun _ ↦ 0)

/-- Definitional equation for `rowBlockLeft`. -/
theorem rowBlockLeft_def [Zero R] (M : Matrix i₁ i₂ R) :
    rowBlockLeft (is := is) M = Matrix.of fun r ↦ Sum.elim (M r) (fun _ ↦ 0) := rfl

@[simp, grind =]
theorem rowBlockLeft_apply_inl [Zero R] (M : Matrix i₁ i₂ R) (r : i₁) (c : i₂) :
    rowBlockLeft (is := is) M r (Sum.inl c) = M r c := rfl

@[simp, grind =]
theorem rowBlockLeft_apply_inr [Zero R] (M : Matrix i₁ i₂ R) (r : i₁) (c : is) :
    rowBlockLeft (is := is) M r (Sum.inr c) = 0 := rfl

/-- Column-block matrix `[M; 0]` on `(i₂ ⊕ is) × i₁`. -/
def colBlockTop [Zero R] (M : Matrix i₂ i₁ R) : Matrix (i₂ ⊕ is) i₁ R :=
  Matrix.of (Sum.elim M (fun _ _ ↦ 0))

/-- Definitional equation for `colBlockTop`. -/
theorem colBlockTop_def [Zero R] (M : Matrix i₂ i₁ R) :
    colBlockTop (is := is) M = Matrix.of (Sum.elim M (fun _ _ ↦ 0)) := rfl

@[simp, grind =]
theorem colBlockTop_apply_inl [Zero R] (M : Matrix i₂ i₁ R) (r : i₂) (c : i₁) :
    colBlockTop (is := is) M (Sum.inl r) c = M r c := rfl

@[simp, grind =]
theorem colBlockTop_apply_inr [Zero R] (M : Matrix i₂ i₁ R) (r : is) (c : i₁) :
    colBlockTop (is := is) M (Sum.inr r) c = 0 := rfl

/-- Column-block matrix `[M₁; M₂]` on `(i₂ ⊕ is) × i₁`. -/
def colBlockPair (M₁ : Matrix i₂ i₁ R) (M₂ : Matrix is i₁ R) : Matrix (i₂ ⊕ is) i₁ R :=
  Matrix.of (Sum.elim M₁ M₂)

/-- Definitional equation for `colBlockPair`. -/
theorem colBlockPair_def (M₁ : Matrix i₂ i₁ R) (M₂ : Matrix is i₁ R) :
    colBlockPair M₁ M₂ = Matrix.of (Sum.elim M₁ M₂) := rfl

@[simp, grind =]
theorem colBlockPair_apply_inl (M₁ : Matrix i₂ i₁ R) (M₂ : Matrix is i₁ R) (r : i₂) (c : i₁) :
    colBlockPair M₁ M₂ (Sum.inl r) c = M₁ r c := rfl

@[simp, grind =]
theorem colBlockPair_apply_inr (M₁ : Matrix i₂ i₁ R) (M₂ : Matrix is i₁ R) (r : is) (c : i₁) :
    colBlockPair M₁ M₂ (Sum.inr r) c = M₂ r c := rfl

/-- The 3-block contact Jacobian `J` on `i₁ ⊕ (i₂ ⊕ is)` with block structure
`[J₁₁, J₁₂, 0; J₂₁, J₂₂, J₂s; 0, Js₂, Jss]`. -/
def contactJacobian [Zero R] (J₁₁ : Matrix i₁ i₁ R) (J₁₂ : Matrix i₁ i₂ R) (J₂₁ : Matrix i₂ i₁ R)
    (J₂₂ : Matrix i₂ i₂ R) (J₂s : Matrix i₂ is R) (Js₂ : Matrix is i₂ R)
    (Jss : Matrix is is R) : Matrix (i₁ ⊕ (i₂ ⊕ is)) (i₁ ⊕ (i₂ ⊕ is)) R :=
  fromBlocks J₁₁ (rowBlockLeft J₁₂) (colBlockTop J₂₁) (fromBlocks J₂₂ J₂s Js₂ Jss)

/-- Definitional equation for `contactJacobian`. -/
theorem contactJacobian_def [Zero R] (J₁₁ : Matrix i₁ i₁ R) (J₁₂ : Matrix i₁ i₂ R)
    (J₂₁ : Matrix i₂ i₁ R) (J₂₂ : Matrix i₂ i₂ R) (J₂s : Matrix i₂ is R) (Js₂ : Matrix is i₂ R)
    (Jss : Matrix is is R) :
    contactJacobian J₁₁ J₁₂ J₂₁ J₂₂ J₂s Js₂ Jss =
      fromBlocks J₁₁ (rowBlockLeft J₁₂) (colBlockTop J₂₁) (fromBlocks J₂₂ J₂s Js₂ Jss) := rfl

end BlockHelpers

section ContactPreprocessing

variable {i₁ i₂ is R : Type*} [Ring R]

@[simp, grind =]
theorem rowBlockLeft_mul_colBlockTop [Fintype i₂] [Fintype is] (M : Matrix i₁ i₂ R)
    (N : Matrix i₂ i₁ R) : rowBlockLeft (is := is) M * colBlockTop N = M * N := by
  ext r c; simp [Matrix.mul_apply, Fintype.sum_sum_type]

@[simp, grind =]
theorem rowBlockLeft_mul_colBlockPair [Fintype i₂] [Fintype is] (M : Matrix i₁ i₂ R)
    (N₁ : Matrix i₂ i₁ R) (N₂ : Matrix is i₁ R) :
    rowBlockLeft (is := is) M * colBlockPair N₁ N₂ = M * N₁ := by
  ext r c; simp [Matrix.mul_apply, Fintype.sum_sum_type]

@[simp, grind =]
theorem fromBlocks_mul_colBlockTop [Fintype i₂] [Fintype is] (J₂₂ : Matrix i₂ i₂ R)
    (J₂s : Matrix i₂ is R) (Js₂ : Matrix is i₂ R) (Jss : Matrix is is R) (N : Matrix i₂ i₁ R) :
    fromBlocks J₂₂ J₂s Js₂ Jss * colBlockTop N = colBlockPair (J₂₂ * N) (Js₂ * N) := by
  ext r c; cases r <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

@[simp, grind =]
theorem colBlockPair_mul_rowBlockLeft [Fintype i₁] (M₁ : Matrix i₂ i₁ R) (M₂ : Matrix is i₁ R)
    (N : Matrix i₁ i₂ R) :
    colBlockPair M₁ M₂ * rowBlockLeft (is := is) N = fromBlocks (M₁ * N) 0 (M₂ * N) 0 := by
  ext r c; cases r <;> cases c <;> simp [Matrix.mul_apply]

@[simp, grind =]
theorem colBlockPair_mul [Fintype i₁] (M₁ : Matrix i₂ i₁ R) (M₂ : Matrix is i₁ R)
    (A : Matrix i₁ i₁ R) : colBlockPair M₁ M₂ * A = colBlockPair (M₁ * A) (M₂ * A) := by
  ext r c; cases r <;> simp [Matrix.mul_apply]

@[simp, grind =]
theorem colBlockTop_add_colBlockPair (M N₁ : Matrix i₂ i₁ R) (N₂ : Matrix is i₁ R) :
    colBlockTop M + colBlockPair N₁ N₂ = colBlockPair (M + N₁) N₂ := by
  ext r c; cases r <;> simp

@[simp, grind =]
theorem neg_colBlockTop (M : Matrix i₂ i₁ R) :
    -(colBlockTop (is := is) M) = colBlockTop (-M) := by
  ext r c; cases r <;> simp

/-- The preprocessing error block `E₂₁ = (1 - J₂₂ * D₂₂Inv) * J₂₁`. -/
def transformError₂₁ [Fintype i₂] [DecidableEq i₂] (J₂₂ D₂₂Inv : Matrix i₂ i₂ R)
    (J₂₁ : Matrix i₂ i₁ R) : Matrix i₂ i₁ R :=
  (1 - J₂₂ * D₂₂Inv) * J₂₁

/-- Definitional equation for `transformError₂₁`. -/
theorem transformError₂₁_def [Fintype i₂] [DecidableEq i₂] (J₂₂ D₂₂Inv : Matrix i₂ i₂ R)
    (J₂₁ : Matrix i₂ i₁ R) : transformError₂₁ J₂₂ D₂₂Inv J₂₁ = (1 - J₂₂ * D₂₂Inv) * J₂₁ := rfl

/-- The transformed contact pivot block `J̃₁₁ = J₁₁ - J₁₂ * D₂₂Inv * J₂₁`. -/
def transformedPivot₁₁ [Fintype i₂] (J₁₁ : Matrix i₁ i₁ R) (J₁₂ : Matrix i₁ i₂ R)
    (D₂₂Inv : Matrix i₂ i₂ R) (J₂₁ : Matrix i₂ i₁ R) : Matrix i₁ i₁ R :=
  J₁₁ - J₁₂ * D₂₂Inv * J₂₁

/-- Definitional equation for `transformedPivot₁₁`. -/
theorem transformedPivot₁₁_def [Fintype i₂] (J₁₁ : Matrix i₁ i₁ R) (J₁₂ : Matrix i₁ i₂ R)
    (D₂₂Inv : Matrix i₂ i₂ R) (J₂₁ : Matrix i₂ i₁ R) :
    transformedPivot₁₁ J₁₁ J₁₂ D₂₂Inv J₂₁ = J₁₁ - J₁₂ * D₂₂Inv * J₂₁ := rfl

/-- The preprocessing right linear transformation `Q_r` on `i₁ ⊕ (i₂ ⊕ is)` with `(2, 1)` block
`-D₂₂Inv * J₂₁` and identity blocks on the diagonal. -/
def rightContactTransform [Fintype i₂] [DecidableEq i₁] [DecidableEq i₂] [DecidableEq is]
    (D₂₂Inv : Matrix i₂ i₂ R) (J₂₁ : Matrix i₂ i₁ R) :
    Matrix (i₁ ⊕ (i₂ ⊕ is)) (i₁ ⊕ (i₂ ⊕ is)) R :=
  blockLowerShear (colBlockTop (is := is) (-(D₂₂Inv * J₂₁)))

/-- Definitional equation for `rightContactTransform`. -/
theorem rightContactTransform_def [Fintype i₂] [DecidableEq i₁] [DecidableEq i₂] [DecidableEq is]
    (D₂₂Inv : Matrix i₂ i₂ R) (J₂₁ : Matrix i₂ i₁ R) :
    rightContactTransform (is := is) D₂₂Inv J₂₁ =
      blockLowerShear (colBlockTop (is := is) (-(D₂₂Inv * J₂₁))) := rfl

/-- The explicit inverse `Q_r⁻¹` of `rightContactTransform`, with `(2, 1)` block
`+D₂₂Inv * J₂₁`. -/
def rightContactTransformInv [Fintype i₂] [DecidableEq i₁] [DecidableEq i₂] [DecidableEq is]
    (D₂₂Inv : Matrix i₂ i₂ R) (J₂₁ : Matrix i₂ i₁ R) :
    Matrix (i₁ ⊕ (i₂ ⊕ is)) (i₁ ⊕ (i₂ ⊕ is)) R :=
  blockLowerShear (colBlockTop (is := is) (D₂₂Inv * J₂₁))

/-- Definitional equation for `rightContactTransformInv`. -/
theorem rightContactTransformInv_def [Fintype i₂] [DecidableEq i₁] [DecidableEq i₂]
    [DecidableEq is] (D₂₂Inv : Matrix i₂ i₂ R) (J₂₁ : Matrix i₂ i₁ R) :
    rightContactTransformInv (is := is) D₂₂Inv J₂₁ =
      blockLowerShear (colBlockTop (is := is) (D₂₂Inv * J₂₁)) := rfl

/-- Right inverse identity `Q_r * Q_r⁻¹ = 1`. -/
@[simp, grind =]
theorem rightContactTransform_mul_inv [Fintype i₁] [Fintype i₂] [Fintype is] [DecidableEq i₁]
    [DecidableEq i₂] [DecidableEq is] (D₂₂Inv : Matrix i₂ i₂ R) (J₂₁ : Matrix i₂ i₁ R) :
    rightContactTransform (is := is) D₂₂Inv J₂₁ *
      rightContactTransformInv (is := is) D₂₂Inv J₂₁ = 1 := by
  rw [rightContactTransform_def, rightContactTransformInv_def, ← blockLowerShear_add,
    ← neg_colBlockTop, neg_add_cancel, blockLowerShear_zero]

/-- Left inverse identity `Q_r⁻¹ * Q_r = 1`. -/
@[simp, grind =]
theorem inv_mul_rightContactTransform [Fintype i₁] [Fintype i₂] [Fintype is] [DecidableEq i₁]
    [DecidableEq i₂] [DecidableEq is] (D₂₂Inv : Matrix i₂ i₂ R) (J₂₁ : Matrix i₂ i₁ R) :
    rightContactTransformInv (is := is) D₂₂Inv J₂₁ *
      rightContactTransform (is := is) D₂₂Inv J₂₁ = 1 := by
  rw [rightContactTransformInv_def, rightContactTransform_def, ← blockLowerShear_add,
    ← neg_colBlockTop, add_neg_cancel, blockLowerShear_zero]

/-- Exact block formula for the linearly transformed contact Jacobian `J̃ = J * Q_r`. -/
theorem contactJacobian_mul_rightContactTransform [Fintype i₁] [Fintype i₂] [Fintype is]
    [DecidableEq i₁] [DecidableEq i₂] [DecidableEq is] (J₁₁ : Matrix i₁ i₁ R) (J₁₂ : Matrix i₁ i₂ R)
    (J₂₁ : Matrix i₂ i₁ R) (J₂₂ : Matrix i₂ i₂ R) (J₂s : Matrix i₂ is R) (Js₂ : Matrix is i₂ R)
    (Jss : Matrix is is R) (D₂₂Inv : Matrix i₂ i₂ R) :
    contactJacobian J₁₁ J₁₂ J₂₁ J₂₂ J₂s Js₂ Jss *
      rightContactTransform (is := is) D₂₂Inv J₂₁ =
    fromBlocks (transformedPivot₁₁ J₁₁ J₁₂ D₂₂Inv J₂₁) (rowBlockLeft J₁₂)
      (colBlockPair (transformError₂₁ J₂₂ D₂₂Inv J₂₁) (-(Js₂ * D₂₂Inv * J₂₁)))
      (fromBlocks J₂₂ J₂s Js₂ Jss) := by
  rw [contactJacobian_def, rightContactTransform_def, blockLowerShear_def, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, rowBlockLeft_mul_colBlockTop,
    fromBlocks_mul_colBlockTop, colBlockTop_add_colBlockPair]
  congr 1
  · rw [transformedPivot₁₁_def, Matrix.mul_neg, ← Matrix.mul_assoc, sub_eq_add_neg]
  · congr 1
    · rw [transformError₂₁_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
        sub_eq_add_neg]
    · rw [Matrix.mul_neg, ← Matrix.mul_assoc]

/-- The first-level Schur complement `S¹` on `i₂ ⊕ is` obtained by eliminating the transformed
contact pivot `J̃₁₁` using `Jtilde₁₁Inv`. -/
def firstSchurComplement [Fintype i₁] [Fintype i₂] [DecidableEq i₂] (J₁₂ : Matrix i₁ i₂ R)
    (J₂₁ : Matrix i₂ i₁ R) (J₂₂ : Matrix i₂ i₂ R) (J₂s : Matrix i₂ is R) (Js₂ : Matrix is i₂ R)
    (Jss : Matrix is is R) (D₂₂Inv : Matrix i₂ i₂ R) (Jtilde₁₁Inv : Matrix i₁ i₁ R) :
    Matrix (i₂ ⊕ is) (i₂ ⊕ is) R :=
  fromBlocks
    (J₂₂ + -(transformError₂₁ J₂₂ D₂₂Inv J₂₁ * Jtilde₁₁Inv * J₁₂))
    J₂s
    (Js₂ - (-(Js₂ * D₂₂Inv * J₂₁)) * Jtilde₁₁Inv * J₁₂)
    Jss

/-- Definitional equation for `firstSchurComplement`. -/
theorem firstSchurComplement_def [Fintype i₁] [Fintype i₂] [DecidableEq i₂] (J₁₂ : Matrix i₁ i₂ R)
    (J₂₁ : Matrix i₂ i₁ R) (J₂₂ : Matrix i₂ i₂ R) (J₂s : Matrix i₂ is R) (Js₂ : Matrix is i₂ R)
    (Jss : Matrix is is R) (D₂₂Inv : Matrix i₂ i₂ R) (Jtilde₁₁Inv : Matrix i₁ i₁ R) :
    firstSchurComplement J₁₂ J₂₁ J₂₂ J₂s Js₂ Jss D₂₂Inv Jtilde₁₁Inv =
      fromBlocks (J₂₂ + -(transformError₂₁ J₂₂ D₂₂Inv J₂₁ * Jtilde₁₁Inv * J₁₂)) J₂s
        (Js₂ - (-(Js₂ * D₂₂Inv * J₂₁)) * Jtilde₁₁Inv * J₁₂) Jss := rfl

/-- `firstSchurComplement` equals the exact `(1, 1)` generalized Schur complement
`genSchurComplement₁₁` of `J̃ = J * Q_r` with respect to `Jtilde₁₁Inv`. -/
theorem firstSchurComplement_eq_genSchurComplement₁₁ [Fintype i₁] [Fintype i₂] [DecidableEq i₂]
    (J₁₂ : Matrix i₁ i₂ R) (J₂₁ : Matrix i₂ i₁ R) (J₂₂ : Matrix i₂ i₂ R) (J₂s : Matrix i₂ is R)
    (Js₂ : Matrix is i₂ R) (Jss : Matrix is is R) (D₂₂Inv : Matrix i₂ i₂ R)
    (Jtilde₁₁Inv : Matrix i₁ i₁ R) :
    firstSchurComplement J₁₂ J₂₁ J₂₂ J₂s Js₂ Jss D₂₂Inv Jtilde₁₁Inv =
      genSchurComplement₁₁ (rowBlockLeft J₁₂)
        (colBlockPair (transformError₂₁ J₂₂ D₂₂Inv J₂₁) (-(Js₂ * D₂₂Inv * J₂₁)))
        (fromBlocks J₂₂ J₂s Js₂ Jss) Jtilde₁₁Inv := by
  rw [firstSchurComplement_def, genSchurComplement₁₁_def, colBlockPair_mul,
    colBlockPair_mul_rowBlockLeft, fromBlocks_sub_eq, sub_zero, sub_zero]
  simp only [sub_eq_add_neg]

/-- The `(⋆, ⋆)` block `Jss` is completely unmodified by the first-level Schur complement `S¹`. -/
@[simp, grind =]
theorem firstSchurComplement_toBlocks₂₂ [Fintype i₁] [Fintype i₂] [DecidableEq i₂]
    (J₁₂ : Matrix i₁ i₂ R) (J₂₁ : Matrix i₂ i₁ R) (J₂₂ : Matrix i₂ i₂ R) (J₂s : Matrix i₂ is R)
    (Js₂ : Matrix is i₂ R) (Jss : Matrix is is R) (D₂₂Inv : Matrix i₂ i₂ R)
    (Jtilde₁₁Inv : Matrix i₁ i₁ R) :
    (firstSchurComplement J₁₂ J₂₁ J₂₂ J₂s Js₂ Jss D₂₂Inv Jtilde₁₁Inv).toBlocks₂₂ = Jss := rfl

/-- If a row `r` of `Js₂` is identically zero (such as interface fluid flow block 4, which has zero
coupling `J₄₂ = 0` to interface force balance), then row `r` of both `J̃_{⋆1}` and the `(⋆, 2)`
block of `S¹` vanishes identically. -/
theorem firstSchurComplement_row_eq_zero [Fintype i₁] [Fintype i₂] [DecidableEq i₂]
    (J₁₂ : Matrix i₁ i₂ R) (J₂₁ : Matrix i₂ i₁ R) (J₂₂ : Matrix i₂ i₂ R) (J₂s : Matrix i₂ is R)
    (Js₂ : Matrix is i₂ R) (Jss : Matrix is is R) (D₂₂Inv : Matrix i₂ i₂ R)
    (Jtilde₁₁Inv : Matrix i₁ i₁ R) {r : is} (hr : ∀ c, Js₂ r c = 0) :
    (∀ c, (-(Js₂ * D₂₂Inv * J₂₁)) r c = 0) ∧
    (∀ c, (firstSchurComplement J₁₂ J₂₁ J₂₂ J₂s Js₂ Jss D₂₂Inv Jtilde₁₁Inv).toBlocks₂₁ r c =
      0) := by
  have h0 : ∀ c, (Js₂ * D₂₂Inv * J₂₁) r c = 0 := fun c ↦ by simp [Matrix.mul_apply, hr]
  refine ⟨fun c ↦ by simp [h0 c], fun c ↦ ?_⟩
  have h2 : (Js₂ * D₂₂Inv * J₂₁ * Jtilde₁₁Inv * J₁₂) r c = 0 := by simp [Matrix.mul_apply, h0]
  rw [firstSchurComplement_def, toBlocks_fromBlocks₂₁]
  simp only [Matrix.neg_mul, sub_neg_eq_add, Matrix.add_apply, hr c, h2, add_zero]

end ContactPreprocessing

section DetContactTransform

variable {i₁ i₂ is R : Type*} [CommRing R] [Fintype i₁] [Fintype i₂] [Fintype is]
  [DecidableEq i₁] [DecidableEq i₂] [DecidableEq is]

/-- The preprocessing linear transformation `Q_r` has determinant `1`. -/
@[simp, grind =]
theorem det_rightContactTransform (D₂₂Inv : Matrix i₂ i₂ R) (J₂₁ : Matrix i₂ i₁ R) :
    (rightContactTransform (is := is) D₂₂Inv J₂₁).det = 1 := by
  rw [rightContactTransform_def, det_blockLowerShear]

end DetContactTransform

/-! ### 3. 5-Block Preconditioners P̂, P, Nested Schur Complements, and Algorithm 2 -/

section SecondSchurFlow

variable {i₄ i₅ R : Type*}

/-- The second-level flow block matrix `S² = [J₄₄, J₄₅; J₅₄, S²₅₅]`. -/
def secondSchurFlow (J₄₄ : Matrix i₄ i₄ R) (J₄₅ : Matrix i₄ i₅ R) (J₅₄ : Matrix i₅ i₄ R)
    (S2_55 : Matrix i₅ i₅ R) : Matrix (i₄ ⊕ i₅) (i₄ ⊕ i₅) R :=
  fromBlocks J₄₄ J₄₅ J₅₄ S2_55

/-- Definitional equation for `secondSchurFlow`. -/
theorem secondSchurFlow_def (J₄₄ : Matrix i₄ i₄ R) (J₄₅ : Matrix i₄ i₅ R) (J₅₄ : Matrix i₅ i₄ R)
    (S2_55 : Matrix i₅ i₅ R) :
    secondSchurFlow J₄₄ J₄₅ J₅₄ S2_55 = fromBlocks J₄₄ J₄₅ J₅₄ S2_55 := rfl

end SecondSchurFlow

section FiveBlockPreconditioner

variable {i₁ i₂ i₃ i₄ i₅ R : Type*} [Ring R]

/-- The third-level Schur complement pivot `S³₅₅ = S²₅₅ - J₅₄ * D₄₄Inv * J₄₅`. -/
def thirdSchurPivot [Fintype i₄] (S2_55 : Matrix i₅ i₅ R) (J₅₄ : Matrix i₅ i₄ R)
    (D₄₄Inv : Matrix i₄ i₄ R) (J₄₅ : Matrix i₄ i₅ R) : Matrix i₅ i₅ R :=
  genSchurComplement₁₁ J₄₅ J₅₄ S2_55 D₄₄Inv

/-- Definitional equation for `thirdSchurPivot`. -/
theorem thirdSchurPivot_def [Fintype i₄] (S2_55 : Matrix i₅ i₅ R) (J₅₄ : Matrix i₅ i₄ R)
    (D₄₄Inv : Matrix i₄ i₄ R) (J₄₅ : Matrix i₄ i₅ R) :
    thirdSchurPivot S2_55 J₅₄ D₄₄Inv J₄₅ = S2_55 - J₅₄ * D₄₄Inv * J₄₅ := rfl

/-- The mechanics-to-flow coupling matrix `B` on `(i₁ ⊕ (i₂ ⊕ i₃)) × (i₄ ⊕ i₅)` with zero contact
row (block 1) and zero interface-flow column (block 4). -/
def mechFlowCoupling (J₂₅ : Matrix i₂ i₅ R) (J₃₅ : Matrix i₃ i₅ R) :
    Matrix (i₁ ⊕ (i₂ ⊕ i₃)) (i₄ ⊕ i₅) R :=
  fromBlocks (0 : Matrix i₁ i₄ R) (0 : Matrix i₁ i₅ R) (0 : Matrix (i₂ ⊕ i₃) i₄ R)
    (colBlockPair J₂₅ J₃₅)

/-- Definitional equation for `mechFlowCoupling`. -/
theorem mechFlowCoupling_def (J₂₅ : Matrix i₂ i₅ R) (J₃₅ : Matrix i₃ i₅ R) :
    mechFlowCoupling (i₁ := i₁) (i₄ := i₄) J₂₅ J₃₅ =
      fromBlocks (0 : Matrix i₁ i₄ R) (0 : Matrix i₁ i₅ R) (0 : Matrix (i₂ ⊕ i₃) i₄ R)
        (colBlockPair J₂₅ J₃₅) := rfl

/-- The flow-to-mechanics coupling matrix `C` on `(i₄ ⊕ i₅) × (i₁ ⊕ (i₂ ⊕ i₃))` with zero
interface-flow row (block 4) and zero contact column (block 1). -/
def flowMechCoupling (J₅₂ : Matrix i₅ i₂ R) (J₅₃ : Matrix i₅ i₃ R) :
    Matrix (i₄ ⊕ i₅) (i₁ ⊕ (i₂ ⊕ i₃)) R :=
  fromBlocks (0 : Matrix i₄ i₁ R) (0 : Matrix i₄ (i₂ ⊕ i₃) R) (0 : Matrix i₅ i₁ R)
    (Matrix.of fun r ↦ Sum.elim (J₅₂ r) (J₅₃ r))

/-- Definitional equation for `flowMechCoupling`. -/
theorem flowMechCoupling_def (J₅₂ : Matrix i₅ i₂ R) (J₅₃ : Matrix i₅ i₃ R) :
    flowMechCoupling (i₁ := i₁) (i₄ := i₄) J₅₂ J₅₃ =
      fromBlocks (0 : Matrix i₄ i₁ R) (0 : Matrix i₄ (i₂ ⊕ i₃) R) (0 : Matrix i₅ i₁ R)
        (Matrix.of fun r ↦ Sum.elim (J₅₂ r) (J₅₃ r)) := rfl

/-- The sequential fixed-stress preconditioner `P̂ = [A, B; 0, S_fs]` on `M ⊕ F`. -/
def sequentialPrecond {M F : Type*} (A : Matrix M M R) (B : Matrix M F R) (Sfs : Matrix F F R) :
    Matrix (M ⊕ F) (M ⊕ F) R :=
  fromBlocks A B 0 Sfs

/-- Definitional equation for `sequentialPrecond`. -/
theorem sequentialPrecond_def {M F : Type*} (A : Matrix M M R) (B : Matrix M F R)
    (Sfs : Matrix F F R) : sequentialPrecond A B Sfs = fromBlocks A B 0 Sfs := rfl

/-- The 5-block nested upper-triangular preconditioner `P` on
`(i₁ ⊕ (i₂ ⊕ i₃)) ⊕ (i₄ ⊕ i₅)` combining contact, momentum/interface-force, interface-flow, and
mass-balance Schur blocks. -/
def nestedPrecond (Jtilde₁₁ : Matrix i₁ i₁ R) (J₁₂ : Matrix i₁ i₂ R) (S1_22 : Matrix i₂ i₂ R)
    (J₂₃ : Matrix i₂ i₃ R) (S1_32 : Matrix i₃ i₂ R) (J₃₃ : Matrix i₃ i₃ R) (J₂₅ : Matrix i₂ i₅ R)
    (J₃₅ : Matrix i₃ i₅ R) (J₄₄ : Matrix i₄ i₄ R) (J₄₅ : Matrix i₄ i₅ R)
    (S3_55 : Matrix i₅ i₅ R) :
    Matrix ((i₁ ⊕ (i₂ ⊕ i₃)) ⊕ (i₄ ⊕ i₅)) ((i₁ ⊕ (i₂ ⊕ i₃)) ⊕ (i₄ ⊕ i₅)) R :=
  fromBlocks
    (fromBlocks Jtilde₁₁ (rowBlockLeft J₁₂) 0 (fromBlocks S1_22 J₂₃ S1_32 J₃₃))
    (mechFlowCoupling J₂₅ J₃₅) 0 (fromBlocks J₄₄ J₄₅ 0 S3_55)

/-- Definitional equation for `nestedPrecond`. -/
theorem nestedPrecond_def (Jtilde₁₁ : Matrix i₁ i₁ R) (J₁₂ : Matrix i₁ i₂ R)
    (S1_22 : Matrix i₂ i₂ R) (J₂₃ : Matrix i₂ i₃ R) (S1_32 : Matrix i₃ i₂ R)
    (J₃₃ : Matrix i₃ i₃ R) (J₂₅ : Matrix i₂ i₅ R) (J₃₅ : Matrix i₃ i₅ R) (J₄₄ : Matrix i₄ i₄ R)
    (J₄₅ : Matrix i₄ i₅ R) (S3_55 : Matrix i₅ i₅ R) :
    nestedPrecond Jtilde₁₁ J₁₂ S1_22 J₂₃ S1_32 J₃₃ J₂₅ J₃₅ J₄₄ J₄₅ S3_55 =
      fromBlocks (fromBlocks Jtilde₁₁ (rowBlockLeft J₁₂) 0 (fromBlocks S1_22 J₂₃ S1_32 J₃₃))
        (mechFlowCoupling J₂₅ J₃₅) 0 (fromBlocks J₄₄ J₄₅ 0 S3_55) := rfl

/-- Exact-subsolver block backward-substitution operator solving `P *ᵥ v = w` sequentially through
`S³₅₅`, `J₄₄`, `[S¹₂₂, J₂₃; S¹₃₂, J₃₃]`, and `J̃₁₁`. -/
def applyPrecondExact [Fintype i₁] [Fintype i₂] [Fintype i₃] [Fintype i₄] [Fintype i₅]
    (Jtilde₁₁Inv : Matrix i₁ i₁ R) (J₁₂ : Matrix i₁ i₂ R)
    (S1ElasInv : Matrix (i₂ ⊕ i₃) (i₂ ⊕ i₃) R) (J₂₅ : Matrix i₂ i₅ R) (J₃₅ : Matrix i₃ i₅ R)
    (J₄₄Inv : Matrix i₄ i₄ R) (J₄₅ : Matrix i₄ i₅ R) (S3_55Inv : Matrix i₅ i₅ R)
    (w : (i₁ ⊕ (i₂ ⊕ i₃)) ⊕ (i₄ ⊕ i₅) → R) :
    (i₁ ⊕ (i₂ ⊕ i₃)) ⊕ (i₄ ⊕ i₅) → R :=
  let v₅ : i₅ → R := S3_55Inv *ᵥ fun i ↦ w (Sum.inr (Sum.inr i))
  let v₄ : i₄ → R := J₄₄Inv *ᵥ ((fun i ↦ w (Sum.inr (Sum.inl i))) - J₄₅ *ᵥ v₅)
  let v₂₃ : i₂ ⊕ i₃ → R :=
    S1ElasInv *ᵥ Sum.elim ((fun i ↦ w (Sum.inl (Sum.inr (Sum.inl i)))) - J₂₅ *ᵥ v₅)
      ((fun i ↦ w (Sum.inl (Sum.inr (Sum.inr i)))) - J₃₅ *ᵥ v₅)
  let v₁ : i₁ → R :=
    Jtilde₁₁Inv *ᵥ ((fun i ↦ w (Sum.inl (Sum.inl i))) - J₁₂ *ᵥ (v₂₃ ∘ Sum.inl))
  Sum.elim (Sum.elim v₁ v₂₃) (Sum.elim v₄ v₅)

/-- Definitional equation for `applyPrecondExact`. -/
theorem applyPrecondExact_def [Fintype i₁] [Fintype i₂] [Fintype i₃] [Fintype i₄] [Fintype i₅]
    (Jtilde₁₁Inv : Matrix i₁ i₁ R) (J₁₂ : Matrix i₁ i₂ R)
    (S1ElasInv : Matrix (i₂ ⊕ i₃) (i₂ ⊕ i₃) R) (J₂₅ : Matrix i₂ i₅ R) (J₃₅ : Matrix i₃ i₅ R)
    (J₄₄Inv : Matrix i₄ i₄ R) (J₄₅ : Matrix i₄ i₅ R) (S3_55Inv : Matrix i₅ i₅ R)
    (w : (i₁ ⊕ (i₂ ⊕ i₃)) ⊕ (i₄ ⊕ i₅) → R) :
    applyPrecondExact Jtilde₁₁Inv J₁₂ S1ElasInv J₂₅ J₃₅ J₄₄Inv J₄₅ S3_55Inv w =
      let v₅ : i₅ → R := S3_55Inv *ᵥ fun i ↦ w (Sum.inr (Sum.inr i))
      let v₄ : i₄ → R := J₄₄Inv *ᵥ ((fun i ↦ w (Sum.inr (Sum.inl i))) - J₄₅ *ᵥ v₅)
      let v₂₃ : i₂ ⊕ i₃ → R :=
        S1ElasInv *ᵥ Sum.elim ((fun i ↦ w (Sum.inl (Sum.inr (Sum.inl i)))) - J₂₅ *ᵥ v₅)
          ((fun i ↦ w (Sum.inl (Sum.inr (Sum.inr i)))) - J₃₅ *ᵥ v₅)
      let v₁ : i₁ → R :=
        Jtilde₁₁Inv *ᵥ ((fun i ↦ w (Sum.inl (Sum.inl i))) - J₁₂ *ᵥ (v₂₃ ∘ Sum.inl))
      Sum.elim (Sum.elim v₁ v₂₃) (Sum.elim v₄ v₅) := rfl

private theorem rowBlockLeft_mulVec [Fintype i₂] [Fintype i₃] (M : Matrix i₁ i₂ R)
    (v : i₂ ⊕ i₃ → R) : rowBlockLeft M *ᵥ v = M *ᵥ (v ∘ Sum.inl) := by
  ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private theorem colBlockPair_mulVec [Fintype i₅] (M₁ : Matrix i₂ i₅ R) (M₂ : Matrix i₃ i₅ R)
    (v : i₅ → R) : colBlockPair M₁ M₂ *ᵥ v = Sum.elim (M₁ *ᵥ v) (M₂ *ᵥ v) := by
  ext x; cases x <;> simp [Matrix.mulVec, dotProduct]

/-- Exactness of block backward substitution: when all four diagonal block subsolvers are exact
right inverses, `nestedPrecond *ᵥ applyPrecondExact w = w`. -/
theorem nestedPrecond_mulVec_applyPrecondExact [Fintype i₁] [Fintype i₂] [Fintype i₃] [Fintype i₄]
    [Fintype i₅] [DecidableEq i₁] [DecidableEq i₂] [DecidableEq i₃] [DecidableEq i₄]
    [DecidableEq i₅]
    {Jtilde₁₁ Jtilde₁₁Inv : Matrix i₁ i₁ R} (J₁₂ : Matrix i₁ i₂ R)
    {S1_22 : Matrix i₂ i₂ R} {J₂₃ : Matrix i₂ i₃ R} {S1_32 : Matrix i₃ i₂ R}
    {J₃₃ : Matrix i₃ i₃ R} {S1ElasInv : Matrix (i₂ ⊕ i₃) (i₂ ⊕ i₃) R}
    (J₂₅ : Matrix i₂ i₅ R) (J₃₅ : Matrix i₃ i₅ R)
    {J₄₄ J₄₄Inv : Matrix i₄ i₄ R} (J₄₅ : Matrix i₄ i₅ R)
    {S3_55 S3_55Inv : Matrix i₅ i₅ R}
    (h1 : Jtilde₁₁ * Jtilde₁₁Inv = 1) (h23 : fromBlocks S1_22 J₂₃ S1_32 J₃₃ * S1ElasInv = 1)
    (h4 : J₄₄ * J₄₄Inv = 1) (h5 : S3_55 * S3_55Inv = 1)
    (w : (i₁ ⊕ (i₂ ⊕ i₃)) ⊕ (i₄ ⊕ i₅) → R) :
    nestedPrecond Jtilde₁₁ J₁₂ S1_22 J₂₃ S1_32 J₃₃ J₂₅ J₃₅ J₄₄ J₄₅ S3_55 *ᵥ
      applyPrecondExact Jtilde₁₁Inv J₁₂ S1ElasInv J₂₅ J₃₅ J₄₄Inv J₄₅ S3_55Inv w = w := by
  let w₁ : i₁ → R := fun i ↦ w (Sum.inl (Sum.inl i))
  let w₂ : i₂ → R := fun i ↦ w (Sum.inl (Sum.inr (Sum.inl i)))
  let w₃ : i₃ → R := fun i ↦ w (Sum.inl (Sum.inr (Sum.inr i)))
  let w₄ : i₄ → R := fun i ↦ w (Sum.inr (Sum.inl i))
  let w₅ : i₅ → R := fun i ↦ w (Sum.inr (Sum.inr i))
  let v₅ : i₅ → R := S3_55Inv *ᵥ w₅
  let v₄ : i₄ → R := J₄₄Inv *ᵥ (w₄ - J₄₅ *ᵥ v₅)
  let v₂₃ : i₂ ⊕ i₃ → R := S1ElasInv *ᵥ Sum.elim (w₂ - J₂₅ *ᵥ v₅) (w₃ - J₃₅ *ᵥ v₅)
  let v₁ : i₁ → R := Jtilde₁₁Inv *ᵥ (w₁ - J₁₂ *ᵥ (v₂₃ ∘ Sum.inl))
  have hv5 : S3_55 *ᵥ v₅ = w₅ := by simp [v₅, mulVec_mulVec, h5]
  have hv4 : J₄₄ *ᵥ v₄ + J₄₅ *ᵥ v₅ = w₄ := by simp [v₄, mulVec_mulVec, h4]
  have hv23 : fromBlocks S1_22 J₂₃ S1_32 J₃₃ *ᵥ v₂₃ + colBlockPair J₂₅ J₃₅ *ᵥ v₅ =
      Sum.elim w₂ w₃ := by
    rw [show fromBlocks S1_22 J₂₃ S1_32 J₃₃ *ᵥ v₂₃ =
        Sum.elim (w₂ - J₂₅ *ᵥ v₅) (w₃ - J₃₅ *ᵥ v₅) by simp [v₂₃, mulVec_mulVec, h23],
      colBlockPair_mulVec]
    ext x; cases x <;> simp
  have hv1 : Jtilde₁₁ *ᵥ v₁ + rowBlockLeft J₁₂ *ᵥ v₂₃ = w₁ := by
    rw [rowBlockLeft_mulVec]; simp [v₁, mulVec_mulVec, h1]
  rw [nestedPrecond_def, mechFlowCoupling_def, applyPrecondExact_def]
  change fromBlocks
      (fromBlocks Jtilde₁₁ (rowBlockLeft J₁₂) 0 (fromBlocks S1_22 J₂₃ S1_32 J₃₃))
      (fromBlocks (0 : Matrix i₁ i₄ R) (0 : Matrix i₁ i₅ R) (0 : Matrix (i₂ ⊕ i₃) i₄ R)
        (colBlockPair J₂₅ J₃₅)) 0 (fromBlocks J₄₄ J₄₅ 0 S3_55) *ᵥ
    Sum.elim (Sum.elim v₁ v₂₃) (Sum.elim v₄ v₅) = w
  rw [fromBlocks_mulVec]
  ext x
  rcases x with (x₁ | (x₂ | x₃)) | (x₄ | x₅)
  · simp only [Sum.elim_inl, fromBlocks_mulVec, Pi.add_apply, zero_mulVec, Pi.zero_apply, add_zero]
    exact congrFun hv1 x₁
  · have h23' := congrFun hv23 (Sum.inl x₂)
    rw [fromBlocks_mulVec] at h23'
    simpa [fromBlocks_mulVec, w₂] using h23'
  · have h23' := congrFun hv23 (Sum.inr x₃)
    rw [fromBlocks_mulVec] at h23'
    simpa [fromBlocks_mulVec, w₃] using h23'
  · simp only [Sum.elim_inr, Sum.elim_inl, fromBlocks_mulVec, Pi.add_apply, zero_mulVec, zero_add]
    exact congrFun hv4 x₄
  · simp only [Sum.elim_inr, fromBlocks_mulVec, zero_mulVec, zero_add]
    exact congrFun hv5 x₅

end FiveBlockPreconditioner

end Poromechanics

end Papers.arxiv_2501_07441
