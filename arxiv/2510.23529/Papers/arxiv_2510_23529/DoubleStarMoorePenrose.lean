module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cláudia Mendes Araújo, Faustino A. Maciala,
   and Pedro Patrício, "On generalized inverses of matrices associated with certain graph
   classes", arXiv:2510.23529 (arXiv:2510.23529v1), https://arxiv.org/abs/2510.23529v1, DOI:
   https://doi.org/10.1007/s00009-026-03059-6. Original paper copyright (c) 2025 Cláudia Mendes
   Araújo, Faustino A. Maciala, and Pedro Patrício, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC
   BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or
   affiliation with the original authors or copyright holders is implied. See
   Papers/arxiv_2510_23529/README.md.
-/

public import Papers.arxiv_2510_23529.Preliminaries

import Mathlib.Algebra.Field.ZMod

/-!
# Moore–Penrose Inverses of Double Star Digraph Matrices

Formalization of Section 3.2 of Cláudia Mendes Araújo, Faustino A.
Maciala, and Pedro Patrício, *On generalized inverses of matrices associated with certain graph
classes* (`generalized_inverses.tex`, `arXiv:2510.23529v1`):
1. **Schur block invertibility**: `fromBlocks_one_isUnit_iff_and_inv` and
   `fromBlocks_one_isUnit_iff_and_inv_comm`.
2. **Gram matrices and Schur reductions**:
   `(doubleStarFactorL a b y w)ᴴ * doubleStarFactorL a b y w`,
   `doubleStarFactorR x z * (doubleStarFactorR x z)ᴴ`, and `IsUnit` criteria over `*`-fields.
3. **Explicit Moore–Penrose characterization**:
   `doubleStarMoorePenroseInv`, `isMoorePenroseInverse_doubleStarMatrix`,
   `exists_isMoorePenroseInverse_doubleStarMatrix_iff`,
   `isMoorePenroseInverse_doubleStarMatrix_iff`,
   and `exists_isMoorePenroseInverse_of_iso_doubleStarDigraph`.
4. **Non-vacuity benchmark witnesses**: positive non-real witness over `ℂ` (`Fin 2`, `Fin 1`) and
   negative non-ordered-star witness over `ZMod 5` (`Fin 2`, `Fin 1`).

## Main declarations

- `fromBlocks_one_isUnit_iff_and_inv`, `fromBlocks_one_isUnit_iff_and_inv_comm`.
- `conjTranspose_doubleStarFactorL_mul_doubleStarFactorL`,
  `doubleStarFactorR_mul_conjTranspose_doubleStarFactorR`,
  `isUnit_conjTranspose_doubleStarFactorL_mul_iff`,
  `isUnit_doubleStarFactorR_mul_conjTranspose_iff`.
- `doubleStarMoorePenroseInv`, `doubleStarMoorePenroseInv_def`,
  `isMoorePenroseInverse_doubleStarMatrix`,
  `exists_isMoorePenroseInverse_doubleStarMatrix_iff_of_ne_zero`,
  `exists_isMoorePenroseInverse_doubleStarMatrix_iff`,
  `isMoorePenroseInverse_doubleStarMatrix_iff`,
  `exists_isMoorePenroseInverse_of_iso_doubleStarDigraph`.
- `doubleStarMoorePenrose_complex_witness`, `doubleStarMoorePenrose_zmod_five_witness`,
  `exists_starRing_zmod_five_doubleStar_not_isMoorePenroseInverse`.

## Source correspondence (`generalized_inverses.tex`, `arXiv:2510.23529v1`, lines 492–581)

-  (lines 498–500): `fromBlocks_one_isUnit_iff_and_inv`,
  `fromBlocks_one_isUnit_iff_and_inv_comm`.
- Gram Schur reductions (lines 531–580):
  `conjTranspose_doubleStarFactorL_mul_doubleStarFactorL`,
  `doubleStarFactorR_mul_conjTranspose_doubleStarFactorR`,
  `isUnit_conjTranspose_doubleStarFactorL_mul_iff`,
  `isUnit_doubleStarFactorR_mul_conjTranspose_iff`.
-  (lines 503–581): `doubleStarMoorePenroseInv`,
  `exists_isMoorePenroseInverse_doubleStarMatrix_iff_of_ne_zero`,
  `exists_isMoorePenroseInverse_doubleStarMatrix_iff`, `isMoorePenroseInverse_doubleStarMatrix`,
  `isMoorePenroseInverse_doubleStarMatrix_iff`,
  `exists_isMoorePenroseInverse_of_iso_doubleStarDigraph`.

## Formalization Notes

None in Section 3.2 (the block existence and explicit Moore–Penrose formula hold for arbitrary
`a, b : K` without needing `a ≠ 0` or `b ≠ 0`, which enter through
`exists_isMoorePenroseInverse_of_iso_doubleStarDigraph`).
-/

@[expose] public section

namespace Papers.arxiv_2510_23529

open Matrix

/-! ### 1. Block Schur invertibility and explicit inverse -/

section BlockSchurLemma

/-- Over any ring `R`, `fromBlocks α β γ (1 : Matrix n n R)` is a unit if and only if
`α - β * γ` is a unit, with explicit two-sided Schur block inverse for any unit representative `u`
of `α - β * γ`. -/
theorem fromBlocks_one_isUnit_iff_and_inv {m n R : Type*} [Ring R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (α : Matrix m m R) (β : Matrix m n R) (γ : Matrix n m R) :
    (IsUnit (fromBlocks α β γ (1 : Matrix n n R)) ↔ IsUnit (α - β * γ)) ∧
      ∀ u : (Matrix m m R)ˣ, (u : Matrix m m R) = α - β * γ →
        let S : Matrix (m ⊕ n) (m ⊕ n) R :=
          fromBlocks (↑u⁻¹ : Matrix m m R) (-((↑u⁻¹ : Matrix m m R) * β))
            (-(γ * (↑u⁻¹ : Matrix m m R))) (1 + γ * (↑u⁻¹ : Matrix m m R) * β)
        fromBlocks α β γ (1 : Matrix n n R) * S = 1 ∧
          S * fromBlocks α β γ (1 : Matrix n n R) = 1 :=
  ⟨Matrix.isUnit_fromBlocks_one_iff α β γ,
    fun _ hu ↦ ⟨Matrix.fromBlocks_one_mul_schurInv hu, Matrix.schurInv_mul_fromBlocks_one hu⟩⟩

/-- Over any commutative ring `R`, `fromBlocks α β γ (1 : Matrix n n R)` is a unit if and only if
`α - β * γ` is a unit, with explicit nonsingular matrix inverse formula. -/
theorem fromBlocks_one_isUnit_iff_and_inv_comm {m n R : Type*} [CommRing R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (α : Matrix m m R) (β : Matrix m n R) (γ : Matrix n m R) :
    (IsUnit (fromBlocks α β γ (1 : Matrix n n R)) ↔ IsUnit (α - β * γ)) ∧
      (IsUnit (α - β * γ) →
        (fromBlocks α β γ (1 : Matrix n n R))⁻¹ =
          fromBlocks (α - β * γ)⁻¹ (-((α - β * γ)⁻¹ * β)) (-(γ * (α - β * γ)⁻¹))
            (1 + γ * (α - β * γ)⁻¹ * β)) :=
  ⟨Matrix.isUnit_fromBlocks_one_iff α β γ, fun h ↦ Matrix.inv_fromBlocks_one h⟩

end BlockSchurLemma

/-! ### 2. Gram matrices and Schur reduction for double-star factors -/

section GramMatrices

/-- Explicit block form of the Gram matrix
`(doubleStarFactorL a b y w)ᴴ * doubleStarFactorL a b y w` over a commutative `*`-semiring. -/
theorem conjTranspose_doubleStarFactorL_mul_doubleStarFactorL {α β K : Type*}
    [CommSemiring K] [StarRing K] [Fintype α] [Fintype β]
    (a b : K) (y : α → K) (w : β → K) :
    (doubleStarFactorL a b y w)ᴴ * doubleStarFactorL a b y w =
      fromBlocks
        (fromBlocks (scalarMat1 (y ⬝ᵥ star y + star b * b)) 0 0 1)
        (fromBlocks 0 (scalarMat1 (star b)) (scalarMat1 a) 0)
        (fromBlocks 0 (scalarMat1 (star a)) (scalarMat1 b) 0)
        (fromBlocks (scalarMat1 (w ⬝ᵥ star w + star a * a)) 0 0 1) := by
  rw [doubleStarFactorL_def, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp only [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
    Matrix.conjTranspose_replicateCol, Matrix.conjTranspose_zero, Matrix.conjTranspose_one,
    scalarMat1_conjTranspose, scalarMat1_mul, ← scalarMat1_add, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, replicateRow_mul_replicateCol_eq_scalarMat1,
    dotProduct_comm (star y) y, dotProduct_comm (star w) w, add_comm (star a * a) (w ⬝ᵥ star w)]

/-- Explicit block form of the dual Gram matrix
`doubleStarFactorR x z * (doubleStarFactorR x z)ᴴ` over any `*`-semiring. -/
theorem doubleStarFactorR_mul_conjTranspose_doubleStarFactorR {α β K : Type*}
    [Semiring K] [StarRing K] [Fintype α] [Fintype β] (x : α → K) (z : β → K) :
    doubleStarFactorR x z * (doubleStarFactorR x z)ᴴ =
      fromBlocks
        (fromBlocks 1 0 0 (scalarMat1 (x ⬝ᵥ star x))) 0 0
        (fromBlocks 1 0 0 (scalarMat1 (z ⬝ᵥ star z))) := by
  rw [doubleStarFactorR_def, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp only [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.conjTranspose_replicateRow, Matrix.conjTranspose_zero, Matrix.conjTranspose_one,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add,
    replicateRow_mul_replicateCol_eq_scalarMat1]

private lemma isUnit_fromBlocks_diag {m n R : Type*} [CommRing R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m m R) (D : Matrix n n R) :
    IsUnit (fromBlocks A 0 0 D) ↔ IsUnit A ∧ IsUnit D := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁, IsUnit.mul_iff,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.isUnit_iff_isUnit_det]
private lemma isUnit_fromBlocks_one_scalarMat1_iff {K : Type*} [Field K] (s : K) :
    IsUnit (fromBlocks (1 : Matrix (Fin 1) (Fin 1) K) 0 0 (scalarMat1 s)) ↔ s ≠ 0 := by
  rw [isUnit_fromBlocks_diag, isUnit_scalarMat1_iff, isUnit_iff_ne_zero]; simp
private lemma isUnit_fromBlocks_scalarMat1_diag_iff {K : Type*} [Field K] (u v : K) :
    IsUnit (fromBlocks (scalarMat1 u) 0 0 (scalarMat1 v)) ↔ u ≠ 0 ∧ v ≠ 0 := by
  rw [isUnit_fromBlocks_diag, isUnit_scalarMat1_iff, isUnit_scalarMat1_iff,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero]

/-- Over any `*`-field `K`, the Gram matrix
`(doubleStarFactorL a b y w)ᴴ * doubleStarFactorL a b y w` is invertible if and only if
`y ⬝ᵥ star y ≠ 0` and `w ⬝ᵥ star w ≠ 0`. -/
theorem isUnit_conjTranspose_doubleStarFactorL_mul_iff {α β K : Type*}
    [Field K] [StarRing K] [Fintype α] [Fintype β] (a b : K) (y : α → K) (w : β → K) :
    IsUnit ((doubleStarFactorL a b y w)ᴴ * doubleStarFactorL a b y w) ↔
      y ⬝ᵥ star y ≠ 0 ∧ w ⬝ᵥ star w ≠ 0 := by
  let σ : Equiv.Perm ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) :=
    Equiv.sumSumSumComm (Fin 1) (Fin 1) (Fin 1) (Fin 1)
  have hsub : ((doubleStarFactorL a b y w)ᴴ * doubleStarFactorL a b y w).submatrix σ σ =
      fromBlocks
        (fromBlocks (scalarMat1 (y ⬝ᵥ star y + star b * b)) 0 0
          (scalarMat1 (w ⬝ᵥ star w + star a * a)))
        (fromBlocks 0 (scalarMat1 (star b)) (scalarMat1 (star a)) 0)
        (fromBlocks 0 (scalarMat1 a) (scalarMat1 b) 0)
        (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) := by
    rw [conjTranspose_doubleStarFactorL_mul_doubleStarFactorL]
    ext u v
    rcases u with (i | i) | (i | i) <;> rcases v with (j | j) | (j | j) <;>
      simp [σ, Matrix.one_apply]
  rw [(isPermSimilar_of_submatrix σ hsub).isUnit_iff, Matrix.isUnit_fromBlocks_one_iff]
  have hschur :
      fromBlocks (scalarMat1 (y ⬝ᵥ star y + star b * b)) 0 0
          (scalarMat1 (w ⬝ᵥ star w + star a * a)) -
        fromBlocks 0 (scalarMat1 (star b)) (scalarMat1 (star a)) 0 *
          fromBlocks 0 (scalarMat1 a) (scalarMat1 b) 0 =
        fromBlocks (scalarMat1 (y ⬝ᵥ star y)) 0 0 (scalarMat1 (w ⬝ᵥ star w)) := by
    rw [Matrix.fromBlocks_multiply, sub_eq_add_neg, Matrix.fromBlocks_neg,
      Matrix.fromBlocks_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, scalarMat1_mul,
      ← scalarMat1_neg, ← scalarMat1_add, neg_zero, add_neg_cancel_right]
  rw [hschur, isUnit_fromBlocks_scalarMat1_diag_iff]

/-- Over any `*`-field `K`, the dual Gram matrix
`doubleStarFactorR x z * (doubleStarFactorR x z)ᴴ` is invertible if and only if
`x ⬝ᵥ star x ≠ 0` and `z ⬝ᵥ star z ≠ 0`. -/
theorem isUnit_doubleStarFactorR_mul_conjTranspose_iff {α β K : Type*}
    [Field K] [StarRing K] [Fintype α] [Fintype β] (x : α → K) (z : β → K) :
    IsUnit (doubleStarFactorR x z * (doubleStarFactorR x z)ᴴ) ↔
      x ⬝ᵥ star x ≠ 0 ∧ z ⬝ᵥ star z ≠ 0 := by
  rw [doubleStarFactorR_mul_conjTranspose_doubleStarFactorR, isUnit_fromBlocks_diag,
    isUnit_fromBlocks_one_scalarMat1_iff, isUnit_fromBlocks_one_scalarMat1_iff]

end GramMatrices
/-! ### 3. Explicit Moore–Penrose inverse of `doubleStarMatrix` -/
section DoubleStarMoorePenroseDef
variable {α β K : Type*} [Ring K] [Inv K] [Star K] [Fintype α] [Fintype β]

/-- Explicit candidate Moore–Penrose inverse `M†` of `doubleStarMatrix a b x y z w`. -/
def doubleStarMoorePenroseInv (a b : K) (x y : α → K) (z w : β → K) :
    Matrix (DoubleStarIdx α β) (DoubleStarIdx α β) K :=
  let s := x ⬝ᵥ star x
  let u := y ⬝ᵥ star y
  let t := z ⬝ᵥ star z
  let v := w ⬝ᵥ star w
  fromBlocks
    (fromBlocks 0 (replicateRow (Fin 1) (u⁻¹ • star y)) (replicateCol (Fin 1) (s⁻¹ • star x)) 0)
    (fromBlocks 0 0 0 (-(s⁻¹ * a * v⁻¹) • vecMulVec (star x) (star w)))
    (fromBlocks 0 0 0 (-(t⁻¹ * b * u⁻¹) • vecMulVec (star z) (star y)))
    (fromBlocks 0 (replicateRow (Fin 1) (v⁻¹ • star w)) (replicateCol (Fin 1) (t⁻¹ • star z)) 0)

/-- Definitional unfolding of `doubleStarMoorePenroseInv`. -/
theorem doubleStarMoorePenroseInv_def (a b : K) (x y : α → K) (z w : β → K) :
    doubleStarMoorePenroseInv a b x y z w =
      fromBlocks
        (fromBlocks 0 (replicateRow (Fin 1) ((y ⬝ᵥ star y)⁻¹ • star y))
          (replicateCol (Fin 1) ((x ⬝ᵥ star x)⁻¹ • star x)) 0)
        (fromBlocks 0 0 0
          (-((x ⬝ᵥ star x)⁻¹ * a * (w ⬝ᵥ star w)⁻¹) • vecMulVec (star x) (star w)))
        (fromBlocks 0 0 0
          (-((z ⬝ᵥ star z)⁻¹ * b * (y ⬝ᵥ star y)⁻¹) • vecMulVec (star z) (star y)))
        (fromBlocks 0 (replicateRow (Fin 1) ((w ⬝ᵥ star w)⁻¹ • star w))
          (replicateCol (Fin 1) ((z ⬝ᵥ star z)⁻¹ • star z)) 0) := rfl
@[simp, grind =] theorem toBlocks₁₁_doubleStarMoorePenroseInv
    (a b : K) (x y : α → K) (z w : β → K) :
    (doubleStarMoorePenroseInv a b x y z w).toBlocks₁₁ =
      fromBlocks 0 (replicateRow (Fin 1) ((y ⬝ᵥ star y)⁻¹ • star y))
        (replicateCol (Fin 1) ((x ⬝ᵥ star x)⁻¹ • star x)) 0 := rfl
@[simp, grind =] theorem toBlocks₁₂_doubleStarMoorePenroseInv
    (a b : K) (x y : α → K) (z w : β → K) :
    (doubleStarMoorePenroseInv a b x y z w).toBlocks₁₂ =
      fromBlocks 0 0 0
        (-((x ⬝ᵥ star x)⁻¹ * a * (w ⬝ᵥ star w)⁻¹) • vecMulVec (star x) (star w)) := rfl
@[simp, grind =] theorem toBlocks₂₁_doubleStarMoorePenroseInv
    (a b : K) (x y : α → K) (z w : β → K) :
    (doubleStarMoorePenroseInv a b x y z w).toBlocks₂₁ =
      fromBlocks 0 0 0
        (-((z ⬝ᵥ star z)⁻¹ * b * (y ⬝ᵥ star y)⁻¹) • vecMulVec (star z) (star y)) := rfl
@[simp, grind =] theorem toBlocks₂₂_doubleStarMoorePenroseInv
    (a b : K) (x y : α → K) (z w : β → K) :
    (doubleStarMoorePenroseInv a b x y z w).toBlocks₂₂ =
      fromBlocks 0 (replicateRow (Fin 1) ((w ⬝ᵥ star w)⁻¹ • star w))
        (replicateCol (Fin 1) ((z ⬝ᵥ star z)⁻¹ • star z)) 0 := rfl
@[simp, grind =] theorem doubleStarMoorePenroseInv_apply_inl_inl
    (a b : K) (x y : α → K) (z w : β → K) (u v : Fin 1 ⊕ α) :
    doubleStarMoorePenroseInv a b x y z w (.inl u) (.inl v) =
      fromBlocks 0 (replicateRow (Fin 1) ((y ⬝ᵥ star y)⁻¹ • star y))
        (replicateCol (Fin 1) ((x ⬝ᵥ star x)⁻¹ • star x)) 0 u v := rfl
@[simp, grind =] theorem doubleStarMoorePenroseInv_apply_inl_inr
    (a b : K) (x y : α → K) (z w : β → K) (u : Fin 1 ⊕ α) (v : Fin 1 ⊕ β) :
    doubleStarMoorePenroseInv a b x y z w (.inl u) (.inr v) =
      fromBlocks 0 0 0
        (-((x ⬝ᵥ star x)⁻¹ * a * (w ⬝ᵥ star w)⁻¹) • vecMulVec (star x) (star w)) u v := rfl
@[simp, grind =] theorem doubleStarMoorePenroseInv_apply_inr_inl
    (a b : K) (x y : α → K) (z w : β → K) (u : Fin 1 ⊕ β) (v : Fin 1 ⊕ α) :
    doubleStarMoorePenroseInv a b x y z w (.inr u) (.inl v) =
      fromBlocks 0 0 0
        (-((z ⬝ᵥ star z)⁻¹ * b * (y ⬝ᵥ star y)⁻¹) • vecMulVec (star z) (star y)) u v := rfl
@[simp, grind =] theorem doubleStarMoorePenroseInv_apply_inr_inr
    (a b : K) (x y : α → K) (z w : β → K) (u v : Fin 1 ⊕ β) :
    doubleStarMoorePenroseInv a b x y z w (.inr u) (.inr v) =
      fromBlocks 0 (replicateRow (Fin 1) ((w ⬝ᵥ star w)⁻¹ • star w))
        (replicateCol (Fin 1) ((z ⬝ᵥ star z)⁻¹ • star z)) 0 u v := rfl

end DoubleStarMoorePenroseDef

section DoubleStarMoorePenroseTheorems

private lemma star_dotProduct_star {ι K : Type*} [Semiring K] [StarRing K] [Fintype ι]
    (v : ι → K) : star (v ⬝ᵥ star v) = v ⬝ᵥ star v := by
  simp only [dotProduct, star_sum, star_mul, star_star, Pi.star_apply]
private lemma replicateRow_mul_vecMulVec {ι κ K : Type*} [CommSemiring K] [Fintype ι]
    (p q : ι → K) (r : κ → K) :
    replicateRow (Fin 1) p * vecMulVec q r = replicateRow (Fin 1) ((p ⬝ᵥ q) • r) := by
  ext i j
  simp only [Matrix.mul_apply, replicateRow_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
private lemma vecMulVec_mul_replicateCol {ι κ K : Type*} [CommSemiring K] [Fintype κ]
    (p : ι → K) (q r : κ → K) :
    vecMulVec p q * replicateCol (Fin 1) r = replicateCol (Fin 1) ((q ⬝ᵥ r) • p) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, replicateCol_apply, Pi.smul_apply, smul_eq_mul,
    dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
private lemma replicateCol_mul_smul_replicateRow {ι κ K : Type*} [CommSemiring K]
    (c : K) (p : ι → K) (q : κ → K) :
    replicateCol (Fin 1) p * replicateRow (Fin 1) (c • q) = c • vecMulVec p q := by
  rw [Matrix.replicateRow_smul, Matrix.mul_smul]
  exact congrArg (c • ·) (Matrix.vecMulVec_eq (Fin 1) p q).symm
private lemma smul_replicateCol_mul_replicateRow {ι κ K : Type*} [CommSemiring K]
    (c : K) (p : ι → K) (q : κ → K) :
    replicateCol (Fin 1) (c • p) * replicateRow (Fin 1) q = c • vecMulVec p q := by
  rw [Matrix.replicateCol_smul, Matrix.smul_mul]
  exact congrArg (c • ·) (Matrix.vecMulVec_eq (Fin 1) p q).symm
private lemma vecMulVec_mul_vecMulVec {ι κ τ K : Type*} [CommSemiring K] [Fintype κ]
    (p : ι → K) (q r : κ → K) (s : τ → K) :
    vecMulVec p q * vecMulVec r s = (q ⬝ᵥ r) • vecMulVec p s := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
private lemma isHermitian_smul_vecMulVec {ι K : Type*} [CommRing K] [StarRing K]
    {c : K} (hc : star c = c) {p q : ι → K} (hpq : star q = p) :
    (c • vecMulVec p q).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hc, Matrix.conjTranspose_vecMulVec, hpq,
    ← hpq, star_star]
private lemma doubleStarBlock_mul_diag {α K : Type*} [Field K] [Star K] [Fintype α]
    (p q : α → K) (hp : p ⬝ᵥ star p ≠ 0) :
    fromBlocks 0 (replicateRow (Fin 1) p) (replicateCol (Fin 1) q) 0 *
        fromBlocks 0 (replicateRow (Fin 1) ((q ⬝ᵥ star q)⁻¹ • star q))
          (replicateCol (Fin 1) ((p ⬝ᵥ star p)⁻¹ • star p)) 0 =
      fromBlocks 1 0 0 ((q ⬝ᵥ star q)⁻¹ • vecMulVec q (star q)) := by
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    replicateRow_mul_replicateCol_eq_scalarMat1, dotProduct_smul, smul_eq_mul,
    inv_mul_cancel₀ hp, scalarMat1_one, replicateCol_mul_smul_replicateRow]
private lemma doubleStarBlock_mul_offDiag {α β K : Type*} [Field K] [Star K]
    [Fintype α] [Fintype β] (c : K) (p q : α → K) (r s : β → K) (hp : p ⬝ᵥ star p ≠ 0) :
    fromBlocks 0 (replicateRow (Fin 1) p) (replicateCol (Fin 1) q) 0 *
        fromBlocks (0 : Matrix (Fin 1) (Fin 1) K) 0 0
          (-((p ⬝ᵥ star p)⁻¹ * c * (s ⬝ᵥ star s)⁻¹) • vecMulVec (star p) (star s)) +
      fromBlocks (scalarMat1 c) 0 0 (0 : Matrix α β K) *
        fromBlocks 0 (replicateRow (Fin 1) ((s ⬝ᵥ star s)⁻¹ • star s))
          (replicateCol (Fin 1) ((r ⬝ᵥ star r)⁻¹ • star r)) 0 = 0 := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
    ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero,
    replicateRow_mul_vecMulVec, Matrix.mul_smul, Matrix.replicateRow_smul,
    scalarMat1_mul_replicateRow, true_and, and_true]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, replicateRow_apply, smul_eq_mul,
    Matrix.zero_apply]
  field_simp [hp]; ring
private lemma doubleStarInvBlock_mul_diag {α K : Type*} [Field K] [Star K] [Fintype α]
    (p q : α → K) (hq : q ⬝ᵥ star q ≠ 0) :
    fromBlocks 0 (replicateRow (Fin 1) ((q ⬝ᵥ star q)⁻¹ • star q))
          (replicateCol (Fin 1) ((p ⬝ᵥ star p)⁻¹ • star p)) 0 *
        fromBlocks 0 (replicateRow (Fin 1) p) (replicateCol (Fin 1) q) 0 =
      fromBlocks 1 0 0 ((p ⬝ᵥ star p)⁻¹ • vecMulVec (star p) p) := by
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    replicateRow_mul_replicateCol_eq_scalarMat1, smul_dotProduct, smul_eq_mul,
    dotProduct_comm (star q) q, inv_mul_cancel₀ hq, scalarMat1_one,
    smul_replicateCol_mul_replicateRow]
private lemma doubleStarInvBlock_mul_offDiag {α β K : Type*} [Field K] [Star K]
    [Fintype α] [Fintype β] (c : K) (p q : α → K) (r s : β → K) (hs : s ⬝ᵥ star s ≠ 0) :
    fromBlocks 0 (replicateRow (Fin 1) ((q ⬝ᵥ star q)⁻¹ • star q))
          (replicateCol (Fin 1) ((p ⬝ᵥ star p)⁻¹ • star p)) 0 *
        fromBlocks (scalarMat1 c) 0 0 (0 : Matrix α β K) +
      fromBlocks (0 : Matrix (Fin 1) (Fin 1) K) 0 0
          (-((p ⬝ᵥ star p)⁻¹ * c * (s ⬝ᵥ star s)⁻¹) • vecMulVec (star p) (star s)) *
        fromBlocks 0 (replicateRow (Fin 1) r) (replicateCol (Fin 1) s) 0 = 0 := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
    ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    vecMulVec_mul_replicateCol, replicateCol_mul_scalarMat1, Matrix.smul_mul,
    Matrix.replicateCol_smul, dotProduct_comm (star s) s, true_and, and_true]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, replicateCol_apply, smul_eq_mul,
    Matrix.zero_apply]
  field_simp [hs]; ring
private lemma scalarMat1_mul_offDiagZero {α β γ K : Type*} [NonUnitalNonAssocSemiring K]
    [Fintype α] (c : K) (M : Matrix α γ K) :
    fromBlocks (scalarMat1 c) (0 : Matrix (Fin 1) α K) (0 : Matrix β (Fin 1) K) 0 *
      fromBlocks (0 : Matrix (Fin 1) (Fin 1) K) 0 (0 : Matrix α (Fin 1) K) M = 0 := by
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_zero]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
private lemma offDiagZero_mul_scalarMat1 {α β γ K : Type*} [NonUnitalNonAssocSemiring K]
    [Fintype β] (c : K) (M : Matrix α β K) :
    fromBlocks (0 : Matrix (Fin 1) (Fin 1) K) (0 : Matrix (Fin 1) β K) 0 M *
      fromBlocks (scalarMat1 c) 0 0 (0 : Matrix β γ K) = 0 := by
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_zero]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
private lemma doubleStarMatrix_mul_doubleStarMoorePenroseInv {α β K : Type*}
    [Field K] [StarRing K] [Fintype α] [Fintype β] (a b : K) (x y : α → K) (z w : β → K)
    (hs : x ⬝ᵥ star x ≠ 0) (ht : z ⬝ᵥ star z ≠ 0) :
    doubleStarMatrix a b x y z w * doubleStarMoorePenroseInv a b x y z w =
      fromBlocks (fromBlocks 1 0 0 ((y ⬝ᵥ star y)⁻¹ • vecMulVec y (star y))) 0 0
        (fromBlocks 1 0 0 ((w ⬝ᵥ star w)⁻¹ • vecMulVec w (star w))) := by
  rw [doubleStarMatrix_def, doubleStarMoorePenroseInv_def, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj]
  simp only [scalarMat1_mul_offDiagZero, add_zero, zero_add]
  refine ⟨doubleStarBlock_mul_diag x y hs, ?_, ?_, doubleStarBlock_mul_diag z w ht⟩
  · simpa only [Matrix.fromBlocks_zero] using doubleStarBlock_mul_offDiag a x y z w hs
  · rw [add_comm]
    simpa only [Matrix.fromBlocks_zero] using doubleStarBlock_mul_offDiag b z w x y ht
private lemma doubleStarMoorePenroseInv_mul_doubleStarMatrix {α β K : Type*}
    [Field K] [StarRing K] [Fintype α] [Fintype β] (a b : K) (x y : α → K) (z w : β → K)
    (hu : y ⬝ᵥ star y ≠ 0) (hv : w ⬝ᵥ star w ≠ 0) :
    doubleStarMoorePenroseInv a b x y z w * doubleStarMatrix a b x y z w =
      fromBlocks (fromBlocks 1 0 0 ((x ⬝ᵥ star x)⁻¹ • vecMulVec (star x) x)) 0 0
        (fromBlocks 1 0 0 ((z ⬝ᵥ star z)⁻¹ • vecMulVec (star z) z)) := by
  rw [doubleStarMoorePenroseInv_def, doubleStarMatrix_def, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj]
  simp only [offDiagZero_mul_scalarMat1, add_zero, zero_add]
  refine ⟨doubleStarInvBlock_mul_diag x y hu, ?_, ?_, doubleStarInvBlock_mul_diag z w hv⟩
  · simpa only [Matrix.fromBlocks_zero] using doubleStarInvBlock_mul_offDiag a x y z w hv
  · rw [add_comm]
    simpa only [Matrix.fromBlocks_zero] using doubleStarInvBlock_mul_offDiag b z w x y hu
private lemma projBlock_mul_doubleStarBlock {α K : Type*} [Field K] [Star K] [Fintype α]
    (p q : α → K) (hq : q ⬝ᵥ star q ≠ 0) :
    fromBlocks (1 : Matrix (Fin 1) (Fin 1) K) 0 0 ((q ⬝ᵥ star q)⁻¹ • vecMulVec q (star q)) *
        fromBlocks 0 (replicateRow (Fin 1) p) (replicateCol (Fin 1) q) 0 =
      fromBlocks 0 (replicateRow (Fin 1) p) (replicateCol (Fin 1) q) 0 := by
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add, Matrix.smul_mul,
    vecMulVec_mul_replicateCol, dotProduct_comm (star q) q, ← Matrix.replicateCol_smul,
    smul_smul, inv_mul_cancel₀ hq, one_smul]
private lemma invBlock_mul_projBlock {α K : Type*} [Field K] [Star K] [Fintype α]
    (p q : α → K) (hq : q ⬝ᵥ star q ≠ 0) :
    fromBlocks 0 (replicateRow (Fin 1) ((q ⬝ᵥ star q)⁻¹ • star q))
          (replicateCol (Fin 1) ((p ⬝ᵥ star p)⁻¹ • star p)) 0 *
        fromBlocks (1 : Matrix (Fin 1) (Fin 1) K) 0 0 ((q ⬝ᵥ star q)⁻¹ • vecMulVec q (star q)) =
      fromBlocks 0 (replicateRow (Fin 1) ((q ⬝ᵥ star q)⁻¹ • star q))
        (replicateCol (Fin 1) ((p ⬝ᵥ star p)⁻¹ • star p)) 0 := by
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add, smul_zero,
    Matrix.mul_smul, replicateRow_mul_vecMulVec, smul_dotProduct, smul_eq_mul,
    dotProduct_comm (star q) q, ← Matrix.replicateRow_smul, smul_smul, inv_mul_cancel₀ hq,
    mul_one]
private lemma offDiagInvBlock_mul_projBlock {α β K : Type*} [Field K] [Star K]
    [Fintype α] [Fintype β] (c : K) (p : α → K) (s : β → K) (hs : s ⬝ᵥ star s ≠ 0) :
    fromBlocks (0 : Matrix (Fin 1) (Fin 1) K) 0 0
          (-((p ⬝ᵥ star p)⁻¹ * c * (s ⬝ᵥ star s)⁻¹) • vecMulVec (star p) (star s)) *
        fromBlocks (1 : Matrix (Fin 1) (Fin 1) K) 0 0 ((s ⬝ᵥ star s)⁻¹ • vecMulVec s (star s)) =
      fromBlocks 0 0 0
        (-((p ⬝ᵥ star p)⁻¹ * c * (s ⬝ᵥ star s)⁻¹) • vecMulVec (star p) (star s)) := by
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero, Matrix.mul_smul,
    Matrix.smul_mul, vecMulVec_mul_vecMulVec, dotProduct_comm (star s) s, smul_smul]
  congr 2; field_simp [hs]

/-- **Explicit Moore–Penrose inverse of a double-star block matrix.** Over any `*`-field `K`, when
`s = x ⬝ᵥ star x`, `u = y ⬝ᵥ star y`, `t = z ⬝ᵥ star z`, and `v = w ⬝ᵥ star w` are all nonzero,
`doubleStarMoorePenroseInv a b x y z w` is the Moore–Penrose inverse of
`doubleStarMatrix a b x y z w`. -/
theorem isMoorePenroseInverse_doubleStarMatrix {α β K : Type*}
    [Field K] [StarRing K] [Fintype α] [Fintype β] (a b : K) (x y : α → K) (z w : β → K)
    (hs : x ⬝ᵥ star x ≠ 0) (hu : y ⬝ᵥ star y ≠ 0)
    (ht : z ⬝ᵥ star z ≠ 0) (hv : w ⬝ᵥ star w ≠ 0) :
    IsMoorePenroseInverse (doubleStarMatrix a b x y z w)
      (doubleStarMoorePenroseInv a b x y z w) := by
  have hMH := doubleStarMatrix_mul_doubleStarMoorePenroseInv a b x y z w hs ht
  have hHM := doubleStarMoorePenroseInv_mul_doubleStarMatrix a b x y z w hu hv
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hMH, doubleStarMatrix_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    simp only [Matrix.zero_mul, add_zero, zero_add]
    refine ⟨projBlock_mul_doubleStarBlock x y hu, ?_, ?_, projBlock_mul_doubleStarBlock z w hv⟩ <;>
      simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
        add_zero]
  · rw [Matrix.mul_assoc, hMH, doubleStarMoorePenroseInv_def, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_inj]
    simp only [Matrix.mul_zero, add_zero, zero_add]
    exact ⟨invBlock_mul_projBlock x y hu, offDiagInvBlock_mul_projBlock a x w hv,
      offDiagInvBlock_mul_projBlock b z y hu, invBlock_mul_projBlock z w hv⟩
  · rw [hMH, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]
    have hu_star : star (y ⬝ᵥ star y)⁻¹ = (y ⬝ᵥ star y)⁻¹ := by
      rw [star_inv₀, star_dotProduct_star]
    have hv_star : star (w ⬝ᵥ star w)⁻¹ = (w ⬝ᵥ star w)⁻¹ := by
      rw [star_inv₀, star_dotProduct_star]
    simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_one, (isHermitian_smul_vecMulVec hu_star (star_star y)).eq,
      (isHermitian_smul_vecMulVec hv_star (star_star w)).eq]
  · rw [hHM, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]
    have hs_star : star (x ⬝ᵥ star x)⁻¹ = (x ⬝ᵥ star x)⁻¹ := by
      rw [star_inv₀, star_dotProduct_star]
    have ht_star : star (z ⬝ᵥ star z)⁻¹ = (z ⬝ᵥ star z)⁻¹ := by
      rw [star_inv₀, star_dotProduct_star]
    simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_one, (isHermitian_smul_vecMulVec hs_star rfl).eq,
      (isHermitian_smul_vecMulVec ht_star rfl).eq]
/-- Over any `*`-field `K` and nonzero vectors `x, y : α → K` and `z, w : β → K`,
`doubleStarMatrix a b x y z w` admits a Moore–Penrose inverse if and only if
`x ⬝ᵥ star x ≠ 0`, `y ⬝ᵥ star y ≠ 0`, `z ⬝ᵥ star z ≠ 0`, and `w ⬝ᵥ star w ≠ 0`. -/
theorem exists_isMoorePenroseInverse_doubleStarMatrix_iff_of_ne_zero {α β K : Type*}
    [Field K] [StarRing K] [Fintype α] [Fintype β] (a b : K) {x y : α → K} {z w : β → K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    (∃ H : Matrix (DoubleStarIdx α β) (DoubleStarIdx α β) K,
        IsMoorePenroseInverse (doubleStarMatrix a b x y z w) H) ↔
      x ⬝ᵥ star x ≠ 0 ∧ y ⬝ᵥ star y ≠ 0 ∧ z ⬝ᵥ star z ≠ 0 ∧ w ⬝ᵥ star w ≠ 0 := by
  have hF : (doubleStarFactorL a b y w).rank =
      Fintype.card ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using rank_doubleStarFactorL a b hy hw
  have hG : (doubleStarFactorR x z).rank =
      Fintype.card ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using rank_doubleStarFactorR hx hz
  rw [Matrix.exists_isMoorePenroseInverse_iff_isUnit_gram_of_full_rank_mul
      (doubleStarFactorL_mul_doubleStarFactorR a b x y z w).symm hF hG,
    isUnit_conjTranspose_doubleStarFactorL_mul_iff,
    isUnit_doubleStarFactorR_mul_conjTranspose_iff]
  tauto
/-- Over any `*`-field `K` and strictly nonzero vectors `x, y : α → K` and `z, w : β → K`,
`doubleStarMatrix a b x y z w` admits a Moore–Penrose inverse if and only if
`x ⬝ᵥ star x ≠ 0`, `y ⬝ᵥ star y ≠ 0`, `z ⬝ᵥ star z ≠ 0`, and `w ⬝ᵥ star w ≠ 0`. -/
theorem exists_isMoorePenroseInverse_doubleStarMatrix_iff {α β K : Type*}
    [Field K] [StarRing K] [Fintype α] [Fintype β] (a b : K) {x y : α → K} {z w : β → K}
    (hx : IsStrictlyNonzero x) (hy : IsStrictlyNonzero y)
    (hz : IsStrictlyNonzero z) (hw : IsStrictlyNonzero w) :
    (∃ H : Matrix (DoubleStarIdx α β) (DoubleStarIdx α β) K,
        IsMoorePenroseInverse (doubleStarMatrix a b x y z w) H) ↔
      x ⬝ᵥ star x ≠ 0 ∧ y ⬝ᵥ star y ≠ 0 ∧ z ⬝ᵥ star z ≠ 0 ∧ w ⬝ᵥ star w ≠ 0 :=
  exists_isMoorePenroseInverse_doubleStarMatrix_iff_of_ne_zero a b
    hx.ne_zero hy.ne_zero hz.ne_zero hw.ne_zero
/-- Uniqueness characterization of the Moore–Penrose inverse of `doubleStarMatrix a b x y z w`
when `x ⬝ᵥ star x`, `y ⬝ᵥ star y`, `z ⬝ᵥ star z`, and `w ⬝ᵥ star w` are all nonzero. -/
theorem isMoorePenroseInverse_doubleStarMatrix_iff {α β K : Type*}
    [Field K] [StarRing K] [Fintype α] [Fintype β] (a b : K) {x y : α → K} {z w : β → K}
    {H : Matrix (DoubleStarIdx α β) (DoubleStarIdx α β) K}
    (hs : x ⬝ᵥ star x ≠ 0) (hu : y ⬝ᵥ star y ≠ 0)
    (ht : z ⬝ᵥ star z ≠ 0) (hv : w ⬝ᵥ star w ≠ 0) :
    IsMoorePenroseInverse (doubleStarMatrix a b x y z w) H ↔
      H = doubleStarMoorePenroseInv a b x y z w :=
  let hMP := isMoorePenroseInverse_doubleStarMatrix a b x y z w hs hu ht hv
  ⟨fun h ↦ h.unique hMP, fun h ↦ h ▸ hMP⟩
/-- Any matrix `A` over a `*`-field `K` whose digraph is isomorphic to the double star digraph
`(SimpleGraph.doubleStar m n).toDigraph` (`1 ≤ m`, `1 ≤ n`) is congruent by a vertex bijection to
`doubleStarMatrix a b x y z w` with nonzero scalars `a, b` and strictly nonzero vectors
`x, y, z, w`, and `A` admits a Moore–Penrose inverse if and only if
`x ⬝ᵥ star x ≠ 0`, `y ⬝ᵥ star y ≠ 0`, `z ⬝ᵥ star z ≠ 0`, and `w ⬝ᵥ star w ≠ 0`. -/
theorem exists_isMoorePenroseInverse_of_iso_doubleStarDigraph {V K : Type*}
    [Field K] [StarRing K] [Fintype V] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Matrix V V K)
    (φ : Digraph.Iso (EvolutionAlgebra.matrixDigraph A) (SimpleGraph.doubleStar m n).toDigraph) :
    ∃ (e : DoubleStarIdx (Fin m) (Fin n) ≃ V) (a b : K) (x y : Fin m → K) (z w : Fin n → K),
      a ≠ 0 ∧ b ≠ 0 ∧ IsStrictlyNonzero x ∧ IsStrictlyNonzero y ∧
      IsStrictlyNonzero z ∧ IsStrictlyNonzero w ∧
      A.submatrix e e = doubleStarMatrix a b x y z w ∧
      ((∃ H : Matrix V V K, IsMoorePenroseInverse A H) ↔
        x ⬝ᵥ star x ≠ 0 ∧ y ⬝ᵥ star y ≠ 0 ∧ z ⬝ᵥ star z ≠ 0 ∧ w ⬝ᵥ star w ≠ 0) := by
  obtain ⟨e, a, b, x, y, z, w, ha, hb, _, _, _, _, hsm, hsn, hsub⟩ :=
    exists_doubleStarMatrix_of_iso_doubleStarDigraph A φ
  obtain ⟨hx, hy⟩ := hsm hm; obtain ⟨hz, hw⟩ := hsn hn
  refine ⟨e, a, b, x, y, z, w, ha, hb, hx, hy, hz, hw, hsub, ?_⟩
  rw [← Matrix.exists_isMoorePenroseInverse_submatrix_iff e e A, hsub]
  exact exists_isMoorePenroseInverse_doubleStarMatrix_iff a b hx hy hz hw
end DoubleStarMoorePenroseTheorems
/-! ### 4. Non-vacuity benchmark witnesses -/
section Witnesses

/-- Positive non-real benchmark witness over `ℂ` (`Fin 2`, `Fin 1`): all double-star digraph
parameters are nonzero, `x ⬝ᵥ star x = 2`, `y ⬝ᵥ star y = 3`, `z ⬝ᵥ star z = 4`,
`w ⬝ᵥ star w = 5`, and `doubleStarMoorePenroseInv` is the Moore–Penrose inverse. -/
theorem doubleStarMoorePenrose_complex_witness :
    let a : ℂ := Complex.I; let b : ℂ := 1 + Complex.I
    let x : Fin 2 → ℂ := ![1, Complex.I]; let y : Fin 2 → ℂ := ![1 + Complex.I, 1]
    let z : Fin 1 → ℂ := ![2 * Complex.I]; let w : Fin 1 → ℂ := ![1 - 2 * Complex.I]
    a ≠ 0 ∧ b ≠ 0 ∧ IsStrictlyNonzero x ∧ IsStrictlyNonzero y ∧
      IsStrictlyNonzero z ∧ IsStrictlyNonzero w ∧
      x ⬝ᵥ star x = 2 ∧ y ⬝ᵥ star y = 3 ∧ z ⬝ᵥ star z = 4 ∧ w ⬝ᵥ star w = 5 ∧
      IsMoorePenroseInverse (doubleStarMatrix a b x y z w)
        (doubleStarMoorePenroseInv a b x y z w) ∧
      ∃ H, IsMoorePenroseInverse (doubleStarMatrix a b x y z w) H := by
  intro a b x y z w
  have ha : a ≠ 0 := Complex.I_ne_zero
  have hb : b ≠ 0 := by intro h; simp [b, Complex.ext_iff] at h
  have hx : IsStrictlyNonzero x := isStrictlyNonzero_of_forall_ne_zero fun i ↦ by
    fin_cases i <;> simp [x, Complex.I_ne_zero]
  have hy : IsStrictlyNonzero y := isStrictlyNonzero_of_forall_ne_zero fun i ↦ by
    fin_cases i
    · intro h; simp [y, Complex.ext_iff] at h
    · simp [y]
  have hz : IsStrictlyNonzero z := isStrictlyNonzero_of_forall_ne_zero fun j ↦ by
    fin_cases j; simp [z, Complex.I_ne_zero]
  have hw : IsStrictlyNonzero w := isStrictlyNonzero_of_forall_ne_zero fun j ↦ by
    fin_cases j; intro h; simp [w, Complex.ext_iff] at h
  have hs : x ⬝ᵥ star x = 2 := by
    simp only [x, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.star_apply, Complex.star_def, Complex.conj_I]; norm_num
  have hu : y ⬝ᵥ star y = 3 := by
    simp only [y, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.star_apply, Complex.star_def, map_add, map_one, Complex.conj_I]
    ring_nf; simp only [Complex.I_sq]; norm_num
  have ht : z ⬝ᵥ star z = 4 := by
    simp only [z, dotProduct, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
      Pi.star_apply, Complex.star_def, map_mul, map_ofNat, Complex.conj_I]
    ring_nf; simp only [Complex.I_sq]; norm_num
  have hv : w ⬝ᵥ star w = 5 := by
    simp only [w, dotProduct, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
      Pi.star_apply, Complex.star_def, map_sub, map_one, map_mul, map_ofNat, Complex.conj_I]
    ring_nf; simp only [Complex.I_sq]; norm_num
  have hMP := isMoorePenroseInverse_doubleStarMatrix a b x y z w
    (fun h ↦ by rw [hs] at h; norm_num at h) (fun h ↦ by rw [hu] at h; norm_num at h)
    (fun h ↦ by rw [ht] at h; norm_num at h) (fun h ↦ by rw [hv] at h; norm_num at h)
  exact ⟨ha, hb, hx, hy, hz, hw, hs, hu, ht, hv, hMP, ⟨_, hMP⟩⟩

private lemma zmod5_facts :
    Fact (Nat.Prime 5) ∧ (1 : ZMod 5) ≠ 0 ∧ (2 : ZMod 5) ≠ 0 ∧
      (3 : ZMod 5) ≠ 0 ∧ (4 : ZMod 5) ≠ 0 ∧ (1 : ZMod 5) * 1 + 2 * 2 = 0 :=
  ⟨⟨by decide⟩, by decide, by decide, by decide, by decide, by decide⟩

/-- Negative sharpness witness over `ZMod 5` equipped with any `StarRing (ZMod 5)` structure:
all double-star parameters are strictly nonzero (`a = 1`, `b = 2`, `x = ![1, 2]`, `y = ![1, 1]`,
`z = ![3]`, `w = ![4]`), yet `x ⬝ᵥ star x = 0` and no Moore–Penrose inverse exists. -/
theorem doubleStarMoorePenrose_zmod_five_witness (inst : StarRing (ZMod 5)) :
    let a : ZMod 5 := 1; let b : ZMod 5 := 2
    let x : Fin 2 → ZMod 5 := ![1, 2]; let y : Fin 2 → ZMod 5 := ![1, 1]
    let z : Fin 1 → ZMod 5 := ![3]; let w : Fin 1 → ZMod 5 := ![4]
    a ≠ 0 ∧ b ≠ 0 ∧ IsStrictlyNonzero x ∧ IsStrictlyNonzero y ∧
      IsStrictlyNonzero z ∧ IsStrictlyNonzero w ∧
      @dotProduct (Fin 2) (ZMod 5) _ _ _ x (fun i ↦ @star (ZMod 5) inst.toStar (x i)) = 0 ∧
      ¬ ∃ H : Matrix (DoubleStarIdx (Fin 2) (Fin 1)) (DoubleStarIdx (Fin 2) (Fin 1)) (ZMod 5),
        @IsMoorePenroseInverse (DoubleStarIdx (Fin 2) (Fin 1)) (DoubleStarIdx (Fin 2) (Fin 1))
          (ZMod 5) _ inst _ _ (doubleStarMatrix a b x y z w) H := by
  intro a b x y z w
  obtain ⟨hp, h1, h2, h3, h4, hsum⟩ := zmod5_facts
  have hx : IsStrictlyNonzero x :=
    isStrictlyNonzero_of_forall_ne_zero fun i ↦ by fin_cases i <;> [exact h1; exact h2]
  have hy : IsStrictlyNonzero y :=
    isStrictlyNonzero_of_forall_ne_zero fun i ↦ by fin_cases i <;> exact h1
  have hz : IsStrictlyNonzero z :=
    isStrictlyNonzero_of_forall_ne_zero fun j ↦ by fin_cases j; exact h3
  have hw : IsStrictlyNonzero w :=
    isStrictlyNonzero_of_forall_ne_zero fun j ↦ by fin_cases j; exact h4
  have hs : @dotProduct (Fin 2) (ZMod 5) _ _ _ x
      (fun i ↦ @star (ZMod 5) inst.toStar (x i)) = 0 := by
    simp only [x, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [@Matrix.zmod_star_eq_id 5 inst, @Matrix.zmod_star_eq_id 5 inst]
    exact hsum
  refine ⟨h1, h2, hx, hy, hz, hw, hs, ?_⟩
  rw [@exists_isMoorePenroseInverse_doubleStarMatrix_iff (Fin 2) (Fin 1) (ZMod 5) _ inst _ _
    a b x y z w hx hy hz hw]
  exact fun h ↦ h.1 hs

/-- Non-vacuity of the `ZMod 5` sharpness witness: `ZMod 5` admits an explicit `StarRing` instance
satisfying all hypotheses of `doubleStarMoorePenrose_zmod_five_witness`. -/
theorem exists_starRing_zmod_five_doubleStar_not_isMoorePenroseInverse :
    ∃ inst : StarRing (ZMod 5),
      let a : ZMod 5 := 1; let b : ZMod 5 := 2
      let x : Fin 2 → ZMod 5 := ![1, 2]; let y : Fin 2 → ZMod 5 := ![1, 1]
      let z : Fin 1 → ZMod 5 := ![3]; let w : Fin 1 → ZMod 5 := ![4]
      a ≠ 0 ∧ b ≠ 0 ∧ IsStrictlyNonzero x ∧ IsStrictlyNonzero y ∧
        IsStrictlyNonzero z ∧ IsStrictlyNonzero w ∧
        @dotProduct (Fin 2) (ZMod 5) _ _ _ x (fun i ↦ @star (ZMod 5) inst.toStar (x i)) = 0 ∧
        ¬ ∃ H : Matrix (DoubleStarIdx (Fin 2) (Fin 1)) (DoubleStarIdx (Fin 2) (Fin 1)) (ZMod 5),
          @IsMoorePenroseInverse (DoubleStarIdx (Fin 2) (Fin 1)) (DoubleStarIdx (Fin 2) (Fin 1))
            (ZMod 5) _ inst _ _ (doubleStarMatrix a b x y z w) H :=
  let inst : StarRing (ZMod 5) :=
    { star := id, star_involutive := fun _ ↦ rfl, star_mul := fun _ _ ↦ mul_comm _ _,
      star_add := fun _ _ ↦ rfl }
  ⟨inst, doubleStarMoorePenrose_zmod_five_witness inst⟩

end Witnesses

end Papers.arxiv_2510_23529
