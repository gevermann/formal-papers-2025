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

/-!
# Drazin and Group Inverses for Double Star Digraph Matrices

Formalization of Section 3.1 ( / ) of
`arXiv:2510.23529v1` (*On generalized inverses of matrices associated with certain graph classes*,
Cláudia Mendes Araújo, Faustino A. Maciala, and Pedro Patrício):

1. **Group invertibility characterization and explicit formula**: nonsingularity criterion for the
   `4 × 4` swapped product `doubleStarFactorR x z * doubleStarFactorL a b y w`, its explicit block
   inverse, the group-invertibility characterization `IsGroupInvertible (doubleStarMatrix a b x y z
   w) ↔ x ⬝ᵥ y ≠ 0 ∧ z ⬝ᵥ w ≠ 0`, and Cline's group-inverse formula.
2. **Doubly orthogonal dot-product case**: `doubleStarThm21Inv`, Drazin index `2`, minimal
   polynomial `X ^ 2 * (X ^ 2 - C (a * b))`, and explicit block formula when `x ⬝ᵥ y = 0` and
   `z ⬝ᵥ w = 0`.
3. **One-sided orthogonal non-nilpotent case**: `doubleStarThm22Inv`, Drazin index `3`, minimal
   polynomial `X ^ 3 * (X ^ 2 - C (x ⬝ᵥ y + a * b))`, and explicit block formula when
   `x ⬝ᵥ y ≠ 0`, `z ⬝ᵥ w = 0`, and `x ⬝ᵥ y + a * b ≠ 0`.
4. **One-sided orthogonal nilpotent case**: Drazin index `5`, minimal polynomial `X ^ 5`, and
   vanishing Drazin inverse when `x ⬝ᵥ y = -(a * b)` and `z ⬝ᵥ w = 0`.
5. **Permutation-similarity symmetry**: reduction of the swapped `x ⬝ᵥ y = 0`, `z ⬝ᵥ w ≠ 0`
   regimes via `doubleStarMatrix_submatrix_sumComm`.
6. **Non-vacuity benchmark witnesses over `ℚ`**: concrete double-star witnesses verifying joint
   hypothesis satisfiability and exact outputs across all four regimes.

## Main declarations

- `inv_doubleStarFactorR_mul_doubleStarFactorL`,
  `isUnit_doubleStarFactorR_mul_doubleStarFactorL_iff`,
  `isGroupInvertible_doubleStarMatrix_iff`,
  `isDrazinInverseOf_one_doubleStarMatrix_of_dotProduct_ne_zero`,
  `drazinInverse_doubleStarMatrix_of_dotProduct_ne_zero`.
- `doubleStarThm21Inv`, `doubleStarThm21Inv_def`,
  `doubleStarMatrix_drazin_of_dotProduct_eq_zero`.
- `doubleStarThm22Inv`, `doubleStarThm22Inv_def`, `doubleStarThm22Inv_submatrix_sumComm`,
  `doubleStarMatrix_drazin_of_dotProduct_ne_zero_of_add_ne_zero`.
- `doubleStarMatrix_drazin_of_dotProduct_eq_neg_mul`.
- `doubleStarMatrix_drazin_of_dotProduct_zero_right_ne_zero`,
  `doubleStarMatrix_drazin_of_dotProduct_zero_right_eq_neg_mul`.
- `doubleStar_group_witness`, `doubleStar_drazin_index_two_witness`,
  `doubleStar_drazin_index_three_witness`, `doubleStar_drazin_index_five_witness`.

## Source correspondence

-  (`generalized_inverses.tex`,
  `arXiv:2510.23529v1`, lines 338–357): `inv_doubleStarFactorR_mul_doubleStarFactorL`,
  `isUnit_doubleStarFactorR_mul_doubleStarFactorL_iff`,
  `isGroupInvertible_doubleStarMatrix_iff`,
  `isDrazinInverseOf_one_doubleStarMatrix_of_dotProduct_ne_zero`,
  `drazinInverse_doubleStarMatrix_of_dotProduct_ne_zero`.
- , : `doubleStarThm21Inv`,
  `doubleStarMatrix_drazin_of_dotProduct_eq_zero`.
- : `doubleStarThm22Inv`,
  `doubleStarMatrix_drazin_of_dotProduct_ne_zero_of_add_ne_zero`.
- : `doubleStarMatrix_drazin_of_dotProduct_eq_neg_mul`.
- Line 488 symmetry remark: `doubleStarMatrix_drazin_of_dotProduct_zero_right_ne_zero`,
  `doubleStarMatrix_drazin_of_dotProduct_zero_right_eq_neg_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_23529

open Matrix Polynomial

/-! ### 1. Group invertibility characterization and explicit formula -/

section GroupInvertible

variable {α β K : Type*} [Field K] [Fintype α] [Fintype β]

private def doubleStarGFInv (a b u v : K) :
    Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) K :=
  fromBlocks
    (fromBlocks 0 (scalarMat1 u⁻¹) 1 0)
    (fromBlocks 0 0 0 (scalarMat1 (-(a * v⁻¹))))
    (fromBlocks 0 0 0 (scalarMat1 (-(b * u⁻¹))))
    (fromBlocks 0 (scalarMat1 v⁻¹) 1 0)

private lemma doubleStarGF_mul_doubleStarGFInv (a b : K) {x y : α → K} {z w : β → K}
    (hxy : x ⬝ᵥ y ≠ 0) (hzw : z ⬝ᵥ w ≠ 0) :
    (doubleStarFactorR x z * doubleStarFactorL a b y w) *
        doubleStarGFInv a b (x ⬝ᵥ y) (z ⬝ᵥ w) =
      1 := by
  rw [doubleStarFactorR_mul_doubleStarFactorL, doubleStarGFInv, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one, ← Matrix.fromBlocks_one]
  simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.fromBlocks_zero,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add,
    scalarMat1_mul, scalarMat1_neg, mul_inv_cancel₀ hxy, mul_inv_cancel₀ hzw,
    scalarMat1_one, add_neg_cancel, neg_add_cancel]

private lemma doubleStarGFInv_mul_doubleStarGF (a b : K) {x y : α → K} {z w : β → K}
    (hxy : x ⬝ᵥ y ≠ 0) (hzw : z ⬝ᵥ w ≠ 0) :
    doubleStarGFInv a b (x ⬝ᵥ y) (z ⬝ᵥ w) *
        (doubleStarFactorR x z * doubleStarFactorL a b y w) =
      1 := by
  rw [doubleStarFactorR_mul_doubleStarFactorL, doubleStarGFInv, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one, ← Matrix.fromBlocks_one]
  simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.fromBlocks_zero,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add, Matrix.neg_mul,
    scalarMat1_mul, scalarMat1_neg, mul_assoc, inv_mul_cancel₀ hxy, inv_mul_cancel₀ hzw,
    mul_one, scalarMat1_one, neg_add_cancel, add_neg_cancel]

/-- Explicit inverse of the `4 × 4` swapped factor product
`doubleStarFactorR x z * doubleStarFactorL a b y w` whenever `x ⬝ᵥ y ≠ 0` and `z ⬝ᵥ w ≠ 0`. -/
theorem inv_doubleStarFactorR_mul_doubleStarFactorL (a b : K) {x y : α → K} {z w : β → K}
    (hxy : x ⬝ᵥ y ≠ 0) (hzw : z ⬝ᵥ w ≠ 0) :
    (doubleStarFactorR x z * doubleStarFactorL a b y w)⁻¹ =
      fromBlocks
        (fromBlocks 0 (scalarMat1 (x ⬝ᵥ y)⁻¹) 1 0)
        (fromBlocks 0 0 0 (scalarMat1 (-(a * (z ⬝ᵥ w)⁻¹))))
        (fromBlocks 0 0 0 (scalarMat1 (-(b * (x ⬝ᵥ y)⁻¹))))
        (fromBlocks 0 (scalarMat1 (z ⬝ᵥ w)⁻¹) 1 0) :=
  Matrix.inv_eq_right_inv (doubleStarGF_mul_doubleStarGFInv a b hxy hzw)

/-- Nonsingularity characterization of the `4 × 4` swapped factor product
`doubleStarFactorR x z * doubleStarFactorL a b y w`. -/
theorem isUnit_doubleStarFactorR_mul_doubleStarFactorL_iff (a b : K) (x y : α → K) (z w : β → K) :
    IsUnit (doubleStarFactorR x z * doubleStarFactorL a b y w) ↔
      x ⬝ᵥ y ≠ 0 ∧ z ⬝ᵥ w ≠ 0 := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨fun hxy ↦ ?_, fun hzw ↦ ?_⟩, fun ⟨hxy, hzw⟩ ↦ ?_⟩
  · have hmul := congrFun (congrFun (hu ▸ u.mul_inv :
      (doubleStarFactorR x z * doubleStarFactorL a b y w) * ↑u⁻¹ = 1)
      (.inl (.inr 0))) (.inl (.inr 0))
    rw [Matrix.mul_apply, Finset.sum_eq_zero] at hmul
    · simp at hmul
    · intro k _; rw [doubleStarFactorR_mul_doubleStarFactorL]
      rcases k with (k | k) | (k | k) <;> simp [hxy]
  · have hmul := congrFun (congrFun (hu ▸ u.mul_inv :
      (doubleStarFactorR x z * doubleStarFactorL a b y w) * ↑u⁻¹ = 1)
      (.inr (.inr 0))) (.inr (.inr 0))
    rw [Matrix.mul_apply, Finset.sum_eq_zero] at hmul
    · simp at hmul
    · intro k _; rw [doubleStarFactorR_mul_doubleStarFactorL]
      rcases k with (k | k) | (k | k) <;> simp [hzw]
  · exact ⟨⟨_, doubleStarGFInv a b (x ⬝ᵥ y) (z ⬝ᵥ w),
      doubleStarGF_mul_doubleStarGFInv a b hxy hzw,
      doubleStarGFInv_mul_doubleStarGF a b hxy hzw⟩, rfl⟩

/-- Group invertibility of `doubleStarMatrix a b x y z w` holds if and only if both
`x ⬝ᵥ y ≠ 0` and `z ⬝ᵥ w ≠ 0`, provided `x, y, z, w` are nonzero vectors. -/
theorem isGroupInvertible_doubleStarMatrix_iff [DecidableEq α] [DecidableEq β]
    (a b : K) {x y : α → K} {z w : β → K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    IsGroupInvertible (doubleStarMatrix a b x y z w) ↔ x ⬝ᵥ y ≠ 0 ∧ z ⬝ᵥ w ≠ 0 := by
  rw [← doubleStarFactorL_mul_doubleStarFactorR,
    isGroupInvertible_mul_iff_isUnit_of_full_rank (rank_doubleStarFactorL a b hy hw)
      (rank_doubleStarFactorR hx hz)]
  exact isUnit_doubleStarFactorR_mul_doubleStarFactorL_iff a b x y z w

/-- When `x ⬝ᵥ y ≠ 0` and `z ⬝ᵥ w ≠ 0`, Cline's factor formula gives an index-`1` Drazin
(group) inverse for `doubleStarMatrix a b x y z w`. -/
theorem isDrazinInverseOf_one_doubleStarMatrix_of_dotProduct_ne_zero
    [DecidableEq α] [DecidableEq β] {a b : K} {x y : α → K} {z w : β → K}
    (hxy : x ⬝ᵥ y ≠ 0) (hzw : z ⬝ᵥ w ≠ 0) :
    IsDrazinInverseOf (doubleStarMatrix a b x y z w)
      (doubleStarFactorL a b y w *
        (doubleStarFactorR x z * doubleStarFactorL a b y w)⁻¹ ^ 2 *
        doubleStarFactorR x z) 1 := by
  have hunit : IsUnit (doubleStarFactorR x z * doubleStarFactorL a b y w) :=
    (isUnit_doubleStarFactorR_mul_doubleStarFactorL_iff a b x y z w).mpr ⟨hxy, hzw⟩
  have hinv : (↑hunit.unit⁻¹ : Matrix _ _ K) =
      (doubleStarFactorR x z * doubleStarFactorL a b y w)⁻¹ := by
    rw [Matrix.coe_units_inv, hunit.unit_spec]
  rw [← doubleStarFactorL_mul_doubleStarFactorR, ← hinv]
  exact IsDrazinInverseOf.mul_swap_rect hunit.unit.isDrazinInverseOf_inv

/-- Explicit Cline group-inverse formula for `doubleStarMatrix a b x y z w` when
`x ⬝ᵥ y ≠ 0` and `z ⬝ᵥ w ≠ 0`. -/
theorem drazinInverse_doubleStarMatrix_of_dotProduct_ne_zero
    [DecidableEq α] [DecidableEq β] {a b : K} {x y : α → K} {z w : β → K}
    (hxy : x ⬝ᵥ y ≠ 0) (hzw : z ⬝ᵥ w ≠ 0) :
    drazinInverse (doubleStarMatrix a b x y z w) =
      doubleStarFactorL a b y w *
        (doubleStarFactorR x z * doubleStarFactorL a b y w)⁻¹ ^ 2 *
        doubleStarFactorR x z :=
  (isDrazinInverseOf_one_doubleStarMatrix_of_dotProduct_ne_zero hxy hzw).eq_drazinInverse.symm

end GroupInvertible

/-! ### 2. Block power identities and explicit inverse definitions -/

section Helpers

private lemma replicateCol_mul_replicateRow {α β K : Type*} [Semiring K]
    (y : α → K) (x : β → K) :
    Matrix.replicateCol (Fin 1) y * Matrix.replicateRow (Fin 1) x = vecMulVec y x := by
  ext i j; simp [Matrix.mul_apply, vecMulVec_apply]

private lemma replicateRow_mul_vecMulVec {α β K : Type*} [CommSemiring K] [Fintype α]
    (x' : α → K) (y : α → K) (x : β → K) :
    Matrix.replicateRow (Fin 1) x' * vecMulVec y x =
      Matrix.replicateRow (Fin 1) ((x' ⬝ᵥ y) • x) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.replicateRow_apply, vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul, dotProduct, Finset.sum_mul, mul_assoc]

private lemma vecMulVec_mul_replicateCol {α β K : Type*} [CommSemiring K] [Fintype β]
    (y : α → K) (x : β → K) (y' : β → K) :
    vecMulVec y x * Matrix.replicateCol (Fin 1) y' =
      Matrix.replicateCol (Fin 1) ((x ⬝ᵥ y') • y) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.replicateCol_apply, Pi.smul_apply,
    smul_eq_mul, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma minpoly_submatrix {m n K : Type*} [Field K] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (A : Matrix n n K) :
    minpoly K (A.submatrix e e) = minpoly K A := by
  have h : (Matrix.reindexAlgEquiv K K e.symm) A = A.submatrix e e := rfl
  rw [← h, minpoly.algEquiv_eq]

private lemma divX_X_sq_sub_C {K : Type*} [Ring K] (c : K) :
    (X ^ 2 - C c).divX = X := by
  rw [sub_eq_add_neg, Polynomial.divX_add, ← Polynomial.C_neg, Polynomial.divX_C,
    Polynomial.divX_X_pow]
  simp

private lemma eq_C_mul_X_add_C_of_degree_lt {K : Type*} [Field K] {q : K[X]} (hq : q ≠ 0)
    (c : K) (hdeg : q.degree < (X ^ 2 - C c).degree) :
    q = C (q.coeff 1) * X + C (q.coeff 0) := by
  rw [Polynomial.degree_X_pow_sub_C (by decide) c] at hdeg
  exact Polynomial.eq_X_add_C_of_natDegree_le_one
    (Nat.lt_succ_iff.mp ((Polynomial.natDegree_lt_iff_degree_lt hq).mpr hdeg))

private lemma pow_mul_aeval_eq_zero_lin_comb {n K : Type*} [Field K] [Fintype n] [DecidableEq n]
    {M : Matrix n n K} {k : ℕ} {q : K[X]} {c : K} (hq : q ≠ 0)
    (hdeg : q.degree < (X ^ 2 - C c).degree) (hMq : M ^ k * aeval M q = 0) :
    q.coeff 0 • M ^ k + q.coeff 1 • M ^ (k + 1) = 0 := by
  have hq_form := eq_C_mul_X_add_C_of_degree_lt hq c hdeg
  conv_lhs at hMq => rw [hq_form]
  simp only [map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    ← pow_succ] at hMq
  rwa [add_comm] at hMq

private lemma doubleStarMatrix_sq {α β K : Type*} [Field K] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (a b : K) (x y : α → K) (z w : β → K) :
    (doubleStarMatrix a b x y z w) ^ 2 =
      fromBlocks
        (fromBlocks (scalarMat1 (x ⬝ᵥ y + a * b)) 0 0 (vecMulVec y x))
        (fromBlocks 0 (replicateRow (Fin 1) (a • z)) (replicateCol (Fin 1) (a • y)) 0)
        (fromBlocks 0 (replicateRow (Fin 1) (b • x)) (replicateCol (Fin 1) (b • w)) 0)
        (fromBlocks (scalarMat1 (z ⬝ᵥ w + a * b)) 0 0 (vecMulVec w z)) := by
  rw [sq, doubleStarMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, replicateRow_mul_replicateCol_eq_scalarMat1,
    replicateCol_mul_replicateRow, scalarMat1_mul, scalarMat1_add, scalarMat1_mul_replicateRow,
    replicateCol_mul_scalarMat1]
  have h1 : (fun i ↦ y i * a) = a • y := funext fun i ↦ mul_comm (y i) a
  have h2 : (fun j ↦ w j * b) = b • w := funext fun j ↦ mul_comm (w j) b
  rw [h1, h2, mul_comm b a, add_comm (scalarMat1 (a * b)) (scalarMat1 (z ⬝ᵥ w))]

private lemma doubleStarMatrix_cube {α β K : Type*} [Field K] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (a b : K) (x y : α → K) (z w : β → K) :
    (doubleStarMatrix a b x y z w) ^ 3 =
      fromBlocks
        (fromBlocks 0 (replicateRow (Fin 1) ((x ⬝ᵥ y + a * b) • x))
          (replicateCol (Fin 1) ((x ⬝ᵥ y + a * b) • y)) 0)
        (fromBlocks (scalarMat1 (a * (x ⬝ᵥ y + a * b + z ⬝ᵥ w))) 0 0 (a • vecMulVec y z))
        (fromBlocks (scalarMat1 (b * (x ⬝ᵥ y + a * b + z ⬝ᵥ w))) 0 0 (b • vecMulVec w x))
        (fromBlocks 0 (replicateRow (Fin 1) ((z ⬝ᵥ w + a * b) • z))
          (replicateCol (Fin 1) ((z ⬝ᵥ w + a * b) • w)) 0) := by
  rw [pow_succ', doubleStarMatrix_sq, doubleStarMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, scalarMat1_add, scalarMat1_mul_replicateRow,
    replicateRow_mul_replicateCol_eq_scalarMat1, replicateCol_mul_replicateRow,
    replicateRow_mul_vecMulVec, vecMulVec_smul]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Matrix.fromBlocks_inj]
  · refine ⟨rfl,
      Matrix.ext fun i j ↦ by
        simp only [Matrix.add_apply, Matrix.replicateRow_apply, Pi.smul_apply, smul_eq_mul]; ring,
      Matrix.ext fun i j ↦ by
        simp only [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.add_apply,
          scalarMat1_apply, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul]; ring, rfl⟩
  · refine ⟨Matrix.ext fun i j ↦ by
        simp only [Matrix.add_apply, Matrix.mul_apply, scalarMat1_apply, Fin.sum_univ_one,
          dotProduct_smul, smul_eq_mul]; ring,
      rfl, rfl, Matrix.ext fun i j ↦ by simp only [vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]⟩
  · refine ⟨Matrix.ext fun i j ↦ by
        simp only [Matrix.add_apply, Matrix.mul_apply, scalarMat1_apply, Fin.sum_univ_one,
          dotProduct_smul, smul_eq_mul]; ring,
      rfl, rfl, Matrix.ext fun i j ↦ by simp only [vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]⟩
  · refine ⟨rfl,
      Matrix.ext fun i j ↦ by
        simp only [Matrix.add_apply, Matrix.replicateRow_apply, Pi.smul_apply, smul_eq_mul]; ring,
      Matrix.ext fun i j ↦ by
        simp only [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.add_apply,
          scalarMat1_apply, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul]; ring, rfl⟩

private lemma doubleStarMatrix_pow_four_of_dotProduct_zero_right
    {α β K : Type*} [Field K] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {a b : K} {x y : α → K} {z w : β → K} (hzw : z ⬝ᵥ w = 0) :
    (doubleStarMatrix a b x y z w) ^ 4 =
      let ζ := x ⬝ᵥ y + a * b
      fromBlocks
        (fromBlocks (scalarMat1 (ζ ^ 2)) 0 0 (ζ • vecMulVec y x))
        (fromBlocks 0 (replicateRow (Fin 1) ((a * ζ) • z))
          (replicateCol (Fin 1) ((a * ζ) • y)) 0)
        (fromBlocks 0 (replicateRow (Fin 1) ((b * ζ) • x))
          (replicateCol (Fin 1) ((b * ζ) • w)) 0)
        (fromBlocks (scalarMat1 (a * b * ζ)) 0 0 ((a * b) • vecMulVec w z)) := by
  dsimp only
  rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ', doubleStarMatrix_cube, doubleStarMatrix_def,
    Matrix.fromBlocks_multiply]
  simp only [hzw, add_zero, zero_add, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_smul, smul_zero,
    replicateRow_mul_replicateCol_eq_scalarMat1, replicateCol_mul_replicateRow,
    replicateRow_mul_vecMulVec, dotProduct_smul]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Matrix.fromBlocks_inj]
  · refine ⟨Matrix.ext fun i j ↦ by
        simp only [Matrix.add_apply, Matrix.mul_apply, scalarMat1_apply, Fin.sum_univ_one,
          smul_eq_mul]; ring, rfl, rfl,
      Matrix.ext fun i j ↦ by
        simp only [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  · refine ⟨rfl, Matrix.ext fun i j ↦ by
        simp only [Matrix.add_apply, Matrix.mul_apply, scalarMat1_apply, Matrix.smul_apply,
          Matrix.replicateRow_apply, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul]; ring,
      Matrix.ext fun i j ↦ by
        simp only [Matrix.mul_apply, Matrix.replicateCol_apply, scalarMat1_apply,
          Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul]; ring, rfl⟩
  · refine ⟨rfl, Matrix.ext fun i j ↦ by
        simp only [Matrix.add_apply, Matrix.mul_apply, scalarMat1_apply, Matrix.replicateRow_apply,
          Fin.sum_univ_one, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, zero_smul,
          Pi.zero_apply]; ring,
      Matrix.ext fun i j ↦ by
        simp only [Matrix.mul_apply, Matrix.replicateCol_apply, scalarMat1_apply,
          Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul]; ring, rfl⟩
  · refine ⟨Matrix.ext fun i j ↦ by
        simp only [Matrix.add_apply, Matrix.mul_apply, scalarMat1_apply, Fin.sum_univ_one,
          add_zero]; ring, rfl, rfl,
      Matrix.ext fun i j ↦ by
        simp only [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; ring⟩

private lemma doubleStarMatrix_pow_five_of_dotProduct_zero_right
    {α β K : Type*} [Field K] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {a b : K} {x y : α → K} {z w : β → K} (hzw : z ⬝ᵥ w = 0) :
    (doubleStarMatrix a b x y z w) ^ 5 =
      (x ⬝ᵥ y + a * b) • (doubleStarMatrix a b x y z w) ^ 3 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ',
    doubleStarMatrix_pow_four_of_dotProduct_zero_right hzw,
    doubleStarMatrix_cube, doubleStarMatrix_def, Matrix.fromBlocks_multiply, fromBlocks_smul]
  simp only [hzw, add_zero, zero_add, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_smul, smul_zero,
    scalarMat1_mul_replicateRow, replicateRow_mul_replicateCol_eq_scalarMat1,
    replicateCol_mul_replicateRow, replicateRow_mul_vecMulVec, dotProduct_smul, fromBlocks_smul]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Matrix.fromBlocks_inj]
  · refine ⟨by simp, Matrix.ext fun i j ↦ by
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.replicateRow_apply,
          Pi.smul_apply, smul_eq_mul]; ring,
      Matrix.ext fun i j ↦ by
        simp only [Matrix.mul_apply, Matrix.replicateCol_apply, scalarMat1_apply,
          Fin.sum_univ_one, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; ring, by simp⟩
  · refine ⟨Matrix.ext fun i j ↦ by
        simp only [Matrix.add_apply, Matrix.mul_apply, scalarMat1_apply, Fin.sum_univ_one,
          Matrix.smul_apply, smul_eq_mul]; ring, by simp, by simp,
      Matrix.ext fun i j ↦ by
        simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  · refine ⟨Matrix.ext fun i j ↦ by
        simp only [Matrix.add_apply, Matrix.mul_apply, scalarMat1_apply, Fin.sum_univ_one,
          Matrix.smul_apply, smul_eq_mul, add_zero]; ring, by simp, by simp,
      Matrix.ext fun i j ↦ by
        simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  · refine ⟨by simp, Matrix.ext fun i j ↦ by
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.replicateRow_apply,
          Pi.smul_apply, smul_eq_mul, zero_smul, Pi.zero_apply]; ring,
      Matrix.ext fun i j ↦ by
        simp only [Matrix.mul_apply, Matrix.replicateCol_apply, scalarMat1_apply,
          Fin.sum_univ_one, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; ring, by simp⟩

end Helpers

section InvDefs

variable {α β K : Type*} [Field K]

/-- Explicit block matrix formula for the Drazin inverse of `doubleStarMatrix a b x y z w`
when `x ⬝ᵥ y = 0` and `z ⬝ᵥ w = 0`. -/
def doubleStarThm21Inv (a b : K) (x y : α → K) (z w : β → K) :
    Matrix (DoubleStarIdx α β) (DoubleStarIdx α β) K :=
  (a * b)⁻¹ • fromBlocks
    (fromBlocks 0 (replicateRow (Fin 1) x) (replicateCol (Fin 1) y) 0)
    (fromBlocks (scalarMat1 a) 0 0 (b⁻¹ • vecMulVec y z))
    (fromBlocks (scalarMat1 b) 0 0 (a⁻¹ • vecMulVec w x))
    (fromBlocks 0 (replicateRow (Fin 1) z) (replicateCol (Fin 1) w) 0)

/-- Definitional unfolding of `doubleStarThm21Inv`. -/
theorem doubleStarThm21Inv_def (a b : K) (x y : α → K) (z w : β → K) :
    doubleStarThm21Inv a b x y z w =
      (a * b)⁻¹ • fromBlocks
        (fromBlocks 0 (replicateRow (Fin 1) x) (replicateCol (Fin 1) y) 0)
        (fromBlocks (scalarMat1 a) 0 0 (b⁻¹ • vecMulVec y z))
        (fromBlocks (scalarMat1 b) 0 0 (a⁻¹ • vecMulVec w x))
        (fromBlocks 0 (replicateRow (Fin 1) z) (replicateCol (Fin 1) w) 0) := rfl

@[simp, grind =] theorem toBlocks₁₁_doubleStarThm21Inv (a b : K) (x y : α → K) (z w : β → K) :
    (doubleStarThm21Inv a b x y z w).toBlocks₁₁ =
      (a * b)⁻¹ • fromBlocks 0 (replicateRow (Fin 1) x) (replicateCol (Fin 1) y) 0 := rfl

@[simp, grind =] theorem toBlocks₁₂_doubleStarThm21Inv (a b : K) (x y : α → K) (z w : β → K) :
    (doubleStarThm21Inv a b x y z w).toBlocks₁₂ =
      (a * b)⁻¹ • fromBlocks (scalarMat1 a) 0 0 (b⁻¹ • vecMulVec y z) := rfl

@[simp, grind =] theorem toBlocks₂₁_doubleStarThm21Inv (a b : K) (x y : α → K) (z w : β → K) :
    (doubleStarThm21Inv a b x y z w).toBlocks₂₁ =
      (a * b)⁻¹ • fromBlocks (scalarMat1 b) 0 0 (a⁻¹ • vecMulVec w x) := rfl

@[simp, grind =] theorem toBlocks₂₂_doubleStarThm21Inv (a b : K) (x y : α → K) (z w : β → K) :
    (doubleStarThm21Inv a b x y z w).toBlocks₂₂ =
      (a * b)⁻¹ • fromBlocks 0 (replicateRow (Fin 1) z) (replicateCol (Fin 1) w) 0 := rfl

/-- Explicit block matrix formula for the Drazin inverse of `doubleStarMatrix a b x y z w`
when `x ⬝ᵥ y ≠ 0`, `z ⬝ᵥ w = 0`, and `x ⬝ᵥ y + a * b ≠ 0`. -/
def doubleStarThm22Inv [Fintype α] (a b : K) (x y : α → K) (z w : β → K) :
    Matrix (DoubleStarIdx α β) (DoubleStarIdx α β) K :=
  let ζ := x ⬝ᵥ y + a * b
  ζ⁻¹ • fromBlocks
    (fromBlocks 0 (replicateRow (Fin 1) x) (replicateCol (Fin 1) y) 0)
    (fromBlocks (scalarMat1 a) 0 0 ((ζ⁻¹ * a) • vecMulVec y z))
    (fromBlocks (scalarMat1 b) 0 0 ((ζ⁻¹ * b) • vecMulVec w x))
    (fromBlocks 0 (replicateRow (Fin 1) ((ζ⁻¹ * a * b) • z))
      (replicateCol (Fin 1) ((ζ⁻¹ * a * b) • w)) 0)

/-- Definitional unfolding of `doubleStarThm22Inv`. -/
theorem doubleStarThm22Inv_def [Fintype α] (a b : K) (x y : α → K) (z w : β → K) :
    doubleStarThm22Inv a b x y z w =
      let ζ := x ⬝ᵥ y + a * b
      ζ⁻¹ • fromBlocks
        (fromBlocks 0 (replicateRow (Fin 1) x) (replicateCol (Fin 1) y) 0)
        (fromBlocks (scalarMat1 a) 0 0 ((ζ⁻¹ * a) • vecMulVec y z))
        (fromBlocks (scalarMat1 b) 0 0 ((ζ⁻¹ * b) • vecMulVec w x))
        (fromBlocks 0 (replicateRow (Fin 1) ((ζ⁻¹ * a * b) • z))
          (replicateCol (Fin 1) ((ζ⁻¹ * a * b) • w)) 0) := rfl

@[simp, grind =] theorem toBlocks₁₁_doubleStarThm22Inv [Fintype α]
    (a b : K) (x y : α → K) (z w : β → K) :
    (doubleStarThm22Inv a b x y z w).toBlocks₁₁ =
      (x ⬝ᵥ y + a * b)⁻¹ • fromBlocks 0 (replicateRow (Fin 1) x) (replicateCol (Fin 1) y) 0 := rfl

@[simp, grind =] theorem toBlocks₁₂_doubleStarThm22Inv [Fintype α]
    (a b : K) (x y : α → K) (z w : β → K) :
    (doubleStarThm22Inv a b x y z w).toBlocks₁₂ =
      (x ⬝ᵥ y + a * b)⁻¹ •
        fromBlocks (scalarMat1 a) 0 0 (((x ⬝ᵥ y + a * b)⁻¹ * a) • vecMulVec y z) := rfl

@[simp, grind =] theorem toBlocks₂₁_doubleStarThm22Inv [Fintype α]
    (a b : K) (x y : α → K) (z w : β → K) :
    (doubleStarThm22Inv a b x y z w).toBlocks₂₁ =
      (x ⬝ᵥ y + a * b)⁻¹ •
        fromBlocks (scalarMat1 b) 0 0 (((x ⬝ᵥ y + a * b)⁻¹ * b) • vecMulVec w x) := rfl

@[simp, grind =] theorem toBlocks₂₂_doubleStarThm22Inv [Fintype α]
    (a b : K) (x y : α → K) (z w : β → K) :
    (doubleStarThm22Inv a b x y z w).toBlocks₂₂ =
      (x ⬝ᵥ y + a * b)⁻¹ •
        fromBlocks 0 (replicateRow (Fin 1) (((x ⬝ᵥ y + a * b)⁻¹ * a * b) • z))
          (replicateCol (Fin 1) (((x ⬝ᵥ y + a * b)⁻¹ * a * b) • w)) 0 := rfl

/-- Swapping the two star halves via `Equiv.sumComm` in `doubleStarThm22Inv b a z w x y` yields
the explicit swapped block Drazin inverse for the `x ⬝ᵥ y = 0`, `z ⬝ᵥ w ≠ 0` case. -/
theorem doubleStarThm22Inv_submatrix_sumComm [Fintype β] (a b : K) (x y : α → K) (z w : β → K) :
    (doubleStarThm22Inv b a z w x y).submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) =
      let ζ := z ⬝ᵥ w + a * b
      ζ⁻¹ • fromBlocks
        (fromBlocks 0 (replicateRow (Fin 1) ((ζ⁻¹ * a * b) • x))
          (replicateCol (Fin 1) ((ζ⁻¹ * a * b) • y)) 0)
        (fromBlocks (scalarMat1 a) 0 0 ((ζ⁻¹ * a) • vecMulVec y z))
        (fromBlocks (scalarMat1 b) 0 0 ((ζ⁻¹ * b) • vecMulVec w x))
        (fromBlocks 0 (replicateRow (Fin 1) z) (replicateCol (Fin 1) w) 0) := by
  have hsmul : ∀ (c : K) (A : Matrix (DoubleStarIdx β α) (DoubleStarIdx β α) K)
      (e : DoubleStarIdx α β ≃ DoubleStarIdx β α), (c • A).submatrix e e = c • A.submatrix e e :=
    fun _ _ _ ↦ rfl
  have hswap : (fromBlocks
      (fromBlocks 0 (replicateRow (Fin 1) z) (replicateCol (Fin 1) w) 0)
      (fromBlocks (scalarMat1 b) 0 0 (((z ⬝ᵥ w + b * a)⁻¹ * b) • vecMulVec w x))
      (fromBlocks (scalarMat1 a) 0 0 (((z ⬝ᵥ w + b * a)⁻¹ * a) • vecMulVec y z))
      (fromBlocks 0 (replicateRow (Fin 1) (((z ⬝ᵥ w + b * a)⁻¹ * b * a) • x))
        (replicateCol (Fin 1) (((z ⬝ᵥ w + b * a)⁻¹ * b * a) • y)) 0)).submatrix
        (Equiv.sumComm (Fin 1 ⊕ α) (Fin 1 ⊕ β)) (Equiv.sumComm (Fin 1 ⊕ α) (Fin 1 ⊕ β)) =
      fromBlocks
        (fromBlocks 0 (replicateRow (Fin 1) (((z ⬝ᵥ w + b * a)⁻¹ * b * a) • x))
          (replicateCol (Fin 1) (((z ⬝ᵥ w + b * a)⁻¹ * b * a) • y)) 0)
        (fromBlocks (scalarMat1 a) 0 0 (((z ⬝ᵥ w + b * a)⁻¹ * a) • vecMulVec y z))
        (fromBlocks (scalarMat1 b) 0 0 (((z ⬝ᵥ w + b * a)⁻¹ * b) • vecMulVec w x))
        (fromBlocks 0 (replicateRow (Fin 1) z) (replicateCol (Fin 1) w) 0) :=
    Matrix.fromBlocks_submatrix_sum_swap_sum_swap _ _ _ _
  rw [doubleStarThm22Inv_def, hsmul, hswap]
  simp only [mul_comm b a, mul_right_comm _ b a]

private lemma inv_sq_smul_doubleStarMatrix_cube_eq_thm22Inv
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {a b : K} {x y : α → K} {z w : β → K} (hzw : z ⬝ᵥ w = 0) :
    ((x ⬝ᵥ y + a * b)⁻¹ ^ 2) • (doubleStarMatrix a b x y z w) ^ 3 =
      doubleStarThm22Inv a b x y z w := by
  set ζ : K := x ⬝ᵥ y + a * b
  rw [doubleStarMatrix_cube, doubleStarThm22Inv_def, fromBlocks_smul, hzw, add_zero, zero_add]
  simp only [fromBlocks_smul, smul_zero]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Matrix.fromBlocks_inj]
  · refine ⟨rfl,
      Matrix.ext fun i j ↦ by
        simp only [Matrix.smul_apply, Matrix.replicateRow_apply, Pi.smul_apply, smul_eq_mul, ζ]
        field_simp,
      Matrix.ext fun i j ↦ by
        simp only [Matrix.smul_apply, Matrix.replicateCol_apply, Pi.smul_apply, smul_eq_mul, ζ]
        field_simp, rfl⟩
  · refine ⟨Matrix.ext fun i j ↦ by
        simp only [Matrix.smul_apply, scalarMat1_apply, smul_eq_mul, ζ]; field_simp, rfl, rfl,
      Matrix.ext fun i j ↦ by
        simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, ζ]; field_simp⟩
  · refine ⟨Matrix.ext fun i j ↦ by
        simp only [Matrix.smul_apply, scalarMat1_apply, smul_eq_mul, ζ]; field_simp, rfl, rfl,
      Matrix.ext fun i j ↦ by
        simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, ζ]; field_simp⟩
  · refine ⟨rfl,
      Matrix.ext fun i j ↦ by
        simp only [Matrix.smul_apply, Matrix.replicateRow_apply, Pi.smul_apply, smul_eq_mul, ζ]
        field_simp,
      Matrix.ext fun i j ↦ by
        simp only [Matrix.smul_apply, Matrix.replicateCol_apply, Pi.smul_apply, smul_eq_mul, ζ]
        field_simp, rfl⟩

private lemma doubleStarThm22Inv_of_dotProduct_eq_zero [Fintype α]
    {a b : K} {x y : α → K} {z w : β → K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hxy : x ⬝ᵥ y = 0) :
    doubleStarThm22Inv a b x y z w = doubleStarThm21Inv a b x y z w := by
  rw [doubleStarThm22Inv_def, doubleStarThm21Inv_def, hxy, zero_add]
  dsimp only
  have h1 : (a * b)⁻¹ * a = b⁻¹ := by field_simp [ha, hb]
  have h2 : (a * b)⁻¹ * b = a⁻¹ := by field_simp [ha, hb]
  rw [h1, h2, inv_mul_cancel₀ hb, one_smul, one_smul]

end InvDefs

/-! ### 3. Doubly orthogonal case (index 2) -/

section DoubleStarThm21

variable {α β K : Type*} [Field K] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- When `x ⬝ᵥ y = 0` and `z ⬝ᵥ w = 0`, with `a, b, y, z` nonzero, `doubleStarMatrix a b x y z w`
has Drazin index `2`, minimal polynomial `X ^ 2 * (X ^ 2 - C (a * b))`, and explicit Drazin
inverse `doubleStarThm21Inv a b x y z w`. -/
theorem doubleStarMatrix_drazin_of_dotProduct_eq_zero
    {a b : K} {x y : α → K} {z w : β → K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ⬝ᵥ y = 0) (hzw : z ⬝ᵥ w = 0) :
    drazinIndex (doubleStarMatrix a b x y z w) = 2 ∧
      minpoly K (doubleStarMatrix a b x y z w) = X ^ 2 * (X ^ 2 - C (a * b)) ∧
      drazinInverse (doubleStarMatrix a b x y z w) = doubleStarThm21Inv a b x y z w := by
  set M := doubleStarMatrix a b x y z w
  set g : K[X] := X ^ 2 - C (a * b)
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hg_mon : g.Monic := Polynomial.monic_X_pow_sub_C (a * b) (by decide)
  have hg0 : g.eval 0 ≠ 0 := by simp [g, hab]
  have hM4 : M ^ 4 = (a * b) • M ^ 2 := by
    rw [show M = doubleStarMatrix a b x y z w from rfl,
      doubleStarMatrix_pow_four_of_dotProduct_zero_right hzw, doubleStarMatrix_sq,
      fromBlocks_smul]
    simp only [hxy, hzw, zero_add, fromBlocks_smul, smul_zero, ← scalarMat1_smul,
      ← replicateRow_smul, ← replicateCol_smul, smul_smul, sq, smul_eq_mul, mul_assoc,
      mul_left_comm b a b]
    rw [mul_comm b a]
  have hM5 : M ^ 5 = (a * b) • M ^ 3 := by
    rw [show M = doubleStarMatrix a b x y z w from rfl,
      doubleStarMatrix_pow_five_of_dotProduct_zero_right hzw, hxy, zero_add]
  have hM2_aeval : M ^ 2 * aeval M g = 0 := by
    simp only [g, map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← pow_add]
    rw [show (2 + 2 : ℕ) = 4 from rfl, hM4, sub_self]
  have hM1_aeval : M ^ (2 - 1) * aeval M g ≠ 0 := by
    intro h0
    have h0' : M ^ 3 - (a * b) • M = 0 := by
      simpa only [Nat.reduceSub, pow_one, g, map_sub, map_pow, aeval_X, aeval_C,
        Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
        ← pow_succ'] using h0
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hz
    have hent := congrFun (congrFun h0' (.inl (.inr i₀))) (.inr (.inr j₀))
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hent
    have hM3e : (M ^ 3) (.inl (.inr i₀)) (.inr (.inr j₀)) = a * (y i₀ * z j₀) := by
      rw [show M = doubleStarMatrix a b x y z w from rfl, doubleStarMatrix_cube]
      simp [vecMulVec_apply]
    have hMe : M (.inl (.inr i₀)) (.inr (.inr j₀)) = 0 := by simp [M]
    rw [hM3e, hMe, mul_zero, sub_zero] at hent
    exact mul_ne_zero ha (mul_ne_zero hi₀ hj₀) hent
  have hind : drazinIndex M = 2 :=
    drazinIndex_eq_succ_of_pow_mul_aeval_eq_zero hg0 hM2_aeval hM1_aeval
  have hminpoly : minpoly K M = X ^ 2 * g := by
    refine minpoly_eq_of_pow_mul_aeval_eq_zero hg_mon hg0 hM2_aeval (Or.inr hM1_aeval) ?_
    intro q hq hMq
    by_contra! hdeg
    have hq_form := eq_C_mul_X_add_C_of_degree_lt hq (a * b) hdeg
    have hlin := pow_mul_aeval_eq_zero_lin_comb hq hdeg hMq
    have hc0 : q.coeff 0 = 0 := by
      have h00 := congrFun (congrFun hlin (.inl (.inl 0))) (.inl (.inl 0))
      have hm2 : (M ^ 2) (.inl (.inl 0)) (.inl (.inl 0)) = a * b := by
        rw [show M = doubleStarMatrix a b x y z w from rfl, doubleStarMatrix_sq]; simp [hxy]
      have hm3 : (M ^ 3) (.inl (.inl 0)) (.inl (.inl 0)) = 0 := by
        rw [show M = doubleStarMatrix a b x y z w from rfl, doubleStarMatrix_cube]; simp
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
        hm2, hm3, mul_zero, add_zero] at h00
      exact (mul_eq_zero.mp h00).resolve_right hab
    have hc1 : q.coeff 1 = 0 := by
      have h01 := congrFun (congrFun hlin (.inl (.inl 0))) (.inr (.inl 0))
      have hm2 : (M ^ 2) (.inl (.inl 0)) (.inr (.inl 0)) = 0 := by
        rw [show M = doubleStarMatrix a b x y z w from rfl, doubleStarMatrix_sq]; simp
      have hm3 : (M ^ 3) (.inl (.inl 0)) (.inr (.inl 0)) = a * (a * b) := by
        rw [show M = doubleStarMatrix a b x y z w from rfl, doubleStarMatrix_cube]; simp [hxy, hzw]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
        hc0, zero_mul, zero_add, hm2, hm3] at h01
      exact (mul_eq_zero.mp h01).resolve_right (mul_ne_zero ha hab)
    exact hq (by rw [hq_form, hc0, hc1]; simp)
  have hdinv : drazinInverse M = doubleStarThm21Inv a b x y z w := by
    rw [drazinInverse_eq_of_pow_mul_aeval_eq_zero hg0 hM2_aeval]
    have hg0_val : g.eval 0 = -(a * b) := by simp [g]
    rw [divX_X_sq_sub_C, aeval_X, hg0_val, inv_neg, neg_neg, smul_pow, Matrix.mul_smul,
      ← pow_add, show (2 + 3 : ℕ) = 5 from rfl, hM5, smul_smul,
      show ((a * b)⁻¹ ^ 3 * (a * b)) = (a * b)⁻¹ ^ 2 by field_simp [ha, hb]]
    have hcube := inv_sq_smul_doubleStarMatrix_cube_eq_thm22Inv (a := a) (b := b)
      (x := x) (y := y) hzw
    rw [hxy, zero_add] at hcube
    exact hcube.trans (doubleStarThm22Inv_of_dotProduct_eq_zero ha hb hxy)
  exact ⟨hind, hminpoly, hdinv⟩

end DoubleStarThm21

/-! ### 4. One-sided orthogonal non-nilpotent case (index 3) -/

section DoubleStarThm22

variable {α β K : Type*} [Field K] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- When `x ⬝ᵥ y ≠ 0`, `z ⬝ᵥ w = 0`, and `ζ := x ⬝ᵥ y + a * b ≠ 0`, with `z, w` nonzero,
`doubleStarMatrix a b x y z w` has Drazin index `3`, minimal polynomial
`X ^ 3 * (X ^ 2 - C (x ⬝ᵥ y + a * b))`, and explicit Drazin inverse
`doubleStarThm22Inv a b x y z w`. -/
theorem doubleStarMatrix_drazin_of_dotProduct_ne_zero_of_add_ne_zero
    {a b : K} {x y : α → K} {z w : β → K}
    (hz : z ≠ 0) (hw : w ≠ 0)
    (hxy : x ⬝ᵥ y ≠ 0) (hzw : z ⬝ᵥ w = 0) (hζ : x ⬝ᵥ y + a * b ≠ 0) :
    drazinIndex (doubleStarMatrix a b x y z w) = 3 ∧
      minpoly K (doubleStarMatrix a b x y z w) = X ^ 3 * (X ^ 2 - C (x ⬝ᵥ y + a * b)) ∧
      drazinInverse (doubleStarMatrix a b x y z w) = doubleStarThm22Inv a b x y z w := by
  set M := doubleStarMatrix a b x y z w
  set ζ : K := x ⬝ᵥ y + a * b
  set g : K[X] := X ^ 2 - C ζ
  have hg_mon : g.Monic := Polynomial.monic_X_pow_sub_C ζ (by decide)
  have hg0 : g.eval 0 ≠ 0 := by simp [g, hζ]
  have hM5 : M ^ 5 = ζ • M ^ 3 := doubleStarMatrix_pow_five_of_dotProduct_zero_right hzw
  have hM3_aeval : M ^ 3 * aeval M g = 0 := by
    simp only [g, map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← pow_add]
    rw [show (3 + 2 : ℕ) = 5 from rfl, hM5, sub_self]
  have hM2_aeval : M ^ (3 - 1) * aeval M g ≠ 0 := by
    intro h0
    have h0' : M ^ 4 - ζ • M ^ 2 = 0 := by
      simpa only [Nat.reduceSub, g, map_sub, map_pow, aeval_X, aeval_C,
        Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
        ← pow_add] using h0
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hz
    have hent := congrFun (congrFun h0' (.inr (.inr i₀))) (.inr (.inr j₀))
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hent
    have hM4e : (M ^ 4) (.inr (.inr i₀)) (.inr (.inr j₀)) = a * b * (w i₀ * z j₀) := by
      rw [show M = doubleStarMatrix a b x y z w from rfl,
        doubleStarMatrix_pow_four_of_dotProduct_zero_right hzw]; simp [vecMulVec_apply]
    have hM2e : (M ^ 2) (.inr (.inr i₀)) (.inr (.inr j₀)) = w i₀ * z j₀ := by
      rw [show M = doubleStarMatrix a b x y z w from rfl, doubleStarMatrix_sq]
      simp [vecMulVec_apply]
    rw [hM4e, hM2e] at hent
    have heq : -(x ⬝ᵥ y) * (w i₀ * z j₀) = 0 := by
      calc -(x ⬝ᵥ y) * (w i₀ * z j₀) = a * b * (w i₀ * z j₀) - ζ * (w i₀ * z j₀) := by
            simp only [ζ]; ring
        _ = 0 := hent
    exact mul_ne_zero (neg_ne_zero.mpr hxy) (mul_ne_zero hi₀ hj₀) heq
  have hind : drazinIndex M = 3 :=
    drazinIndex_eq_succ_of_pow_mul_aeval_eq_zero hg0 hM3_aeval hM2_aeval
  have hminpoly : minpoly K M = X ^ 3 * g := by
    refine minpoly_eq_of_pow_mul_aeval_eq_zero hg_mon hg0 hM3_aeval (Or.inr hM2_aeval) ?_
    intro q hq hMq
    by_contra! hdeg
    have hq_form := eq_C_mul_X_add_C_of_degree_lt hq ζ hdeg
    have hlin := pow_mul_aeval_eq_zero_lin_comb hq hdeg hMq
    have hc1 : q.coeff 1 = 0 := by
      have h00 := congrFun (congrFun hlin (.inl (.inl 0))) (.inl (.inl 0))
      have hm3 : (M ^ 3) (.inl (.inl 0)) (.inl (.inl 0)) = 0 := by
        rw [show M = doubleStarMatrix a b x y z w from rfl, doubleStarMatrix_cube]; simp
      have hm4 : (M ^ 4) (.inl (.inl 0)) (.inl (.inl 0)) = ζ ^ 2 := by
        rw [show M = doubleStarMatrix a b x y z w from rfl,
          doubleStarMatrix_pow_four_of_dotProduct_zero_right hzw]; simp [ζ]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
        hm3, hm4, mul_zero, zero_add] at h00
      exact (mul_eq_zero.mp h00).resolve_right (pow_ne_zero 2 hζ)
    have hc0 : q.coeff 0 = 0 := by
      have hx : x ≠ 0 := fun hx0 ↦ hxy (by simp [hx0])
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
      have h01 := congrFun (congrFun hlin (.inl (.inl 0))) (.inl (.inr i₀))
      have hm3 : (M ^ 3) (.inl (.inl 0)) (.inl (.inr i₀)) = ζ * x i₀ := by
        rw [show M = doubleStarMatrix a b x y z w from rfl, doubleStarMatrix_cube]; simp [ζ]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
        hc1, zero_mul, add_zero, hm3] at h01
      exact (mul_eq_zero.mp h01).resolve_right (mul_ne_zero hζ hi₀)
    exact hq (by rw [hq_form, hc0, hc1]; simp)
  have hdinv : drazinInverse M = doubleStarThm22Inv a b x y z w := by
    rw [drazinInverse_eq_of_pow_mul_aeval_eq_zero hg0 hM3_aeval]
    have hg0_val : g.eval 0 = -ζ := by simp [g]
    have hM7 : M ^ 7 = ζ ^ 2 • M ^ 3 := by
      calc M ^ 7 = M ^ 2 * M ^ 5 := by rw [← pow_add]
        _ = ζ • (M ^ 2 * M ^ 3) := by rw [hM5, Matrix.mul_smul]
        _ = ζ • M ^ 5 := by rw [← pow_add]
        _ = ζ ^ 2 • M ^ 3 := by rw [hM5, smul_smul, sq]
    rw [divX_X_sq_sub_C, aeval_X, hg0_val, inv_neg, neg_neg, smul_pow, Matrix.mul_smul,
      ← pow_add, show (3 + 4 : ℕ) = 7 from rfl, hM7, smul_smul,
      show (ζ⁻¹ ^ 4 * ζ ^ 2) = ζ⁻¹ ^ 2 by field_simp [hζ]]
    exact inv_sq_smul_doubleStarMatrix_cube_eq_thm22Inv hzw
  exact ⟨hind, hminpoly, hdinv⟩

end DoubleStarThm22

/-! ### 5. One-sided orthogonal nilpotent case (index 5) -/

section DoubleStarThm23

variable {α β K : Type*} [Field K] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- When `x ⬝ᵥ y = -(a * b)` and `z ⬝ᵥ w = 0`, with `a, b, z, w` nonzero,
`doubleStarMatrix a b x y z w` is nilpotent of index `5`: `drazinIndex = 5`,
`minpoly K = X ^ 5`, and `drazinInverse = 0`. -/
theorem doubleStarMatrix_drazin_of_dotProduct_eq_neg_mul
    {a b : K} {x y : α → K} {z w : β → K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (hxy : x ⬝ᵥ y = -(a * b)) (hzw : z ⬝ᵥ w = 0) :
    drazinIndex (doubleStarMatrix a b x y z w) = 5 ∧
      minpoly K (doubleStarMatrix a b x y z w) = X ^ 5 ∧
      drazinInverse (doubleStarMatrix a b x y z w) = 0 := by
  set M := doubleStarMatrix a b x y z w
  have hM5 : M ^ 5 = 0 := by
    rw [doubleStarMatrix_pow_five_of_dotProduct_zero_right hzw, hxy, neg_add_cancel, zero_smul]
  have hM4_ne : M ^ 4 ≠ 0 := by
    intro h0
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hz
    have hent := congrFun (congrFun h0 (.inr (.inr i₀))) (.inr (.inr j₀))
    have hM4e : (M ^ 4) (.inr (.inr i₀)) (.inr (.inr j₀)) = a * b * (w i₀ * z j₀) := by
      rw [show M = doubleStarMatrix a b x y z w from rfl,
        doubleStarMatrix_pow_four_of_dotProduct_zero_right hzw]; simp [vecMulVec_apply]
    rw [hM4e, Matrix.zero_apply] at hent
    exact mul_ne_zero (mul_ne_zero ha hb) (mul_ne_zero hi₀ hj₀) hent
  have hind : drazinIndex M = 5 := by
    refine drazinIndex_eq_succ_of_pow_mul_aeval_eq_zero (g := (1 : K[X]))
      (by simp) (by simpa using hM5) (by simpa using hM4_ne)
  have hminpoly : minpoly K M = X ^ 5 := by
    simpa using minpoly_eq_of_pow_mul_aeval_eq_zero (A := M) (g := (1 : K[X]))
      monic_one (by simp) (by simpa using hM5) (Or.inr (by simpa using hM4_ne))
      (fun q hq _ ↦ by simpa using Polynomial.zero_le_degree_iff.mpr hq)
  have hdinv : drazinInverse M = 0 := drazinInverse_of_isNilpotent ⟨5, hM5⟩
  exact ⟨hind, hminpoly, hdinv⟩

end DoubleStarThm23

/-! ### 6. Permutation-similarity symmetry remark -/

section SymmetryRemark

variable {α β K : Type*} [Field K] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Swapped `x ⬝ᵥ y = 0`, `z ⬝ᵥ w ≠ 0`, `z ⬝ᵥ w + a * b ≠ 0` Drazin characterization obtained by
permutation similarity (`Equiv.sumComm`) from the `x ⬝ᵥ y ≠ 0`, `z ⬝ᵥ w = 0` theorem. -/
theorem doubleStarMatrix_drazin_of_dotProduct_zero_right_ne_zero
    {a b : K} {x y : α → K} {z w : β → K}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ⬝ᵥ y = 0) (hzw : z ⬝ᵥ w ≠ 0) (hζ : z ⬝ᵥ w + a * b ≠ 0) :
    drazinIndex (doubleStarMatrix a b x y z w) = 3 ∧
      minpoly K (doubleStarMatrix a b x y z w) = X ^ 3 * (X ^ 2 - C (z ⬝ᵥ w + a * b)) ∧
      drazinInverse (doubleStarMatrix a b x y z w) =
        (doubleStarThm22Inv b a z w x y).submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) := by
  let e : DoubleStarIdx β α ≃ DoubleStarIdx α β := Equiv.sumComm (Fin 1 ⊕ β) (Fin 1 ⊕ α)
  have hsub := doubleStarMatrix_submatrix_sumComm a b x y z w
  have hζ' : z ⬝ᵥ w + b * a ≠ 0 := by rwa [mul_comm]
  obtain ⟨hind, hmin, hdinv⟩ :=
    doubleStarMatrix_drazin_of_dotProduct_ne_zero_of_add_ne_zero hx hy hzw hxy hζ'
  refine ⟨?_, ?_, ?_⟩
  · rw [← drazinIndex_submatrix_equiv e (doubleStarMatrix a b x y z w), hsub, hind]
  · rw [← minpoly_submatrix e (doubleStarMatrix a b x y z w), hsub, hmin, mul_comm b a]
  · have hdin : (drazinInverse (doubleStarMatrix a b x y z w)).submatrix e e =
        doubleStarThm22Inv b a z w x y := by
      rw [← drazinInverse_submatrix_equiv e (doubleStarMatrix a b x y z w), hsub, hdinv]
    have hback := congrArg (fun M ↦ M.submatrix e.symm e.symm) hdin
    rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at hback
    exact hback

/-- Swapped `x ⬝ᵥ y = 0`, `z ⬝ᵥ w = -(a * b)` nilpotent index-`5` characterization obtained by
permutation similarity (`Equiv.sumComm`) from the `x ⬝ᵥ y = -(a * b)`, `z ⬝ᵥ w = 0` theorem. -/
theorem doubleStarMatrix_drazin_of_dotProduct_zero_right_eq_neg_mul
    {a b : K} {x y : α → K} {z w : β → K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ⬝ᵥ y = 0) (hzw : z ⬝ᵥ w = -(a * b)) :
    drazinIndex (doubleStarMatrix a b x y z w) = 5 ∧
      minpoly K (doubleStarMatrix a b x y z w) = X ^ 5 ∧
      drazinInverse (doubleStarMatrix a b x y z w) = 0 := by
  let e : DoubleStarIdx β α ≃ DoubleStarIdx α β := Equiv.sumComm (Fin 1 ⊕ β) (Fin 1 ⊕ α)
  have hsub := doubleStarMatrix_submatrix_sumComm a b x y z w
  have hzw' : z ⬝ᵥ w = -(b * a) := by rwa [mul_comm]
  obtain ⟨hind, hmin, hdinv⟩ :=
    doubleStarMatrix_drazin_of_dotProduct_eq_neg_mul hb ha hx hy hzw' hxy
  refine ⟨?_, ?_, ?_⟩
  · rw [← drazinIndex_submatrix_equiv e (doubleStarMatrix a b x y z w), hsub, hind]
  · rw [← minpoly_submatrix e (doubleStarMatrix a b x y z w), hsub, hmin]
  · have hdin : (drazinInverse (doubleStarMatrix a b x y z w)).submatrix e e = 0 := by
      rw [← drazinInverse_submatrix_equiv e (doubleStarMatrix a b x y z w), hsub, hdinv]
    have hback := congrArg (fun M ↦ M.submatrix e.symm e.symm) hdin
    rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at hback
    exact hback.trans (by ext i j; simp)

end SymmetryRemark

/-! ### 7. Non-vacuity benchmark witnesses over `ℚ` -/

section Witnesses

private lemma isStrictlyNonzero_finOne (c : ℚ) (hc : c ≠ 0) :
    IsStrictlyNonzero (![c] : Fin 1 → ℚ) :=
  isStrictlyNonzero_of_forall_ne_zero fun i ↦ by fin_cases i; simpa using hc

private lemma witnessPairTwo_spec :
    let u : Fin 2 → ℚ := ![1, 1]
    let v : Fin 2 → ℚ := ![1, -1]
    IsStrictlyNonzero u ∧ IsStrictlyNonzero v ∧ u ⬝ᵥ v = 0 :=
  ⟨isStrictlyNonzero_of_forall_ne_zero (fun j ↦ by fin_cases j <;> norm_num),
    isStrictlyNonzero_of_forall_ne_zero (fun j ↦ by fin_cases j <;> norm_num),
    by simp [dotProduct, Fin.sum_univ_two]⟩

/-- Concrete `ℚ` group-invertible double-star witness (`Fin 1`, `Fin 1`, `a = b = 1`, all-ones
vectors): strictly nonzero vectors, nonzero dot products, `IsGroupInvertible`, and Cline's
formula. -/
theorem doubleStar_group_witness :
    let x : Fin 1 → ℚ := ![1]; let y : Fin 1 → ℚ := ![1]
    let z : Fin 1 → ℚ := ![1]; let w : Fin 1 → ℚ := ![1]
    let M := doubleStarMatrix (1 : ℚ) 1 x y z w
    (1 : ℚ) ≠ 0 ∧ IsStrictlyNonzero x ∧ IsStrictlyNonzero y ∧
      IsStrictlyNonzero z ∧ IsStrictlyNonzero w ∧
      x ⬝ᵥ y ≠ 0 ∧ z ⬝ᵥ w ≠ 0 ∧ IsGroupInvertible M ∧
      drazinInverse M =
        doubleStarFactorL (1 : ℚ) 1 y w *
          (doubleStarFactorR x z * doubleStarFactorL (1 : ℚ) 1 y w)⁻¹ ^ 2 *
          doubleStarFactorR x z := by
  intro x y z w M
  have h1vec : IsStrictlyNonzero (![1] : Fin 1 → ℚ) := isStrictlyNonzero_finOne 1 one_ne_zero
  have hxy : x ⬝ᵥ y ≠ 0 := by simp [x, y, dotProduct]
  have hzw : z ⬝ᵥ w ≠ 0 := by simp [z, w, dotProduct]
  exact ⟨one_ne_zero, h1vec, h1vec, h1vec, h1vec, hxy, hzw,
    (isGroupInvertible_doubleStarMatrix_iff 1 1 h1vec.ne_zero h1vec.ne_zero h1vec.ne_zero
      h1vec.ne_zero).mpr ⟨hxy, hzw⟩,
    drazinInverse_doubleStarMatrix_of_dotProduct_ne_zero hxy hzw⟩

/-- Concrete `ℚ` index-`2` double-star witness (`Fin 2`, `Fin 2`, `x = ![1, 1]`, `y = ![1, -1]`,
`z = ![1, 1]`, `w = ![1, -1]`): strictly nonzero parameters with `x ⬝ᵥ y = 0` and `z ⬝ᵥ w = 0`,
satisfying `drazinIndex M = 2`, `minpoly ℚ M = X ^ 2 * (X ^ 2 - C 1)`, and
`drazinInverse M = doubleStarThm21Inv 1 1 x y z w`. -/
theorem doubleStar_drazin_index_two_witness :
    let x : Fin 2 → ℚ := ![1, 1]; let y : Fin 2 → ℚ := ![1, -1]
    let z : Fin 2 → ℚ := ![1, 1]; let w : Fin 2 → ℚ := ![1, -1]
    let M := doubleStarMatrix (1 : ℚ) 1 x y z w
    (1 : ℚ) ≠ 0 ∧ IsStrictlyNonzero x ∧ IsStrictlyNonzero y ∧
      IsStrictlyNonzero z ∧ IsStrictlyNonzero w ∧ x ⬝ᵥ y = 0 ∧ z ⬝ᵥ w = 0 ∧
      drazinIndex M = 2 ∧ minpoly ℚ M = X ^ 2 * (X ^ 2 - C 1) ∧
      drazinInverse M = doubleStarThm21Inv 1 1 x y z w := by
  intro x y z w M
  obtain ⟨hx, hy, hxy⟩ := witnessPairTwo_spec
  obtain ⟨hz, hw, hzw⟩ := witnessPairTwo_spec
  obtain ⟨hind, hmin, hdinv⟩ := doubleStarMatrix_drazin_of_dotProduct_eq_zero
    one_ne_zero one_ne_zero hy.ne_zero hz.ne_zero hxy hzw
  rw [mul_one] at hmin
  exact ⟨one_ne_zero, hx, hy, hz, hw, hxy, hzw, hind, hmin, hdinv⟩

/-- Concrete `ℚ` index-`3` double-star witness (`Fin 1`, `Fin 2`, `x = ![1]`, `y = ![1]`,
`z = ![1, 1]`, `w = ![1, -1]`): strictly nonzero parameters with `x ⬝ᵥ y = 1`, `z ⬝ᵥ w = 0`,
and `x ⬝ᵥ y + 1 = 2`, satisfying `drazinIndex M = 3`, `minpoly ℚ M = X ^ 3 * (X ^ 2 - C 2)`, and
`drazinInverse M = doubleStarThm22Inv 1 1 x y z w`. -/
theorem doubleStar_drazin_index_three_witness :
    let x : Fin 1 → ℚ := ![1]; let y : Fin 1 → ℚ := ![1]
    let z : Fin 2 → ℚ := ![1, 1]; let w : Fin 2 → ℚ := ![1, -1]
    let M := doubleStarMatrix (1 : ℚ) 1 x y z w
    (1 : ℚ) ≠ 0 ∧ IsStrictlyNonzero x ∧ IsStrictlyNonzero y ∧
      IsStrictlyNonzero z ∧ IsStrictlyNonzero w ∧
      x ⬝ᵥ y ≠ 0 ∧ z ⬝ᵥ w = 0 ∧ x ⬝ᵥ y + 1 * 1 ≠ 0 ∧
      drazinIndex M = 3 ∧ minpoly ℚ M = X ^ 3 * (X ^ 2 - C 2) ∧
      drazinInverse M = doubleStarThm22Inv 1 1 x y z w := by
  intro x y z w M
  have h1vec : IsStrictlyNonzero (![1] : Fin 1 → ℚ) := isStrictlyNonzero_finOne 1 one_ne_zero
  obtain ⟨hz, hw, hzw⟩ := witnessPairTwo_spec
  have hxy_val : x ⬝ᵥ y = 1 := by simp [x, y, dotProduct]
  have hxy : x ⬝ᵥ y ≠ 0 := by rw [hxy_val]; norm_num
  have hζ : x ⬝ᵥ y + 1 * 1 ≠ 0 := by rw [hxy_val]; norm_num
  obtain ⟨hind, hmin, hdinv⟩ :=
    doubleStarMatrix_drazin_of_dotProduct_ne_zero_of_add_ne_zero
      hz.ne_zero hw.ne_zero hxy hzw hζ
  rw [hxy_val, show (1 + 1 * 1 : ℚ) = 2 by norm_num] at hmin
  exact ⟨one_ne_zero, h1vec, h1vec, hz, hw, hxy, hzw, hζ, hind, hmin, hdinv⟩

/-- Concrete `ℚ` index-`5` nilpotent double-star witness (`Fin 1`, `Fin 2`, `x = ![1]`, `y = ![-1]`,
`z = ![1, 1]`, `w = ![1, -1]`): strictly nonzero parameters with `x ⬝ᵥ y = -1` and `z ⬝ᵥ w = 0`,
satisfying `drazinIndex M = 5`, `minpoly ℚ M = X ^ 5`, and `drazinInverse M = 0`. -/
theorem doubleStar_drazin_index_five_witness :
    let x : Fin 1 → ℚ := ![1]; let y : Fin 1 → ℚ := ![-1]
    let z : Fin 2 → ℚ := ![1, 1]; let w : Fin 2 → ℚ := ![1, -1]
    let M := doubleStarMatrix (1 : ℚ) 1 x y z w
    (1 : ℚ) ≠ 0 ∧ IsStrictlyNonzero x ∧ IsStrictlyNonzero y ∧
      IsStrictlyNonzero z ∧ IsStrictlyNonzero w ∧
      x ⬝ᵥ y = -(1 * 1) ∧ z ⬝ᵥ w = 0 ∧
      drazinIndex M = 5 ∧ minpoly ℚ M = X ^ 5 ∧ drazinInverse M = 0 := by
  intro x y z w M
  have hx : IsStrictlyNonzero x := isStrictlyNonzero_finOne 1 one_ne_zero
  have hy : IsStrictlyNonzero y := isStrictlyNonzero_finOne (-1) (by norm_num)
  obtain ⟨hz, hw, hzw⟩ := witnessPairTwo_spec
  have hxy : x ⬝ᵥ y = -(1 * 1) := by simp [x, y, dotProduct]
  obtain ⟨hind, hmin, hdinv⟩ := doubleStarMatrix_drazin_of_dotProduct_eq_neg_mul
    one_ne_zero one_ne_zero hz.ne_zero hw.ne_zero hxy hzw
  exact ⟨one_ne_zero, hx, hy, hz, hw, hxy, hzw, hind, hmin, hdinv⟩

end Witnesses

end Papers.arxiv_2510_23529
