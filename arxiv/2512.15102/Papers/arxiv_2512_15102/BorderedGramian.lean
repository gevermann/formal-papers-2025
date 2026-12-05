module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank de Hoog, Markus Hegland,
   "Determinant-Based Error Bounds for CUR Matrix Approximation: Oversampling and Volume
   Sampling", arXiv:2512.15102, https://arxiv.org/abs/2512.15102. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2512_15102.Defs

/-!
# Determinant Identities for Bordered Gramians

This module formalizes Section 2.1 of `arXiv:2512.15102`, deriving explicit determinant identities
for Gramian matrices when augmenting a base submatrix `A ∈ ℝ^{r × k}` with a column `b`, a row
`cᵀ`, or both a row `cᵀ` and a column `[b; d]`.

## Main declarations

* `Papers.«arxiv-2512.15102».addCol`
* `Papers.«arxiv-2512.15102».addRow`
* `Papers.«arxiv-2512.15102».addRowCol`
* `Papers.«arxiv-2512.15102».gramDet_addCol`
* `Papers.«arxiv-2512.15102».gramDet_addCol_any`
* `Papers.«arxiv-2512.15102».gramDet_addRow`
* `Papers.«arxiv-2512.15102».gramDet_addRowCol`
* `Papers.«arxiv-2512.15102».gramDet_submatrix_succAbove`

## Source correspondence

* Extended bordered matrices (`section2.tex`, `eq:XY`, `arXiv:2512.15102`):
  `addCol`, `addRow`, `addRowCol`.
* Adding a column (`section2.tex`, `prop:add-col`, `eq:add-col`, `arXiv:2512.15102`):
  `gramDet_addCol`, `gramDet_addCol_any`.
* Adding a row (`section2.tex`, `prop:add-row`, `eq:add-row`, `arXiv:2512.15102`):
  `gramDet_addRow`.
* Adding both a row and a column (`section2.tex`, `prop:add-both`, `eq:add-both`,
  `arXiv:2512.15102`): `gramDet_addRowCol`, `gramDet_submatrix_succAbove`.
-/

namespace Papers.arxiv_2512_15102

open scoped Matrix Papers.arxiv_2512_15102

public section

section BorderedConstructors

/-- Column-augmented matrix `Y = [A, b] ∈ ℝ^{r × (k + 1)}` formed by appending column `b` to `A`. -/
def addCol {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ) (b : Fin r → ℝ) :
    Matrix (Fin r) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (b i) (A i) j

/-- Row-augmented matrix `Z = [A; cᵀ] ∈ ℝ^{(r + 1) × k}` formed by appending row `cᵀ` to `A`. -/
def addRow {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ) (c : Fin k → ℝ) :
    Matrix (Fin (r + 1)) (Fin k) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (c j) (fun i' ↦ A i' j) i

/-- Doubly bordered matrix `X = [A, b; cᵀ, d] ∈ ℝ^{(r + 1) × (k + 1)}` formed by appending column
`b`, row `cᵀ`, and corner scalar `d` to `A`. -/
def addRowCol {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ) (b : Fin r → ℝ) (c : Fin k → ℝ) (d : ℝ) :
    Matrix (Fin (r + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases d c j) (fun i' ↦ Fin.lastCases (b i') (A i') j) i

@[simp]
theorem addCol_castSucc {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ) (b : Fin r → ℝ)
    (i : Fin r) (j : Fin k) :
    addCol A b i (Fin.castSucc j) = A i j := by
  simp [addCol]

@[simp]
theorem addCol_last {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ) (b : Fin r → ℝ) (i : Fin r) :
    addCol A b i (Fin.last k) = b i := by
  simp [addCol]

@[simp]
theorem addRow_castSucc {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ) (c : Fin k → ℝ)
    (i : Fin r) (j : Fin k) :
    addRow A c (Fin.castSucc i) j = A i j := by
  simp [addRow]

@[simp]
theorem addRow_last {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ) (c : Fin k → ℝ) (j : Fin k) :
    addRow A c (Fin.last r) j = c j := by
  simp [addRow]

@[simp]
theorem addRowCol_castSucc_castSucc {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ)
    (b : Fin r → ℝ) (c : Fin k → ℝ) (d : ℝ) (i : Fin r) (j : Fin k) :
    addRowCol A b c d (Fin.castSucc i) (Fin.castSucc j) = A i j := by
  simp [addRowCol]

@[simp]
theorem addRowCol_castSucc_last {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ)
    (b : Fin r → ℝ) (c : Fin k → ℝ) (d : ℝ) (i : Fin r) :
    addRowCol A b c d (Fin.castSucc i) (Fin.last k) = b i := by
  simp [addRowCol]

@[simp]
theorem addRowCol_last_castSucc {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ)
    (b : Fin r → ℝ) (c : Fin k → ℝ) (d : ℝ) (j : Fin k) :
    addRowCol A b c d (Fin.last r) (Fin.castSucc j) = c j := by
  simp [addRowCol]

@[simp]
theorem addRowCol_last_last {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ)
    (b : Fin r → ℝ) (c : Fin k → ℝ) (d : ℝ) :
    addRowCol A b c d (Fin.last r) (Fin.last k) = d := by
  simp [addRowCol]

/-- Canonical splitting equivalence `Fin k ⊕ Unit ≃ Fin (k + 1)` sending `Sum.inl j` to
`Fin.castSucc j` and `Sum.inr ()` to `Fin.last k`. -/
def finSuccEquivUnit (k : ℕ) : Fin k ⊕ Unit ≃ Fin (k + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last k)
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv := by
    rintro (j | ⟨⟩) <;> simp
  right_inv j := by
    refine Fin.lastCases ?_ ?_ j <;> simp

end BorderedConstructors

section BorderedIdentities

/-- Matrix determinant lemma (rank-one update): for any nonsingular `k × k` matrix `B` and vectors
`u, v : Fin k → ℝ`, `det (B + u vᵀ) = det B * (1 + vᵀ B⁻¹ u)`. -/
theorem det_add_vecMulVec {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} (hB : IsUnit B.det)
    (u v : Fin k → ℝ) :
    (B + Matrix.vecMulVec u v).det = B.det * (1 + v ⬝ᵥ (B⁻¹ *ᵥ u)) := by
  let _ : Invertible B.det := hB.invertible
  let _ : Invertible B := Matrix.invertibleOfDetInvertible B
  let _ : Invertible (1 : Matrix Unit Unit ℝ) := invertibleOne
  let colU : Matrix (Fin k) Unit ℝ := Matrix.of fun i _ ↦ -u i
  let rowV : Matrix Unit (Fin k) ℝ := Matrix.of fun _ j ↦ v j
  let M : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ := Matrix.fromBlocks B colU rowV 1
  have h1 : M.det = B.det * (1 + v ⬝ᵥ (B⁻¹ *ᵥ u)) := by
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    congr 1
    rw [Matrix.det_unique, Matrix.mul_assoc]
    simp only [colU, rowV, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_neg, Finset.sum_neg_distrib]
    ring
  have h2 : M.det = (B + Matrix.vecMulVec u v).det := by
    rw [Matrix.det_fromBlocks₂₂, invOf_one, Matrix.det_one, one_mul]
    congr 1
    ext i j
    simp [colU, rowV, Matrix.vecMulVec_apply, Matrix.mul_apply]
  exact h2.symm.trans h1

private lemma dotProduct_mulVec_transpose_eq {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (Q : Matrix m₁ m₂ ℝ) (x : m₁ → ℝ) (y : m₂ → ℝ) :
    x ⬝ᵥ (Q *ᵥ y) = (Qᵀ *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Adding a column** (`prop:add-col`): for `A : Matrix (Fin r) (Fin k) ℝ` of full column rank and
`b : Fin r → ℝ`, the Gram determinant of `Y = [A, b]` factors as
`det (Yᵀ * Y) = det (Aᵀ * A) * ‖(1 - A * A⁺) *ᵥ b‖ ^ 2`. -/
theorem gramDet_addCol {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ) (b : Fin r → ℝ)
    (hA : Function.Injective A.mulVecLin) :
    gramDet (addCol A b) =
      gramDet A * ‖WithLp.toLp 2 ((1 - A * pseudoInverse A) *ᵥ b)‖ ^ 2 := by
  have hdet : IsUnit (Aᵀ * A).det :=
    isUnit_iff_ne_zero.mpr (det_transpose_mul_self_pos_of_injective hA).ne'
  let _ : Invertible (Aᵀ * A).det := hdet.invertible
  let _ : Invertible (Aᵀ * A) := Matrix.invertibleOfDetInvertible (Aᵀ * A)
  let colAtb : Matrix (Fin k) Unit ℝ := Matrix.of fun j _ ↦ (Aᵀ *ᵥ b) j
  let rowAtb : Matrix Unit (Fin k) ℝ := Matrix.of fun _ j ↦ (Aᵀ *ᵥ b) j
  have hreindex : gramDet (addCol A b) =
      (((addCol A b)ᵀ * addCol A b).submatrix (finSuccEquivUnit k) (finSuccEquivUnit k)).det := by
    rw [gramDet_def]
    exact (Matrix.det_reindex_self (finSuccEquivUnit k).symm ((addCol A b)ᵀ * addCol A b)).symm
  have hblocks : ((addCol A b)ᵀ * addCol A b).submatrix (finSuccEquivUnit k) (finSuccEquivUnit k) =
      Matrix.fromBlocks (Aᵀ * A) colAtb rowAtb (Matrix.of fun _ _ : Unit ↦ b ⬝ᵥ b) := by
    ext x y
    rcases x with j₁ | ⟨⟩ <;> rcases y with j₂ | ⟨⟩
    · simp [finSuccEquivUnit, Matrix.mul_apply]
    · simp [colAtb, finSuccEquivUnit, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    · simp [rowAtb, finSuccEquivUnit, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
    · simp [finSuccEquivUnit, Matrix.mul_apply, dotProduct]
  rw [hreindex, hblocks, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, gramDet_def]
  congr 1
  rw [Matrix.det_unique]
  set P := 1 - A * pseudoInverse A
  have hP_norm : ‖WithLp.toLp 2 (P *ᵥ b)‖ ^ 2 = b ⬝ᵥ b - b ⬝ᵥ ((A * pseudoInverse A) *ᵥ b) := by
    rw [euclidean_norm_sq_eq_dotProduct]
    calc
      (P *ᵥ b) ⬝ᵥ (P *ᵥ b) = b ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ b)) := by
        simpa only [dotProduct_comm] using dotProduct_mulVec_transpose_eq P (P *ᵥ b) b
      _ = b ⬝ᵥ ((P * P) *ᵥ b) := by
        rw [transpose_one_sub_mul_pseudoInverse, Matrix.mulVec_mulVec]
      _ = b ⬝ᵥ (P *ᵥ b) := by
        rw [one_sub_mul_pseudoInverse_mul_self]
      _ = b ⬝ᵥ b - b ⬝ᵥ ((A * pseudoInverse A) *ᵥ b) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  have hproj : b ⬝ᵥ ((A * pseudoInverse A) *ᵥ b) =
      (Aᵀ *ᵥ b) ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b)) := by
    rw [mul_pseudoInverse_eq_of_injective hA, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose_eq]
  rw [hP_norm, hproj, Matrix.mul_assoc]
  simp only [colAtb, rowAtb, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply,
    dotProduct, Matrix.mulVec]

/-- Unconditional column-addition Gram identity:
`det ([A, b]ᵀ [A, b]) = det (Aᵀ A) * ‖(I - A A⁺) b‖²` holds for every real matrix
`A : Matrix (Fin r) (Fin k) ℝ`, whether full-rank or rank-deficient. -/
theorem gramDet_addCol_any {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ) (b : Fin r → ℝ) :
    gramDet (addCol A b) =
      gramDet A * ‖WithLp.toLp 2 ((1 - A * pseudoInverse A) *ᵥ b)‖ ^ 2 := by
  by_cases hA : Function.Injective A.mulVecLin
  · exact gramDet_addCol A b hA
  · obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp hA
    have hw_ne : u - v ≠ 0 := sub_ne_zero.mpr hne
    have hAw : A *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]
      exact huv
    have hA_det0 : gramDet A = 0 := by
      rw [gramDet_def]
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨u - v, hw_ne, ?_⟩
      rw [← Matrix.mulVec_mulVec, hAw, Matrix.mulVec_zero]
    let w' : Fin (k + 1) → ℝ := Fin.lastCases 0 (u - v)
    have hw'_ne : w' ≠ 0 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hw_ne
      intro h0
      exact hj (by simpa [w'] using congrFun h0 (Fin.castSucc j))
    have hYw : addCol A b *ᵥ w' = 0 := by
      ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp only [addCol_castSucc, addCol_last, w', Fin.lastCases_castSucc, Fin.lastCases_last,
        mul_zero, add_zero, Pi.zero_apply]
      exact congrFun hAw i
    have hY_det0 : gramDet (addCol A b) = 0 := by
      rw [gramDet_def]
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨w', hw'_ne, ?_⟩
      rw [← Matrix.mulVec_mulVec, hYw, Matrix.mulVec_zero]
    rw [hY_det0, hA_det0, zero_mul]

/-- Gram matrix of `addRow A c` equals the rank-one update `Aᵀ * A + c cᵀ`. -/
theorem transpose_addRow_mul_self {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ) (c : Fin k → ℝ) :
    (addRow A c)ᵀ * addRow A c = Aᵀ * A + Matrix.vecMulVec c c := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply]

/-- Adding a rank-one symmetric term `c cᵀ` never decreases the Gram determinant:
`det (Aᵀ * A) ≤ det (Aᵀ * A + c cᵀ)`. -/
theorem gramDet_le_det_add_vecMulVec {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ) (c : Fin k → ℝ) :
    gramDet A ≤ (Aᵀ * A + Matrix.vecMulVec c c).det := by
  rw [← transpose_addRow_mul_self A c, ← gramDet_def (addRow A c)]
  have hsub : (addRow A c).submatrix Fin.castSucc id = A := by
    ext i j
    simp
  conv_lhs => rw [← hsub]
  rcases k with _ | k'
  · rw [gramDet_eq_sum_row_minors_sq (addRow A c),
      gramDet_eq_sum_row_minors_sq ((addRow A c).submatrix Fin.castSucc id)]
    simp [Finset.powersetCard_zero]
  · have hinc := gramDet_increment_first_rows (addRow A c)
    let S := ((Finset.univ : Finset (Fin (r + 1))).powersetCard (k' + 1)).attach.filter
      (fun H ↦ ¬H.1 ⊆ Finset.univ.map Fin.castSuccEmb)
    have hnonneg : 0 ≤ ∑ H ∈ S,
        ((addRow A c).submatrix
          (H.1.orderEmbOfFin (Finset.mem_powersetCard.mp H.2).2) id).det ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith

/-- **Adding a row** (`prop:add-row`): for `A : Matrix (Fin r) (Fin k) ℝ` of full column rank and
`c : Fin k → ℝ`, the Gram determinant of `Z = [A; cᵀ]` satisfies
`det (Zᵀ * Z) = det (Aᵀ * A + c cᵀ) = det (Aᵀ * A) * (1 + cᵀ (Aᵀ * A)⁻¹ c)`. -/
theorem gramDet_addRow {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ) (c : Fin k → ℝ)
    (hA : Function.Injective A.mulVecLin) :
    gramDet (addRow A c) = (Aᵀ * A + Matrix.vecMulVec c c).det ∧
      (Aᵀ * A + Matrix.vecMulVec c c).det =
        gramDet A * (1 + c ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ c)) := by
  have hdet : IsUnit (Aᵀ * A).det :=
    isUnit_iff_ne_zero.mpr (det_transpose_mul_self_pos_of_injective hA).ne'
  refine ⟨?_, ?_⟩
  · rw [gramDet_def, transpose_addRow_mul_self]
  · rw [gramDet_def]
    exact det_add_vecMulVec hdet c c

/-- **Adding both a row and a column** (`prop:add-both`): for `A : Matrix (Fin r) (Fin k) ℝ` of full
column rank, `b : Fin r → ℝ`, `c : Fin k → ℝ`, and `d : ℝ`, setting
`u = (1 - A * A⁺) *ᵥ b` and `γ = d - c ⬝ᵥ (A⁺ *ᵥ b)`, the Gram determinant of
`X = [A, b; cᵀ, d]` decomposes as
`det (Xᵀ * X) = det (Aᵀ * A + c cᵀ) * ‖u‖ ^ 2 + det (Aᵀ * A) * γ ^ 2`. -/
theorem gramDet_addRowCol {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ)
    (b : Fin r → ℝ) (c : Fin k → ℝ) (d : ℝ)
    (hA : Function.Injective A.mulVecLin) :
    let u := (1 - A * pseudoInverse A) *ᵥ b
    let γ := d - c ⬝ᵥ (pseudoInverse A *ᵥ b)
    gramDet (addRowCol A b c d) =
      (Aᵀ * A + Matrix.vecMulVec c c).det * ‖WithLp.toLp 2 u‖ ^ 2 + gramDet A * γ ^ 2 := by
  intro u γ
  set w := pseudoInverse A *ᵥ b
  let W := addRowCol A u c γ
  let R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := addRowCol 1 w 0 1
  have hfactor : addRowCol A b c d = W * R := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [addRowCol_last_last, W, R, addRowCol_last_castSucc, addRowCol_castSucc_last]
      change d = (∑ x : Fin k, c x * w x) + γ * 1
      simp only [γ, dotProduct]
      ring
    · simp [W, R, Matrix.one_apply]
    · simp only [W, R, addRowCol_castSucc_last, addRowCol_castSucc_castSucc, addRowCol_last_last]
      have hbu : (∑ x : Fin k, A i' x * w x) + u i' * 1 = b i' := by
        have hv : A *ᵥ w + u = b := by
          simp only [w, u, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
          abel
        simpa [Matrix.mulVec, dotProduct] using congrFun hv i'
      exact hbu.symm
    · simp [W, R, Matrix.one_apply]
  have hR_det : R.det = 1 := by
    have hre : R.det = (R.submatrix (finSuccEquivUnit k) (finSuccEquivUnit k)).det :=
      (Matrix.det_reindex_self (finSuccEquivUnit k).symm R).symm
    let colW : Matrix (Fin k) Unit ℝ := Matrix.of fun i _ ↦ w i
    have hblk : R.submatrix (finSuccEquivUnit k) (finSuccEquivUnit k) =
        Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) colW 0
          (1 : Matrix Unit Unit ℝ) := by
      ext x y
      rcases x with j₁ | ⟨⟩ <;> rcases y with j₂ | ⟨⟩ <;>
        simp [R, colW, finSuccEquivUnit]
    rw [hre, hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hX_eq_W : gramDet (addRowCol A b c d) = gramDet W := by
    rw [hfactor, gramDet_def, gramDet_def, Matrix.transpose_mul, ← Matrix.mul_assoc,
      Matrix.det_mul, Matrix.mul_assoc, Matrix.det_mul, Matrix.det_transpose, hR_det, one_mul,
      mul_one]
  rw [hX_eq_W]
  have hAt_u : Aᵀ *ᵥ u = 0 := by
    change Aᵀ *ᵥ ((1 - A * pseudoInverse A) *ᵥ b) = 0
    rw [Matrix.mulVec_mulVec, transpose_mul_one_sub_mul_pseudoInverse, Matrix.zero_mulVec]
  set B := Aᵀ * A + Matrix.vecMulVec c c
  have hB_pos : 0 < B.det := by
    have hposA : 0 < gramDet A := by
      rw [gramDet_def]
      exact det_transpose_mul_self_pos_of_injective hA
    exact lt_of_lt_of_le hposA (gramDet_le_det_add_vecMulVec A c)
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_pos.ne'
  let _ : Invertible B.det := hB_unit.invertible
  let _ : Invertible B := Matrix.invertibleOfDetInvertible B
  have hW_re : gramDet W =
      ((Wᵀ * W).submatrix (finSuccEquivUnit k) (finSuccEquivUnit k)).det := by
    rw [gramDet_def]
    exact (Matrix.det_reindex_self (finSuccEquivUnit k).symm (Wᵀ * W)).symm
  let colGc : Matrix (Fin k) Unit ℝ := Matrix.of fun j _ ↦ γ * c j
  let rowGc : Matrix Unit (Fin k) ℝ := Matrix.of fun _ j ↦ γ * c j
  have hW_blk : (Wᵀ * W).submatrix (finSuccEquivUnit k) (finSuccEquivUnit k) =
      Matrix.fromBlocks B colGc rowGc (Matrix.of fun _ _ : Unit ↦ u ⬝ᵥ u + γ ^ 2) := by
    ext x y
    rcases x with j₁ | ⟨⟩ <;> rcases y with j₂ | ⟨⟩
    · simp [W, B, finSuccEquivUnit, Matrix.mul_apply, Fin.sum_univ_castSucc,
        Matrix.vecMulVec_apply]
    · simp only [W, colGc, finSuccEquivUnit, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
        Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_castSucc,
        addRowCol_castSucc_castSucc, addRowCol_castSucc_last, addRowCol_last_castSucc,
        addRowCol_last_last, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
      have h0 : ∑ x : Fin r, A x j₁ * u x = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hAt_u j₁
      linarith
    · simp only [W, rowGc, finSuccEquivUnit, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
        Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_castSucc,
        addRowCol_castSucc_castSucc, addRowCol_castSucc_last, addRowCol_last_castSucc,
        addRowCol_last_last, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
      have h0 : ∑ x : Fin r, u x * A x j₂ = 0 := by
        simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hAt_u j₂
      linarith
    · simp [W, finSuccEquivUnit, Matrix.mul_apply, Fin.sum_univ_castSucc, dotProduct, sq]
  rw [hW_re, hW_blk, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    Matrix.det_unique (Matrix.of (fun _ _ : Unit ↦ u ⬝ᵥ u + γ ^ 2) - rowGc * B⁻¹ * colGc)]
  have hB_minus : B.det * (1 - c ⬝ᵥ (B⁻¹ *ᵥ c)) = gramDet A := by
    have hupd := det_add_vecMulVec hB_unit (-c) c
    have hB_sub : B + Matrix.vecMulVec (-c) c = Aᵀ * A := by
      ext j₁ j₂
      simp [B, Matrix.vecMulVec_apply]
    rw [hB_sub, Matrix.mulVec_neg, dotProduct_neg, ← sub_eq_add_neg, ← gramDet_def] at hupd
    exact hupd.symm
  have hquad : (Matrix.of (fun _ _ : Unit ↦ u ⬝ᵥ u + γ ^ 2) -
      rowGc * B⁻¹ * colGc) default default =
      ‖WithLp.toLp 2 u‖ ^ 2 + γ ^ 2 * (1 - c ⬝ᵥ (B⁻¹ *ᵥ c)) := by
    rw [euclidean_norm_sq_eq_dotProduct, Matrix.mul_assoc rowGc B⁻¹ colGc]
    simp only [colGc, rowGc, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hfactor_sum : (∑ x : Fin k, ∑ x_1 : Fin k, γ * c x * (B⁻¹ x x_1 * (γ * c x_1))) =
        γ ^ 2 * ∑ x : Fin k, ∑ x_1 : Fin k, c x * (B⁻¹ x x_1 * c x_1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x_1 _ ↦ by ring
    linarith
  rw [hquad]
  calc
    B.det * (‖WithLp.toLp 2 u‖ ^ 2 + γ ^ 2 * (1 - c ⬝ᵥ (B⁻¹ *ᵥ c)))
      = B.det * ‖WithLp.toLp 2 u‖ ^ 2 + γ ^ 2 * (B.det * (1 - c ⬝ᵥ (B⁻¹ *ᵥ c))) := by ring
    _ = B.det * ‖WithLp.toLp 2 u‖ ^ 2 + gramDet A * γ ^ 2 := by
      rw [hB_minus]
      ring

private lemma injective_lastCases_succAbove {n : ℕ} (i₀ : Fin (n + 1)) :
    Function.Injective (Fin.lastCases i₀ i₀.succAbove : Fin (n + 1) → Fin (n + 1)) := by
  intro a b
  refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b <;> intro hab
  · rfl
  · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
    exact False.elim (i₀.succAbove_ne b' hab.symm)
  · simp only [Fin.lastCases_castSucc, Fin.lastCases_last] at hab
    exact False.elim (i₀.succAbove_ne a' hab)
  · simp only [Fin.lastCases_castSucc] at hab
    exact congrArg Fin.castSucc (Fin.succAbove_right_injective hab)

/-- Equivalence `Fin (n + 1) ≃ Fin (n + 1)` placing `Fin.castSucc j` at `i₀.succAbove j` and
`Fin.last n` at `i₀`. -/
noncomputable def succAboveLastEquiv {n : ℕ} (i₀ : Fin (n + 1)) : Fin (n + 1) ≃ Fin (n + 1) :=
  Equiv.ofBijective (Fin.lastCases i₀ i₀.succAbove)
    ((Finite.injective_iff_bijective).mp (injective_lastCases_succAbove i₀))

private lemma succAboveLastEquiv_castSucc {n : ℕ} (i₀ : Fin (n + 1)) (j : Fin n) :
    succAboveLastEquiv i₀ (Fin.castSucc j) = i₀.succAbove j := by
  simp [succAboveLastEquiv]

private lemma succAboveLastEquiv_last {n : ℕ} (i₀ : Fin (n + 1)) :
    succAboveLastEquiv i₀ (Fin.last n) = i₀ := by
  simp [succAboveLastEquiv]

/-- Bordered Gram determinant decomposition around an arbitrary deleted row `i₀` and column `j₀`
of `X : Matrix (Fin (r + 1)) (Fin (k + 1)) ℝ`. -/
theorem gramDet_submatrix_succAbove {r k : ℕ} (X : Matrix (Fin (r + 1)) (Fin (k + 1)) ℝ)
    (i₀ : Fin (r + 1)) (j₀ : Fin (k + 1))
    (hA : Function.Injective (X.submatrix i₀.succAbove j₀.succAbove).mulVecLin) :
    let A := X.submatrix i₀.succAbove j₀.succAbove
    let b : Fin r → ℝ := fun i ↦ X (i₀.succAbove i) j₀
    let c : Fin k → ℝ := fun j ↦ X i₀ (j₀.succAbove j)
    let d : ℝ := X i₀ j₀
    let u := (1 - A * pseudoInverse A) *ᵥ b
    let γ := d - c ⬝ᵥ (pseudoInverse A *ᵥ b)
    gramDet X =
      (Aᵀ * A + Matrix.vecMulVec c c).det * ‖WithLp.toLp 2 u‖ ^ 2 + gramDet A * γ ^ 2 := by
  intro A b c d u γ
  have hsub : X.submatrix (succAboveLastEquiv i₀) (succAboveLastEquiv j₀) =
      addRowCol A b c d := by
    ext i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
      simp [A, b, c, d, succAboveLastEquiv_castSucc, succAboveLastEquiv_last]
  have heq : gramDet X = gramDet (addRowCol A b c d) := by
    rw [← hsub]
    exact (gramDet_submatrix_equiv X (succAboveLastEquiv i₀) (succAboveLastEquiv j₀)).symm
  rw [heq]
  exact gramDet_addRowCol A b c d hA

end BorderedIdentities

end

end Papers.arxiv_2512_15102
