module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Zhang, Peng Ding, "A stronger
   Sylvester's criterion for positive semidefinite matrices", arXiv:2501.00894 (v1),
   https://arxiv.org/abs/2501.00894v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2501_00894.InnerSaturatedBase

import PaperLib.Analysis.TotalPositivity.PosDefCriterion
import PaperLib.LinearAlgebra.Determinant.Condensation
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Stronger Sylvester's Criterion for Positive Semidefinite Matrices

This module formalizes Lemmas 1–3 and the main theorem (Theorem 2) of Mingrui Zhang and Peng Ding,
*"A stronger Sylvester's criterion for positive semidefinite matrices"* (`arXiv:2501.00894v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_00894.detQuadBorderMatrix`, `Papers.arxiv_2501_00894.detQuadA`,
  `Papers.arxiv_2501_00894.detQuadB`, `Papers.arxiv_2501_00894.detQuadC`,
  `Papers.arxiv_2501_00894.det_updateCornerSymm_eq_quadratic`,
  `Papers.arxiv_2501_00894.det_eq_quadratic`, `Papers.arxiv_2501_00894.detQuad_discriminant`:
  quadratic expansion of `det X` in `X_{1, m}` and the Desnanot–Jacobi discriminant identity.
* `Papers.arxiv_2501_00894.posSemidef_of_consecutive_and_interior_posDef`,
  `Papers.arxiv_2501_00894.det_eq_zero_of_not_isUnit_interiorSubmatrix`,
  `Papers.arxiv_2501_00894.exists_pos_smul_detQuad_of_isInnerSaturatedIndexSet`,
  `Papers.arxiv_2501_00894.exists_pos_mul_det_of_isInnerSaturatedIndexSet`,
  `Papers.arxiv_2501_00894.tfae_posSemidef_innerSaturated`,
  `Papers.arxiv_2501_00894.posSemidef_iff_exists_innerSaturated_det_nonneg`,
  `Papers.arxiv_2501_00894.posSemidef_iff_forall_innerSaturated_det_nonneg`: sufficient PSD
  condition, singular-interior lemmas, and the stronger Sylvester criterion TFAE.

## Source correspondence

* `sylvester.tex` (`arXiv:2501.00894v1`):
  - Theorem 2 (, lines 232–240 & 825–844) -> `tfae_posSemidef_innerSaturated`,
    `posSemidef_iff_exists_innerSaturated_det_nonneg`,
    `posSemidef_iff_forall_innerSaturated_det_nonneg`
  - Lemma 1 (, lines 521–650) -> `detQuadBorderMatrix`, `detQuadA`,
    `detQuadB`, `detQuadC`, `det_updateCornerSymm_eq_quadratic`, `det_eq_quadratic`,
    `detQuad_discriminant`
  - Lemma 2 (, lines 654–681) ->
    `posSemidef_of_consecutive_and_interior_posDef`
  - Lemma 3 (, lines 683–822) ->
    `det_eq_zero_of_not_isUnit_interiorSubmatrix`,
    `exists_pos_smul_detQuad_of_isInnerSaturatedIndexSet`,
    `exists_pos_mul_det_of_isInnerSaturatedIndexSet`

## Formalization Notes

None.
-/

public section

open scoped Finset Matrix BigOperators

namespace Papers.arxiv_2501_00894

/-! ### 1. Quadratic determinant expansion in `X_{1, m}` and Desnanot–Jacobi discriminant -/

/-- The `(m - 1) × (m - 1)` matrix obtained from `X_{1:(m-1), 2:m}` by zeroing entry `(0, m - 2)`.
-/
def detQuadBorderMatrix {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val + 1 = m - 1 then 0 else X ⟨i.val, by omega⟩ ⟨j.val + 1, by omega⟩

/-- Definitional unfolding of `detQuadBorderMatrix`. -/
theorem detQuadBorderMatrix_def {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    detQuadBorderMatrix X = Matrix.of fun i j ↦
      if i.val = 0 ∧ j.val + 1 = m - 1 then 0 else X ⟨i.val, by omega⟩ ⟨j.val + 1, by omega⟩ := by
  rfl

/-- Entrywise evaluation of `detQuadBorderMatrix`. -/
@[simp, grind =]
theorem detQuadBorderMatrix_apply {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (i j : Fin (m - 1)) :
    detQuadBorderMatrix X i j =
      if i.val = 0 ∧ j.val + 1 = m - 1 then 0 else X ⟨i.val, by omega⟩ ⟨j.val + 1, by omega⟩ := by
  rfl

/-- Leading quadratic coefficient `a` of `det X` in `X_{1, m}`. -/
noncomputable def detQuadA {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  if m = 2 then -1 else -(interiorSubmatrix X).det

/-- Definitional unfolding of `detQuadA`. -/
theorem detQuadA_def {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    detQuadA X = if m = 2 then -1 else -(interiorSubmatrix X).det := by rfl

/-- Linear coefficient `b` of `det X` in `X_{1, m}`. -/
noncomputable def detQuadB {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  2 * (-1 : ℝ) ^ (m + 1) * (detQuadBorderMatrix X).det

/-- Definitional unfolding of `detQuadB`. -/
theorem detQuadB_def {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    detQuadB X = 2 * (-1 : ℝ) ^ (m + 1) * (detQuadBorderMatrix X).det := by rfl

/-- Constant term `c` of `det X` in `X_{1, m}`. -/
noncomputable def detQuadC {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (updateCornerSymm X 0).det

/-- Definitional unfolding of `detQuadC`. -/
theorem detQuadC_def {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    detQuadC X = (updateCornerSymm X 0).det := by rfl

private theorem detQuadA_eq_neg_det_interiorSubmatrix {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ)
    (hm : 2 ≤ m) : detQuadA X = -(interiorSubmatrix X).det := by
  rw [detQuadA_def]; split_ifs with h2 <;> [(subst h2; simp); rfl]

/-- When `2 ≤ m` and `interiorSubmatrix X` is PD, `detQuadA X < 0`. -/
theorem detQuadA_lt_zero_of_interiorSubmatrix_posDef {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    (hm : 2 ≤ m) (hA : (interiorSubmatrix X).PosDef) : detQuadA X < 0 := by
  rw [detQuadA_eq_neg_det_interiorSubmatrix X hm]; exact neg_lt_zero.mpr hA.det_pos

/-- `detQuadBorderMatrix` is invariant under symmetric corner updates. -/
@[simp]
theorem detQuadBorderMatrix_updateCornerSymm {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (k : ℝ) :
    detQuadBorderMatrix (updateCornerSymm X k) = detQuadBorderMatrix X := by
  ext i j; rw [detQuadBorderMatrix_apply, detQuadBorderMatrix_apply, updateCornerSymm_apply]
  split_ifs with h0 h1
  · rfl
  · exfalso; rcases h1 with ⟨hi, hj⟩ | ⟨_, hj⟩ <;> [exact h0 ⟨hi, by dsimp at hj ⊢; omega⟩; omega]
  · rfl

/-- `detQuadA` is invariant under symmetric corner updates. -/
@[simp]
theorem detQuadA_updateCornerSymm {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (k : ℝ) :
    detQuadA (updateCornerSymm X k) = detQuadA X := by simp [detQuadA_def]

/-- `detQuadB` is invariant under symmetric corner updates. -/
@[simp]
theorem detQuadB_updateCornerSymm {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (k : ℝ) :
    detQuadB (updateCornerSymm X k) = detQuadB X := by simp [detQuadB_def]

/-- `detQuadC` is invariant under symmetric corner updates. -/
@[simp]
theorem detQuadC_updateCornerSymm {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (k : ℝ) :
    detQuadC (updateCornerSymm X k) = detQuadC X := by simp [detQuadC_def]

private def genericBorderMatrix {R : Type*} [Zero R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = n then 0 else M ⟨i.val, by omega⟩ ⟨j.val + 1, by omega⟩

private def genericUpdateCorner {R : Type*} {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (t : R) : Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  Matrix.of fun i j ↦
    if (i.val = 0 ∧ j.val = n + 1) ∨ (i.val = n + 1 ∧ j.val = 0) then t else M i j

private theorem det_upperRight_genericUpdateCorner {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (t : R) :
    ((genericUpdateCorner M t).submatrix
      (Fin.last (n + 1)).succAbove (0 : Fin (n + 2)).succAbove).det =
      (genericBorderMatrix M).det + (-1 : R) ^ n * t * (Matrix.interiorCore M).det := by
  let U := (genericUpdateCorner M t).submatrix
    (Fin.last (n + 1)).succAbove (0 : Fin (n + 2)).succAbove
  let B := genericBorderMatrix M
  change U.det = B.det + (-1 : R) ^ n * t * (Matrix.interiorCore M).det
  have hsub_row : ∀ j : Fin (n + 1), U.submatrix Fin.succ j.succAbove =
      B.submatrix Fin.succ j.succAbove := fun j ↦ by
    ext r s; have := r.isLt
    dsimp only [U, B, Matrix.submatrix_apply, genericUpdateCorner, genericBorderMatrix,
      Matrix.of_apply]
    simp only [Fin.succAbove_last, Fin.zero_succAbove, Fin.val_castSucc, Fin.val_succ]
    rw [ite_eq_right_iff.mpr (fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega),
      ite_eq_right_iff.mpr (fun h ↦ by omega)]
    rfl
  have hcore : B.submatrix Fin.succ (Fin.last n).succAbove = Matrix.interiorCore M := by
    ext r s; dsimp only [B, genericBorderMatrix, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.interiorCore_apply]
    simp only [Fin.succAbove_last, Fin.val_castSucc, Fin.val_succ]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]; rfl
  rw [Matrix.det_succ_row_zero U, Matrix.det_succ_row_zero B]
  rw [← Finset.add_sum_erase Finset.univ
    (fun j : Fin (n + 1) ↦ (-1 : R) ^ j.val * U 0 j * (U.submatrix Fin.succ j.succAbove).det)
    (Finset.mem_univ (Fin.last n))]
  rw [← Finset.add_sum_erase Finset.univ
    (fun j : Fin (n + 1) ↦ (-1 : R) ^ j.val * B 0 j * (B.submatrix Fin.succ j.succAbove).det)
    (Finset.mem_univ (Fin.last n))]
  have herase : ∑ j ∈ Finset.univ.erase (Fin.last n),
      (-1 : R) ^ j.val * U 0 j * (U.submatrix Fin.succ j.succAbove).det =
      ∑ j ∈ Finset.univ.erase (Fin.last n),
      (-1 : R) ^ j.val * B 0 j * (B.submatrix Fin.succ j.succAbove).det := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_ne : j.val ≠ n := fun hv ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hv)
    have hU0 : U 0 j = B 0 j := by
      have := j.isLt
      dsimp only [U, B, Matrix.submatrix_apply, genericUpdateCorner, genericBorderMatrix,
        Matrix.of_apply]
      split_ifs with h1 h2 h3
      · exfalso; simp only [Fin.succAbove_last, Fin.castSucc_zero, Fin.val_zero,
          Fin.zero_succAbove, Fin.val_succ] at h1; rcases h1 with ⟨_, hc⟩ | ⟨hc, _⟩ <;> omega
      · exfalso; simp only [Fin.succAbove_last, Fin.castSucc_zero, Fin.val_zero,
          Fin.zero_succAbove, Fin.val_succ] at h1; rcases h1 with ⟨_, hc⟩ | ⟨hc, _⟩ <;> omega
      · exact False.elim (hj_ne h3.2)
      · rfl
    rw [hU0, hsub_row j]
  have hUlast : U 0 (Fin.last n) = t := by simp [U, genericUpdateCorner, Fin.succAbove_last]
  have hBlast : B 0 (Fin.last n) = 0 := by simp [B, genericBorderMatrix]
  rw [herase, hsub_row (Fin.last n), hcore, hUlast, hBlast, Fin.val_last]; ring

private theorem mul_det_genericUpdateCorner_sub_zero {R : Type*} [CommRing R] {n : ℕ}
    {M : Matrix (Fin (n + 2)) (Fin (n + 2)) R} (hM : M.IsSymm) (t : R) :
    (Matrix.interiorCore M).det * ((genericUpdateCorner M t).det - (genericUpdateCorner M 0).det) =
      (Matrix.interiorCore M).det *
        (-(Matrix.interiorCore M).det * t ^ 2 +
          2 * (-1 : R) ^ (n + 3) * (genericBorderMatrix M).det * t) := by
  have hsymm : ∀ s : R, (genericUpdateCorner M s).IsSymm := fun s ↦ by
    ext i j; dsimp only [Matrix.transpose_apply, genericUpdateCorner, Matrix.of_apply]
    split_ifs <;> [rfl; (exfalso; tauto); (exfalso; tauto); exact hM.apply i j]
  have hcore : ∀ s : R, Matrix.interiorCore (genericUpdateCorner M s) = Matrix.interiorCore M :=
    fun s ↦ by
      ext i j; have := i.isLt
      dsimp only [Matrix.interiorCore_apply, genericUpdateCorner, Matrix.of_apply]
      simp only [Fin.val_succ, Fin.val_castSucc]
      exact ite_eq_right_iff.mpr fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have h11 : ∀ s : R, (genericUpdateCorner M s).submatrix
      (Fin.last (n + 1)).succAbove (Fin.last (n + 1)).succAbove =
      M.submatrix (Fin.last (n + 1)).succAbove (Fin.last (n + 1)).succAbove := fun s ↦ by
    ext i j; have := i.isLt; have := j.isLt
    dsimp only [Matrix.submatrix_apply, genericUpdateCorner, Matrix.of_apply]
    simp only [Fin.succAbove_last, Fin.val_castSucc]
    exact ite_eq_right_iff.mpr fun h ↦ by rcases h with ⟨_, h1⟩ | ⟨h1, _⟩ <;> omega
  have h22 : ∀ s : R, (genericUpdateCorner M s).submatrix
      (0 : Fin (n + 2)).succAbove (0 : Fin (n + 2)).succAbove =
      M.submatrix (0 : Fin (n + 2)).succAbove (0 : Fin (n + 2)).succAbove := fun s ↦ by
    ext i j; dsimp only [Matrix.submatrix_apply, genericUpdateCorner, Matrix.of_apply]
    simp only [Fin.zero_succAbove, Fin.val_succ]
    exact ite_eq_right_iff.mpr fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> omega
  have htr : ∀ s : R, ((genericUpdateCorner M s).submatrix
      (0 : Fin (n + 2)).succAbove (Fin.last (n + 1)).succAbove).det =
      ((genericUpdateCorner M s).submatrix
        (Fin.last (n + 1)).succAbove (0 : Fin (n + 2)).succAbove).det := fun s ↦ by
    rw [← Matrix.det_transpose]; congr 1; ext i j; exact (hsymm s).apply _ _
  have hdj_t := Matrix.det_interiorCore_mul_det (genericUpdateCorner M t)
  have hdj_0 := Matrix.det_interiorCore_mul_det (genericUpdateCorner M 0)
  rw [hcore t, h11 t, h22 t, htr t, det_upperRight_genericUpdateCorner M t] at hdj_t
  rw [hcore 0, h11 0, h22 0, htr 0, det_upperRight_genericUpdateCorner M 0] at hdj_0
  have hsign2 : ((-1 : R) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; simp
  have hsign3 : (-1 : R) ^ (n + 3) = -((-1 : R) ^ n) := by rw [pow_add]; norm_num
  rw [mul_sub, hdj_t, hdj_0, hsign3]
  linear_combination -(t ^ 2 * (Matrix.interiorCore M).det ^ 2) * hsign2

/-- **Quadratic determinant formula under symmetric corner updates** (`2 ≤ m`, symmetric `X`). -/
theorem det_updateCornerSymm_eq_quadratic {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hm : 2 ≤ m)
    (hX : X.IsSymm) (t : ℝ) :
    (updateCornerSymm X t).det = detQuadA X * t ^ 2 + detQuadB X * t + detQuadC X := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) (Polynomial ℝ) :=
    X.map Polynomial.C + Matrix.diagonal fun _ ↦ Polynomial.X
  have hMsymm : M.IsSymm := by
    ext i j; simp only [M, Matrix.transpose_apply, Matrix.add_apply, Matrix.map_apply,
      hX.apply i j]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hcoreM : Matrix.interiorCore M =
      (interiorSubmatrix X).map Polynomial.C + Matrix.diagonal fun _ ↦ Polynomial.X := by
    ext i j; simp only [M, Matrix.interiorCore_apply, Matrix.add_apply, Matrix.map_apply,
      interiorSubmatrix_apply]
    have hcast_i : i.castSucc.succ = ⟨i.val + 1, by omega⟩ := rfl
    have hcast_j : j.castSucc.succ = ⟨j.val + 1, by omega⟩ := rfl
    rw [hcast_i, hcast_j]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨j.val + 1, by omega⟩ :=
        fun h ↦ hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      simp [hij, hne]
  have hd_ne : (Matrix.interiorCore M).det ≠ 0 := by
    rw [hcoreM, Matrix.det_add_diagonal_eq_sum_principalMinor]; intro hzero
    have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff n) hzero
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero,
      Finset.sum_eq_single (∅ : Finset (Fin n))] at hcoeff
    · simp only [Finset.compl_empty, Finset.prod_const, Finset.card_fin,
        Matrix.principalMinor_empty, mul_one, Polynomial.coeff_X_pow, ↓reduceIte] at hcoeff
      exact one_ne_zero hcoeff
    · intro s _ hs_ne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hs_ne
      have hcard_lt : #(sᶜ) < n := by
        have hsum := Finset.card_add_card_compl s; rw [Fintype.card_fin] at hsum
        have : 1 ≤ #s := Finset.one_le_card.mpr ⟨x, hx⟩; omega
      rw [Finset.prod_const, Matrix.principalMinor_map Polynomial.C (interiorSubmatrix X) s,
        mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hcard_lt.ne), mul_zero]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ ∅))
  have hid := mul_left_cancel₀ hd_ne (mul_det_genericUpdateCorner_sub_zero hMsymm (Polynomial.C t))
  let ev : Polynomial ℝ →+* ℝ := Polynomial.constantCoeff
  have hevM : M.map ev = X := by
    ext i j; by_cases hij : i = j <;> simp [M, ev, hij]
  have hev_upd : ∀ s : ℝ, (genericUpdateCorner M (Polynomial.C s)).map ev =
      updateCornerSymm X s := fun s ↦ by
    ext i j; rw [Matrix.map_apply, updateCornerSymm_apply]
    dsimp only [genericUpdateCorner, Matrix.of_apply]
    split_ifs with h1 h2
    · simp [ev]
    · exfalso; omega
    · exfalso; omega
    · exact congrFun (congrFun hevM i) j
  have hev_core : (Matrix.interiorCore M).map ev = interiorSubmatrix X := by
    ext i j; rw [Matrix.map_apply, interiorSubmatrix_apply]
    exact congrFun (congrFun hevM i.castSucc.succ) j.castSucc.succ
  have hev_border : (genericBorderMatrix M).map ev = detQuadBorderMatrix X := by
    ext i j; rw [Matrix.map_apply, detQuadBorderMatrix_apply]
    dsimp only [genericBorderMatrix, Matrix.of_apply]
    split_ifs with h1 h2
    · simp [ev]
    · exfalso; omega
    · exfalso; omega
    · exact congrFun (congrFun hevM ⟨i.val, by omega⟩) ⟨j.val + 1, by omega⟩
  have hev := congrArg ev hid
  simp only [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat, map_one] at hev
  rw [RingHom.map_det, RingHom.map_det, RingHom.map_det, RingHom.map_det] at hev
  have hev0 : (genericUpdateCorner M 0).map ev = updateCornerSymm X 0 := by simpa using hev_upd 0
  have hevt : ev (Polynomial.C t) = t := by simp [ev]
  simp only [RingHom.mapMatrix_apply, hev_upd, hev0, hev_core, hev_border, hevt] at hev
  rw [detQuadA_eq_neg_det_interiorSubmatrix X (by omega), detQuadB_def, detQuadC_def]; linarith

/-- **Quadratic determinant formula for `X.det`** (`2 ≤ m`, symmetric `X`). -/
theorem det_eq_quadratic {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hm : 2 ≤ m) (hX : X.IsSymm) :
    X.det =
      detQuadA X * (X ⟨0, by omega⟩ ⟨m - 1, by omega⟩) ^ 2 +
        detQuadB X * (X ⟨0, by omega⟩ ⟨m - 1, by omega⟩) + detQuadC X := by
  conv_lhs => rw [← updateCornerSymm_self (by omega : 1 ≤ m) hX]
  exact det_updateCornerSymm_eq_quadratic hm hX _

/-- **Desnanot–Jacobi discriminant identity** (`2 ≤ m`, symmetric `X`). -/
theorem detQuad_discriminant {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hm : 2 ≤ m)
    (hX : X.IsSymm) :
    detQuadB X ^ 2 - 4 * detQuadA X * detQuadC X =
      4 * (upperLeftSubmatrix X).det * (lowerRightSubmatrix X).det := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  let M0 := genericUpdateCorner X 0
  have hM0_eq : M0 = updateCornerSymm X 0 := by
    ext i j; rw [updateCornerSymm_apply]; dsimp only [M0, genericUpdateCorner, Matrix.of_apply]
    split_ifs <;> [rfl; (exfalso; omega); (exfalso; omega); rfl]
  have hM0_symm : M0.IsSymm := hM0_eq ▸ isSymm_updateCornerSymm hX 0
  have hcore : Matrix.interiorCore M0 = interiorSubmatrix X := by
    ext i j; have := i.isLt; rw [interiorSubmatrix_apply]
    dsimp only [M0, Matrix.interiorCore_apply, genericUpdateCorner, Matrix.of_apply]
    simp only [Fin.val_succ, Fin.val_castSucc]
    rw [ite_eq_right_iff.mpr fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega]; rfl
  have h11 : M0.submatrix (Fin.last (n + 1)).succAbove (Fin.last (n + 1)).succAbove =
      upperLeftSubmatrix X := by
    ext i j; have := i.isLt; have := j.isLt; rw [upperLeftSubmatrix_apply]
    dsimp only [M0, Matrix.submatrix_apply, genericUpdateCorner, Matrix.of_apply]
    simp only [Fin.succAbove_last, Fin.val_castSucc]
    rw [ite_eq_right_iff.mpr fun h ↦ by rcases h with ⟨_, h1⟩ | ⟨h1, _⟩ <;> omega]; rfl
  have h22 : M0.submatrix (0 : Fin (n + 2)).succAbove (0 : Fin (n + 2)).succAbove =
      lowerRightSubmatrix X := by
    ext i j; rw [lowerRightSubmatrix_apply]
    dsimp only [M0, Matrix.submatrix_apply, genericUpdateCorner, Matrix.of_apply]
    split_ifs with h
    · exfalso; simp only [Fin.zero_succAbove, Fin.val_succ] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> omega
    · rfl
  have htr : (M0.submatrix (0 : Fin (n + 2)).succAbove (Fin.last (n + 1)).succAbove).det =
      (M0.submatrix (Fin.last (n + 1)).succAbove (0 : Fin (n + 2)).succAbove).det := by
    rw [← Matrix.det_transpose]; congr 1; ext i j; exact hM0_symm.apply _ _
  have hborder : genericBorderMatrix X = detQuadBorderMatrix X := by
    ext i j; rw [detQuadBorderMatrix_apply]; dsimp only [genericBorderMatrix, Matrix.of_apply]
    split_ifs <;> [rfl; (exfalso; omega); (exfalso; omega); rfl]
  have hdj := Matrix.det_interiorCore_mul_det M0
  rw [hcore, h11, h22, htr] at hdj
  have hUR := det_upperRight_genericUpdateCorner X 0
  simp only [mul_zero, zero_mul, add_zero, hborder] at hUR
  change (interiorSubmatrix X).det * M0.det =
    (upperLeftSubmatrix X).det * (lowerRightSubmatrix X).det -
      (M0.submatrix (Fin.last (n + 1)).succAbove (0 : Fin (n + 2)).succAbove).det *
        (M0.submatrix (Fin.last (n + 1)).succAbove (0 : Fin (n + 2)).succAbove).det at hdj
  rw [hUR, hM0_eq] at hdj
  have hsign : ((-1 : ℝ) ^ (n + 3)) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; simp
  rw [detQuadA_eq_neg_det_interiorSubmatrix X (by omega), detQuadB_def, detQuadC_def]
  linear_combination 4 * hdj + 4 * (detQuadBorderMatrix X).det ^ 2 * hsign

/-! ### 2. Sufficient PSD condition and singular-interior inner-saturated lemmas -/

private def coreBorderEquiv (n : ℕ) : Fin n ⊕ Fin 2 ≃ Fin (n + 2) where
  toFun s := match s with
    | Sum.inl i => ⟨i.val + 1, by omega⟩
    | Sum.inr j => if j.val = 0 then ⟨0, by omega⟩ else ⟨n + 1, by omega⟩
  invFun k :=
    if hk0 : k.val = 0 then Sum.inr 0
    else if hk1 : k.val = n + 1 then Sum.inr 1
    else Sum.inl ⟨k.val - 1, by omega⟩
  left_inv s := by
    rcases s with i | j
    · simp [i.isLt.ne]
    · fin_cases j <;> simp
  right_inv k := by
    dsimp; split_ifs with hk0 hk1 <;> [exact Fin.ext hk0.symm; exact Fin.ext hk1.symm;
      exact Fin.ext (by dsimp; omega)]

private theorem posSemidef_fin2_of_diag_and_det {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.IsHermitian) (h0 : 0 ≤ S 0 0) (h1 : 0 ≤ S 1 1) (hdet : 0 ≤ S.det) :
    S.PosSemidef := by
  rw [sylvester_posSemidef_iff (Matrix.isHermitian_iff_isSymm.mp hS)]; intro I hne
  by_cases ha : (0 : Fin 2) ∈ I <;> by_cases hb : (1 : Fin 2) ∈ I
  · have hI : I = Finset.univ := by ext x; fin_cases x <;> simp [ha, hb]
    rw [hI, principalSubmatrix_univ, Matrix.det_submatrix_equiv_self]; exact hdet
  · have hI : I = {0} := by ext x; fin_cases x <;> simp [ha, hb]
    rw [hI, det_principalSubmatrix_singleton]; exact h0
  · have hI : I = {1} := by ext x; fin_cases x <;> simp [ha, hb]
    rw [hI, det_principalSubmatrix_singleton]; exact h1
  · obtain ⟨x, _⟩ := hne; fin_cases x <;> contradiction

/-- General `2 ≤ m` form of the sufficient positive-semidefiniteness condition. -/
theorem posSemidef_of_consecutive_and_interior_posDef' {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    (hm : 2 ≤ m) (hX : X.IsSymm) (h1 : (upperLeftSubmatrix X).PosSemidef)
    (h2 : (lowerRightSubmatrix X).PosSemidef) (hA : (interiorSubmatrix X).PosDef)
    (hdet : 0 ≤ X.det) : X.PosSemidef := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  let e := coreBorderEquiv n
  let A : Matrix (Fin n) (Fin n) ℝ := interiorSubmatrix X
  let B : Matrix (Fin n) (Fin 2) ℝ := X.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
  let D : Matrix (Fin 2) (Fin 2) ℝ := X.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
  have hblock : X.submatrix e e = Matrix.fromBlocks A B Bᴴ D := by
    ext (i | i) (j | j)
    · simp [A, interiorSubmatrix_apply, e, coreBorderEquiv]
    · rfl
    · exact hX.apply _ _
    · rfl
  let _ : Invertible A := hA.isUnit.invertible
  let S : Matrix (Fin 2) (Fin 2) ℝ := D - Bᴴ * A⁻¹ * B
  have hdet_eq : X.det = A.det * S.det := by
    rw [← Matrix.det_submatrix_equiv_self e X, hblock, Matrix.det_fromBlocks₁₁,
      Matrix.invOf_eq_nonsing_inv]
  have hS_det : 0 ≤ S.det := nonneg_of_mul_nonneg_right (hdet_eq ▸ hdet) hA.det_pos
  have hS_herm : S.IsHermitian :=
    ((Matrix.isHermitian_iff_isSymm.mpr hX).submatrix (e ∘ Sum.inr)).sub
      (Matrix.isHermitian_conjTranspose_mul_mul B hA.inv.isHermitian)
  let f₀ : Fin n ⊕ Fin 1 → Fin (n + 1) :=
    Sum.elim (fun i ↦ ⟨i.val + 1, by omega⟩) (fun _ ↦ ⟨0, by omega⟩)
  let B₀ : Matrix (Fin n) (Fin 1) ℝ := B.submatrix id (fun _ ↦ 0)
  let D₀ : Matrix (Fin 1) (Fin 1) ℝ := D.submatrix (fun _ ↦ 0) (fun _ ↦ 0)
  have hblock₀ : (upperLeftSubmatrix X).submatrix f₀ f₀ = Matrix.fromBlocks A B₀ B₀ᴴ D₀ := by
    ext (i | i) (j | j)
    · simp [A, f₀, upperLeftSubmatrix_apply, interiorSubmatrix_apply]
    · rw [Subsingleton.elim j 0]; simp [f₀, upperLeftSubmatrix_apply, B₀, B, e, coreBorderEquiv]
    · rw [Subsingleton.elim i 0]
      simp only [Matrix.submatrix_apply, f₀, Sum.elim_inr, Sum.elim_inl, upperLeftSubmatrix_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, star_trivial, B₀, B, Function.comp,
        id_eq, e, coreBorderEquiv]
      exact hX.apply _ _
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [f₀, upperLeftSubmatrix_apply, D₀, D, e, coreBorderEquiv]
  have hS00 : 0 ≤ S 0 0 := by
    convert ((Matrix.PosDef.fromBlocks₁₁ B₀ D₀ hA).mp (hblock₀ ▸ h1.submatrix f₀)).diag_nonneg
      (i := 0) using 1; simp [S, D₀, B₀, A, Matrix.mul_apply]
  let f₁ : Fin n ⊕ Fin 1 → Fin (n + 1) :=
    Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun _ ↦ ⟨n, by omega⟩)
  let B₁ : Matrix (Fin n) (Fin 1) ℝ := B.submatrix id (fun _ ↦ 1)
  let D₁ : Matrix (Fin 1) (Fin 1) ℝ := D.submatrix (fun _ ↦ 1) (fun _ ↦ 1)
  have hblock₁ : (lowerRightSubmatrix X).submatrix f₁ f₁ = Matrix.fromBlocks A B₁ B₁ᴴ D₁ := by
    ext (i | i) (j | j)
    · simp [A, f₁, lowerRightSubmatrix_apply, interiorSubmatrix_apply]
    · rw [Subsingleton.elim j 0]; simp [f₁, lowerRightSubmatrix_apply, B₁, B, e, coreBorderEquiv]
    · rw [Subsingleton.elim i 0]
      simp only [Matrix.submatrix_apply, f₁, Sum.elim_inr, Sum.elim_inl, lowerRightSubmatrix_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, star_trivial, B₁, B, Function.comp,
        id_eq, e, coreBorderEquiv]
      exact hX.apply _ _
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [f₁, lowerRightSubmatrix_apply, D₁, D, e, coreBorderEquiv]
  have hS11 : 0 ≤ S 1 1 := by
    convert ((Matrix.PosDef.fromBlocks₁₁ B₁ D₁ hA).mp (hblock₁ ▸ h2.submatrix f₁)).diag_nonneg
      (i := 0) using 1; simp [S, D₁, B₁, A, Matrix.mul_apply]
  exact (Matrix.posSemidef_submatrix_equiv e).mp
    (hblock ▸ (Matrix.PosDef.fromBlocks₁₁ B D hA).mpr
      (posSemidef_fin2_of_diag_and_det hS_herm hS00 hS11 hS_det))

/-- **Sufficient positive-semidefiniteness condition**: for `3 ≤ m`, symmetric `X` is PSD whenever
`upperLeftSubmatrix X` and `lowerRightSubmatrix X` are PSD, `interiorSubmatrix X` is PD, and
`0 ≤ X.det`. -/
theorem posSemidef_of_consecutive_and_interior_posDef {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    (hm : 3 ≤ m) (hX : X.IsSymm) (h1 : (upperLeftSubmatrix X).PosSemidef)
    (h2 : (lowerRightSubmatrix X).PosSemidef) (hA : (interiorSubmatrix X).PosDef)
    (hdet : 0 ≤ X.det) : X.PosSemidef :=
  posSemidef_of_consecutive_and_interior_posDef' (by omega) hX h1 h2 hA hdet

private theorem three_le_of_not_isUnit_interiorSubmatrix {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    (hA : ¬ IsUnit (interiorSubmatrix X)) : 3 ≤ m := by
  by_contra hlt; have hsub : m - 2 = 0 := by omega
  apply hA; rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (interiorSubmatrix X).det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self (finCongr hsub).symm (interiorSubmatrix X)]; simp
  exact hdet ▸ isUnit_one

private theorem border_dotProduct_eq_zero_of_interior_mulVec_eq_zero {m : ℕ}
    {X : Matrix (Fin m) (Fin m) ℝ} (hm : 3 ≤ m) (hX : X.IsSymm)
    (h1 : (upperLeftSubmatrix X).PosSemidef) (h2 : (lowerRightSubmatrix X).PosSemidef)
    {u : Fin (m - 2) → ℝ} (hu : (interiorSubmatrix X) *ᵥ u = 0) :
    (fun i : Fin (m - 2) ↦ X ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩) ⬝ᵥ u = 0 ∧
      (fun i : Fin (m - 2) ↦ X ⟨i.val + 1, by omega⟩ ⟨m - 1, by omega⟩) ⬝ᵥ u = 0 := by
  let f₀ : Fin 1 ⊕ Fin (m - 2) → Fin (m - 1) :=
    Sum.elim (fun _ ↦ ⟨0, by omega⟩) (fun i ↦ ⟨i.val + 1, by omega⟩)
  have hsub₀ : ((upperLeftSubmatrix X).submatrix f₀ f₀).toBlocks₂₂ = interiorSubmatrix X := by
    ext i j; simp [Matrix.toBlocks₂₂, f₀, upperLeftSubmatrix_apply, interiorSubmatrix_apply]
  have hx0 := congrFun ((h1.submatrix f₀).toBlocks₁₂_mulVec_eq_zero (hsub₀.symm ▸ hu)) 0
  simp only [Matrix.mulVec, dotProduct, Matrix.toBlocks₁₂, Matrix.of_apply,
    Matrix.submatrix_apply, f₀, Sum.elim_inl, Sum.elim_inr, upperLeftSubmatrix_apply,
    Pi.zero_apply] at hx0
  let f₁ : Fin 1 ⊕ Fin (m - 2) → Fin (m - 1) :=
    Sum.elim (fun _ ↦ ⟨m - 2, by omega⟩) (fun i ↦ ⟨i.val, by omega⟩)
  have hsub₁ : ((lowerRightSubmatrix X).submatrix f₁ f₁).toBlocks₂₂ = interiorSubmatrix X := by
    ext i j; simp [Matrix.toBlocks₂₂, f₁, lowerRightSubmatrix_apply, interiorSubmatrix_apply]
  have hy0 := congrFun ((h2.submatrix f₁).toBlocks₁₂_mulVec_eq_zero (hsub₁.symm ▸ hu)) 0
  simp only [Matrix.mulVec, dotProduct, Matrix.toBlocks₁₂, Matrix.of_apply,
    Matrix.submatrix_apply, f₁, Sum.elim_inl, Sum.elim_inr, lowerRightSubmatrix_apply,
    Pi.zero_apply] at hy0
  refine ⟨?_, ?_⟩
  · rw [← hx0]; exact Finset.sum_congr rfl fun i _ ↦
      congrArg (· * u i) (hX.apply ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩).symm
  · rw [← hy0]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm1 : (⟨m - 2 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hm1]; exact congrArg (· * u i) (hX.apply ⟨i.val + 1, by omega⟩ ⟨m - 1, by omega⟩).symm

/-- **Singular-interior determinant vanishing**: if `X` is symmetric, `upperLeftSubmatrix X` and
`lowerRightSubmatrix X` are PSD, and `interiorSubmatrix X` is not invertible, then `X.det = 0`. -/
theorem det_eq_zero_of_not_isUnit_interiorSubmatrix {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsSymm) (h1 : (upperLeftSubmatrix X).PosSemidef)
    (h2 : (lowerRightSubmatrix X).PosSemidef) (hA : ¬ IsUnit (interiorSubmatrix X)) :
    X.det = 0 := by
  have hm : 3 ≤ m := three_le_of_not_isUnit_interiorSubmatrix hA
  have hex : ∃ u : Fin (m - 2) → ℝ, u ≠ 0 ∧ (interiorSubmatrix X) *ᵥ u = 0 := by
    by_contra hall; push Not at hall; apply hA; rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u₁ u₂ hu; by_contra hne
    exact hall (u₁ - u₂) (sub_ne_zero.mpr hne) (by rw [Matrix.mulVec_sub, hu, sub_self])
  obtain ⟨u, hu_ne, hu0⟩ := hex
  obtain ⟨hx0, hy0⟩ := border_dotProduct_eq_zero_of_interior_mulVec_eq_zero hm hX h1 h2 hu0
  let v : Fin m → ℝ := fun k ↦
    if hk : 0 < k.val ∧ k.val + 1 < m then u ⟨k.val - 1, by omega⟩ else 0
  have hv_ne : v ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu_ne; intro hv0
    have hvi := congrFun hv0 ⟨i.val + 1, by omega⟩
    dsimp only [v, Pi.zero_apply] at hvi
    split_ifs at hvi with hcond
    · exact hi hvi
    · exact hcond ⟨by omega, by omega⟩
  have hXv : X *ᵥ v = 0 := by
    ext k; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsum_eq : ∑ j : Fin m, X k j * v j =
        ∑ i : Fin (m - 2), X k ⟨i.val + 1, by omega⟩ * u i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin m ↦ 0 < j.val ∧ j.val + 1 < m)]
      have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ (0 < j.val ∧ j.val + 1 < m)),
          X k j * v j = 0 := Finset.sum_eq_zero fun j hj ↦ by
        dsimp only [v]; rw [dite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hj).2,
          mul_zero]
      rw [hz, add_zero]; symm
      exact Finset.sum_bij (fun i _ ↦ (⟨i.val + 1, by omega⟩ : Fin m))
        (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun j hj ↦ ⟨⟨j.val - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
        (fun i _ ↦ by simp [v, show 0 < i.val + 1 ∧ i.val + 1 + 1 < m by omega])
    rw [hsum_eq]
    by_cases hk0 : k.val = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, ← hx0, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦
        congrArg (· * u i) (hX.apply ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
    · by_cases hk1 : k.val + 1 = m
      · rw [show k = ⟨m - 1, by omega⟩ from Fin.ext (by have := k.isLt; dsimp; omega), ← hy0,
          dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦
          congrArg (· * u i) (hX.apply ⟨i.val + 1, by omega⟩ ⟨m - 1, by omega⟩)
      · have hku := congrFun hu0 ⟨k.val - 1, by have := k.isLt; omega⟩
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hku; rw [← hku]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hk_sub : (⟨k.val - 1 + 1, by have := k.isLt; omega⟩ : Fin m) = k :=
          Fin.ext (by dsimp; omega)
        simp [interiorSubmatrix_apply, hk_sub]
  by_contra hdet
  exact hv_ne (Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det X).mpr (IsUnit.mk0 _ hdet)) (by rw [hXv, Matrix.mulVec_zero]))

private theorem sum_inner_mem_eq_sum_fin {m : ℕ} {J : Finset (Fin m)}
    (hJsub : J ⊆ innerIndices m) (g : Fin (m - 2) → ℝ)
    (hzero : ∀ i : Fin (m - 2), (⟨i.val + 1, by omega⟩ : Fin m) ∉ J → g i = 0) :
    ∑ i : Fin (m - 2), g i =
      ∑ r : Fin #J, g ⟨(J.orderEmbOfFin rfl r).val - 1, by
        have := mem_innerIndices.mp (hJsub (Finset.orderEmbOfFin_mem J rfl r)); omega⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (m - 2) ↦ (⟨i.val + 1, by omega⟩ : Fin m) ∈ J)]
  rw [Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.mem_filter.mp hi).2, add_zero]; symm
  refine Finset.sum_bij
    (fun r _ ↦ ⟨(J.orderEmbOfFin rfl r).val - 1, by
      have := mem_innerIndices.mp (hJsub (Finset.orderEmbOfFin_mem J rfl r)); omega⟩)
    (fun r _ ↦ by
      have := mem_innerIndices.mp (hJsub (Finset.orderEmbOfFin_mem J rfl r))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 : (⟨(J.orderEmbOfFin rfl r).val - 1 + 1, by omega⟩ : Fin m) = J.orderEmbOfFin rfl r :=
        Fin.ext (by dsimp; omega)
      exact h1.symm ▸ Finset.orderEmbOfFin_mem J rfl r)
    (fun a _ b _ h ↦ by
      have := mem_innerIndices.mp (hJsub (Finset.orderEmbOfFin_mem J rfl a))
      have := mem_innerIndices.mp (hJsub (Finset.orderEmbOfFin_mem J rfl b))
      have hv := congrArg Fin.val h; dsimp at hv
      exact (J.orderEmbOfFin rfl).injective (Fin.ext (by omega)))
    (fun i hi ↦ by
      let e := J.orderIsoOfFin rfl
      have hiJ := (Finset.mem_filter.mp hi).2
      refine ⟨e.symm ⟨⟨i.val + 1, by omega⟩, hiJ⟩, Finset.mem_univ _, ?_⟩
      have hv : (J.orderEmbOfFin rfl (e.symm ⟨⟨i.val + 1, by omega⟩, hiJ⟩)).val = i.val + 1 :=
        congrArg (fun x : J ↦ x.1.val) (e.apply_symm_apply ⟨⟨i.val + 1, by omega⟩, hiJ⟩)
      exact Fin.ext (by dsimp; omega))
    (fun _ _ ↦ rfl)

private noncomputable def innerBasisRes {m : ℕ} {J : Finset (Fin m)}
    (hJsub : J ⊆ innerIndices m) (v : Fin (m - 2) → ℝ) : Fin #J → ℝ :=
  fun r ↦ v ⟨(J.orderEmbOfFin rfl r).val - 1, by
    have := mem_innerIndices.mp (hJsub (Finset.orderEmbOfFin_mem J rfl r)); omega⟩

private noncomputable def innerBasisLift {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ)
    {J : Finset (Fin m)} (hJsub : J ⊆ innerIndices m) (p : Fin (m - 2) → ℝ) : Fin (m - 2) → ℝ :=
  fun i ↦ if hi : (⟨i.val + 1, by omega⟩ : Fin m) ∈ J then
    ((principalSubmatrix X J)⁻¹ *ᵥ innerBasisRes hJsub p)
      ((J.orderIsoOfFin rfl).toEquiv.symm ⟨⟨i.val + 1, by omega⟩, hi⟩)
  else 0

private theorem mulVec_innerBasisLift {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hm : 3 ≤ m)
    (hX : X.IsSymm) {J : Finset (Fin m)} (hJ : IsInnerColBasis X J)
    {p : Fin (m - 2) → ℝ} (hp : ∀ u, (interiorSubmatrix X) *ᵥ u = 0 → p ⬝ᵥ u = 0) :
    (interiorSubmatrix X) *ᵥ innerBasisLift X (isInnerColBasis_iff.mp hJ).1 p = p := by
  obtain ⟨hJsub, _, hJspan⟩ := isInnerColBasis_iff.mp hJ
  have huJ := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_principalSubmatrix_of_isInnerColBasis hX hJ)
  let e : Fin #J ≃ J := (J.orderIsoOfFin rfl).toEquiv
  let α : Fin #J → ℝ := (principalSubmatrix X J)⁻¹ *ᵥ innerBasisRes hJsub p
  have hAJ_α : (principalSubmatrix X J) *ᵥ α = innerBasisRes hJsub p := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ huJ, Matrix.one_mulVec]
  have hw_on_J : ∀ r : Fin #J,
      ((interiorSubmatrix X) *ᵥ innerBasisLift X hJsub p)
        ⟨(J.orderEmbOfFin rfl r).val - 1, by
          have := mem_innerIndices.mp (hJsub (Finset.orderEmbOfFin_mem J rfl r)); omega⟩ =
      innerBasisRes hJsub p r := fun r ↦ by
    have := mem_innerIndices.mp (hJsub (Finset.orderEmbOfFin_mem J rfl r))
    rw [← congrFun hAJ_α r, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    rw [sum_inner_mem_eq_sum_fin hJsub _ fun i hi ↦ by
      dsimp only [innerBasisLift]; rw [dite_eq_right_iff.mpr fun h ↦ absurd h hi, mul_zero]]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have := mem_innerIndices.mp (hJsub (Finset.orderEmbOfFin_mem J rfl s))
    have hr1 : (⟨(J.orderEmbOfFin rfl r).val - 1 + 1, by omega⟩ : Fin m) = J.orderEmbOfFin rfl r :=
      Fin.ext (by dsimp; omega)
    have hs1 : (⟨(J.orderEmbOfFin rfl s).val - 1 + 1, by omega⟩ : Fin m) = J.orderEmbOfFin rfl s :=
      Fin.ext (by dsimp; omega)
    have hsJ : (⟨(J.orderEmbOfFin rfl s).val - 1 + 1, by omega⟩ : Fin m) ∈ J :=
      hs1.symm ▸ Finset.orderEmbOfFin_mem J rfl s
    rw [interiorSubmatrix_apply, principalSubmatrix_apply, hr1]
    dsimp only [innerBasisLift]
    split_ifs with h
    · have he_s : e.symm ⟨⟨(J.orderEmbOfFin rfl s).val - 1 + 1, by omega⟩, h⟩ = s := by
        apply e.injective; rw [e.apply_symm_apply]; exact Subtype.ext hs1
      exact congrArg₂ (· * ·) (congrArg (X _) hs1) (congrArg α he_s)
    · exact False.elim (h hsJ)
  ext k
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (hJspan ⟨k.val + 1, by omega⟩ (mem_innerIndices.mpr ⟨by dsimp; omega, by dsimp; omega⟩))
  let u : Fin (m - 2) → ℝ := fun i ↦ (if i = k then 1 else 0) -
    if hi : (⟨i.val + 1, by omega⟩ : Fin m) ∈ J then c ⟨⟨i.val + 1, by omega⟩, hi⟩ else 0
  have expand_dot : ∀ q : Fin (m - 2) → ℝ, q ⬝ᵥ u = q k -
      ∑ r : Fin #J, c (e r) * q ⟨(J.orderEmbOfFin rfl r).val - 1, by
        have := mem_innerIndices.mp (hJsub (Finset.orderEmbOfFin_mem J rfl r)); omega⟩ := fun q ↦ by
    rw [dotProduct]; simp_rw [u, mul_sub]; rw [Finset.sum_sub_distrib]; congr 1
    · rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik])
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ k)))]; simp
    · rw [sum_inner_mem_eq_sum_fin hJsub _ fun i hi ↦ by
        rw [dite_eq_right_iff.mpr fun h ↦ absurd h hi, mul_zero]]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have := mem_innerIndices.mp (hJsub (Finset.orderEmbOfFin_mem J rfl r))
      have hr1 : (⟨(J.orderEmbOfFin rfl r).val - 1 + 1, by omega⟩ : Fin m) =
          J.orderEmbOfFin rfl r := Fin.ext (by dsimp; omega)
      have hrJ : (⟨(J.orderEmbOfFin rfl r).val - 1 + 1, by omega⟩ : Fin m) ∈ J :=
        hr1.symm ▸ Finset.orderEmbOfFin_mem J rfl r
      split_ifs with h
      · have he_r : (⟨⟨(J.orderEmbOfFin rfl r).val - 1 + 1, by omega⟩, h⟩ : J) = e r :=
          Subtype.ext hr1
        rw [he_r]; ring
      · exact False.elim (h hrJ)
  have hu_ker : (interiorSubmatrix X) *ᵥ u = 0 := by
    ext r; rw [Matrix.mulVec, Pi.zero_apply, expand_dot, sub_eq_zero]
    have hcr := congrFun hc ⟨⟨r.val + 1, by omega⟩,
      mem_innerIndices.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcr
    rw [interiorSubmatrix_apply, ← hcr, ← e.sum_comp]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have := mem_innerIndices.mp (hJsub (Finset.orderEmbOfFin_mem J rfl s))
    have hs1 : (⟨(J.orderEmbOfFin rfl s).val - 1 + 1, by omega⟩ : Fin m) = J.orderEmbOfFin rfl s :=
      Fin.ext (by dsimp; omega)
    simp only [interiorSubmatrix_apply, hs1]; rfl
  have hpu : p ⬝ᵥ u = 0 := hp u hu_ker
  have hAwu : ((interiorSubmatrix X) *ᵥ innerBasisLift X hJsub p) ⬝ᵥ u = 0 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_interiorSubmatrix hX).eq, hu_ker, zero_dotProduct]
  rw [expand_dot] at hpu hAwu
  have hsum_eq : ∑ r : Fin #J, c (e r) *
      ((interiorSubmatrix X) *ᵥ innerBasisLift X hJsub p) ⟨(J.orderEmbOfFin rfl r).val - 1, _⟩ =
      ∑ r : Fin #J, c (e r) * innerBasisRes hJsub p r :=
    Finset.sum_congr rfl fun r _ ↦ by rw [hw_on_J r]
  dsimp only [innerBasisRes] at hsum_eq; linarith

private theorem dotProduct_innerBasisLift_eq {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsSymm) {J : Finset (Fin m)} (hJsub : J ⊆ innerIndices m)
    (p q : Fin (m - 2) → ℝ) :
    innerBasisLift X hJsub p ⬝ᵥ q =
      innerBasisRes hJsub p ⬝ᵥ ((principalSubmatrix X J)⁻¹ *ᵥ innerBasisRes hJsub q) := by
  let e : Fin #J ≃ J := (J.orderIsoOfFin rfl).toEquiv
  have hsum : innerBasisLift X hJsub p ⬝ᵥ q =
      ((principalSubmatrix X J)⁻¹ *ᵥ innerBasisRes hJsub p) ⬝ᵥ innerBasisRes hJsub q := by
    rw [dotProduct, dotProduct, sum_inner_mem_eq_sum_fin hJsub _ fun i hi ↦ by
      dsimp only [innerBasisLift]; rw [dite_eq_right_iff.mpr fun h ↦ absurd h hi, zero_mul]]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have := mem_innerIndices.mp (hJsub (Finset.orderEmbOfFin_mem J rfl r))
    have hr1 : (⟨(J.orderEmbOfFin rfl r).val - 1 + 1, by omega⟩ : Fin m) = J.orderEmbOfFin rfl r :=
      Fin.ext (by dsimp; omega)
    have hrJ : (⟨(J.orderEmbOfFin rfl r).val - 1 + 1, by omega⟩ : Fin m) ∈ J :=
      hr1.symm ▸ Finset.orderEmbOfFin_mem J rfl r
    dsimp only [innerBasisLift, innerBasisRes]
    split_ifs with h
    · have he_r : e.symm ⟨⟨(J.orderEmbOfFin rfl r).val - 1 + 1, by omega⟩, h⟩ = r := by
        apply e.injective; rw [e.apply_symm_apply]; exact Subtype.ext hr1
      exact congrArg (· * _) (congrArg ((principalSubmatrix X J)⁻¹ *ᵥ innerBasisRes hJsub p) he_r)
    · exact False.elim (h hrJ)
  rw [hsum]
  have hinv_symm : ((principalSubmatrix X J)⁻¹)ᵀ = (principalSubmatrix X J)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_principalSubmatrix hX J).eq]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hinv_symm,
    dotProduct_comm]

private theorem innerBasisRes_inv_quad_eq {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hm : 3 ≤ m)
    (hX : X.IsSymm) {J₁ J₂ : Finset (Fin m)} (hJ₁ : IsInnerColBasis X J₁)
    (hJ₂ : IsInnerColBasis X J₂) {p q : Fin (m - 2) → ℝ}
    (hp : ∀ u, (interiorSubmatrix X) *ᵥ u = 0 → p ⬝ᵥ u = 0)
    (hq : ∀ u, (interiorSubmatrix X) *ᵥ u = 0 → q ⬝ᵥ u = 0) :
    innerBasisRes (isInnerColBasis_iff.mp hJ₁).1 p ⬝ᵥ
      ((principalSubmatrix X J₁)⁻¹ *ᵥ innerBasisRes (isInnerColBasis_iff.mp hJ₁).1 q) =
    innerBasisRes (isInnerColBasis_iff.mp hJ₂).1 p ⬝ᵥ
      ((principalSubmatrix X J₂)⁻¹ *ᵥ innerBasisRes (isInnerColBasis_iff.mp hJ₂).1 q) := by
  have hinv₂ : ((principalSubmatrix X J₂)⁻¹)ᵀ = (principalSubmatrix X J₂)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_principalSubmatrix hX J₂).eq]
  rw [← dotProduct_innerBasisLift_eq hX _ p q]
  conv_lhs => rw [← mulVec_innerBasisLift hm hX hJ₂ hq]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_interiorSubmatrix hX).eq,
    mulVec_innerBasisLift hm hX hJ₁ hp, dotProduct_comm, dotProduct_innerBasisLift_eq hX _ q p,
    dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hinv₂, dotProduct_comm]

private theorem det_updateCornerSymm_principalSubmatrix_schur {m : ℕ}
    {X : Matrix (Fin m) (Fin m) ℝ} (hm : 3 ≤ m) (hX : X.IsSymm)
    (hA_psd : (interiorSubmatrix X).PosSemidef) {I : Finset (Fin m)}
    (hI : IsInnerSaturatedIndexSet X I) (t : ℝ) :
    let hJ := (isInnerSaturatedIndexSet_iff.mp hI).2
    let hJsub := (isInnerColBasis_iff.mp hJ).1
    let x : Fin (m - 2) → ℝ := fun i ↦ X ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩
    let y : Fin (m - 2) → ℝ := fun i ↦ X ⟨i.val + 1, by omega⟩ ⟨m - 1, by omega⟩
    (updateCornerSymm (principalSubmatrix X I) t).det =
      (principalSubmatrix X (I ∩ innerIndices m)).det *
        ((X ⟨0, by omega⟩ ⟨0, by omega⟩ -
            innerBasisRes hJsub x ⬝ᵥ ((principalSubmatrix X (I ∩ innerIndices m))⁻¹ *ᵥ
              innerBasisRes hJsub x)) *
          (X ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ -
            innerBasisRes hJsub y ⬝ᵥ ((principalSubmatrix X (I ∩ innerIndices m))⁻¹ *ᵥ
              innerBasisRes hJsub y)) -
          (t - innerBasisRes hJsub x ⬝ᵥ ((principalSubmatrix X (I ∩ innerIndices m))⁻¹ *ᵥ
            innerBasisRes hJsub y)) ^ 2) := by
  intro hJ hJsub x y
  have hb := (isInnerSaturatedIndexSet_iff.mp hI).1
  have hcardI := two_le_card_of_borderIndices_subset (by omega) hb
  have hcardJ := card_inter_innerIndices_of_borderIndices_subset (by omega) hb
  let e : Fin #(I ∩ innerIndices m) ⊕ Fin 2 ≃ Fin #I :=
    (coreBorderEquiv #(I ∩ innerIndices m)).trans (finCongr (by omega))
  have he_map : ∀ s : Fin #(I ∩ innerIndices m) ⊕ Fin 2,
      I.orderEmbOfFin rfl (e s) = match s with
        | Sum.inl r => (I ∩ innerIndices m).orderEmbOfFin rfl r
        | Sum.inr j => if j.val = 0 then ⟨0, by omega⟩ else ⟨m - 1, by omega⟩ := by
    rintro (r | j)
    · have hr := orderEmbOfFin_border_eq (by omega) hb (e (Sum.inl r))
      have hval : (e (Sum.inl r)).val = r.val + 1 := rfl
      simp only [show ¬ (e (Sum.inl r)).val = 0 by rw [hval]; omega,
        show ¬ (e (Sum.inl r)).val + 1 = #I by rw [hval]; omega, ↓reduceDIte] at hr
      rw [hr]; congr 1
    · fin_cases j
      · have hr := orderEmbOfFin_border_eq (by omega) hb (e (Sum.inr 0))
        have h0 : (e (Sum.inr 0)).val = 0 := rfl; simp only [h0, ↓reduceDIte] at hr; exact hr
      · have hr := orderEmbOfFin_border_eq (by omega) hb (e (Sum.inr 1))
        have hval : (e (Sum.inr 1)).val = #(I ∩ innerIndices m) + 1 := rfl
        simp only [show ¬ (e (Sum.inr 1)).val = 0 by rw [hval]; omega,
          show (e (Sum.inr 1)).val + 1 = #I by rw [hval]; omega, ↓reduceDIte] at hr; exact hr
  let N := principalSubmatrix (updateCornerSymm X t) I
  have hN_eq : updateCornerSymm (principalSubmatrix X I) t = N :=
    (principalSubmatrix_updateCornerSymm_of_borderIndices_subset X t (by omega) hb).symm
  have hN_symm : N.IsSymm := isSymm_principalSubmatrix (isSymm_updateCornerSymm hX t) I
  let A := principalSubmatrix X (I ∩ innerIndices m)
  let B : Matrix (Fin #(I ∩ innerIndices m)) (Fin 2) ℝ :=
    Matrix.of fun r j ↦ if j.val = 0 then innerBasisRes hJsub x r else innerBasisRes hJsub y r
  let D : Matrix (Fin 2) (Fin 2) ℝ :=
    !![X ⟨0, by omega⟩ ⟨0, by omega⟩, t; t, X ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩]
  have hB_entry : ∀ r j, N (e (Sum.inl r)) (e (Sum.inr j)) = B r j := fun r j ↦ by
    have := mem_innerIndices.mp (hJsub (Finset.orderEmbOfFin_mem (I ∩ innerIndices m) rfl r))
    have hr1 : (⟨((I ∩ innerIndices m).orderEmbOfFin rfl r).val - 1 + 1, by omega⟩ : Fin m) =
        (I ∩ innerIndices m).orderEmbOfFin rfl r := Fin.ext (by dsimp; omega)
    dsimp only [N, B, Matrix.of_apply, innerBasisRes, x, y]
    rw [principalSubmatrix_apply, updateCornerSymm_apply, he_map (Sum.inl r), he_map (Sum.inr j)]
    dsimp only
    fin_cases j
    · simp only [↓reduceIte]
      rw [ite_eq_right_iff.mpr fun hc ↦ by rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega]
      exact congrArg (X · ⟨0, by omega⟩) hr1.symm
    · simp only [one_ne_zero, ↓reduceIte]
      rw [ite_eq_right_iff.mpr fun hc ↦ by rcases hc with ⟨h1, _⟩ | ⟨_, h1⟩ <;> omega]
      exact congrArg (X · ⟨m - 1, by omega⟩) hr1.symm
  have hblock : N.submatrix e e = Matrix.fromBlocks A B Bᴴ D := by
    ext (r | i) (s | j)
    · dsimp only [N, A, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁]
      rw [principalSubmatrix_apply, principalSubmatrix_apply, updateCornerSymm_apply,
        he_map (Sum.inl r), he_map (Sum.inl s)]
      dsimp only
      have := mem_innerIndices.mp (hJsub (Finset.orderEmbOfFin_mem (I ∩ innerIndices m) rfl r))
      have := mem_innerIndices.mp (hJsub (Finset.orderEmbOfFin_mem (I ∩ innerIndices m) rfl s))
      exact ite_eq_right_iff.mpr fun hc ↦ by rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    · exact hB_entry r j
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply,
        star_trivial]
      rw [hN_symm.apply (e (Sum.inl s)) (e (Sum.inr i))]; exact hB_entry s i
    · dsimp only [N, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂]
      rw [principalSubmatrix_apply, updateCornerSymm_apply, he_map (Sum.inr i), he_map (Sum.inr j)]
      fin_cases i <;> fin_cases j
      · dsimp [D]; exact ite_eq_right_iff.mpr fun hc ↦ by omega
      · dsimp [D]; exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Or.inl ⟨rfl, by omega⟩))
      · dsimp [D]; exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Or.inr ⟨by omega, rfl⟩))
      · dsimp [D]; exact ite_eq_right_iff.mpr fun hc ↦ by omega
  have hA_pd : A.PosDef := posDef_principalSubmatrix_of_isInnerColBasis hX hJ hA_psd
  let _ : Invertible A := hA_pd.isUnit.invertible
  have hinv_symm : (A⁻¹)ᵀ = A⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_principalSubmatrix hX _).eq]
  have hdetN : (updateCornerSymm (principalSubmatrix X I) t).det =
      A.det * (D - Bᴴ * A⁻¹ * B).det := by
    rw [hN_eq, ← Matrix.det_submatrix_equiv_self e N, hblock, Matrix.det_fromBlocks₁₁,
      Matrix.invOf_eq_nonsing_inv]
  have hQ : ∀ c₁ c₂ : Fin 2, (Bᴴ * A⁻¹ * B) c₁ c₂ =
      (fun r ↦ B r c₁) ⬝ᵥ (A⁻¹ *ᵥ fun r ↦ B r c₂) := fun c₁ c₂ ↦ by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, dotProduct,
      Matrix.mulVec]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hQ10 : (Bᴴ * A⁻¹ * B) 1 0 = innerBasisRes hJsub x ⬝ᵥ (A⁻¹ *ᵥ innerBasisRes hJsub y) := by
    rw [hQ 1 0]; simp only [B, Matrix.of_apply, Fin.val_one, one_ne_zero, Fin.val_zero, ↓reduceIte]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hinv_symm,
      dotProduct_comm]
  rw [hdetN, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, hQ 0 0, hQ 0 1, hQ10, hQ 1 1, B, D, Matrix.of_apply,
    Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    A]
  ring

/-- **Positive quadratic proportionality across inner-saturated submatrices**. -/
theorem exists_pos_smul_detQuad_of_isInnerSaturatedIndexSet {m : ℕ}
    {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.IsSymm)
    (h1 : (upperLeftSubmatrix X).PosSemidef) (h2 : (lowerRightSubmatrix X).PosSemidef)
    (hA : ¬ IsUnit (interiorSubmatrix X)) {I₁ I₂ : Finset (Fin m)}
    (hI₁ : IsInnerSaturatedIndexSet X I₁) (hI₂ : IsInnerSaturatedIndexSet X I₂) :
    ∃ k > (0 : ℝ),
      detQuadA (principalSubmatrix X I₁) = k * detQuadA (principalSubmatrix X I₂) ∧
        detQuadB (principalSubmatrix X I₁) = k * detQuadB (principalSubmatrix X I₂) ∧
        detQuadC (principalSubmatrix X I₁) = k * detQuadC (principalSubmatrix X I₂) := by
  have hm : 3 ≤ m := three_le_of_not_isUnit_interiorSubmatrix hA
  have hA_psd := posSemidef_interiorSubmatrix_of_upperLeftSubmatrix h1
  have hJ₁ := (isInnerSaturatedIndexSet_iff.mp hI₁).2
  have hJ₂ := (isInnerSaturatedIndexSet_iff.mp hI₂).2
  have hd₁ := (posDef_principalSubmatrix_of_isInnerColBasis hX hJ₁ hA_psd).det_pos
  have hd₂ := (posDef_principalSubmatrix_of_isInnerColBasis hX hJ₂ hA_psd).det_pos
  let k : ℝ := (principalSubmatrix X (I₁ ∩ innerIndices m)).det /
    (principalSubmatrix X (I₂ ∩ innerIndices m)).det
  have hx_orth : ∀ u, (interiorSubmatrix X) *ᵥ u = 0 →
      (fun i : Fin (m - 2) ↦ X ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩) ⬝ᵥ u = 0 := fun u hu ↦
    (border_dotProduct_eq_zero_of_interior_mulVec_eq_zero hm hX h1 h2 hu).1
  have hy_orth : ∀ u, (interiorSubmatrix X) *ᵥ u = 0 →
      (fun i : Fin (m - 2) ↦ X ⟨i.val + 1, by omega⟩ ⟨m - 1, by omega⟩) ⬝ᵥ u = 0 := fun u hu ↦
    (border_dotProduct_eq_zero_of_interior_mulVec_eq_zero hm hX h1 h2 hu).2
  have hqxx := innerBasisRes_inv_quad_eq hm hX hJ₁ hJ₂ hx_orth hx_orth
  have hqxy := innerBasisRes_inv_quad_eq hm hX hJ₁ hJ₂ hx_orth hy_orth
  have hqyy := innerBasisRes_inv_quad_eq hm hX hJ₁ hJ₂ hy_orth hy_orth
  have hpoly : ∀ t : ℝ,
      detQuadA (principalSubmatrix X I₁) * t ^ 2 + detQuadB (principalSubmatrix X I₁) * t +
        detQuadC (principalSubmatrix X I₁) =
      k * (detQuadA (principalSubmatrix X I₂) * t ^ 2 + detQuadB (principalSubmatrix X I₂) * t +
        detQuadC (principalSubmatrix X I₂)) := fun t ↦ by
    rw [← det_updateCornerSymm_eq_quadratic
          (two_le_card_of_isInnerSaturatedIndexSet (by omega) hI₁)
          (isSymm_principalSubmatrix hX I₁) t,
        ← det_updateCornerSymm_eq_quadratic
          (two_le_card_of_isInnerSaturatedIndexSet (by omega) hI₂)
          (isSymm_principalSubmatrix hX I₂) t,
        det_updateCornerSymm_principalSubmatrix_schur hm hX hA_psd hI₁ t,
        det_updateCornerSymm_principalSubmatrix_schur hm hX hA_psd hI₂ t]
    dsimp only [k]; rw [hqxx, hqxy, hqyy]; field_simp [hd₂.ne']
  have h0 := hpoly 0; have h1' := hpoly 1; have hm1 := hpoly (-1)
  exact ⟨k, div_pos hd₁ hd₂, by linarith, by linarith, by linarith⟩

/-- Under symmetric `X` with PSD `upperLeftSubmatrix X` and `lowerRightSubmatrix X`, any two
inner-saturated principal submatrices have positively proportional determinants. -/
theorem exists_pos_mul_det_of_isInnerSaturatedIndexSet {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsSymm) (h1 : (upperLeftSubmatrix X).PosSemidef)
    (h2 : (lowerRightSubmatrix X).PosSemidef) {I₁ I₂ : Finset (Fin m)}
    (hI₁ : IsInnerSaturatedIndexSet X I₁) (hI₂ : IsInnerSaturatedIndexSet X I₂) :
    ∃ k > (0 : ℝ), (principalSubmatrix X I₁).det = k * (principalSubmatrix X I₂).det := by
  by_cases hA : IsUnit (interiorSubmatrix X)
  · rw [(isInnerSaturatedIndexSet_iff_eq_univ_of_isUnit_interiorSubmatrix hA).mp hI₁,
      (isInnerSaturatedIndexSet_iff_eq_univ_of_isUnit_interiorSubmatrix hA).mp hI₂]
    exact ⟨1, zero_lt_one, (one_mul _).symm⟩
  · have hm : 3 ≤ m := three_le_of_not_isUnit_interiorSubmatrix hA
    obtain ⟨k, hk, ha, hb, hc⟩ :=
      exists_pos_smul_detQuad_of_isInnerSaturatedIndexSet hX h1 h2 hA hI₁ hI₂
    refine ⟨k, hk, ?_⟩
    rw [det_eq_quadratic (two_le_card_of_isInnerSaturatedIndexSet (by omega) hI₁)
          (isSymm_principalSubmatrix hX I₁),
        det_eq_quadratic (two_le_card_of_isInnerSaturatedIndexSet (by omega) hI₂)
          (isSymm_principalSubmatrix hX I₂),
        principalSubmatrix_apply_zero_last_of_borderIndices_subset X (by omega)
          (isInnerSaturatedIndexSet_iff.mp hI₁).1,
        principalSubmatrix_apply_zero_last_of_borderIndices_subset X (by omega)
          (isInnerSaturatedIndexSet_iff.mp hI₂).1, ha, hb, hc]; ring

/-! ### 3. Stronger Sylvester's criterion for positive semidefinite matrices -/

private theorem posSemidef_of_exists_innerSaturated_det_nonneg :
    ∀ {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}, X.IsSymm →
      (∀ (a b : Fin m) (hab : a ≤ b), ∃ I,
        IsInnerSaturatedIndexSet (consecutiveSubmatrix X a b hab) I ∧
        0 ≤ (principalSubmatrix (consecutiveSubmatrix X a b hab) I).det) →
      X.PosSemidef
  | 0, X, hX, _ =>
      posSemidef_iff_isSymm_and_dotProduct_nonneg.mpr ⟨hX, fun c ↦ by simp [Subsingleton.elim c 0]⟩
  | 1, X, hX, hcond => by
      rw [sylvester_posSemidef_iff hX]; intro I ⟨x, hx⟩
      have hI : I = Finset.univ := Finset.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
      obtain ⟨I₀, hI₀, hdet₀⟩ := hcond 0 0 le_rfl
      rw [(isInnerSaturatedIndexSet_of_le_two (by omega)).mp hI₀, principalSubmatrix_univ,
        Matrix.det_submatrix_equiv_self] at hdet₀
      have hdet1 : (consecutiveSubmatrix X 0 0 le_rfl).det = X.det := by
        rw [Matrix.det_fin_one, Matrix.det_fin_one, consecutiveSubmatrix_apply]; rfl
      rw [hI, principalSubmatrix_univ, Matrix.det_submatrix_equiv_self, ← hdet1]; exact hdet₀
  | m₀ + 2, X, hX, hcond => by
      have h1 : (upperLeftSubmatrix X).PosSemidef :=
        posSemidef_of_exists_innerSaturated_det_nonneg (isSymm_upperLeftSubmatrix hX)
          fun a b hab ↦ by
            let a' : Fin (m₀ + 2) := ⟨a.val, by omega⟩
            let b' : Fin (m₀ + 2) := ⟨b.val, by omega⟩
            have hab' : a' ≤ b' := Fin.le_def.mpr (Fin.le_def.mp hab)
            obtain ⟨I, hI, hdet⟩ := hcond a' b' hab'
            have hcs := consecutiveSubmatrix_eq_consecutiveSubmatrix_upperLeftSubmatrix X a' b' hab'
              (by dsimp [b']; omega)
            exact ⟨I, hcs ▸ hI, hcs ▸ hdet⟩
      have h2 : (lowerRightSubmatrix X).PosSemidef :=
        posSemidef_of_exists_innerSaturated_det_nonneg (isSymm_lowerRightSubmatrix hX)
          fun a b hab ↦ by
            let a' : Fin (m₀ + 2) := ⟨a.val + 1, by omega⟩
            let b' : Fin (m₀ + 2) := ⟨b.val + 1, by omega⟩
            have hab' : a' ≤ b' := by rw [Fin.le_def] at hab ⊢; dsimp [a', b']; omega
            obtain ⟨I, hI, hdet⟩ := hcond a' b' hab'
            have hlen : b'.val - a'.val + 1 = b.val - a.val + 1 := by dsimp [a', b']; omega
            have hcs : consecutiveSubmatrix X a' b' hab' =
                (consecutiveSubmatrix (lowerRightSubmatrix X) a b hab).submatrix
                  (finCongr hlen) (finCongr hlen) := by
              ext i j; simp only [consecutiveSubmatrix_apply, Matrix.submatrix_apply,
                lowerRightSubmatrix_apply, finCongr_apply, Fin.val_cast, a', b']
              congr 1 <;> exact Fin.ext (by dsimp; omega)
            rw [hcs, isInnerSaturatedIndexSet_submatrix_finCongr] at hI
            refine ⟨I.map (finCongr hlen).toEmbedding, hI, ?_⟩
            have hdet_eq : (principalSubmatrix (consecutiveSubmatrix X a' b' hab') I).det =
                (principalSubmatrix (consecutiveSubmatrix (lowerRightSubmatrix X) a b hab)
                  (I.map (finCongr hlen).toEmbedding)).det := by
              rw [det_principalSubmatrix, det_principalSubmatrix, hcs]
              exact Matrix.principalMinor_submatrix _ (finCongr hlen).toEmbedding I
            exact hdet_eq ▸ hdet
      have hm1 : 1 ≤ m₀ + 2 := by omega
      obtain ⟨I_full, hI_full, hdet_full⟩ :=
        hcond ⟨0, hm1⟩ ⟨m₀ + 2 - 1, by omega⟩ (Fin.le_def.mpr (Nat.zero_le _))
      have hcs_full := consecutiveSubmatrix_zero_last X hm1
      have hlen_full : (⟨m₀ + 2 - 1, by omega⟩ : Fin (m₀ + 2)).val -
          (⟨0, hm1⟩ : Fin (m₀ + 2)).val + 1 = m₀ + 2 := by dsimp
      rw [hcs_full, isInnerSaturatedIndexSet_submatrix_finCongr] at hI_full
      let I₀ : Finset (Fin (m₀ + 2)) := I_full.map (finCongr hlen_full).toEmbedding
      have hdet₀ : 0 ≤ (principalSubmatrix X I₀).det := by
        have hdet_eq : (principalSubmatrix
            (consecutiveSubmatrix X ⟨0, hm1⟩ ⟨m₀ + 2 - 1, by omega⟩
              (Fin.le_def.mpr (Nat.zero_le _))) I_full).det = (principalSubmatrix X I₀).det := by
          rw [det_principalSubmatrix, det_principalSubmatrix, hcs_full]
          exact Matrix.principalMinor_submatrix X (finCongr hlen_full).toEmbedding I_full
        exact hdet_eq ▸ hdet_full
      by_cases huA : IsUnit (interiorSubmatrix X)
      · have hA_pd :=
          (posSemidef_interiorSubmatrix_of_upperLeftSubmatrix h1).posDef_iff_isUnit.mpr huA
        have hI₀_univ : I₀ = Finset.univ :=
          (isInnerSaturatedIndexSet_iff_eq_univ_of_isUnit_interiorSubmatrix huA).mp hI_full
        have hdet_univ : X.principalMinor Finset.univ = X.det := by
          rw [← det_principalSubmatrix, principalSubmatrix_univ, Matrix.det_submatrix_equiv_self]
        rw [det_principalSubmatrix, hI₀_univ, hdet_univ] at hdet₀
        exact posSemidef_of_consecutive_and_interior_posDef' (by omega) hX h1 h2 hA_pd hdet₀
      · rw [sylvester_posSemidef_iff hX]; intro I' _
        by_cases hborder : borderIndices (m₀ + 2) ⊆ I'
        · have h1_I' := posSemidef_upperLeftSubmatrix_principalSubmatrix (by omega) hborder h1
          have h2_I' := posSemidef_lowerRightSubmatrix_principalSubmatrix (by omega) hborder h2
          by_cases huJ' : IsUnit (principalSubmatrix X (I' ∩ innerIndices (m₀ + 2)))
          · obtain ⟨J'', hJ'J'', hJ''⟩ := exists_isInnerColBasis_superset X
              Finset.inter_subset_right
              (linearIndependent_of_isUnit_principalSubmatrix Finset.inter_subset_right huJ')
            let I'' := borderIndices (m₀ + 2) ∪ J''
            have hI'' : IsInnerSaturatedIndexSet X I'' :=
              (isInnerSaturatedIndexSet_def X I'').mpr ⟨J'', hJ'', rfl⟩
            have hsub_I'' : I' ⊆ I'' := fun x hx ↦ by
              rcases Finset.mem_union.mp (borderIndices_union_innerIndices (m₀ + 2) ▸
                Finset.mem_univ x) with hbx | hix
              · exact Finset.mem_union_left _ hbx
              · exact Finset.mem_union_right _ (hJ'J'' (Finset.mem_inter.mpr ⟨hx, hix⟩))
            obtain ⟨k, hk, hk_det⟩ :=
              exists_pos_mul_det_of_isInnerSaturatedIndexSet hX h1 h2 hI'' hI_full
            have hb'' := (isInnerSaturatedIndexSet_iff.mp hI'').1
            have hpsd_I'' := posSemidef_of_consecutive_and_interior_posDef'
              (two_le_card_of_isInnerSaturatedIndexSet (by omega) hI'')
              (isSymm_principalSubmatrix hX I'')
              (posSemidef_upperLeftSubmatrix_principalSubmatrix (by omega) hb'' h1)
              (posSemidef_lowerRightSubmatrix_principalSubmatrix (by omega) hb'' h2)
              (posDef_interiorSubmatrix_principalSubmatrix_of_isInnerSaturatedIndexSet (by omega)
                hX hI'' (posSemidef_interiorSubmatrix_of_upperLeftSubmatrix h1))
              (hk_det ▸ mul_nonneg hk.le hdet₀)
            obtain ⟨K, hK⟩ := exists_map_orderEmbOfFin_eq_of_subset hsub_I''
            rw [← hK, ← Matrix.det_submatrix_equiv_self (finCongr (Finset.card_map _).symm),
              ← principalSubmatrix_principalSubmatrix]
            exact (posSemidef_principalSubmatrix hpsd_I'' K).det_nonneg
          · have hnu_int : ¬ IsUnit (interiorSubmatrix (principalSubmatrix X I')) := by
              rw [interiorSubmatrix_principalSubmatrix_of_borderIndices_subset X (by omega) hborder,
                Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self,
                ← Matrix.isUnit_iff_isUnit_det]
              exact huJ'
            rw [det_eq_zero_of_not_isUnit_interiorSubmatrix
              (isSymm_principalSubmatrix hX I') h1_I' h2_I' hnu_int]
        · rw [borderIndices_eq_pair (by omega), Finset.insert_subset_iff,
            Finset.singleton_subset_iff] at hborder
          push Not at hborder
          by_cases h0_in : (⟨0, by omega⟩ : Fin (m₀ + 2)) ∈ I'
          · have hlast_out := hborder h0_in
            have hlt : ∀ r : Fin #I', (I'.orderEmbOfFin rfl r).val < m₀ + 1 := fun r ↦ by
              have hne : I'.orderEmbOfFin rfl r ≠ ⟨m₀ + 1, by omega⟩ :=
                fun heq ↦ hlast_out (heq ▸ Finset.orderEmbOfFin_mem I' rfl r)
              have := (I'.orderEmbOfFin rfl r).isLt
              by_contra hge; exact hne (Fin.ext (by dsimp; omega))
            have hsub : principalSubmatrix X I' = (upperLeftSubmatrix X).submatrix
                (fun r ↦ ⟨(I'.orderEmbOfFin rfl r).val, hlt r⟩)
                (fun r ↦ ⟨(I'.orderEmbOfFin rfl r).val, hlt r⟩) := by
              ext; rw [principalSubmatrix_apply, Matrix.submatrix_apply, upperLeftSubmatrix_apply]
            rw [hsub]; exact (h1.submatrix _).det_nonneg
          · have hpos : ∀ r : Fin #I', 0 < (I'.orderEmbOfFin rfl r).val := fun r ↦ by
              have hne : I'.orderEmbOfFin rfl r ≠ ⟨0, by omega⟩ :=
                fun heq ↦ h0_in (heq ▸ Finset.orderEmbOfFin_mem I' rfl r)
              by_contra hle; exact hne (Fin.ext (by dsimp; omega))
            have hsub : principalSubmatrix X I' = (lowerRightSubmatrix X).submatrix
                (fun r ↦ ⟨(I'.orderEmbOfFin rfl r).val - 1, by
                  have := (I'.orderEmbOfFin rfl r).isLt; omega⟩)
                (fun r ↦ ⟨(I'.orderEmbOfFin rfl r).val - 1, by
                  have := (I'.orderEmbOfFin rfl r).isLt; omega⟩) := by
              ext r s; simp only [principalSubmatrix_apply, Matrix.submatrix_apply,
                lowerRightSubmatrix_apply]
              congr 1 <;> exact Fin.ext (by have := hpos r; have := hpos s; dsimp; omega)
            rw [hsub]; exact (h2.submatrix _).det_nonneg

/-- **Stronger Sylvester's criterion for positive semidefinite matrices (TFAE)**. -/
theorem tfae_posSemidef_innerSaturated {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.IsSymm) :
    [X.PosSemidef,
     ∀ (a b : Fin m) (hab : a ≤ b), ∃ I,
       IsInnerSaturatedIndexSet (consecutiveSubmatrix X a b hab) I ∧
       0 ≤ (principalSubmatrix (consecutiveSubmatrix X a b hab) I).det,
     ∀ (a b : Fin m) (hab : a ≤ b) (I : Finset (Fin (b.val - a.val + 1))),
       IsInnerSaturatedIndexSet (consecutiveSubmatrix X a b hab) I →
       0 ≤ (principalSubmatrix (consecutiveSubmatrix X a b hab) I).det].TFAE := by
  tfae_have 1 → 3 := fun hpsd a b hab I _ ↦
    (posSemidef_principalSubmatrix (posSemidef_consecutiveSubmatrix hpsd a b hab) I).det_nonneg
  tfae_have 3 → 2 := fun hall a b hab ↦ by
    obtain ⟨I, hI⟩ := exists_isInnerSaturatedIndexSet (consecutiveSubmatrix X a b hab)
    exact ⟨I, hI, hall a b hab I hI⟩
  tfae_have 2 → 1 := posSemidef_of_exists_innerSaturated_det_nonneg hX
  tfae_finish

/-- Equivalence between `X.PosSemidef` and nonnegativity of one inner-saturated determinant for
every consecutive principal submatrix of `X`. -/
theorem posSemidef_iff_exists_innerSaturated_det_nonneg {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsSymm) :
    X.PosSemidef ↔
      ∀ (a b : Fin m) (hab : a ≤ b), ∃ I,
        IsInnerSaturatedIndexSet (consecutiveSubmatrix X a b hab) I ∧
        0 ≤ (principalSubmatrix (consecutiveSubmatrix X a b hab) I).det :=
  (tfae_posSemidef_innerSaturated hX).out 1 2

/-- Equivalence between `X.PosSemidef` and nonnegativity of all inner-saturated determinants for
every consecutive principal submatrix of `X`. -/
theorem posSemidef_iff_forall_innerSaturated_det_nonneg {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsSymm) :
    X.PosSemidef ↔
      ∀ (a b : Fin m) (hab : a ≤ b) (I : Finset (Fin (b.val - a.val + 1))),
        IsInnerSaturatedIndexSet (consecutiveSubmatrix X a b hab) I →
        0 ≤ (principalSubmatrix (consecutiveSubmatrix X a b hab) I).det :=
  (tfae_posSemidef_innerSaturated hX).out 1 3

end Papers.arxiv_2501_00894
