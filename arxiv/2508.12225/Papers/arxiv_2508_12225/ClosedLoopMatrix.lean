module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad T. Shahab, "Adaptive Control with Set-Point Tracking and Linear-like Closed-loop Behavior",
arXiv:2508.12225 (v1), https://arxiv.org/abs/2508.12225v1. Original paper copyright (c) 2025 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2508_12225.ControlLaw

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Closed-Loop Auxiliary State Matrix and Characteristic Polynomial

This module formalizes the closed-loop auxiliary state matrix $\mathcal{A}_{\theta^*}$ and its
characteristic polynomial identity from Section IV of Mohamad T. Shahab, *"Adaptive Control with
Set-Point Tracking and Linear-like Closed-loop Behavior"* (`arXiv:2508.12225v1`):

1. **Closed-loop auxiliary matrix $\mathcal{A}_{\theta^*}$ (`closedLoopAuxMatrix`)**: the
   $(2n+1) \times (2n+1)$ companion-like matrix (`\label{A_mat1}`, lines 975–992).
2. **Characteristic polynomial identity (`charpoly_closedLoopAuxMatrix_eq_bezout`,
   `charpoly_closedLoopAuxMatrix`)**: algebraic determinant evaluation via block column elimination
   showing $\det(z I_{2n+1} - \mathcal{A}_{\theta^*}) =
   z^{n+1}\overline{\mathbf{A}}_{\theta^*}(z^{-1}) z^n\mathbf{L}_{\theta^*}(z^{-1}) +
   z^n\mathbf{B}_{\theta^*}(z^{-1}) z^{n+1}\mathbf{P}_{\theta^*}(z^{-1}) =
   z^{2n+1}\mathbf{A}^*(z^{-1})$ for coprime $\theta^*$ (lines 1003–1026).

## Main declarations

- `Papers.arxiv_2508_12225.closedLoopAuxMatrix`,
  `Papers.arxiv_2508_12225.closedLoopAuxMatrix_def`,
  `Papers.arxiv_2508_12225.closedLoopAuxMatrix_zero`,
  `Papers.arxiv_2508_12225.closedLoopAuxMatrix_mid`,
  `Papers.arxiv_2508_12225.closedLoopAuxMatrix_shift`,
  `Papers.arxiv_2508_12225.charpoly_closedLoopAuxMatrix_eq_bezout`,
  `Papers.arxiv_2508_12225.charpoly_closedLoopAuxMatrix`.

## Source correspondence

- `cdc25_pp_arxiv_v1.tex` (`arXiv:2508.12225v1`):
  - Section IV (`\label{A_mat1}`, lines 974–1026): `closedLoopAuxMatrix`,
    `charpoly_closedLoopAuxMatrix_eq_bezout`, `charpoly_closedLoopAuxMatrix`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Polynomial
open scoped BigOperators Matrix

namespace Papers.arxiv_2508_12225

/-! ### 1. Closed-Loop Auxiliary State Matrix and Characteristic Polynomial -/

section ClosedLoopMatrixDef

/-- $(2n+1) \times (2n+1)$ closed-loop auxiliary state matrix $\mathcal{A}_{\theta^*}$. -/
def closedLoopAuxMatrix (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
  Matrix.of fun i k ↦
    if i.1 = 0 then θstar k
    else if i.1 = n + 1 then controlGainVec n aStar θstar k
    else if k.1 + 1 = i.1 then 1
    else 0

/-- Definitional unfolding of `closedLoopAuxMatrix`. -/
theorem closedLoopAuxMatrix_def (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    closedLoopAuxMatrix n aStar θstar = Matrix.of fun i k ↦
      if i.1 = 0 then θstar k
      else if i.1 = n + 1 then controlGainVec n aStar θstar k
      else if k.1 + 1 = i.1 then 1
      else 0 := by
  rw [closedLoopAuxMatrix]

@[simp]
lemma closedLoopAuxMatrix_zero (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) (k : Fin (2 * n + 1)) :
    closedLoopAuxMatrix n aStar θstar 0 k = θstar k := by
  rw [closedLoopAuxMatrix_def, Matrix.of_apply]
  simp

@[simp]
lemma closedLoopAuxMatrix_mid {n : ℕ} (hn : 0 < n) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) (k : Fin (2 * n + 1)) :
    closedLoopAuxMatrix n aStar θstar ⟨n + 1, by omega⟩ k =
      controlGainVec n aStar θstar k := by
  rw [closedLoopAuxMatrix_def, Matrix.of_apply]
  have h0 : n + 1 ≠ 0 := by omega
  simp only [h0, ↓reduceIte]

@[simp]
lemma closedLoopAuxMatrix_shift {n : ℕ} {aStar : Fin (2 * n + 1) → ℝ}
    {θstar : EuclideanSpace ℝ (Fin (2 * n + 1))} {i k : Fin (2 * n + 1)}
    (hi0 : i.1 ≠ 0) (himid : i.1 ≠ n + 1) :
    closedLoopAuxMatrix n aStar θstar i k = if k.1 + 1 = i.1 then 1 else 0 := by
  rw [closedLoopAuxMatrix_def, Matrix.of_apply]
  simp only [hi0, himid, ↓reduceIte]

private lemma charmatrix_entry {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    M.charmatrix i j = (if i = j then X else 0) - C (M i j) := by
  rw [Matrix.charmatrix_apply]
  simp [Matrix.diagonal_apply]

private def colElimMat (n : ℕ) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (Polynomial ℝ) :=
  Matrix.of fun j k ↦
    if (j.1 ≤ n ∧ k.1 ≤ n ∧ j.1 ≤ k.1) ∨ (n + 1 ≤ j.1 ∧ n + 1 ≤ k.1 ∧ j.1 ≤ k.1) then
      X ^ (k.1 - j.1)
    else 0

private lemma det_colElimMat (n : ℕ) : (colElimMat n).det = 1 := by
  have htri : (colElimMat n).BlockTriangular id := by
    intro j k hkj
    simp only [id_eq, Fin.lt_def] at hkj
    rw [colElimMat, Matrix.of_apply]
    have hcond : ¬ ((j.1 ≤ n ∧ k.1 ≤ n ∧ j.1 ≤ k.1) ∨
        (n + 1 ≤ j.1 ∧ n + 1 ≤ k.1 ∧ j.1 ≤ k.1)) := by omega
    simp only [hcond, ↓reduceIte]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  rw [colElimMat, Matrix.of_apply]
  have hcond : (k.1 ≤ n ∧ k.1 ≤ n ∧ k.1 ≤ k.1) ∨
      (n + 1 ≤ k.1 ∧ n + 1 ≤ k.1 ∧ k.1 ≤ k.1) := by omega
  simp only [hcond, ↓reduceIte, Nat.sub_self, pow_zero]

private lemma charmatrix_mul_colElim_top_left {n : ℕ}
    (aStar : Fin (2 * n + 1) → ℝ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1)))
    {i k : Fin (2 * n + 1)} (hi1 : 1 ≤ i.1) (hin : i.1 ≤ n) (hk : k.1 ≤ n) :
    ((closedLoopAuxMatrix n aStar θstar).charmatrix * colElimMat n) i k =
      if k.1 = i.1 - 1 then (-1 : Polynomial ℝ) else 0 := by
  rw [Matrix.mul_apply]
  let im1 : Fin (2 * n + 1) := ⟨i.1 - 1, by omega⟩
  have hne : im1 ≠ i := Fin.ne_of_val_ne (by dsimp [im1]; omega)
  have hsum : (∑ j : Fin (2 * n + 1),
      (closedLoopAuxMatrix n aStar θstar).charmatrix i j * colElimMat n j k) =
      (closedLoopAuxMatrix n aStar θstar).charmatrix i im1 * colElimMat n im1 k +
        (closedLoopAuxMatrix n aStar θstar).charmatrix i i * colElimMat n i k := by
    refine Finset.sum_eq_add im1 i hne (fun j _ hj ↦ ?_)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
    have hj1 : j.1 ≠ i.1 - 1 := fun h ↦ hj.1 (Fin.ext h)
    have hj2 : i ≠ j := hj.2.symm
    rw [charmatrix_entry, closedLoopAuxMatrix_shift (by omega) (by omega)]
    have hshift : j.1 + 1 ≠ i.1 := by omega
    simp only [hj2, ↓reduceIte, hshift, map_zero, sub_self, zero_mul]
  rw [hsum]
  have hM1 : (closedLoopAuxMatrix n aStar θstar).charmatrix i im1 = -1 := by
    rw [charmatrix_entry, closedLoopAuxMatrix_shift (by omega) (by omega)]
    have hshift : im1.1 + 1 = i.1 := by dsimp [im1]; omega
    simp only [hne.symm, ↓reduceIte, hshift, map_one, zero_sub]
  have hM2 : (closedLoopAuxMatrix n aStar θstar).charmatrix i i = X := by
    rw [charmatrix_entry, closedLoopAuxMatrix_shift (by omega) (by omega)]
    have hshift : i.1 + 1 ≠ i.1 := by omega
    simp only [↓reduceIte, hshift, map_zero, sub_zero]
  rw [hM1, hM2, colElimMat, Matrix.of_apply, Matrix.of_apply]
  by_cases hlt : k.1 < i.1 - 1
  · have hc1 : ¬ ((im1.1 ≤ n ∧ k.1 ≤ n ∧ im1.1 ≤ k.1) ∨
        (n + 1 ≤ im1.1 ∧ n + 1 ≤ k.1 ∧ im1.1 ≤ k.1)) := by dsimp [im1]; omega
    have hc2 : ¬ ((i.1 ≤ n ∧ k.1 ≤ n ∧ i.1 ≤ k.1) ∨
        (n + 1 ≤ i.1 ∧ n + 1 ≤ k.1 ∧ i.1 ≤ k.1)) := by omega
    have hne_k : k.1 ≠ i.1 - 1 := by omega
    simp only [hc1, hc2, hne_k, ↓reduceIte, mul_zero, add_zero]
  · by_cases heq : k.1 = i.1 - 1
    · have hc1 : (im1.1 ≤ n ∧ k.1 ≤ n ∧ im1.1 ≤ k.1) ∨
          (n + 1 ≤ im1.1 ∧ n + 1 ≤ k.1 ∧ im1.1 ≤ k.1) := by dsimp [im1]; omega
      have hc2 : ¬ ((i.1 ≤ n ∧ k.1 ≤ n ∧ i.1 ≤ k.1) ∨
          (n + 1 ≤ i.1 ∧ n + 1 ≤ k.1 ∧ i.1 ≤ k.1)) := by omega
      have hsub : k.1 - im1.1 = 0 := by dsimp [im1]; omega
      simp only [hc1, hc2, ↓reduceIte, hsub, pow_zero, mul_one, mul_zero, add_zero]
      simp only [heq, ↓reduceIte]
    · have hc1 : (im1.1 ≤ n ∧ k.1 ≤ n ∧ im1.1 ≤ k.1) ∨
          (n + 1 ≤ im1.1 ∧ n + 1 ≤ k.1 ∧ im1.1 ≤ k.1) := by dsimp [im1]; omega
      have hc2 : (i.1 ≤ n ∧ k.1 ≤ n ∧ i.1 ≤ k.1) ∨
          (n + 1 ≤ i.1 ∧ n + 1 ≤ k.1 ∧ i.1 ≤ k.1) := by omega
      simp only [hc1, hc2, ↓reduceIte, neg_one_mul]
      simp only [heq, ↓reduceIte]
      have hexp : k.1 - im1.1 = (k.1 - i.1) + 1 := by dsimp [im1]; omega
      rw [hexp, pow_succ', neg_add_cancel]

private lemma charmatrix_mul_colElim_top_right {n : ℕ}
    (aStar : Fin (2 * n + 1) → ℝ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1)))
    {i k : Fin (2 * n + 1)} (hi1 : 1 ≤ i.1) (hin : i.1 ≤ n) (hk : n + 1 ≤ k.1) :
    ((closedLoopAuxMatrix n aStar θstar).charmatrix * colElimMat n) i k = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hjn : j.1 ≤ n
  · rw [colElimMat, Matrix.of_apply]
    have hc : ¬ ((j.1 ≤ n ∧ k.1 ≤ n ∧ j.1 ≤ k.1) ∨
        (n + 1 ≤ j.1 ∧ n + 1 ≤ k.1 ∧ j.1 ≤ k.1)) := by omega
    simp only [hc, ↓reduceIte, mul_zero]
  · rw [charmatrix_entry, closedLoopAuxMatrix_shift (by omega) (by omega)]
    have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
    have hshift : j.1 + 1 ≠ i.1 := by omega
    simp only [hne, hshift, ↓reduceIte, map_zero, sub_self, zero_mul]

private lemma charmatrix_mul_colElim_bot_left {n : ℕ}
    (aStar : Fin (2 * n + 1) → ℝ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1)))
    {i k : Fin (2 * n + 1)} (hi : n + 2 ≤ i.1) (hk : k.1 ≤ n) :
    ((closedLoopAuxMatrix n aStar θstar).charmatrix * colElimMat n) i k = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hjn : j.1 ≤ n
  · rw [charmatrix_entry, closedLoopAuxMatrix_shift (by omega) (by omega)]
    have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
    have hshift : j.1 + 1 ≠ i.1 := by omega
    simp only [hne, hshift, ↓reduceIte, map_zero, sub_self, zero_mul]
  · rw [colElimMat, Matrix.of_apply]
    have hc : ¬ ((j.1 ≤ n ∧ k.1 ≤ n ∧ j.1 ≤ k.1) ∨
        (n + 1 ≤ j.1 ∧ n + 1 ≤ k.1 ∧ j.1 ≤ k.1)) := by omega
    simp only [hc, ↓reduceIte, mul_zero]

private lemma charmatrix_mul_colElim_bot_right {n : ℕ}
    (aStar : Fin (2 * n + 1) → ℝ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1)))
    {i k : Fin (2 * n + 1)} (hi : n + 2 ≤ i.1) (hk : n + 1 ≤ k.1) :
    ((closedLoopAuxMatrix n aStar θstar).charmatrix * colElimMat n) i k =
      if k.1 = i.1 - 1 then (-1 : Polynomial ℝ) else 0 := by
  rw [Matrix.mul_apply]
  let im1 : Fin (2 * n + 1) := ⟨i.1 - 1, by omega⟩
  have hne : im1 ≠ i := Fin.ne_of_val_ne (by dsimp [im1]; omega)
  have hsum : (∑ j : Fin (2 * n + 1),
      (closedLoopAuxMatrix n aStar θstar).charmatrix i j * colElimMat n j k) =
      (closedLoopAuxMatrix n aStar θstar).charmatrix i im1 * colElimMat n im1 k +
        (closedLoopAuxMatrix n aStar θstar).charmatrix i i * colElimMat n i k := by
    refine Finset.sum_eq_add im1 i hne (fun j _ hj ↦ ?_)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
    have hj1 : j.1 ≠ i.1 - 1 := fun h ↦ hj.1 (Fin.ext h)
    have hj2 : i ≠ j := hj.2.symm
    rw [charmatrix_entry, closedLoopAuxMatrix_shift (by omega) (by omega)]
    have hshift : j.1 + 1 ≠ i.1 := by omega
    simp only [hj2, ↓reduceIte, hshift, map_zero, sub_self, zero_mul]
  rw [hsum]
  have hM1 : (closedLoopAuxMatrix n aStar θstar).charmatrix i im1 = -1 := by
    rw [charmatrix_entry, closedLoopAuxMatrix_shift (by omega) (by omega)]
    have hshift : im1.1 + 1 = i.1 := by dsimp [im1]; omega
    simp only [hne.symm, ↓reduceIte, hshift, map_one, zero_sub]
  have hM2 : (closedLoopAuxMatrix n aStar θstar).charmatrix i i = X := by
    rw [charmatrix_entry, closedLoopAuxMatrix_shift (by omega) (by omega)]
    have hshift : i.1 + 1 ≠ i.1 := by omega
    simp only [↓reduceIte, hshift, map_zero, sub_zero]
  rw [hM1, hM2, colElimMat, Matrix.of_apply, Matrix.of_apply]
  by_cases hlt : k.1 < i.1 - 1
  · have hc1 : ¬ ((im1.1 ≤ n ∧ k.1 ≤ n ∧ im1.1 ≤ k.1) ∨
        (n + 1 ≤ im1.1 ∧ n + 1 ≤ k.1 ∧ im1.1 ≤ k.1)) := by dsimp [im1]; omega
    have hc2 : ¬ ((i.1 ≤ n ∧ k.1 ≤ n ∧ i.1 ≤ k.1) ∨
        (n + 1 ≤ i.1 ∧ n + 1 ≤ k.1 ∧ i.1 ≤ k.1)) := by omega
    have hne_k : k.1 ≠ i.1 - 1 := by omega
    simp only [hc1, hc2, hne_k, ↓reduceIte, mul_zero, add_zero]
  · by_cases heq : k.1 = i.1 - 1
    · have hc1 : (im1.1 ≤ n ∧ k.1 ≤ n ∧ im1.1 ≤ k.1) ∨
          (n + 1 ≤ im1.1 ∧ n + 1 ≤ k.1 ∧ im1.1 ≤ k.1) := by dsimp [im1]; omega
      have hc2 : ¬ ((i.1 ≤ n ∧ k.1 ≤ n ∧ i.1 ≤ k.1) ∨
          (n + 1 ≤ i.1 ∧ n + 1 ≤ k.1 ∧ i.1 ≤ k.1)) := by omega
      have hsub : k.1 - im1.1 = 0 := by dsimp [im1]; omega
      simp only [hc1, hc2, ↓reduceIte, hsub, pow_zero, mul_one, mul_zero, add_zero]
      simp only [heq, ↓reduceIte]
    · have hc1 : (im1.1 ≤ n ∧ k.1 ≤ n ∧ im1.1 ≤ k.1) ∨
          (n + 1 ≤ im1.1 ∧ n + 1 ≤ k.1 ∧ im1.1 ≤ k.1) := by dsimp [im1]; omega
      have hc2 : (i.1 ≤ n ∧ k.1 ≤ n ∧ i.1 ≤ k.1) ∨
          (n + 1 ≤ i.1 ∧ n + 1 ≤ k.1 ∧ i.1 ≤ k.1) := by omega
      simp only [hc1, hc2, ↓reduceIte, neg_one_mul]
      simp only [heq, ↓reduceIte]
      have hexp : k.1 - im1.1 = (k.1 - i.1) + 1 := by dsimp [im1]; omega
      rw [hexp, pow_succ', neg_add_cancel]

private lemma sum_charmatrix_mul_colElim_eq_range (n : ℕ)
    (aStar : Fin (2 * n + 1) → ℝ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1)))
    (i k : Fin (2 * n + 1)) :
    (∑ j : Fin (2 * n + 1),
      (closedLoopAuxMatrix n aStar θstar).charmatrix i j * colElimMat n j k) =
      ∑ m ∈ Finset.range (2 * n + 1),
        if hm : m < 2 * n + 1 then
          (closedLoopAuxMatrix n aStar θstar).charmatrix i ⟨m, hm⟩ *
            colElimMat n ⟨m, hm⟩ k
        else 0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [j.isLt, ↓reduceDIte]

private lemma charmatrix_mul_colElim_entry0_n (n : ℕ)
    (aStar : Fin (2 * n + 1) → ℝ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    ((closedLoopAuxMatrix n aStar θstar).charmatrix * colElimMat n)
      ⟨0, Nat.succ_pos _⟩ ⟨n, by omega⟩ = auxDenomPoly n θstar := by
  rw [Matrix.mul_apply, auxDenomPoly_def]
  have hsplit : (∑ j : Fin (2 * n + 1),
      (closedLoopAuxMatrix n aStar θstar).charmatrix ⟨0, Nat.succ_pos _⟩ j *
        colElimMat n j ⟨n, by omega⟩) =
      ∑ j : Fin (n + 1),
        (closedLoopAuxMatrix n aStar θstar).charmatrix ⟨0, Nat.succ_pos _⟩ ⟨j.1, by omega⟩ *
          X ^ (n - j.1) := by
    let f : ℕ → Polynomial ℝ := fun m ↦
      if hm : m < 2 * n + 1 then
        (closedLoopAuxMatrix n aStar θstar).charmatrix ⟨0, Nat.succ_pos _⟩ ⟨m, hm⟩ *
          colElimMat n ⟨m, hm⟩ ⟨n, by omega⟩
      else 0
    rw [sum_charmatrix_mul_colElim_eq_range,
      show Finset.range (2 * n + 1) = Finset.range ((n + 1) + n) by congr 1; ring,
      Finset.sum_range_add]
    have htail : ∑ m ∈ Finset.range n, f (n + 1 + m) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_lt : m < n := Finset.mem_range.mp hm
      have hlt : n + 1 + m < 2 * n + 1 := by omega
      simp only [f, hlt, ↓reduceDIte, colElimMat, Matrix.of_apply]
      have hc : ¬ ((n + 1 + m ≤ n ∧ n ≤ n ∧ n + 1 + m ≤ n) ∨
          (n + 1 ≤ n + 1 + m ∧ n + 1 ≤ n ∧ n + 1 + m ≤ n)) := by omega
      simp only [hc, ↓reduceIte, mul_zero]
    rw [htail, add_zero, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.1 < 2 * n + 1 := by omega
    simp only [hj, ↓reduceDIte, colElimMat, Matrix.of_apply]
    have hc : (j.1 ≤ n ∧ n ≤ n ∧ j.1 ≤ n) ∨ (n + 1 ≤ j.1 ∧ n + 1 ≤ n ∧ j.1 ≤ n) := by omega
    simp only [hc, ↓reduceIte]
  rw [hsplit, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : (closedLoopAuxMatrix n aStar θstar).charmatrix ⟨0, Nat.succ_pos _⟩
      ⟨(0 : Fin (n + 1)).1, by omega⟩ * X ^ (n - (0 : Fin (n + 1)).1) =
      X ^ (n + 1) - C (auxA n θstar 0) * X ^ (n - (0 : Fin (n + 1)).1) := by
    rw [charmatrix_entry, Fin.zero_eta, closedLoopAuxMatrix_zero]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.zero_eta, ↓reduceIte, Nat.sub_zero, sub_mul,
      ← pow_succ', auxA_def]
  rw [h0]
  have hrest : (∑ i : Fin n,
      (closedLoopAuxMatrix n aStar θstar).charmatrix ⟨0, Nat.succ_pos _⟩ ⟨i.succ.1, by omega⟩ *
        X ^ (n - i.succ.1)) =
      -∑ i : Fin n, C (auxA n θstar i.succ) * X ^ (n - i.succ.1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [charmatrix_entry, Fin.zero_eta, closedLoopAuxMatrix_zero]
    have hne : (0 : Fin (2 * n + 1)) ≠ ⟨i.succ.1, by omega⟩ :=
      Fin.ne_of_val_ne (by simp)
    simp only [hne, ↓reduceIte, zero_sub, neg_mul, auxA_def]
  rw [hrest]
  abel

private lemma charmatrix_mul_colElim_entry0_2n {n : ℕ} (hn : 0 < n)
    (aStar : Fin (2 * n + 1) → ℝ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    ((closedLoopAuxMatrix n aStar θstar).charmatrix * colElimMat n)
      ⟨0, Nat.succ_pos _⟩ ⟨2 * n, by omega⟩ = -auxNumerPoly n θstar := by
  rw [Matrix.mul_apply, auxNumerPoly_def]
  have hsplit : (∑ j : Fin (2 * n + 1),
      (closedLoopAuxMatrix n aStar θstar).charmatrix ⟨0, Nat.succ_pos _⟩ j *
        colElimMat n j ⟨2 * n, by omega⟩) =
      ∑ r : Fin n,
        (closedLoopAuxMatrix n aStar θstar).charmatrix ⟨0, Nat.succ_pos _⟩
          ⟨(n + 1) + r.1, by omega⟩ * X ^ (n - 1 - r.1) := by
    let f : ℕ → Polynomial ℝ := fun m ↦
      if hm : m < 2 * n + 1 then
        (closedLoopAuxMatrix n aStar θstar).charmatrix ⟨0, Nat.succ_pos _⟩ ⟨m, hm⟩ *
          colElimMat n ⟨m, hm⟩ ⟨2 * n, by omega⟩
      else 0
    rw [sum_charmatrix_mul_colElim_eq_range,
      show Finset.range (2 * n + 1) = Finset.range ((n + 1) + n) by congr 1; ring,
      Finset.sum_range_add]
    have hhead : ∑ m ∈ Finset.range (n + 1), f m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_lt : m < n + 1 := Finset.mem_range.mp hm
      have hlt : m < 2 * n + 1 := by omega
      simp only [f, hlt, ↓reduceDIte, colElimMat, Matrix.of_apply]
      have hc : ¬ ((m ≤ n ∧ 2 * n ≤ n ∧ m ≤ 2 * n) ∨
          (n + 1 ≤ m ∧ n + 1 ≤ 2 * n ∧ m ≤ 2 * n)) := by omega
      simp only [hc, ↓reduceIte, mul_zero]
    rw [hhead, zero_add, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr : n + 1 + r.1 < 2 * n + 1 := by omega
    simp only [hr, ↓reduceDIte, colElimMat, Matrix.of_apply]
    have hc : (n + 1 + r.1 ≤ n ∧ 2 * n ≤ n ∧ n + 1 + r.1 ≤ 2 * n) ∨
        (n + 1 ≤ n + 1 + r.1 ∧ n + 1 ≤ 2 * n ∧ n + 1 + r.1 ≤ 2 * n) := by omega
    simp only [hc, ↓reduceIte]
    have hexp : 2 * n - (n + 1 + r.1) = n - 1 - r.1 := by
      have hr_lt : r.1 < n := r.isLt
      rw [show 2 * n = n + n by ring]
      omega
    rw [hexp]
  rw [hsplit, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [charmatrix_entry, Fin.zero_eta, closedLoopAuxMatrix_zero]
  have hne : (0 : Fin (2 * n + 1)) ≠ ⟨(n + 1) + r.1, by omega⟩ :=
    Fin.ne_of_val_ne (by simp; omega)
  simp only [hne, ↓reduceIte, zero_sub, neg_mul, auxB_def]

private lemma charmatrix_mul_colElim_entryMid_n {n : ℕ} (hn : 0 < n)
    (aStar : Fin (2 * n + 1) → ℝ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    ((closedLoopAuxMatrix n aStar θstar).charmatrix * colElimMat n)
      ⟨n + 1, by omega⟩ ⟨n, by omega⟩ = controllerPPoly n aStar θstar := by
  rw [Matrix.mul_apply, controllerPPoly_def]
  have hsplit : (∑ j : Fin (2 * n + 1),
      (closedLoopAuxMatrix n aStar θstar).charmatrix ⟨n + 1, by omega⟩ j *
        colElimMat n j ⟨n, by omega⟩) =
      ∑ j : Fin (n + 1),
        (closedLoopAuxMatrix n aStar θstar).charmatrix ⟨n + 1, by omega⟩ ⟨j.1, by omega⟩ *
          X ^ (n - j.1) := by
    let f : ℕ → Polynomial ℝ := fun m ↦
      if hm : m < 2 * n + 1 then
        (closedLoopAuxMatrix n aStar θstar).charmatrix ⟨n + 1, by omega⟩ ⟨m, hm⟩ *
          colElimMat n ⟨m, hm⟩ ⟨n, by omega⟩
      else 0
    rw [sum_charmatrix_mul_colElim_eq_range,
      show Finset.range (2 * n + 1) = Finset.range ((n + 1) + n) by congr 1; ring,
      Finset.sum_range_add]
    have htail : ∑ m ∈ Finset.range n, f (n + 1 + m) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_lt : m < n := Finset.mem_range.mp hm
      have hlt : n + 1 + m < 2 * n + 1 := by omega
      simp only [f, hlt, ↓reduceDIte, colElimMat, Matrix.of_apply]
      have hc : ¬ ((n + 1 + m ≤ n ∧ n ≤ n ∧ n + 1 + m ≤ n) ∨
          (n + 1 ≤ n + 1 + m ∧ n + 1 ≤ n ∧ n + 1 + m ≤ n)) := by omega
      simp only [hc, ↓reduceIte, mul_zero]
    rw [htail, add_zero, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.1 < 2 * n + 1 := by omega
    simp only [hj, ↓reduceDIte, colElimMat, Matrix.of_apply]
    have hc : (j.1 ≤ n ∧ n ≤ n ∧ j.1 ≤ n) ∨ (n + 1 ≤ j.1 ∧ n + 1 ≤ n ∧ j.1 ≤ n) := by omega
    simp only [hc, ↓reduceIte]
  rw [hsplit]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [charmatrix_entry, closedLoopAuxMatrix_mid hn, controlGainVec_apply_castAdd]
  have hne : (⟨n + 1, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨j.1, by omega⟩ :=
    Fin.ne_of_val_ne (by simp; omega)
  simp only [hne, ↓reduceIte, zero_sub, map_neg, neg_neg]

private lemma charmatrix_mul_colElim_entryMid_2n {n : ℕ} (hn : 0 < n)
    (aStar : Fin (2 * n + 1) → ℝ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    ((closedLoopAuxMatrix n aStar θstar).charmatrix * colElimMat n)
      ⟨n + 1, by omega⟩ ⟨2 * n, by omega⟩ = controllerLPoly n aStar θstar := by
  rw [Matrix.mul_apply, controllerLPoly_def]
  have hsplit : (∑ j : Fin (2 * n + 1),
      (closedLoopAuxMatrix n aStar θstar).charmatrix ⟨n + 1, by omega⟩ j *
        colElimMat n j ⟨2 * n, by omega⟩) =
      ∑ r : Fin n,
        (closedLoopAuxMatrix n aStar θstar).charmatrix ⟨n + 1, by omega⟩
          ⟨(n + 1) + r.1, by omega⟩ * X ^ (n - 1 - r.1) := by
    let f : ℕ → Polynomial ℝ := fun m ↦
      if hm : m < 2 * n + 1 then
        (closedLoopAuxMatrix n aStar θstar).charmatrix ⟨n + 1, by omega⟩ ⟨m, hm⟩ *
          colElimMat n ⟨m, hm⟩ ⟨2 * n, by omega⟩
      else 0
    rw [sum_charmatrix_mul_colElim_eq_range,
      show Finset.range (2 * n + 1) = Finset.range ((n + 1) + n) by congr 1; ring,
      Finset.sum_range_add]
    have hhead : ∑ m ∈ Finset.range (n + 1), f m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_lt : m < n + 1 := Finset.mem_range.mp hm
      have hlt : m < 2 * n + 1 := by omega
      simp only [f, hlt, ↓reduceDIte, colElimMat, Matrix.of_apply]
      have hc : ¬ ((m ≤ n ∧ 2 * n ≤ n ∧ m ≤ 2 * n) ∨
          (n + 1 ≤ m ∧ n + 1 ≤ 2 * n ∧ m ≤ 2 * n)) := by omega
      simp only [hc, ↓reduceIte, mul_zero]
    rw [hhead, zero_add, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr : n + 1 + r.1 < 2 * n + 1 := by omega
    simp only [hr, ↓reduceDIte, colElimMat, Matrix.of_apply]
    have hc : (n + 1 + r.1 ≤ n ∧ 2 * n ≤ n ∧ n + 1 + r.1 ≤ 2 * n) ∨
        (n + 1 ≤ n + 1 + r.1 ∧ n + 1 ≤ 2 * n ∧ n + 1 + r.1 ≤ 2 * n) := by omega
    simp only [hc, ↓reduceIte]
    have hexp : 2 * n - (n + 1 + r.1) = n - 1 - r.1 := by
      have hr_lt : r.1 < n := r.isLt
      rw [show 2 * n = n + n by ring]
      omega
    rw [hexp]
  rw [hsplit]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : (closedLoopAuxMatrix (m + 1) aStar θstar).charmatrix ⟨m + 1 + 1, by omega⟩
      ⟨(m + 1 + 1) + (0 : Fin (m + 1)).1, by omega⟩ * X ^ (m + 1 - 1 - (0 : Fin (m + 1)).1) =
      X ^ (m + 1) + C (controllerLCoeff (m + 1) aStar θstar 0) *
        X ^ (m + 1 - 1 - (0 : Fin (m + 1)).1) := by
    rw [charmatrix_entry, closedLoopAuxMatrix_mid hn, controlGainVec_apply_natAdd]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, add_zero, ↓reduceIte, Nat.add_sub_cancel,
      Nat.sub_zero, map_neg, sub_neg_eq_add, add_mul, ← pow_succ']
  rw [h0]
  have hrest : (∑ i : Fin m,
      (closedLoopAuxMatrix (m + 1) aStar θstar).charmatrix ⟨m + 1 + 1, by omega⟩
        ⟨(m + 1 + 1) + i.succ.1, by omega⟩ * X ^ (m + 1 - 1 - i.succ.1)) =
      ∑ i : Fin m, C (controllerLCoeff (m + 1) aStar θstar i.succ) *
        X ^ (m + 1 - 1 - i.succ.1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [charmatrix_entry, closedLoopAuxMatrix_mid hn, controlGainVec_apply_natAdd]
    have hne : (⟨m + 1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1)) ≠
        ⟨(m + 1 + 1) + i.succ.1, by omega⟩ := Fin.ne_of_val_ne (by simp)
    simp only [hne, ↓reduceIte, zero_sub, map_neg, neg_neg]
  rw [hrest]
  abel

private def blockRowFn {n : ℕ} (hn : 0 < n) :
    (Fin n ⊕ Fin (n - 1)) ⊕ Fin 2 → Fin (2 * n + 1)
  | Sum.inl (Sum.inl r) => ⟨r.1 + 1, by omega⟩
  | Sum.inl (Sum.inr r) => ⟨n + 2 + r.1, by omega⟩
  | Sum.inr ⟨0, _⟩ => ⟨0, by omega⟩
  | Sum.inr ⟨1, _⟩ => ⟨n + 1, by omega⟩

private def blockColFn {n : ℕ} (hn : 0 < n) :
    (Fin n ⊕ Fin (n - 1)) ⊕ Fin 2 → Fin (2 * n + 1)
  | Sum.inl (Sum.inl r) => ⟨r.1, by omega⟩
  | Sum.inl (Sum.inr r) => ⟨n + 1 + r.1, by omega⟩
  | Sum.inr ⟨0, _⟩ => ⟨n, by omega⟩
  | Sum.inr ⟨1, _⟩ => ⟨2 * n, by omega⟩

private def blockRowEquiv {n : ℕ} (hn : 0 < n) :
    (Fin n ⊕ Fin (n - 1)) ⊕ Fin 2 ≃ Fin (2 * n + 1) :=
  Equiv.ofBijective (blockRowFn hn)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b hab ↦ by
        rcases a with (r | r) | ⟨k, hk⟩ <;> rcases b with (s | s) | ⟨l, hl⟩
        · dsimp only [blockRowFn] at hab; rw [Fin.mk.injEq] at hab
          exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (by omega))
        · dsimp only [blockRowFn] at hab; rw [Fin.mk.injEq] at hab; omega
        · interval_cases l <;> dsimp only [blockRowFn] at hab <;> rw [Fin.mk.injEq] at hab <;> omega
        · dsimp only [blockRowFn] at hab; rw [Fin.mk.injEq] at hab; omega
        · dsimp only [blockRowFn] at hab; rw [Fin.mk.injEq] at hab
          exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by omega))
        · interval_cases l <;> dsimp only [blockRowFn] at hab <;> rw [Fin.mk.injEq] at hab <;> omega
        · interval_cases k <;> dsimp only [blockRowFn] at hab <;> rw [Fin.mk.injEq] at hab <;> omega
        · interval_cases k <;> dsimp only [blockRowFn] at hab <;> rw [Fin.mk.injEq] at hab <;> omega
        · interval_cases k <;> interval_cases l <;>
            dsimp only [blockRowFn] at hab <;> rw [Fin.mk.injEq] at hab <;> trivial,
       by simp [Fintype.card_sum]; omega⟩)

private def blockColEquiv {n : ℕ} (hn : 0 < n) :
    (Fin n ⊕ Fin (n - 1)) ⊕ Fin 2 ≃ Fin (2 * n + 1) :=
  Equiv.ofBijective (blockColFn hn)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b hab ↦ by
        rcases a with (r | r) | ⟨k, hk⟩ <;> rcases b with (s | s) | ⟨l, hl⟩
        · dsimp only [blockColFn] at hab; rw [Fin.mk.injEq] at hab
          exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (by omega))
        · dsimp only [blockColFn] at hab; rw [Fin.mk.injEq] at hab; omega
        · interval_cases l <;> dsimp only [blockColFn] at hab <;> rw [Fin.mk.injEq] at hab <;> omega
        · dsimp only [blockColFn] at hab; rw [Fin.mk.injEq] at hab; omega
        · dsimp only [blockColFn] at hab; rw [Fin.mk.injEq] at hab
          exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by omega))
        · interval_cases l <;> dsimp only [blockColFn] at hab <;> rw [Fin.mk.injEq] at hab <;> omega
        · interval_cases k <;> dsimp only [blockColFn] at hab <;> rw [Fin.mk.injEq] at hab <;> omega
        · interval_cases k <;> dsimp only [blockColFn] at hab <;> rw [Fin.mk.injEq] at hab <;> omega
        · interval_cases k <;> interval_cases l <;>
            dsimp only [blockColFn] at hab <;> rw [Fin.mk.injEq] at hab <;> omega,
       by simp [Fintype.card_sum]; omega⟩)

private def cycleSplitEquiv {n : ℕ} (hn : 0 < n) :
    Fin (n + 1) ⊕ Fin n ≃ (Fin n ⊕ Fin (n - 1)) ⊕ Fin 2 :=
  Equiv.ofBijective
    (fun x ↦ match x with
      | Sum.inl k =>
        if hk : k.1 < n then Sum.inl (Sum.inl ⟨k.1, hk⟩) else Sum.inr ⟨0, by omega⟩
      | Sum.inr k =>
        if hk : k.1 < n - 1 then Sum.inl (Sum.inr ⟨k.1, hk⟩) else Sum.inr ⟨1, by omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b hab ↦ by
        rcases a with k | k <;> rcases b with l | l <;> dsimp only at hab
        · by_cases hk : k.1 < n <;> by_cases hl : l.1 < n
          · simp only [hk, hl, ↓reduceDIte, Sum.inl.injEq, Fin.mk.injEq] at hab
            exact congrArg Sum.inl (Fin.ext hab)
          · simp only [hk, hl, ↓reduceDIte, reduceCtorEq] at hab
          · simp only [hk, hl, ↓reduceDIte, reduceCtorEq] at hab
          · exact congrArg Sum.inl (Fin.ext (by omega))
        · by_cases hk : k.1 < n <;> by_cases hl : l.1 < n - 1 <;>
            simp [hk, hl] at hab
        · by_cases hk : k.1 < n - 1 <;> by_cases hl : l.1 < n <;>
            simp [hk, hl] at hab
        · by_cases hk : k.1 < n - 1 <;> by_cases hl : l.1 < n - 1
          · simp only [hk, hl, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq] at hab
            exact congrArg Sum.inr (Fin.ext hab)
          · simp only [hk, hl, ↓reduceDIte, reduceCtorEq] at hab
          · simp only [hk, hl, ↓reduceDIte, reduceCtorEq] at hab
          · exact congrArg Sum.inr (Fin.ext (by omega)),
       by simp [Fintype.card_sum]; omega⟩)

private lemma blockRowEquiv_apply {n : ℕ} (hn : 0 < n)
    (x : (Fin n ⊕ Fin (n - 1)) ⊕ Fin 2) :
    blockRowEquiv hn x = blockRowFn hn x := rfl

private lemma blockColEquiv_apply {n : ℕ} (hn : 0 < n)
    (x : (Fin n ⊕ Fin (n - 1)) ⊕ Fin 2) :
    blockColEquiv hn x = blockColFn hn x := rfl

private lemma cycleSplitEquiv_inl {n : ℕ} (hn : 0 < n) (k : Fin (n + 1)) :
    cycleSplitEquiv hn (Sum.inl k) =
      if hk : k.1 < n then Sum.inl (Sum.inl ⟨k.1, hk⟩) else Sum.inr ⟨0, by omega⟩ := rfl

private lemma cycleSplitEquiv_inr {n : ℕ} (hn : 0 < n) (k : Fin n) :
    cycleSplitEquiv hn (Sum.inr k) =
      if hk : k.1 < n - 1 then Sum.inl (Sum.inr ⟨k.1, hk⟩) else Sum.inr ⟨1, by omega⟩ := rfl

private lemma sign_blockColEquiv_trans_blockRowEquiv_symm {n : ℕ} (hn : 0 < n) :
    Equiv.Perm.sign ((blockColEquiv hn).trans (blockRowEquiv hn).symm) =
      (-1 : ℤˣ) ^ (2 * n - 1) := by
  let σ : Equiv.Perm ((Fin n ⊕ Fin (n - 1)) ⊕ Fin 2) :=
    (blockColEquiv hn).trans (blockRowEquiv hn).symm
  let eC : Fin (n + 1) ⊕ Fin n ≃ (Fin n ⊕ Fin (n - 1)) ⊕ Fin 2 := cycleSplitEquiv hn
  let fnEquiv : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
  let cyc2 : Equiv.Perm (Fin n) := fnEquiv.permCongr (Fin.cycleRange (Fin.last (n - 1))).symm
  let τ : Equiv.Perm (Fin (n + 1) ⊕ Fin n) :=
    Equiv.Perm.sumCongr (Fin.cycleRange (Fin.last n)).symm cyc2
  have hconj : eC.permCongr τ = σ := by
    ext x
    apply (blockRowEquiv hn).injective
    simp only [σ, Equiv.permCongr_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
    change blockRowFn hn (eC (τ (eC.symm x))) = blockColFn hn x
    have hinv : ∀ y : Fin (n + 1) ⊕ Fin n,
        blockRowFn hn (eC (τ y)) = blockColFn hn (eC y) := by
      intro y
      rcases y with k | k
      · simp only [τ, eC, Equiv.Perm.sumCongr_apply, Sum.map_inl, cycleSplitEquiv_inl]
        generalize hm : (Fin.cycleRange (Fin.last n)).symm k = m
        have hmk : Fin.cycleRange (Fin.last n) m = k := by
          rw [← hm, Equiv.apply_symm_apply]
        split_ifs with hm1 hk hk'
        · have hlt : m < Fin.last n := by simp [Fin.lt_def, Fin.val_last]; omega
          have hstep := Fin.cycleRange_of_lt hlt
          rw [hmk] at hstep
          have hval := congrArg Fin.val hstep
          have h1 : (1 : Fin (n + 1)).1 = 1 := by
            simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
          rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega : m.1 + 1 < n + 1)] at hval
          dsimp only [blockRowFn, blockColFn]
          exact Fin.ext (by dsimp; omega)
        · have hlt : m < Fin.last n := by simp [Fin.lt_def, Fin.val_last]; omega
          have hstep := Fin.cycleRange_of_lt hlt
          rw [hmk] at hstep
          have hval := congrArg Fin.val hstep
          have h1 : (1 : Fin (n + 1)).1 = 1 := by
            simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
          rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega : m.1 + 1 < n + 1)] at hval
          dsimp only [blockRowFn, blockColFn]
          exact Fin.ext (by dsimp; omega)
        · have hmlast : m = Fin.last n := Fin.ext (by simp; omega)
          rw [hmlast, Fin.cycleRange_self] at hmk
          have hk0 : k.1 = 0 := congrArg Fin.val hmk.symm
          dsimp only [blockRowFn, blockColFn]
          exact Fin.ext (by dsimp; omega)
        · have hmlast : m = Fin.last n := Fin.ext (by simp; omega)
          rw [hmlast, Fin.cycleRange_self] at hmk
          have hk0 : k.1 = 0 := congrArg Fin.val hmk.symm
          omega
      · simp only [τ, eC, Equiv.Perm.sumCongr_apply, Sum.map_inr, cycleSplitEquiv_inr]
        generalize hm : cyc2 k = m
        have hmk : Fin.cycleRange (Fin.last (n - 1)) (fnEquiv.symm m) = fnEquiv.symm k := by
          have hm1 :
              (Fin.cycleRange (Fin.last (n - 1))).symm (fnEquiv.symm k) = fnEquiv.symm m := by
            rw [← hm]; simp [cyc2]
          rw [← hm1, Equiv.apply_symm_apply]
        split_ifs with hm1 hk hk'
        · have hlt : fnEquiv.symm m < Fin.last (n - 1) := by
            simp [Fin.lt_def, Fin.val_last, fnEquiv]; omega
          have hstep := Fin.cycleRange_of_lt hlt
          rw [hmk] at hstep
          have hlt_mod : (fnEquiv.symm m).1 + 1 < (n - 1) + 1 := by
            have hfn_m : (fnEquiv.symm m).1 = m.1 := by simp [fnEquiv]
            rw [hfn_m]
            omega
          have h1_lt : 1 < (n - 1) + 1 := by
            simp only [Fin.lt_def, Fin.val_last, fnEquiv] at hlt
            omega
          have hval : m.1 + 1 = k.1 := by
            have hv := congrArg Fin.val hstep
            have h1 : (1 : Fin ((n - 1) + 1)).1 = 1 := Nat.mod_eq_of_lt h1_lt
            rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt_mod] at hv
            simpa [fnEquiv] using hv.symm
          dsimp only [blockRowFn, blockColFn]
          exact Fin.ext (by dsimp; omega)
        · have hlt : fnEquiv.symm m < Fin.last (n - 1) := by
            simp [Fin.lt_def, Fin.val_last, fnEquiv]; omega
          have hstep := Fin.cycleRange_of_lt hlt
          rw [hmk] at hstep
          have hlt_mod : (fnEquiv.symm m).1 + 1 < (n - 1) + 1 := by
            have hfn_m : (fnEquiv.symm m).1 = m.1 := by simp [fnEquiv]
            rw [hfn_m]
            omega
          have h1_lt : 1 < (n - 1) + 1 := by
            simp only [Fin.lt_def, Fin.val_last, fnEquiv] at hlt
            omega
          have hval : m.1 + 1 = k.1 := by
            have hv := congrArg Fin.val hstep
            have h1 : (1 : Fin ((n - 1) + 1)).1 = 1 := Nat.mod_eq_of_lt h1_lt
            rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt_mod] at hv
            simpa [fnEquiv] using hv.symm
          dsimp only [blockRowFn, blockColFn]
          exact Fin.ext (by dsimp; omega)
        · have hmlast : fnEquiv.symm m = Fin.last (n - 1) :=
            Fin.ext (by simp [fnEquiv]; omega)
          rw [hmlast, Fin.cycleRange_self] at hmk
          have hk0 : k.1 = 0 := by
            have hval := congrArg Fin.val hmk.symm
            simpa [fnEquiv] using hval
          dsimp only [blockRowFn, blockColFn]
          exact Fin.ext (by dsimp; omega)
        · have hmlast : fnEquiv.symm m = Fin.last (n - 1) :=
            Fin.ext (by simp [fnEquiv]; omega)
          rw [hmlast, Fin.cycleRange_self] at hmk
          have hk0 : k.1 = 0 := by
            have hval := congrArg Fin.val hmk.symm
            simpa [fnEquiv] using hval
          dsimp only [blockRowFn, blockColFn]
          exact Fin.ext (by dsimp; omega)
    simpa using hinv (eC.symm x)
  change Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (2 * n - 1)
  rw [← hconj, Equiv.Perm.sign_permCongr]
  dsimp only [τ, cyc2]
  rw [Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_symm,
    Equiv.Perm.sign_symm, Fin.sign_cycleRange, Fin.sign_cycleRange,
    Fin.val_last, Fin.val_last, ← pow_add]
  congr 1
  omega

/-- General algebraic characteristic polynomial identity for `closedLoopAuxMatrix`: for any `0 < n`,
`aStar`, and `θstar`,
$\det(z I_{2n+1} - \mathcal{A}_{\theta^*}) =
z^{n+1}\overline{\mathbf{A}}_{\theta^*}(z^{-1}) z^n\mathbf{L}_{\theta^*}(z^{-1}) +
z^n\mathbf{B}_{\theta^*}(z^{-1}) z^{n+1}\mathbf{P}_{\theta^*}(z^{-1})$. -/
theorem charpoly_closedLoopAuxMatrix_eq_bezout {n : ℕ} (hn : 0 < n)
    (aStar : Fin (2 * n + 1) → ℝ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    (closedLoopAuxMatrix n aStar θstar).charpoly =
      auxDenomPoly n θstar * controllerLPoly n aStar θstar +
        auxNumerPoly n θstar * controllerPPoly n aStar θstar := by
  let MU : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (Polynomial ℝ) :=
    (closedLoopAuxMatrix n aStar θstar).charmatrix * colElimMat n
  have hchar : (closedLoopAuxMatrix n aStar θstar).charpoly = MU.det := by
    change (closedLoopAuxMatrix n aStar θstar).charmatrix.det = MU.det
    dsimp only [MU]
    rw [Matrix.det_mul, det_colElimMat, mul_one]
  rw [hchar]
  let rE := blockRowEquiv hn
  let cE := blockColEquiv hn
  let σ : Equiv.Perm ((Fin n ⊕ Fin (n - 1)) ⊕ Fin 2) := rE.trans cE.symm
  have hperm : (MU.submatrix rE cE).det = (Equiv.Perm.sign σ : Polynomial ℝ) * MU.det := by
    have hsub : MU.submatrix rE cE = (MU.submatrix cE cE).submatrix σ id := by
      ext a b
      simp [σ]
    rw [hsub, Matrix.det_permute, Matrix.det_submatrix_equiv_self]
  let B := Matrix.toBlocks₁₁ (MU.submatrix rE cE)
  let D := Matrix.toBlocks₂₂ (MU.submatrix rE cE)
  have hB12 : Matrix.toBlocks₁₂ (MU.submatrix rE cE) = 0 := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases b
    · simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.submatrix_apply, rE, cE,
        blockRowEquiv_apply, blockColEquiv_apply, blockColFn, Matrix.zero_apply]
      rcases a with r | r <;> dsimp only [MU, blockRowFn]
      · rw [charmatrix_mul_colElim_top_left aStar θstar
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
        exact ite_eq_right_iff.mpr fun h ↦ by dsimp at h; omega
      · exact charmatrix_mul_colElim_bot_left aStar θstar (by dsimp; omega) (by dsimp; omega)
    · simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.submatrix_apply, rE, cE,
        blockRowEquiv_apply, blockColEquiv_apply, blockColFn, Matrix.zero_apply]
      rcases a with r | r <;> dsimp only [MU, blockRowFn]
      · exact charmatrix_mul_colElim_top_right aStar θstar
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      · rw [charmatrix_mul_colElim_bot_right aStar θstar (by dsimp; omega) (by dsimp; omega)]
        exact ite_eq_right_iff.mpr fun h ↦ by dsimp at h; omega
  have hblocks : (MU.submatrix rE cE).det = B.det * D.det := by
    have hfrom : Matrix.fromBlocks B (Matrix.toBlocks₁₂ (MU.submatrix rE cE))
        (Matrix.toBlocks₂₁ (MU.submatrix rE cE)) D = MU.submatrix rE cE :=
      Matrix.fromBlocks_toBlocks (MU.submatrix rE cE)
    rw [← hfrom, hB12, Matrix.det_fromBlocks_zero₁₂]
  have hB_det : B.det = (-1 : Polynomial ℝ) ^ (2 * n - 1) := by
    let eB : Fin n ⊕ Fin (n - 1) ≃ Fin (n + (n - 1)) := finSumFinEquiv
    let B' := B.submatrix eB.symm eB.symm
    have hB_eq : B.det = B'.det := (Matrix.det_reindex_self eB B).symm
    rw [hB_eq]
    have htri : B'.BlockTriangular id := by
      intro i j hij
      simp only [id_eq, Fin.lt_def] at hij
      simp only [B', B, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.submatrix_apply, rE, cE,
        blockRowEquiv_apply, blockColEquiv_apply]
      rcases h1 : eB.symm i with r | r <;> rcases h2 : eB.symm j with s | s
      · have hir : i.1 = r.1 := by
          have := congrArg Fin.val ((Equiv.symm_apply_eq eB).mp h1)
          simpa [eB, Fin.val_castAdd] using this
        have hjs : j.1 = s.1 := by
          have := congrArg Fin.val ((Equiv.symm_apply_eq eB).mp h2)
          simpa [eB, Fin.val_castAdd] using this
        dsimp only [MU, blockRowFn, blockColFn]
        rw [charmatrix_mul_colElim_top_left aStar θstar
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
        split_ifs <;> first | rfl | (dsimp at *; omega)
      · dsimp only [MU, blockRowFn, blockColFn]
        exact charmatrix_mul_colElim_top_right aStar θstar
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      · dsimp only [MU, blockRowFn, blockColFn]
        exact charmatrix_mul_colElim_bot_left aStar θstar (by dsimp; omega) (by dsimp; omega)
      · have hir : i.1 = n + r.1 := by
          have := congrArg Fin.val ((Equiv.symm_apply_eq eB).mp h1)
          simpa [eB, Fin.val_natAdd] using this
        have hjs : j.1 = n + s.1 := by
          have := congrArg Fin.val ((Equiv.symm_apply_eq eB).mp h2)
          simpa [eB, Fin.val_natAdd] using this
        dsimp only [MU, blockRowFn, blockColFn]
        rw [charmatrix_mul_colElim_bot_right aStar θstar (by dsimp; omega) (by dsimp; omega)]
        split_ifs <;> first | rfl | (dsimp at *; omega)
    rw [Matrix.det_of_isUpperTriangular htri]
    have hdiag : ∀ i : Fin (n + (n - 1)), B' i i = (-1 : Polynomial ℝ) := by
      intro i
      simp only [B', B, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.submatrix_apply, rE, cE,
        blockRowEquiv_apply, blockColEquiv_apply]
      rcases eB.symm i with r | r <;> dsimp only [MU, blockRowFn, blockColFn]
      · rw [charmatrix_mul_colElim_top_left aStar θstar
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
        split_ifs <;> first | rfl | (dsimp at *; omega)
      · rw [charmatrix_mul_colElim_bot_right aStar θstar (by dsimp; omega) (by dsimp; omega)]
        split_ifs <;> first | rfl | (dsimp at *; omega)
    simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  have hD_det : D.det =
      auxDenomPoly n θstar * controllerLPoly n aStar θstar +
        auxNumerPoly n θstar * controllerPPoly n aStar θstar := by
    rw [Matrix.det_fin_two]
    simp only [D, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, rE, cE,
      blockRowEquiv_apply, blockColEquiv_apply, blockRowFn, blockColFn]
    have h00 : MU ⟨0, by omega⟩ ⟨n, by omega⟩ = auxDenomPoly n θstar :=
      charmatrix_mul_colElim_entry0_n n aStar θstar
    have h01 : MU ⟨0, by omega⟩ ⟨2 * n, by omega⟩ = -auxNumerPoly n θstar :=
      charmatrix_mul_colElim_entry0_2n hn aStar θstar
    have h10 : MU ⟨n + 1, by omega⟩ ⟨n, by omega⟩ = controllerPPoly n aStar θstar :=
      charmatrix_mul_colElim_entryMid_n hn aStar θstar
    have h11 : MU ⟨n + 1, by omega⟩ ⟨2 * n, by omega⟩ = controllerLPoly n aStar θstar :=
      charmatrix_mul_colElim_entryMid_2n hn aStar θstar
    change MU ⟨0, by omega⟩ ⟨n, by omega⟩ * MU ⟨n + 1, by omega⟩ ⟨2 * n, by omega⟩ -
      MU ⟨0, by omega⟩ ⟨2 * n, by omega⟩ * MU ⟨n + 1, by omega⟩ ⟨n, by omega⟩ = _
    rw [h00, h01, h10, h11]
    ring
  have hsign : (Equiv.Perm.sign σ : Polynomial ℝ) = (-1 : Polynomial ℝ) ^ (2 * n - 1) := by
    have hσ_eq : σ = (cE.trans rE.symm)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one]
      ext x
      simp [σ]
    have hs := sign_blockColEquiv_trans_blockRowEquiv_symm hn
    rw [hσ_eq, Equiv.Perm.sign_inv]
    change (Equiv.Perm.sign (cE.trans rE.symm) : ℤˣ) = (-1 : ℤˣ) ^ (2 * n - 1) at hs
    simp [hs]
  rw [hblocks, hB_det, hD_det, hsign] at hperm
  have hunit : IsUnit ((-1 : Polynomial ℝ) ^ (2 * n - 1)) := (isUnit_one.neg).pow _
  exact hunit.mul_left_cancel hperm.symm

/-- Characteristic polynomial of $\mathcal{A}_{\theta^*}$: whenever `0 < n` and
`auxDenomPoly n θstar` and `auxNumerPoly n θstar` are coprime,
$\det(z I_{2n+1} - \mathcal{A}_{\theta^*}) = z^{2n+1}\mathbf{A}^*(z^{-1})$. -/
theorem charpoly_closedLoopAuxMatrix {n : ℕ} (hn : 0 < n)
    (aStar : Fin (2 * n + 1) → ℝ) {θstar : EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hcop : IsCoprime (auxDenomPoly n θstar) (auxNumerPoly n θstar)) :
    (closedLoopAuxMatrix n aStar θstar).charpoly = charTargetPoly n aStar := by
  rw [charpoly_closedLoopAuxMatrix_eq_bezout hn aStar θstar, bezout_controller_eq aStar hcop]

end ClosedLoopMatrixDef

end Papers.arxiv_2508_12225
