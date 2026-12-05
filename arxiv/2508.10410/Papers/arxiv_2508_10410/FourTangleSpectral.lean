module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Ramaharo, "The bracket polynomial of
   the Celtic link shadow $CK_4^{2n}$", arXiv:2508.10410, https://arxiv.org/abs/2508.10410.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10410.TangleConcatRecursion
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Characteristic Polynomial, Reflection Symmetries, and Minimal Recurrences of $M_{14}$

Formalization of the spectral factorization (`main.tex:644`), left-right reflection symmetries,
and annihilating polynomial recurrences of the $14 \times 14$ transfer matrix $M_{14}$ in Section 4
of Franck Ramaharo, *The bracket polynomial of the Celtic link shadow $CK_4^{2n}$*
(`arXiv:2508.10410`).

## Main results

* `Papers.arxiv_2508_10410.statesMatrix14Over_charpoly` and
  `statesMatrix14Over_charpoly_factored`: characteristic polynomial
  $\chi(M, \lambda) = (\lambda - 1)(\lambda - x - 1)^3 (\lambda - x - 2 - r)^3
  (\lambda - x - 2 + r)^3 (\lambda - \frac{p - q}{2})^2 (\lambda - \frac{p + q}{2})^2$
  (`main.tex:644`).
* `Papers.arxiv_2508_10410.fundamentalCoeff_symmetries`: left-right reflection symmetries
  $a_1^{(n)} = 1$, $a_4^{(n)} = a_2^{(n)}$, $a_7^{(n)} = a_6^{(n)}$, $a_8^{(n)} = a_5^{(n)}$,
  and $a_{14}^{(n)} = a_{13}^{(n)}$.
* `Papers.arxiv_2508_10410.statesMatrix14_upper_rec4`: degree-4 minimal recurrence on the
  upper subsystem.
* `Papers.arxiv_2508_10410.statesMatrix14_rec6`: degree-6 minimal-polynomial recurrence
  satisfied by every entry of $M_{14}^n A_0$.
-/

public section

namespace Papers.arxiv_2508_10410

open Polynomial Matrix

section StatesMatrix14Charpoly

/-- The $14 \times 14$ states matrix $M(x)$ over an arbitrary commutative ring `R`. -/
def statesMatrix14Over {R : Type*} [CommRing R] (x : R) : Matrix (Fin 14) (Fin 14) R :=
  let s := x + 1
  let t := x + 2
  let u := x ^ 2 + 3 * x + 2
  let v := x ^ 2 + 3 * x + 3
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, t, 0, 0, 0, s, 0, 0, 0, 0, 0, 0, 0, 1],
    ![1, 0, s, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, t, 0, 0, s, 0, 0, 0, 0, 0, 1, 0],
    ![1, 0, s, 0, t, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, s, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 1, 0, 0, s, 0, 0, 0, 0, 0, 1, 0],
    ![1, 0, s, 0, 1, 0, 0, t, 0, 0, 0, 0, 0, 0],
    ![1, 0, s, 0, t, 0, 0, t, v, u, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, s, 0, 0, 0, 0],
    ![1, t, 0, t, 0, s, s, 0, 0, 0, v, u, t, t],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, s, 0, 0],
    ![0, 0, 0, 1, 0, 0, s, 0, 0, 0, 0, 0, t, 0],
    ![0, 1, 0, 0, 0, s, 0, 0, 0, 0, 0, 0, 0, t]]

theorem statesMatrix14_eq_statesMatrix14Over (x : Polynomial ℤ) :
    statesMatrix14 x = statesMatrix14Over x := by
  rw [statesMatrix14_def]; rfl

private theorem vecCons14_eval {α : Type*}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : α) :
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α) 0 = a0 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α) 1 = a1 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α) 2 = a2 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α) 3 = a3 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α) 4 = a4 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α) 5 = a5 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α) 6 = a6 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α) 7 = a7 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α) 8 = a8 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α) 9 = a9 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α) 10 = a10 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α) 11 = a11 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α) 12 = a12 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α) 13 = a13 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem vecCons14_eval_mk {α : Type*}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : α) :
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨0, by omega⟩ = a0 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨1, by omega⟩ = a1 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨2, by omega⟩ = a2 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨3, by omega⟩ = a3 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨4, by omega⟩ = a4 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨5, by omega⟩ = a5 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨6, by omega⟩ = a6 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨7, by omega⟩ = a7 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨8, by omega⟩ = a8 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨9, by omega⟩ = a9 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨10, by omega⟩ = a10 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨11, by omega⟩ = a11 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨12, by omega⟩ = a12 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨13, by omega⟩ = a13 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fin14_sum {R : Type*} [AddCommMonoid R] (f : Fin 14 → R) :
    ∑ i : Fin 14, f i =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 +
        (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + f 13)))))))))))) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_one]
  rfl

private def blockOrderEquiv : Fin 14 ≃ Fin 14 where
  toFun := ![0, 1, 7, 4, 8, 2, 5, 9, 10, 11, 12, 13, 6, 3]
  invFun := ![0, 1, 5, 13, 3, 6, 12, 2, 4, 7, 8, 9, 10, 11]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private noncomputable def blockCharmatrix {R : Type*} [CommRing R] (x : R) :
    Matrix (Fin 14) (Fin 14) (Polynomial R) :=
  (Matrix.scalar (Fin 14) Polynomial.X - (statesMatrix14Over x).map Polynomial.C).reindex
    blockOrderEquiv blockOrderEquiv

private def blockEquiv1 : Fin 14 ≃ Fin 1 ⊕ Fin 13 :=
  (finCongr (by omega : 14 = 1 + 13)).trans finSumFinEquiv.symm

private def blockEquiv2 : Fin 13 ≃ Fin 3 ⊕ Fin 10 :=
  (finCongr (by omega : 13 = 3 + 10)).trans finSumFinEquiv.symm

private def blockEquiv3 : Fin 10 ≃ Fin 3 ⊕ Fin 7 :=
  (finCongr (by omega : 10 = 3 + 7)).trans finSumFinEquiv.symm

private def blockEquiv4 : Fin 7 ≃ Fin 3 ⊕ Fin 4 :=
  (finCongr (by omega : 7 = 3 + 4)).trans finSumFinEquiv.symm

private def blockEquiv5 : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
  (finCongr (by omega : 4 = 2 + 2)).trans finSumFinEquiv.symm

private noncomputable def blockSub1 {R : Type*} [CommRing R] (x : R) :
    Matrix (Fin 13) (Fin 13) (Polynomial R) :=
  ((blockCharmatrix x).reindex blockEquiv1 blockEquiv1).toBlocks₂₂

private noncomputable def blockSub2 {R : Type*} [CommRing R] (x : R) :
    Matrix (Fin 10) (Fin 10) (Polynomial R) :=
  ((blockSub1 x).reindex blockEquiv2 blockEquiv2).toBlocks₂₂

private noncomputable def blockSub3 {R : Type*} [CommRing R] (x : R) :
    Matrix (Fin 7) (Fin 7) (Polynomial R) :=
  ((blockSub2 x).reindex blockEquiv3 blockEquiv3).toBlocks₂₂

private noncomputable def blockSub4 {R : Type*} [CommRing R] (x : R) :
    Matrix (Fin 4) (Fin 4) (Polynomial R) :=
  ((blockSub3 x).reindex blockEquiv4 blockEquiv4).toBlocks₂₂

private theorem statesMatrix14Over_eq_zero_iff {R : Type*} [CommRing R] (x : R) (a b : Fin 14)
    (h : statesMatrix14Over (0 : ℤ) a b = 0) :
    statesMatrix14Over x a b = 0 := by
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd h (by decide)
    | rfl

private theorem blockCharmatrix_zero_of_decide {R : Type*} [CommRing R] (x : R)
    (a b : Fin 14) (hab : blockOrderEquiv.symm a ≠ blockOrderEquiv.symm b)
    (h0 : statesMatrix14Over (0 : ℤ) (blockOrderEquiv.symm a) (blockOrderEquiv.symm b) = 0) :
    blockCharmatrix x a b = 0 := by
  have hz := statesMatrix14Over_eq_zero_iff x _ _ h0
  rw [blockCharmatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hab, Matrix.map_apply, hz, map_zero, sub_self]

private theorem blockCharmatrix_block1 {R : Type*} [CommRing R] (x : R) :
    (blockCharmatrix x).reindex blockEquiv1 blockEquiv1 =
      Matrix.fromBlocks ((blockCharmatrix x).reindex blockEquiv1 blockEquiv1).toBlocks₁₁ 0
        ((blockCharmatrix x).reindex blockEquiv1 blockEquiv1).toBlocks₂₁ (blockSub1 x) := by
  refine Matrix.ext fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j <;>
    (simp only [Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.zero_apply, blockSub1]
     try rfl)
  dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  exact blockCharmatrix_zero_of_decide x _ _ (by revert i j; decide) (by revert i j; decide)

private theorem blockSub1_block2 {R : Type*} [CommRing R] (x : R) :
    (blockSub1 x).reindex blockEquiv2 blockEquiv2 =
      Matrix.fromBlocks ((blockSub1 x).reindex blockEquiv2 blockEquiv2).toBlocks₁₁ 0
        ((blockSub1 x).reindex blockEquiv2 blockEquiv2).toBlocks₂₁ (blockSub2 x) := by
  refine Matrix.ext fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j <;>
    (simp only [Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.zero_apply, blockSub2]
     try rfl)
  dsimp only [blockSub1, Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.of_apply]
  exact blockCharmatrix_zero_of_decide x _ _ (by revert i j; decide) (by revert i j; decide)

private theorem blockSub2_block3 {R : Type*} [CommRing R] (x : R) :
    (blockSub2 x).reindex blockEquiv3 blockEquiv3 =
      Matrix.fromBlocks ((blockSub2 x).reindex blockEquiv3 blockEquiv3).toBlocks₁₁ 0
        ((blockSub2 x).reindex blockEquiv3 blockEquiv3).toBlocks₂₁ (blockSub3 x) := by
  refine Matrix.ext fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j <;>
    (simp only [Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.zero_apply, blockSub3]
     try rfl)
  dsimp only [blockSub2, blockSub1, Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.of_apply]
  exact blockCharmatrix_zero_of_decide x _ _ (by revert i j; decide) (by revert i j; decide)

private theorem blockSub3_block4 {R : Type*} [CommRing R] (x : R) :
    (blockSub3 x).reindex blockEquiv4 blockEquiv4 =
      Matrix.fromBlocks ((blockSub3 x).reindex blockEquiv4 blockEquiv4).toBlocks₁₁ 0
        ((blockSub3 x).reindex blockEquiv4 blockEquiv4).toBlocks₂₁ (blockSub4 x) := by
  refine Matrix.ext fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j <;>
    (simp only [Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.zero_apply, blockSub4]
     try rfl)
  dsimp only [blockSub3, blockSub2, blockSub1, Matrix.toBlocks₂₂, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.of_apply]
  exact blockCharmatrix_zero_of_decide x _ _ (by revert i j; decide) (by revert i j; decide)

private theorem blockSub4_block5 {R : Type*} [CommRing R] (x : R) :
    (blockSub4 x).reindex blockEquiv5 blockEquiv5 =
      Matrix.fromBlocks ((blockSub4 x).reindex blockEquiv5 blockEquiv5).toBlocks₁₁ 0
        ((blockSub4 x).reindex blockEquiv5 blockEquiv5).toBlocks₂₁
        ((blockSub4 x).reindex blockEquiv5 blockEquiv5).toBlocks₂₂ := by
  refine Matrix.ext fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j <;>
    (simp only [Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.zero_apply]
     try rfl)
  dsimp only [blockSub4, blockSub3, blockSub2, blockSub1, Matrix.toBlocks₂₂, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.of_apply]
  exact blockCharmatrix_zero_of_decide x _ _ (by revert i j; decide) (by revert i j; decide)

private theorem blockCharmatrix_entry_diag {R : Type*} [CommRing R] (x : R)
    (a i : Fin 14) (ha : blockOrderEquiv.symm a = i) :
    blockCharmatrix x a a = Polynomial.X - Polynomial.C (statesMatrix14Over x i i) := by
  rw [blockCharmatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.map_apply, ha]

private theorem blockCharmatrix_entry_offdiag {R : Type*} [CommRing R] (x : R)
    (a b i j : Fin 14) (hab : blockOrderEquiv.symm a ≠ blockOrderEquiv.symm b)
    (ha : blockOrderEquiv.symm a = i) (hb : blockOrderEquiv.symm b = j) :
    blockCharmatrix x a b = -Polynomial.C (statesMatrix14Over x i j) := by
  rw [blockCharmatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hab, Matrix.map_apply, ha, hb, zero_sub]

private theorem det_block0 {R : Type*} [CommRing R] (x : R) :
    (((blockCharmatrix x).reindex blockEquiv1 blockEquiv1).toBlocks₁₁).det = Polynomial.X - 1 := by
  rw [Matrix.det_fin_one]
  dsimp only [Matrix.toBlocks₁₁, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
  have i0 : blockOrderEquiv.symm (blockEquiv1.symm (Sum.inl 0)) = 0 := by decide
  rw [blockCharmatrix_entry_diag x _ 0 i0]
  dsimp only [statesMatrix14Over]
  simp only [vecCons14_eval, map_one]

private theorem det_block1 {R : Type*} [CommRing R] (x : R) :
    (((blockSub1 x).reindex blockEquiv2 blockEquiv2).toBlocks₁₁).det =
      (Polynomial.X - Polynomial.C (x + 1)) *
        ((Polynomial.X - Polynomial.C (x + 2)) ^ 2 - Polynomial.C (2 * x + 3)) := by
  rw [Matrix.det_fin_three]
  dsimp only [blockSub1, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.of_apply]
  have i0 : blockOrderEquiv.symm (blockEquiv1.symm (Sum.inr (blockEquiv2.symm (Sum.inl 0)))) =
      1 := by decide
  have i1 : blockOrderEquiv.symm (blockEquiv1.symm (Sum.inr (blockEquiv2.symm (Sum.inl 1)))) =
      5 := by decide
  have i2 : blockOrderEquiv.symm (blockEquiv1.symm (Sum.inr (blockEquiv2.symm (Sum.inl 2)))) =
      13 := by decide
  rw [blockCharmatrix_entry_diag x _ 1 i0, blockCharmatrix_entry_diag x _ 5 i1,
    blockCharmatrix_entry_diag x _ 13 i2,
    blockCharmatrix_entry_offdiag x _ _ 1 5 (by decide) i0 i1,
    blockCharmatrix_entry_offdiag x _ _ 1 13 (by decide) i0 i2,
    blockCharmatrix_entry_offdiag x _ _ 5 1 (by decide) i1 i0,
    blockCharmatrix_entry_offdiag x _ _ 5 13 (by decide) i1 i2,
    blockCharmatrix_entry_offdiag x _ _ 13 1 (by decide) i2 i0,
    blockCharmatrix_entry_offdiag x _ _ 13 5 (by decide) i2 i1]
  dsimp only [statesMatrix14Over]
  simp only [vecCons14_eval, map_one, map_add, map_mul, map_ofNat]
  ring

private theorem det_block2 {R : Type*} [CommRing R] (x : R) :
    (((blockSub2 x).reindex blockEquiv3 blockEquiv3).toBlocks₁₁).det =
      (Polynomial.X - Polynomial.C (x + 1)) *
        ((Polynomial.X - Polynomial.C (x + 2)) ^ 2 - Polynomial.C (2 * x + 3)) := by
  rw [Matrix.det_fin_three]
  dsimp only [blockSub2, blockSub1, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.of_apply]
  have i0 : blockOrderEquiv.symm (blockEquiv1.symm (Sum.inr (blockEquiv2.symm (Sum.inr
      (blockEquiv3.symm (Sum.inl 0)))))) = 3 := by decide
  have i1 : blockOrderEquiv.symm (blockEquiv1.symm (Sum.inr (blockEquiv2.symm (Sum.inr
      (blockEquiv3.symm (Sum.inl 1)))))) = 6 := by decide
  have i2 : blockOrderEquiv.symm (blockEquiv1.symm (Sum.inr (blockEquiv2.symm (Sum.inr
      (blockEquiv3.symm (Sum.inl 2)))))) = 12 := by decide
  rw [blockCharmatrix_entry_diag x _ 3 i0, blockCharmatrix_entry_diag x _ 6 i1,
    blockCharmatrix_entry_diag x _ 12 i2,
    blockCharmatrix_entry_offdiag x _ _ 3 6 (by decide) i0 i1,
    blockCharmatrix_entry_offdiag x _ _ 3 12 (by decide) i0 i2,
    blockCharmatrix_entry_offdiag x _ _ 6 3 (by decide) i1 i0,
    blockCharmatrix_entry_offdiag x _ _ 6 12 (by decide) i1 i2,
    blockCharmatrix_entry_offdiag x _ _ 12 3 (by decide) i2 i0,
    blockCharmatrix_entry_offdiag x _ _ 12 6 (by decide) i2 i1]
  dsimp only [statesMatrix14Over]
  simp only [vecCons14_eval, map_one, map_add, map_mul, map_ofNat]
  ring

private theorem det_block3 {R : Type*} [CommRing R] (x : R) :
    (((blockSub3 x).reindex blockEquiv4 blockEquiv4).toBlocks₁₁).det =
      (Polynomial.X - Polynomial.C (x + 1)) *
        ((Polynomial.X - Polynomial.C (x + 2)) ^ 2 - Polynomial.C (2 * x + 3)) := by
  rw [Matrix.det_fin_three]
  dsimp only [blockSub3, blockSub2, blockSub1, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
  have i0 : blockOrderEquiv.symm (blockEquiv1.symm (Sum.inr (blockEquiv2.symm (Sum.inr
      (blockEquiv3.symm (Sum.inr (blockEquiv4.symm (Sum.inl 0)))))))) = 2 := by decide
  have i1 : blockOrderEquiv.symm (blockEquiv1.symm (Sum.inr (blockEquiv2.symm (Sum.inr
      (blockEquiv3.symm (Sum.inr (blockEquiv4.symm (Sum.inl 1)))))))) = 4 := by decide
  have i2 : blockOrderEquiv.symm (blockEquiv1.symm (Sum.inr (blockEquiv2.symm (Sum.inr
      (blockEquiv3.symm (Sum.inr (blockEquiv4.symm (Sum.inl 2)))))))) = 7 := by decide
  rw [blockCharmatrix_entry_diag x _ 2 i0, blockCharmatrix_entry_diag x _ 4 i1,
    blockCharmatrix_entry_diag x _ 7 i2,
    blockCharmatrix_entry_offdiag x _ _ 2 4 (by decide) i0 i1,
    blockCharmatrix_entry_offdiag x _ _ 2 7 (by decide) i0 i2,
    blockCharmatrix_entry_offdiag x _ _ 4 2 (by decide) i1 i0,
    blockCharmatrix_entry_offdiag x _ _ 4 7 (by decide) i1 i2,
    blockCharmatrix_entry_offdiag x _ _ 7 2 (by decide) i2 i0,
    blockCharmatrix_entry_offdiag x _ _ 7 4 (by decide) i2 i1]
  dsimp only [statesMatrix14Over]
  simp only [vecCons14_eval, map_one, map_add, map_mul, map_ofNat]
  ring

private theorem det_block4 {R : Type*} [CommRing R] (x : R) :
    (((blockSub4 x).reindex blockEquiv5 blockEquiv5).toBlocks₁₁).det =
      Polynomial.X ^ 2 - Polynomial.C ((x + 2) ^ 2) * Polynomial.X +
        Polynomial.C ((x + 1) ^ 3) := by
  rw [Matrix.det_fin_two]
  dsimp only [blockSub4, blockSub3, blockSub2, blockSub1, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
  have i0 : blockOrderEquiv.symm (blockEquiv1.symm (Sum.inr (blockEquiv2.symm (Sum.inr
      (blockEquiv3.symm (Sum.inr (blockEquiv4.symm (Sum.inr (blockEquiv5.symm (Sum.inl 0)))))))))) =
      8 := by decide
  have i1 : blockOrderEquiv.symm (blockEquiv1.symm (Sum.inr (blockEquiv2.symm (Sum.inr
      (blockEquiv3.symm (Sum.inr (blockEquiv4.symm (Sum.inr (blockEquiv5.symm (Sum.inl 1)))))))))) =
      9 := by decide
  rw [blockCharmatrix_entry_diag x _ 8 i0, blockCharmatrix_entry_diag x _ 9 i1,
    blockCharmatrix_entry_offdiag x _ _ 8 9 (by decide) i0 i1,
    blockCharmatrix_entry_offdiag x _ _ 9 8 (by decide) i1 i0]
  dsimp only [statesMatrix14Over]
  simp only [vecCons14_eval, map_one, map_add, map_mul, map_pow, map_ofNat]
  ring

private theorem det_block5 {R : Type*} [CommRing R] (x : R) :
    (((blockSub4 x).reindex blockEquiv5 blockEquiv5).toBlocks₂₂).det =
      Polynomial.X ^ 2 - Polynomial.C ((x + 2) ^ 2) * Polynomial.X +
        Polynomial.C ((x + 1) ^ 3) := by
  rw [Matrix.det_fin_two]
  dsimp only [blockSub4, blockSub3, blockSub2, blockSub1, Matrix.toBlocks₂₂,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
  have i0 : blockOrderEquiv.symm (blockEquiv1.symm (Sum.inr (blockEquiv2.symm (Sum.inr
      (blockEquiv3.symm (Sum.inr (blockEquiv4.symm (Sum.inr (blockEquiv5.symm (Sum.inr 0)))))))))) =
      10 := by decide
  have i1 : blockOrderEquiv.symm (blockEquiv1.symm (Sum.inr (blockEquiv2.symm (Sum.inr
      (blockEquiv3.symm (Sum.inr (blockEquiv4.symm (Sum.inr (blockEquiv5.symm (Sum.inr 1)))))))))) =
      11 := by decide
  rw [blockCharmatrix_entry_diag x _ 10 i0, blockCharmatrix_entry_diag x _ 11 i1,
    blockCharmatrix_entry_offdiag x _ _ 10 11 (by decide) i0 i1,
    blockCharmatrix_entry_offdiag x _ _ 11 10 (by decide) i1 i0]
  dsimp only [statesMatrix14Over]
  simp only [vecCons14_eval, map_one, map_add, map_mul, map_pow, map_ofNat]
  ring

/-- Characteristic polynomial of the $14 \times 14$ states matrix $M(x)$ over any commutative
ring `R`:
$\chi(M(x), \lambda) = (\lambda - 1)(\lambda - x - 1)^3 ((\lambda - x - 2)^2 - (2x + 3))^3
(\lambda^2 - (x + 2)^2 \lambda + (x + 1)^3)^2$. -/
theorem statesMatrix14Over_charpoly {R : Type*} [CommRing R] (x : R) :
    (statesMatrix14Over x).charpoly =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (x + 1)) ^ 3 *
        ((Polynomial.X - Polynomial.C (x + 2)) ^ 2 - Polynomial.C (2 * x + 3)) ^ 3 *
        (Polynomial.X ^ 2 - Polynomial.C ((x + 2) ^ 2) * Polynomial.X +
          Polynomial.C ((x + 1) ^ 3)) ^ 2 := by
  rw [Matrix.charpoly, Matrix.charmatrix, ← Matrix.det_reindex_self blockOrderEquiv]
  change (blockCharmatrix x).det = _
  rw [← Matrix.det_reindex_self blockEquiv1, blockCharmatrix_block1, Matrix.det_fromBlocks_zero₁₂,
    ← Matrix.det_reindex_self blockEquiv2, blockSub1_block2, Matrix.det_fromBlocks_zero₁₂,
    ← Matrix.det_reindex_self blockEquiv3, blockSub2_block3, Matrix.det_fromBlocks_zero₁₂,
    ← Matrix.det_reindex_self blockEquiv4, blockSub3_block4, Matrix.det_fromBlocks_zero₁₂,
    ← Matrix.det_reindex_self blockEquiv5, blockSub4_block5, Matrix.det_fromBlocks_zero₁₂,
    det_block0, det_block1, det_block2, det_block3, det_block4, det_block5]
  ring

/-- Factored characteristic polynomial (`main.tex:644`):
$\chi(M, \lambda) = (\lambda - 1)(\lambda - x - 1)^3 (\lambda - x - 2 - r)^3
(\lambda - x - 2 + r)^3 (\lambda - \frac{p - q}{2})^2 (\lambda - \frac{p + q}{2})^2$
over any commutative ring `R` with `2` invertible, $r^2 = 2x + 3$, and
$q^2 = x^4 + 4x^3 + 12x^2 + 20x + 12$. -/
theorem statesMatrix14Over_charpoly_factored {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) :
    let p := x ^ 2 + 4 * x + 4
    (statesMatrix14Over x).charpoly =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (x + 1)) ^ 3 *
        (Polynomial.X - Polynomial.C (x + 2 + r)) ^ 3 *
        (Polynomial.X - Polynomial.C (x + 2 - r)) ^ 3 *
        (Polynomial.X - Polynomial.C ((p - q) * ⅟2)) ^ 2 *
        (Polynomial.X - Polynomial.C ((p + q) * ⅟2)) ^ 2 := by
  intro p
  rw [statesMatrix14Over_charpoly]
  have hquad_r : (Polynomial.X - Polynomial.C (x + 2)) ^ 2 - Polynomial.C (2 * x + 3) =
      (Polynomial.X - Polynomial.C (x + 2 + r)) * (Polynomial.X - Polynomial.C (x + 2 - r)) := by
    rw [← hr]
    simp only [map_add, map_sub, map_pow]
    ring
  have hquad_q : Polynomial.X ^ 2 - Polynomial.C ((x + 2) ^ 2) * Polynomial.X +
      Polynomial.C ((x + 1) ^ 3) =
      (Polynomial.X - Polynomial.C ((p - q) * ⅟2)) *
        (Polynomial.X - Polynomial.C ((p + q) * ⅟2)) := by
    have hsum : (p - q) * ⅟2 + (p + q) * ⅟2 = (x + 2) ^ 2 := by
      calc
        (p - q) * ⅟2 + (p + q) * ⅟2 = p * (2 * ⅟2) := by dsimp only [p]; ring
        _ = (x + 2) ^ 2 := by rw [mul_invOf_self]; dsimp only [p]; ring
    have hprod : ((p - q) * ⅟2) * ((p + q) * ⅟2) = (x + 1) ^ 3 := by
      calc
        ((p - q) * ⅟2) * ((p + q) * ⅟2) = (p ^ 2 - q ^ 2) * (⅟2 * ⅟2) := by ring
        _ = ((x + 1) ^ 3 * (2 * ⅟2)) * (2 * ⅟2) := by rw [hq]; dsimp only [p]; ring
        _ = (x + 1) ^ 3 := by rw [mul_invOf_self, mul_one, mul_one]
    rw [← hsum, ← hprod]
    simp only [map_add, map_mul]
    ring
  rw [hquad_r, hquad_q]
  ring

end StatesMatrix14Charpoly

section SymmetriesAndRecurrence

/-- Left-right reflection symmetries of $A_n = (a_1^{(n)}, \dots, a_{14}^{(n)})^\intercal$ for all
$n \ge 0$: $a_1^{(n)} = 1$, $a_4^{(n)} = a_2^{(n)}$, $a_7^{(n)} = a_6^{(n)}$,
$a_8^{(n)} = a_5^{(n)}$, and $a_{14}^{(n)} = a_{13}^{(n)}$. -/
theorem fundamentalCoeff_symmetries (n : ℕ) :
    (fundamentalTangle.iterConcat n).coeff 0 = 1 ∧
    (fundamentalTangle.iterConcat n).coeff 3 = (fundamentalTangle.iterConcat n).coeff 1 ∧
    (fundamentalTangle.iterConcat n).coeff 6 = (fundamentalTangle.iterConcat n).coeff 5 ∧
    (fundamentalTangle.iterConcat n).coeff 7 = (fundamentalTangle.iterConcat n).coeff 4 ∧
    (fundamentalTangle.iterConcat n).coeff 13 = (fundamentalTangle.iterConcat n).coeff 12 := by
  induction n with
  | zero =>
    have h0 := fundamentalTangle_iterConcat_bracketVec_zero
    have hc : ∀ i : Fin 14, (fundamentalTangle.iterConcat 0).coeff i = fundamentalInitVec14 i :=
      fun i ↦ congrFun h0 i
    rw [hc 0, hc 1, hc 3, hc 4, hc 5, hc 6, hc 7, hc 12, hc 13, fundamentalInitVec14_def]
    simp
  | succ n ih =>
    rcases ih with ⟨h1, h4, h7, h8, h14⟩
    have hs := fundamentalTangle_iterConcat_bracketVec_succ n
    have hc : ∀ i : Fin 14, (fundamentalTangle.iterConcat (n + 1)).coeff i =
        ((statesMatrix14 Polynomial.X).mulVec (fundamentalTangle.iterConcat n).bracketVec) i :=
      fun i ↦ congrFun hs i
    simp only [hc, statesMatrix14_def, FourTangle.bracketVec_def, Matrix.mulVec, dotProduct,
      fin14_sum, vecCons14_eval]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h1]; ring
    · rw [h4, h7, h14]; ring
    · rw [h4, h7, h14]; ring
    · rw [h8]; ring
    · rw [h4, h7, h14]; ring

/-- Exact value of $M_{14} A_0$. -/
@[expose] noncomputable def initVec14Step1 (_x : Polynomial ℤ) : Fin 14 → Polynomial ℤ :=
  ![1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0]

theorem initVec14Step1_def (x : Polynomial ℤ) :
    initVec14Step1 x = ![1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0] := rfl

/-- Exact value of $M_{14}^2 A_0$. -/
@[expose] noncomputable def initVec14Step2 (x : Polynomial ℤ) : Fin 14 → Polynomial ℤ :=
  ![1, x + 3, x + 4, x + 3, 2 * x + 5, 1, 1, 2 * x + 5,
    x ^ 2 + 6 * x + 9, 1, x ^ 2 + 5 * x + 8, 1, 1, 1]

theorem initVec14Step2_def (x : Polynomial ℤ) :
    initVec14Step2 x =
      ![1, x + 3, x + 4, x + 3, 2 * x + 5, 1, 1, 2 * x + 5,
        x ^ 2 + 6 * x + 9, 1, x ^ 2 + 5 * x + 8, 1, 1, 1] := rfl

/-- Exact value of $M_{14}^3 A_0$. -/
@[expose] noncomputable def initVec14Step3 (x : Polynomial ℤ) : Fin 14 → Polynomial ℤ :=
  ![1, x ^ 2 + 6 * x + 9, x ^ 2 + 9 * x + 15, x ^ 2 + 6 * x + 9,
    3 * x ^ 2 + 16 * x + 20, 2 * x + 5, 2 * x + 5, 3 * x ^ 2 + 16 * x + 20,
    x ^ 4 + 9 * x ^ 3 + 36 * x ^ 2 + 71 * x + 54, x ^ 2 + 7 * x + 10,
    x ^ 4 + 8 * x ^ 3 + 29 * x ^ 2 + 56 * x + 45, x ^ 2 + 6 * x + 9,
    3 * x + 6, 3 * x + 6]

theorem initVec14Step3_def (x : Polynomial ℤ) :
    initVec14Step3 x =
      ![1, x ^ 2 + 6 * x + 9, x ^ 2 + 9 * x + 15, x ^ 2 + 6 * x + 9,
        3 * x ^ 2 + 16 * x + 20, 2 * x + 5, 2 * x + 5, 3 * x ^ 2 + 16 * x + 20,
        x ^ 4 + 9 * x ^ 3 + 36 * x ^ 2 + 71 * x + 54, x ^ 2 + 7 * x + 10,
        x ^ 4 + 8 * x ^ 3 + 29 * x ^ 2 + 56 * x + 45, x ^ 2 + 6 * x + 9,
        3 * x + 6, 3 * x + 6] := rfl

/-- Exact value of $M_{14}^4 A_0$. -/
@[expose] noncomputable def initVec14Step4 (x : Polynomial ℤ) : Fin 14 → Polynomial ℤ :=
  ![1, x ^ 3 + 10 * x ^ 2 + 31 * x + 30, x ^ 3 + 16 * x ^ 2 + 56 * x + 56,
    x ^ 3 + 10 * x ^ 2 + 31 * x + 30, 4 * x ^ 3 + 35 * x ^ 2 + 92 * x + 76,
    3 * x ^ 2 + 16 * x + 20, 3 * x ^ 2 + 16 * x + 20,
    4 * x ^ 3 + 35 * x ^ 2 + 92 * x + 76,
    x ^ 6 + 12 * x ^ 5 + 67 * x ^ 4 + 223 * x ^ 3 + 462 * x ^ 2 + 547 * x + 278,
    x ^ 4 + 10 * x ^ 3 + 44 * x ^ 2 + 88 * x + 64,
    x ^ 6 + 11 * x ^ 5 + 57 * x ^ 4 + 178 * x ^ 3 + 355 * x ^ 2 + 422 * x + 224,
    x ^ 4 + 9 * x ^ 3 + 36 * x ^ 2 + 71 * x + 54,
    6 * x ^ 2 + 25 * x + 26, 6 * x ^ 2 + 25 * x + 26]

theorem initVec14Step4_def (x : Polynomial ℤ) :
    initVec14Step4 x =
      ![1, x ^ 3 + 10 * x ^ 2 + 31 * x + 30, x ^ 3 + 16 * x ^ 2 + 56 * x + 56,
        x ^ 3 + 10 * x ^ 2 + 31 * x + 30, 4 * x ^ 3 + 35 * x ^ 2 + 92 * x + 76,
        3 * x ^ 2 + 16 * x + 20, 3 * x ^ 2 + 16 * x + 20,
        4 * x ^ 3 + 35 * x ^ 2 + 92 * x + 76,
        x ^ 6 + 12 * x ^ 5 + 67 * x ^ 4 + 223 * x ^ 3 + 462 * x ^ 2 + 547 * x + 278,
        x ^ 4 + 10 * x ^ 3 + 44 * x ^ 2 + 88 * x + 64,
        x ^ 6 + 11 * x ^ 5 + 57 * x ^ 4 + 178 * x ^ 3 + 355 * x ^ 2 + 422 * x + 224,
        x ^ 4 + 9 * x ^ 3 + 36 * x ^ 2 + 71 * x + 54,
        6 * x ^ 2 + 25 * x + 26, 6 * x ^ 2 + 25 * x + 26] := rfl

/-- Exact value of $M_{14}^5 A_0$. -/
@[expose] noncomputable def initVec14Step5 (x : Polynomial ℤ) : Fin 14 → Polynomial ℤ :=
  ![1, x ^ 4 + 15 * x ^ 3 + 76 * x ^ 2 + 153 * x + 107,
    x ^ 4 + 25 * x ^ 3 + 142 * x ^ 2 + 296 * x + 209,
    x ^ 4 + 15 * x ^ 3 + 76 * x ^ 2 + 153 * x + 107,
    5 * x ^ 4 + 64 * x ^ 3 + 269 * x ^ 2 + 464 * x + 285,
    4 * x ^ 3 + 35 * x ^ 2 + 92 * x + 76, 4 * x ^ 3 + 35 * x ^ 2 + 92 * x + 76,
    5 * x ^ 4 + 64 * x ^ 3 + 269 * x ^ 2 + 464 * x + 285,
    x ^ 8 + 15 * x ^ 7 + 107 * x ^ 6 + 473 * x ^ 5 + 1417 * x ^ 4 + 2945 * x ^ 3 +
      4117 * x ^ 2 + 3475 * x + 1323,
    x ^ 6 + 13 * x ^ 5 + 78 * x ^ 4 + 277 * x ^ 3 + 594 * x ^ 2 + 699 * x + 342,
    x ^ 8 + 14 * x ^ 7 + 94 * x ^ 6 + 394 * x ^ 5 + 1127 * x ^ 4 + 2260 * x ^ 3 +
      3108 * x ^ 2 + 2650 * x + 1045,
    x ^ 6 + 12 * x ^ 5 + 67 * x ^ 4 + 223 * x ^ 3 + 462 * x ^ 2 + 547 * x + 278,
    10 * x ^ 3 + 66 * x ^ 2 + 143 * x + 102, 10 * x ^ 3 + 66 * x ^ 2 + 143 * x + 102]

theorem initVec14Step5_def (x : Polynomial ℤ) :
    initVec14Step5 x =
      ![1, x ^ 4 + 15 * x ^ 3 + 76 * x ^ 2 + 153 * x + 107,
        x ^ 4 + 25 * x ^ 3 + 142 * x ^ 2 + 296 * x + 209,
        x ^ 4 + 15 * x ^ 3 + 76 * x ^ 2 + 153 * x + 107,
        5 * x ^ 4 + 64 * x ^ 3 + 269 * x ^ 2 + 464 * x + 285,
        4 * x ^ 3 + 35 * x ^ 2 + 92 * x + 76, 4 * x ^ 3 + 35 * x ^ 2 + 92 * x + 76,
        5 * x ^ 4 + 64 * x ^ 3 + 269 * x ^ 2 + 464 * x + 285,
        x ^ 8 + 15 * x ^ 7 + 107 * x ^ 6 + 473 * x ^ 5 + 1417 * x ^ 4 + 2945 * x ^ 3 +
          4117 * x ^ 2 + 3475 * x + 1323,
        x ^ 6 + 13 * x ^ 5 + 78 * x ^ 4 + 277 * x ^ 3 + 594 * x ^ 2 + 699 * x + 342,
        x ^ 8 + 14 * x ^ 7 + 94 * x ^ 6 + 394 * x ^ 5 + 1127 * x ^ 4 + 2260 * x ^ 3 +
          3108 * x ^ 2 + 2650 * x + 1045,
        x ^ 6 + 12 * x ^ 5 + 67 * x ^ 4 + 223 * x ^ 3 + 462 * x ^ 2 + 547 * x + 278,
        10 * x ^ 3 + 66 * x ^ 2 + 143 * x + 102, 10 * x ^ 3 + 66 * x ^ 2 + 143 * x + 102] := rfl

/-- Exact value of $M_{14}^6 A_0$. -/
@[expose] noncomputable def initVec14Step6 (x : Polynomial ℤ) : Fin 14 → Polynomial ℤ :=
  ![1, x ^ 5 + 21 * x ^ 4 + 155 * x ^ 3 + 498 * x ^ 2 + 724 * x + 393,
    x ^ 5 + 36 * x ^ 4 + 295 * x ^ 3 + 976 * x ^ 2 + 1433 * x + 780,
    x ^ 5 + 21 * x ^ 4 + 155 * x ^ 3 + 498 * x ^ 2 + 724 * x + 393,
    6 * x ^ 5 + 105 * x ^ 4 + 628 * x ^ 3 + 1709 * x ^ 2 + 2182 * x + 1065,
    5 * x ^ 4 + 64 * x ^ 3 + 269 * x ^ 2 + 464 * x + 285,
    5 * x ^ 4 + 64 * x ^ 3 + 269 * x ^ 2 + 464 * x + 285,
    6 * x ^ 5 + 105 * x ^ 4 + 628 * x ^ 3 + 1709 * x ^ 2 + 2182 * x + 1065,
    x ^ 10 + 18 * x ^ 9 + 156 * x ^ 8 + 855 * x ^ 7 + 3276 * x ^ 6 + 9163 * x ^ 5 +
      18958 * x ^ 4 + 28657 * x ^ 3 + 30168 * x ^ 2 + 19749 * x + 6003,
    x ^ 8 + 16 * x ^ 7 + 121 * x ^ 6 + 564 * x ^ 5 + 1772 * x ^ 4 + 3816 * x ^ 3 +
      5410 * x ^ 2 + 4516 * x + 1665,
    x ^ 10 + 17 * x ^ 9 + 140 * x ^ 8 + 733 * x ^ 7 + 2696 * x ^ 6 + 7273 * x ^ 5 +
      14596 * x ^ 4 + 21595 * x ^ 3 + 22576 * x ^ 2 + 14951 * x + 4680,
    x ^ 8 + 15 * x ^ 7 + 107 * x ^ 6 + 473 * x ^ 5 + 1417 * x ^ 4 + 2945 * x ^ 3 +
      4117 * x ^ 2 + 3475 * x + 1323,
    15 * x ^ 4 + 140 * x ^ 3 + 478 * x ^ 2 + 709 * x + 387,
    15 * x ^ 4 + 140 * x ^ 3 + 478 * x ^ 2 + 709 * x + 387]

theorem initVec14Step6_def (x : Polynomial ℤ) :
    initVec14Step6 x =
      ![1, x ^ 5 + 21 * x ^ 4 + 155 * x ^ 3 + 498 * x ^ 2 + 724 * x + 393,
        x ^ 5 + 36 * x ^ 4 + 295 * x ^ 3 + 976 * x ^ 2 + 1433 * x + 780,
        x ^ 5 + 21 * x ^ 4 + 155 * x ^ 3 + 498 * x ^ 2 + 724 * x + 393,
        6 * x ^ 5 + 105 * x ^ 4 + 628 * x ^ 3 + 1709 * x ^ 2 + 2182 * x + 1065,
        5 * x ^ 4 + 64 * x ^ 3 + 269 * x ^ 2 + 464 * x + 285,
        5 * x ^ 4 + 64 * x ^ 3 + 269 * x ^ 2 + 464 * x + 285,
        6 * x ^ 5 + 105 * x ^ 4 + 628 * x ^ 3 + 1709 * x ^ 2 + 2182 * x + 1065,
        x ^ 10 + 18 * x ^ 9 + 156 * x ^ 8 + 855 * x ^ 7 + 3276 * x ^ 6 + 9163 * x ^ 5 +
          18958 * x ^ 4 + 28657 * x ^ 3 + 30168 * x ^ 2 + 19749 * x + 6003,
        x ^ 8 + 16 * x ^ 7 + 121 * x ^ 6 + 564 * x ^ 5 + 1772 * x ^ 4 + 3816 * x ^ 3 +
          5410 * x ^ 2 + 4516 * x + 1665,
        x ^ 10 + 17 * x ^ 9 + 140 * x ^ 8 + 733 * x ^ 7 + 2696 * x ^ 6 + 7273 * x ^ 5 +
          14596 * x ^ 4 + 21595 * x ^ 3 + 22576 * x ^ 2 + 14951 * x + 4680,
        x ^ 8 + 15 * x ^ 7 + 107 * x ^ 6 + 473 * x ^ 5 + 1417 * x ^ 4 + 2945 * x ^ 3 +
          4117 * x ^ 2 + 3475 * x + 1323,
        15 * x ^ 4 + 140 * x ^ 3 + 478 * x ^ 2 + 709 * x + 387,
        15 * x ^ 4 + 140 * x ^ 3 + 478 * x ^ 2 + 709 * x + 387] := rfl

private theorem statesMatrix14_mulVec_of_eq (x : Polynomial ℤ) (v w : Fin 14 → Polynomial ℤ)
    (h : ∀ k : Fin 14,
      (Matrix.mulVec (let s := x + 1
       let t := x + 2
       let u := x ^ 2 + 3 * x + 2
       let v0 := x ^ 2 + 3 * x + 3
       ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
         ![1, t, 0, 0, 0, s, 0, 0, 0, 0, 0, 0, 0, 1],
         ![1, 0, s, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
         ![1, 0, 0, t, 0, 0, s, 0, 0, 0, 0, 0, 1, 0],
         ![1, 0, s, 0, t, 0, 0, 1, 0, 0, 0, 0, 0, 0],
         ![0, 1, 0, 0, 0, s, 0, 0, 0, 0, 0, 0, 0, 1],
         ![0, 0, 0, 1, 0, 0, s, 0, 0, 0, 0, 0, 1, 0],
         ![1, 0, s, 0, 1, 0, 0, t, 0, 0, 0, 0, 0, 0],
         ![1, 0, s, 0, t, 0, 0, t, v0, u, 0, 0, 0, 0],
         ![0, 0, 0, 0, 0, 0, 0, 0, 1, s, 0, 0, 0, 0],
         ![1, t, 0, t, 0, s, s, 0, 0, 0, v0, u, t, t],
         ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, s, 0, 0],
         ![0, 0, 0, 1, 0, 0, s, 0, 0, 0, 0, 0, t, 0],
         ![0, 1, 0, 0, 0, s, 0, 0, 0, 0, 0, 0, 0, t]]) v) k = w k) :
    (statesMatrix14 x).mulVec v = w := by
  funext k
  rw [statesMatrix14_def]
  exact h k

private theorem mulVec_entry_ring (x : Polynomial ℤ) (v w : Fin 14 → Polynomial ℤ)
    (hc : ∀ k : Fin 14,
      (Matrix.mulVec (![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
         ![1, x + 2, 0, 0, 0, x + 1, 0, 0, 0, 0, 0, 0, 0, 1],
         ![1, 0, x + 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
         ![1, 0, 0, x + 2, 0, 0, x + 1, 0, 0, 0, 0, 0, 1, 0],
         ![1, 0, x + 1, 0, x + 2, 0, 0, 1, 0, 0, 0, 0, 0, 0],
         ![0, 1, 0, 0, 0, x + 1, 0, 0, 0, 0, 0, 0, 0, 1],
         ![0, 0, 0, 1, 0, 0, x + 1, 0, 0, 0, 0, 0, 1, 0],
         ![1, 0, x + 1, 0, 1, 0, 0, x + 2, 0, 0, 0, 0, 0, 0],
         ![1, 0, x + 1, 0, x + 2, 0, 0, x + 2, x ^ 2 + 3 * x + 3, x ^ 2 + 3 * x + 2,
            0, 0, 0, 0],
         ![0, 0, 0, 0, 0, 0, 0, 0, 1, x + 1, 0, 0, 0, 0],
         ![1, x + 2, 0, x + 2, 0, x + 1, x + 1, 0, 0, 0, x ^ 2 + 3 * x + 3,
            x ^ 2 + 3 * x + 2, x + 2, x + 2],
         ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, x + 1, 0, 0],
         ![0, 0, 0, 1, 0, 0, x + 1, 0, 0, 0, 0, 0, x + 2, 0],
         ![0, 1, 0, 0, 0, x + 1, 0, 0, 0, 0, 0, 0, 0, x + 2]] :
           Matrix (Fin 14) (Fin 14) (Polynomial ℤ)) v) k = w k) :
    (statesMatrix14 x).mulVec v = w :=
  statesMatrix14_mulVec_of_eq x v w hc

theorem statesMatrix14_mulVec_step1 (x : Polynomial ℤ) :
    (statesMatrix14 x).mulVec fundamentalInitVec14 = initVec14Step1 x := by
  rw [fundamentalInitVec14_def, initVec14Step1_def]
  refine mulVec_entry_ring x _ _ fun k ↦ ?_
  fin_cases k <;>
    (simp only [Matrix.mulVec, dotProduct, fin14_sum, vecCons14_eval, vecCons14_eval_mk]; ring)

theorem statesMatrix14_mulVec_step2 (x : Polynomial ℤ) :
    (statesMatrix14 x).mulVec (initVec14Step1 x) = initVec14Step2 x := by
  rw [initVec14Step1_def, initVec14Step2_def]
  refine mulVec_entry_ring x _ _ fun k ↦ ?_
  fin_cases k <;>
    (simp only [Matrix.mulVec, dotProduct, fin14_sum, vecCons14_eval, vecCons14_eval_mk]; ring)

theorem statesMatrix14_mulVec_step3 (x : Polynomial ℤ) :
    (statesMatrix14 x).mulVec (initVec14Step2 x) = initVec14Step3 x := by
  rw [initVec14Step2_def, initVec14Step3_def]
  refine mulVec_entry_ring x _ _ fun k ↦ ?_
  fin_cases k <;>
    (simp only [Matrix.mulVec, dotProduct, fin14_sum, vecCons14_eval, vecCons14_eval_mk]; ring)

theorem statesMatrix14_mulVec_step4 (x : Polynomial ℤ) :
    (statesMatrix14 x).mulVec (initVec14Step3 x) = initVec14Step4 x := by
  rw [initVec14Step3_def, initVec14Step4_def]
  refine mulVec_entry_ring x _ _ fun k ↦ ?_
  fin_cases k <;>
    (simp only [Matrix.mulVec, dotProduct, fin14_sum, vecCons14_eval, vecCons14_eval_mk]; ring)

theorem statesMatrix14_mulVec_step5 (x : Polynomial ℤ) :
    (statesMatrix14 x).mulVec (initVec14Step4 x) = initVec14Step5 x := by
  rw [initVec14Step4_def, initVec14Step5_def]
  refine mulVec_entry_ring x _ _ fun k ↦ ?_
  fin_cases k <;>
    (simp only [Matrix.mulVec, dotProduct, fin14_sum, vecCons14_eval, vecCons14_eval_mk]; ring)

theorem statesMatrix14_mulVec_step6 (x : Polynomial ℤ) :
    (statesMatrix14 x).mulVec (initVec14Step5 x) = initVec14Step6 x := by
  rw [initVec14Step5_def, initVec14Step6_def]
  refine mulVec_entry_ring x _ _ fun k ↦ ?_
  fin_cases k <;>
    (simp only [Matrix.mulVec, dotProduct, fin14_sum, vecCons14_eval, vecCons14_eval_mk]; ring)

/-- On the upper subsystem (indices `0, 1, 2, 3, 4, 5, 6, 7, 12, 13`), $M^4 A_0$ satisfies the
degree-4 characteristic polynomial
$(\lambda - 1)(\lambda - x - 1)((\lambda - x - 2)^2 - (2x + 3))$. -/
theorem statesMatrix14_upper_rec4 (x : Polynomial ℤ) (i : Fin 14)
    (hi : i ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 12, 13} : Finset (Fin 14))) (n : ℕ) :
    let M := statesMatrix14 x
    let c3 := 3 * x + 6
    let c2 := -(3 * x ^ 2 + 11 * x + 10)
    let c1 := x ^ 3 + 6 * x ^ 2 + 11 * x + 6
    let c0 := -(x ^ 3 + 3 * x ^ 2 + 3 * x + 1)
    ((M ^ (n + 4)).mulVec fundamentalInitVec14) i =
      c3 * ((M ^ (n + 3)).mulVec fundamentalInitVec14) i +
        c2 * ((M ^ (n + 2)).mulVec fundamentalInitVec14) i +
        c1 * ((M ^ (n + 1)).mulVec fundamentalInitVec14) i +
        c0 * ((M ^ n).mulVec fundamentalInitVec14) i := by
  intro M c3 c2 c1 c0
  have hs1 := statesMatrix14_mulVec_step1 x
  have hs2 := statesMatrix14_mulVec_step2 x
  have hs3 := statesMatrix14_mulVec_step3 x
  have hs4 := statesMatrix14_mulVec_step4 x
  have hpow2 : (M ^ 2).mulVec fundamentalInitVec14 = initVec14Step2 x := by
    rw [sq, ← Matrix.mulVec_mulVec, hs1, hs2]
  have hpow3 : (M ^ 3).mulVec fundamentalInitVec14 = initVec14Step3 x := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hpow2, hs3]
  have hpow4 : (M ^ 4).mulVec fundamentalInitVec14 = initVec14Step4 x := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hpow3, hs4]
  have hbase : ∀ j ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 12, 13} : Finset (Fin 14)),
      ((M ^ 4).mulVec fundamentalInitVec14) j =
        c3 * ((M ^ 3).mulVec fundamentalInitVec14) j +
          c2 * ((M ^ 2).mulVec fundamentalInitVec14) j +
          c1 * (M.mulVec fundamentalInitVec14) j +
          c0 * fundamentalInitVec14 j := by
    intro j hj
    rw [hpow4, hpow3, hpow2, hs1]
    dsimp only [M, c3, c2, c1, c0]
    rw [fundamentalInitVec14_def, initVec14Step1_def, initVec14Step2_def, initVec14Step3_def,
      initVec14Step4_def]
    fin_cases j <;>
      first
      | exact absurd hj (by decide)
      | (simp only [vecCons14_eval_mk]; ring)
  have hupper_closed : ∀ (v : Fin 14 → Polynomial ℤ),
      (∀ j ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 12, 13} : Finset (Fin 14)), v j = 0) →
      ∀ j ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 12, 13} : Finset (Fin 14)), (M.mulVec v) j = 0 := by
    intro v hv j hj
    dsimp only [M]
    rw [statesMatrix14_def]
    fin_cases j <;>
      first
      | exact absurd hj (by decide)
      | (simp only [Matrix.mulVec, dotProduct, fin14_sum, vecCons14_eval, vecCons14_eval_mk]
         repeat (first | rw [hv 0 (by decide)] | rw [hv 1 (by decide)] | rw [hv 2 (by decide)] |
           rw [hv 3 (by decide)] | rw [hv 4 (by decide)] | rw [hv 5 (by decide)] |
           rw [hv 6 (by decide)] | rw [hv 7 (by decide)] | rw [hv 12 (by decide)] |
           rw [hv 13 (by decide)])
         ring)
  let d : ℕ → Fin 14 → Polynomial ℤ := fun k ↦
    (M ^ (k + 4)).mulVec fundamentalInitVec14 -
      (c3 • (M ^ (k + 3)).mulVec fundamentalInitVec14 +
        c2 • (M ^ (k + 2)).mulVec fundamentalInitVec14 +
        c1 • (M ^ (k + 1)).mulVec fundamentalInitVec14 +
        c0 • (M ^ k).mulVec fundamentalInitVec14)
  have hd_zero : ∀ k j, j ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 12, 13} : Finset (Fin 14)) →
      d k j = 0 := by
    intro k
    induction k with
    | zero =>
      intro j hj
      simp only [d, zero_add, pow_zero, pow_one, Matrix.one_mulVec, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero]
      exact hbase j hj
    | succ k ih =>
      have hp : ∀ m, M.mulVec ((M ^ m).mulVec fundamentalInitVec14) =
          (M ^ (m + 1)).mulVec fundamentalInitVec14 := fun m ↦ by
        rw [Matrix.mulVec_mulVec, ← pow_succ']
      have hstep : d (k + 1) = M.mulVec (d k) := by
        dsimp only [d]
        simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, hp]
      rw [hstep]
      exact hupper_closed (d k) ih
  have hdi := hd_zero n i hi
  simp only [d, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at hdi
  exact hdi

/-- Every coordinate of $M^n A_0$ satisfies the degree-6 minimal-polynomial recurrence
$(\lambda - 1)(\lambda - x - 1)((\lambda - x - 2)^2 - (2x + 3))
(\lambda^2 - (x + 2)^2 \lambda + (x + 1)^3) = 0$. -/
theorem statesMatrix14_rec6 (x : Polynomial ℤ) (i : Fin 14) (n : ℕ) :
    let M := statesMatrix14 x
    let e5 := x ^ 2 + 7 * x + 10
    let e4 := -(4 * x ^ 3 + 24 * x ^ 2 + 50 * x + 35)
    let e3 := 6 * x ^ 4 + 39 * x ^ 3 + 99 * x ^ 2 + 116 * x + 52
    let e2 := -(4 * x ^ 5 + 30 * x ^ 4 + 92 * x ^ 3 + 143 * x ^ 2 + 112 * x + 35)
    let e1 := x ^ 6 + 10 * x ^ 5 + 39 * x ^ 4 + 77 * x ^ 3 + 82 * x ^ 2 + 45 * x + 10
    let e0 := -(x + 1) ^ 6
    ((M ^ (n + 6)).mulVec fundamentalInitVec14) i =
      e5 * ((M ^ (n + 5)).mulVec fundamentalInitVec14) i +
        e4 * ((M ^ (n + 4)).mulVec fundamentalInitVec14) i +
        e3 * ((M ^ (n + 3)).mulVec fundamentalInitVec14) i +
        e2 * ((M ^ (n + 2)).mulVec fundamentalInitVec14) i +
        e1 * ((M ^ (n + 1)).mulVec fundamentalInitVec14) i +
        e0 * ((M ^ n).mulVec fundamentalInitVec14) i := by
  intro M e5 e4 e3 e2 e1 e0
  have hs1 := statesMatrix14_mulVec_step1 x
  have hs2 := statesMatrix14_mulVec_step2 x
  have hs3 := statesMatrix14_mulVec_step3 x
  have hs4 := statesMatrix14_mulVec_step4 x
  have hs5 := statesMatrix14_mulVec_step5 x
  have hs6 := statesMatrix14_mulVec_step6 x
  have hpow2 : (M ^ 2).mulVec fundamentalInitVec14 = initVec14Step2 x := by
    rw [sq, ← Matrix.mulVec_mulVec, hs1, hs2]
  have hpow3 : (M ^ 3).mulVec fundamentalInitVec14 = initVec14Step3 x := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hpow2, hs3]
  have hpow4 : (M ^ 4).mulVec fundamentalInitVec14 = initVec14Step4 x := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hpow3, hs4]
  have hpow5 : (M ^ 5).mulVec fundamentalInitVec14 = initVec14Step5 x := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hpow4, hs5]
  have hpow6 : (M ^ 6).mulVec fundamentalInitVec14 = initVec14Step6 x := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hpow5, hs6]
  have hbase : ∀ j : Fin 14,
      ((M ^ 6).mulVec fundamentalInitVec14) j =
        e5 * ((M ^ 5).mulVec fundamentalInitVec14) j +
          e4 * ((M ^ 4).mulVec fundamentalInitVec14) j +
          e3 * ((M ^ 3).mulVec fundamentalInitVec14) j +
          e2 * ((M ^ 2).mulVec fundamentalInitVec14) j +
          e1 * (M.mulVec fundamentalInitVec14) j +
          e0 * fundamentalInitVec14 j := by
    intro j
    rw [hpow6, hpow5, hpow4, hpow3, hpow2, hs1]
    dsimp only [M, e5, e4, e3, e2, e1, e0]
    rw [fundamentalInitVec14_def, initVec14Step1_def, initVec14Step2_def, initVec14Step3_def,
      initVec14Step4_def, initVec14Step5_def, initVec14Step6_def]
    fin_cases j <;> (simp only [vecCons14_eval_mk]; ring)
  have hind : ∀ k, (M ^ (k + 6)).mulVec fundamentalInitVec14 =
      e5 • (M ^ (k + 5)).mulVec fundamentalInitVec14 +
        e4 • (M ^ (k + 4)).mulVec fundamentalInitVec14 +
        e3 • (M ^ (k + 3)).mulVec fundamentalInitVec14 +
        e2 • (M ^ (k + 2)).mulVec fundamentalInitVec14 +
        e1 • (M ^ (k + 1)).mulVec fundamentalInitVec14 +
        e0 • (M ^ k).mulVec fundamentalInitVec14 := by
    intro k
    induction k with
    | zero =>
      funext j
      simp only [zero_add, pow_zero, pow_one, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      exact hbase j
    | succ k ih =>
      have hp : ∀ m, M.mulVec ((M ^ m).mulVec fundamentalInitVec14) =
          (M ^ (m + 1)).mulVec fundamentalInitVec14 := fun m ↦ by
        rw [Matrix.mulVec_mulVec, ← pow_succ']
      have hstep := congrArg M.mulVec ih
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hp] at hstep
      exact hstep
  exact congrFun (hind n) i

end SymmetriesAndRecurrence

end Papers.arxiv_2508_10410
