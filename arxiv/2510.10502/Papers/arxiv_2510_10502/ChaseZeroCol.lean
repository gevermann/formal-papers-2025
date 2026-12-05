module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Huang, Jungong Xue, "Exact deflation
   for accurate SVD computation of nonnegative bidiagonal products of arbitrary rank",
   arXiv:2510.10502, https://arxiv.org/abs/2510.10502v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10502.CompoundPerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.NumericalAnalysis.FloatingPoint.Basic

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Active Deflation Stage Carrier, Zero-Column Chasing, and Algorithm 2 Errata Witnesses

This module formalizes the intermediate active-block carrier `deflateStageMatrix`, subtraction-free
planar orthogonal reflection chasing `chaseZeroCol`, and compiling counterexample witnesses for the
unchased column-permutation and trailing zero-row cases in Section 4.2 and Algorithm 2 of
`arXiv:2510.10502v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.deflateStageMatrix`,
  `Papers.arxiv_2510_10502.deflateStageMatrix_zero`,
  `Papers.arxiv_2510_10502.deflateStageMatrix_done`,
  `Papers.arxiv_2510_10502.deflateStageMatrix_advance`: active deflation block structure,
  initial identity, terminal `eq:biform` full-rank bidiagonal extraction, and peeling advance.
* `Papers.arxiv_2510_10502.planarReflect`, `Papers.arxiv_2510_10502.bulgeStageMatrix`,
  `Papers.arxiv_2510_10502.chaseZeroColStep`, `Papers.arxiv_2510_10502.chaseZeroCol`,
  `Papers.arxiv_2510_10502.chaseZeroCol_spec`: symmetric `2 × 2` planar orthogonal reflections
  and subtraction-free upward bulge chasing eliminating `(t - 1, t)`.
* `Papers.arxiv_2510_10502.alg2_unchased_col_perm_counterexample_fin_three`,
  `Papers.arxiv_2510_10502.alg2_trailing_zero_row_coupling_counterexample_fin_two`: explicit
  nonnegative `BidiagProd` counterexample witnesses on `Fin 3` and `Fin 2`.

## Formalization Notes

* In `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 4.2
  (lines 745–747) and Algorithm 2 (`\label{a5}`, lines 812–818, 826), permuting
  a vanishing first trailing column without chasing moves a nonzero `(t - 1, t)` coupling entry
  out of the bidiagonal band (`alg2_unchased_col_perm_counterexample_fin_three`), while deleting
  that column discards the coupling entry and alters the singular values. Similarly, when all
  trailing rows vanish with a nonzero `(t - 1, t)` coupling entry, that entry remains outside the
  leading `rank × rank` block of `\eqref{biform}`
  (`alg2_trailing_zero_row_coupling_counterexample_fin_two`).
-/

@[expose] public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

/-! ### 1. Active deflation stage matrix carrier -/

section DeflateStageMatrix

/-- Canonical `n₀ × n_K` block structure after `t` completed bidiagonal deflation steps with active
trailing dimensions `n' × m'` (`t + n' ≤ n₀`, `t + m' ≤ n_K`). -/
def deflateStageMatrix (n₀ n_K t n' m' : ℕ) (_htn : t + n' ≤ n₀) (_htm : t + m' ≤ n_K)
    (d e : Fin t → ℝ) (A_trail : Matrix (Fin n') (Fin m') ℝ) : Matrix (Fin n₀) (Fin n_K) ℝ :=
  of fun (i : Fin n₀) (j : Fin n_K) ↦
    if hi : (i : ℕ) < t then
      if (j : ℕ) = (i : ℕ) then d ⟨i, hi⟩
      else if (j : ℕ) = (i : ℕ) + 1 then e ⟨i, hi⟩ else 0
    else if _ : (i : ℕ) < t + n' then
      if _ : t ≤ (j : ℕ) ∧ (j : ℕ) < t + m' then
        A_trail ⟨(i : ℕ) - t, by omega⟩ ⟨(j : ℕ) - t, by omega⟩
      else 0
    else 0

/-- Definitional expansion of `deflateStageMatrix`. -/
theorem deflateStageMatrix_def (n₀ n_K t n' m' : ℕ) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    (d e : Fin t → ℝ) (A_trail : Matrix (Fin n') (Fin m') ℝ) :
    deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail =
      of fun (i : Fin n₀) (j : Fin n_K) ↦
        if hi : (i : ℕ) < t then
          if (j : ℕ) = (i : ℕ) then d ⟨i, hi⟩
          else if (j : ℕ) = (i : ℕ) + 1 then e ⟨i, hi⟩ else 0
        else if _ : (i : ℕ) < t + n' then
          if _ : t ≤ (j : ℕ) ∧ (j : ℕ) < t + m' then
            A_trail ⟨(i : ℕ) - t, by omega⟩ ⟨(j : ℕ) - t, by omega⟩
          else 0
        else 0 := rfl

@[simp, grind =]
theorem deflateStageMatrix_apply (n₀ n_K t n' m' : ℕ) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    (d e : Fin t → ℝ) (A_trail : Matrix (Fin n') (Fin m') ℝ) (i : Fin n₀) (j : Fin n_K) :
    deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail i j =
      if hi : (i : ℕ) < t then
        if (j : ℕ) = (i : ℕ) then d ⟨i, hi⟩
        else if (j : ℕ) = (i : ℕ) + 1 then e ⟨i, hi⟩ else 0
      else if _ : (i : ℕ) < t + n' then
        if _ : t ≤ (j : ℕ) ∧ (j : ℕ) < t + m' then
          A_trail ⟨(i : ℕ) - t, by omega⟩ ⟨(j : ℕ) - t, by omega⟩
        else 0
      else 0 := rfl

/-- At `t = 0` with full active dimensions `n₀ × n_K`, `deflateStageMatrix` equals `A`. -/
@[simp]
theorem deflateStageMatrix_zero (n₀ n_K : ℕ) (A : Matrix (Fin n₀) (Fin n_K) ℝ) :
    deflateStageMatrix n₀ n_K 0 n₀ n_K (by omega) (by omega) Fin.elim0 Fin.elim0 A = A := by
  ext i j; simp [deflateStageMatrix_apply, i.2, j.2]

/-- Terminal deflation stage (`eq:biform`, line 747): when `n' = 0 ∨ m' = 0` and the last coupling
entry vanishes (`0 < t → e ⟨t - 1, _⟩ = 0`), `deflateStageMatrix` equals `Matrix.upperBidiag` on the
top-left `t × t` block, vanishes outside `[0, t) × [0, t)`, and when `∀ p, 0 < d p` has positive
leading determinant `∏ p, d p > 0` and exact matrix rank `t`. -/
theorem deflateStageMatrix_done {n₀ n_K t n' m' : ℕ} (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    (d e : Fin t → ℝ) (A_trail : Matrix (Fin n') (Fin m') ℝ)
    (hdone : n' = 0 ∨ m' = 0) (he : ∀ ht : 0 < t, e ⟨t - 1, by omega⟩ = 0) :
    let B := Matrix.upperBidiag d (fun p : Fin (t - 1) ↦ e ⟨p, by omega⟩)
    let M := deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail
    M.submatrix (Fin.castLE (by omega : t ≤ n₀)) (Fin.castLE (by omega : t ≤ n_K)) = B ∧
      (∀ (i : Fin n₀) (j : Fin n_K), t ≤ (i : ℕ) ∨ t ≤ (j : ℕ) → M i j = 0) ∧
      M = rectId n₀ t ℝ * B * rectId t n_K ℝ ∧
      ((∀ p : Fin t, 0 < d p) → 0 < B.det ∧ M.rank = t) := by
  intro B M
  have hsub : M.submatrix (Fin.castLE (by omega : t ≤ n₀))
      (Fin.castLE (by omega : t ≤ n_K)) = B := by
    ext i j
    simp only [submatrix_apply, M, deflateStageMatrix_apply, Fin.val_castLE, i.2, ↓reduceDIte]
    split_ifs with h1 h2
    · rcases Fin.ext h1.symm with rfl; simp [B]
    · simpa [B] using (Matrix.upperBidiag_apply_of_eq_add_one d
        (fun p : Fin (t - 1) ↦ e ⟨p, by omega⟩) h2).symm
    · exact (Matrix.upperBidiag_apply_of_ne d _ ⟨h1, h2⟩).symm
  have hout : ∀ (i : Fin n₀) (j : Fin n_K), t ≤ (i : ℕ) ∨ t ≤ (j : ℕ) → M i j = 0 := by
    intro i j hij; simp only [M, deflateStageMatrix_apply]
    split_ifs with hi h1 h2 hi' hj'
    · omega
    · have hpos : 0 < t := by omega
      have hfin : (⟨(i : ℕ), hi⟩ : Fin t) = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin, he hpos]
    · rfl
    · rcases hdone with rfl | rfl <;> omega
    · rfl
    · rfl
  have hfac : M = rectId n₀ t ℝ * B * rectId t n_K ℝ := by
    ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply]
    by_cases hi : (i : ℕ) < t
    · rw [Finset.sum_eq_single ⟨i, hi⟩
        (fun k _ hk ↦ by
          simp [rectId_apply, show (i : ℕ) ≠ (k : ℕ) from fun e ↦ hk (Fin.ext e.symm)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [rectId_apply, ↓reduceIte, one_mul, Matrix.mul_apply]
      by_cases hj : (j : ℕ) < t
      · rw [Finset.sum_eq_single ⟨j, hj⟩
          (fun l _ hl ↦ by simp [show (l : ℕ) ≠ (j : ℕ) from fun e ↦ hl (Fin.ext e)])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simpa [rectId_apply] using Matrix.ext_iff.mpr hsub ⟨i, hi⟩ ⟨j, hj⟩
      · rw [hout i j (Or.inr (by omega))]
        exact (Finset.sum_eq_zero fun l _ ↦ by
          simp [show (l : ℕ) ≠ (j : ℕ) by omega]).symm
    · rw [hout i j (Or.inl (by omega))]
      exact (Finset.sum_eq_zero fun k _ ↦ by
        simp [rectId_apply, show (i : ℕ) ≠ (k : ℕ) by omega]).symm
  refine ⟨hsub, hout, hfac, fun hd ↦ ?_⟩
  have hdet : 0 < B.det := by rw [Matrix.det_upperBidiag]; exact Finset.prod_pos fun p _ ↦ hd p
  refine ⟨hdet, le_antisymm ?_ ?_⟩
  · rw [hfac, Matrix.mul_assoc]
    exact (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_height B).trans_eq (Fintype.card_fin t)))
  · rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨(Fin.castLEOrderEmb (by omega : t ≤ n₀)).toEmbedding,
      (Fin.castLEOrderEmb (by omega : t ≤ n_K)).toEmbedding, ?_⟩
    have heq : M.submatrix (Fin.castLEOrderEmb (by omega : t ≤ n₀)).toEmbedding
        (Fin.castLEOrderEmb (by omega : t ≤ n_K)).toEmbedding = B := by
      ext a b; exact Matrix.ext_iff.mpr hsub a b
    rw [heq]; exact hdet.ne'

/-- Direct sum `1 ⊕ A_next` on `Fin (n + 1) × Fin (m + 1)`. -/
def blockOneSum {n m : ℕ} {R : Type*} [Zero R] [One R]
    (A_next : Matrix (Fin n) (Fin m) R) : Matrix (Fin (n + 1)) (Fin (m + 1)) R :=
  of fun (i : Fin (n + 1)) (j : Fin (m + 1)) ↦
    if hi : (i : ℕ) = 0 then if (j : ℕ) = 0 then 1 else 0
    else if hj : (j : ℕ) = 0 then 0
    else A_next ⟨(i : ℕ) - 1, by have := i.2; omega⟩ ⟨(j : ℕ) - 1, by have := j.2; omega⟩

/-- Definitional expansion of `blockOneSum`. -/
theorem blockOneSum_def {n m : ℕ} {R : Type*} [Zero R] [One R]
    (A_next : Matrix (Fin n) (Fin m) R) :
    blockOneSum A_next =
      of fun (i : Fin (n + 1)) (j : Fin (m + 1)) ↦
        if hi : (i : ℕ) = 0 then if (j : ℕ) = 0 then 1 else 0
        else if hj : (j : ℕ) = 0 then 0
        else A_next ⟨(i : ℕ) - 1, by have := i.2; omega⟩
          ⟨(j : ℕ) - 1, by have := j.2; omega⟩ := rfl

@[simp, grind =]
theorem blockOneSum_apply {n m : ℕ} {R : Type*} [Zero R] [One R]
    (A_next : Matrix (Fin n) (Fin m) R) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    blockOneSum A_next i j =
      if hi : (i : ℕ) = 0 then if (j : ℕ) = 0 then 1 else 0
      else if hj : (j : ℕ) = 0 then 0
      else A_next ⟨(i : ℕ) - 1, by have := i.2; omega⟩
        ⟨(j : ℕ) - 1, by have := j.2; omega⟩ := rfl

/-- `blockOneSum A_next` coincides with `Matrix.fromBlocks 1 0 0 A_next` reindexed along
`finSumFinEquiv`. -/
theorem blockOneSum_eq_reindex_fromBlocks {n m : ℕ} {R : Type*} [Zero R] [One R]
    (A_next : Matrix (Fin n) (Fin m) R) :
    blockOneSum A_next =
      Matrix.reindex
        (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n)))
        (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m)))
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0 A_next) := by
  have h0 : ∀ {k}, (0 : Fin (1 + k)) = Fin.castAdd k (0 : Fin 1) := rfl
  have hs : ∀ {k} (x : Fin k), Fin.cast (Nat.add_comm 1 k).symm x.succ = Fin.natAdd 1 x :=
    fun x ↦ Fin.ext (by simp; omega)
  ext i j
  rw [blockOneSum_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [h0, finSumFinEquiv_symm_apply_castAdd]
  · simp [h0, hs, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  · simp [h0, hs, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  · simp [hs, finSumFinEquiv_symm_apply_natAdd]

/-- Peeling advance (`deflateStageMatrix_advance`) matching Section 4.1 line 610 and Section 4.2
line 734: when `A_trail = blockOneSum A_next * elemUpp (m'' + 1) 0 d_new e_new`,
`deflateStageMatrix` advances from `(t, n'' + 1, m'' + 1)` to `(t + 1, n'', m'')`. -/
theorem deflateStageMatrix_advance {n₀ n_K t n'' m'' : ℕ}
    (htn : t + (n'' + 1) ≤ n₀) (htm : t + (m'' + 1) ≤ n_K)
    (d e : Fin t → ℝ) (A_trail : Matrix (Fin (n'' + 1)) (Fin (m'' + 1)) ℝ)
    (d_new e_new : ℝ) (A_next : Matrix (Fin n'') (Fin m'') ℝ)
    (hA : A_trail = blockOneSum A_next * elemUpp (m'' + 1) 0 d_new e_new) :
    deflateStageMatrix n₀ n_K t (n'' + 1) (m'' + 1) htn htm d e A_trail =
      deflateStageMatrix n₀ n_K (t + 1) n'' m'' (by omega) (by omega)
        (Fin.snoc d d_new) (Fin.snoc e (if 0 < m'' then e_new else 0)) A_next := by
  have hA_apply : ∀ (r : Fin (n'' + 1)) (c : Fin (m'' + 1)), A_trail r c =
      if hr : (r : ℕ) = 0 then
        if (c : ℕ) = 0 then d_new else if (c : ℕ) = 1 then e_new else 0
      else if hc : (c : ℕ) = 0 then 0
      else A_next ⟨(r : ℕ) - 1, by have := r.2; omega⟩
        ⟨(c : ℕ) - 1, by have := c.2; omega⟩ := fun r c ↦ by
    rw [hA, Matrix.mul_apply]
    by_cases hr0 : (r : ℕ) = 0
    · simp only [hr0, ↓reduceDIte]
      rw [Finset.sum_eq_single (0 : Fin (m'' + 1))
        (fun k _ hk ↦ by
          simp [blockOneSum_apply, hr0, show (k : ℕ) ≠ 0 from fun h ↦ hk (Fin.ext h)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [blockOneSum_apply, elemUpp_def, biupp_apply]; simp [hr0, eq_comm]
    · simp only [hr0, ↓reduceDIte]
      by_cases hc0 : (c : ℕ) = 0
      · simp only [hc0, ↓reduceDIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk0 : (k : ℕ) = 0
        · simp [blockOneSum_apply, hr0, hk0]
        · rw [elemUpp_def, biupp_apply]; simp [hk0, hc0]
      · simp only [hc0, ↓reduceDIte]
        rw [Finset.sum_eq_single c
          (fun k _ hk ↦ by
            by_cases hk0 : (k : ℕ) = 0
            · simp [blockOneSum_apply, hr0, hk0]
            · rw [elemUpp_def, biupp_apply]
              simp [show (k : ℕ) ≠ (c : ℕ) from fun h ↦ hk (Fin.ext h),
                show k ≠ 0 from fun h ↦ hk0 (by simp [h])])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        rw [blockOneSum_apply, elemUpp_def, biupp_apply]; simp [hr0, hc0]
  ext i j
  simp only [deflateStageMatrix_apply]
  by_cases hi_lt : (i : ℕ) < t
  · have hi_lt1 : (i : ℕ) < t + 1 := by omega
    have hcs : (⟨(i : ℕ), hi_lt1⟩ : Fin (t + 1)) = (⟨(i : ℕ), hi_lt⟩ : Fin t).castSucc := rfl
    simp only [hi_lt, hi_lt1, ↓reduceDIte, hcs, Fin.snoc_castSucc]
  · by_cases hi_eq : (i : ℕ) = t
    · have hi_tr : (i : ℕ) < t + (n'' + 1) := by omega
      have hi_lt1 : (i : ℕ) < t + 1 := by omega
      have hlast : (⟨(i : ℕ), hi_lt1⟩ : Fin (t + 1)) = Fin.last t := Fin.ext hi_eq
      simp only [hi_lt, hi_tr, hi_lt1, ↓reduceDIte, hlast, Fin.snoc_last]
      by_cases hj_t : (j : ℕ) = t
      · simp [hj_t, hi_eq, hA_apply]
      · by_cases hj_t1 : (j : ℕ) = t + 1
        · by_cases hm : 0 < m''
          · simp [hj_t1, hi_eq, hm, hA_apply]
          · simp [hj_t1, hi_eq, hm]
        · simp only [show (j : ℕ) ≠ (i : ℕ) by omega, show (j : ℕ) ≠ (i : ℕ) + 1 by omega,
            ↓reduceIte]
          by_cases hj_tr : t ≤ (j : ℕ) ∧ (j : ℕ) < t + (m'' + 1)
          · simp [hj_tr, hA_apply, show (i : ℕ) - t = 0 by omega,
              show (j : ℕ) - t ≠ 0 by omega, show (j : ℕ) - t ≠ 1 by omega]
          · simp [hj_tr]
    · have hi_nlt1 : ¬ (i : ℕ) < t + 1 := by omega
      simp only [hi_lt, hi_nlt1, ↓reduceDIte]
      by_cases hi_tr : (i : ℕ) < t + (n'' + 1)
      · have hi_tr' : (i : ℕ) < (t + 1) + n'' := by omega
        simp only [hi_tr, hi_tr', ↓reduceDIte]
        by_cases hj_t : (j : ℕ) = t
        · have hj_tr : t ≤ (j : ℕ) ∧ (j : ℕ) < t + (m'' + 1) := by omega
          have hj_ntr' : ¬ (t + 1 ≤ (j : ℕ) ∧ (j : ℕ) < (t + 1) + m'') := by omega
          rw [dite_eq_left hj_tr, dite_eq_right hj_ntr']
          simp [hA_apply, show (i : ℕ) - t ≠ 0 by omega, show (j : ℕ) - t = 0 by omega]
        · by_cases hj_tr' : t + 1 ≤ (j : ℕ) ∧ (j : ℕ) < (t + 1) + m''
          · have hj_tr : t ≤ (j : ℕ) ∧ (j : ℕ) < t + (m'' + 1) := by omega
            rw [dite_eq_left hj_tr, dite_eq_left hj_tr']
            simp only [hA_apply, show (i : ℕ) - t ≠ 0 by omega, ↓reduceDIte,
              show (j : ℕ) - t ≠ 0 by omega]
            rfl
          · have hj_ntr : ¬ (t ≤ (j : ℕ) ∧ (j : ℕ) < t + (m'' + 1)) := by omega
            rw [dite_eq_right hj_ntr, dite_eq_right hj_tr']
      · have hi_ntr' : ¬ (i : ℕ) < (t + 1) + n'' := by omega
        simp [hi_tr, hi_ntr']

end DeflateStageMatrix

/-! ### 2. Planar orthogonal reflections and subtraction-free zero-column chasing -/

section ChaseZeroCol

/-- Symmetric `2 × 2` planar orthogonal reflection matrix on coordinates `(p, q)` (`p ≠ q`),
having `{p, q}` block `[[c, s], [s, -c]]` and `1` on all other diagonal coordinates. -/
def planarReflect (n_K : ℕ) (p q : Fin n_K) (c s : ℝ) : Matrix (Fin n_K) (Fin n_K) ℝ :=
  of fun i j ↦
    if i = p then if j = p then c else if j = q then s else 0
    else if i = q then if j = p then s else if j = q then -c else 0
    else if i = j then 1 else 0

/-- Definitional expansion of `planarReflect`. -/
theorem planarReflect_def (n_K : ℕ) (p q : Fin n_K) (c s : ℝ) :
    planarReflect n_K p q c s =
      of fun i j ↦
        if i = p then if j = p then c else if j = q then s else 0
        else if i = q then if j = p then s else if j = q then -c else 0
        else if i = j then 1 else 0 := rfl

@[simp, grind =]
theorem planarReflect_apply (n_K : ℕ) (p q : Fin n_K) (c s : ℝ) (i j : Fin n_K) :
    planarReflect n_K p q c s i j =
      if i = p then if j = p then c else if j = q then s else 0
      else if i = q then if j = p then s else if j = q then -c else 0
      else if i = j then 1 else 0 := rfl

/-- Factorization of `planarReflect` via `Matrix.givensMatrix` and a single sign-flip diagonal. -/
theorem planarReflect_eq_diagonal_mul_givensMatrix {n_K : ℕ} {p q : Fin n_K} (hpq : p ≠ q)
    (c s : ℝ) :
    planarReflect n_K p q c s =
      Matrix.diagonal (fun k : Fin n_K ↦ if k = q then (-1 : ℝ) else 1) *
        Matrix.givensMatrix p q c s := by
  ext i j
  rw [Matrix.diagonal_mul, planarReflect_apply, Matrix.givensMatrix_def, of_apply]
  by_cases hip : i = p
  · rw [hip]; simp [hpq]
  · by_cases hiq : i = q
    · rw [hiq]
      by_cases hjp : j = p
      · rw [hjp]; simp [hpq.symm]
      · by_cases hjq : j = q
        · rw [hjq]; simp [hpq.symm]
        · simp [hpq.symm, hjp, hjq]
    · simp [hip, hiq]

/-- `planarReflect` is symmetric whenever `p ≠ q`. -/
theorem planarReflect_transpose {n_K : ℕ} {p q : Fin n_K} (hpq : p ≠ q) (c s : ℝ) :
    (planarReflect n_K p q c s)ᵀ = planarReflect n_K p q c s := by
  ext i j; rw [transpose_apply, planarReflect_apply, planarReflect_apply]
  by_cases hip : i = p <;> by_cases hiq : i = q <;>
    by_cases hjp : j = p <;> by_cases hjq : j = q <;> subst_vars <;> simp_all [eq_comm]

/-- When `p ≠ q` and `c ^ 2 + s ^ 2 = 1`, `planarReflect` belongs to `Matrix.orthogonalGroup`. -/
theorem planarReflect_mem_orthogonalGroup {n_K : ℕ} {p q : Fin n_K} (hpq : p ≠ q)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    planarReflect n_K p q c s ∈ Matrix.orthogonalGroup (Fin n_K) ℝ := by
  rw [planarReflect_eq_diagonal_mul_givensMatrix hpq c s]
  have hdiag : Matrix.diagonal (fun k : Fin n_K ↦ if k = q then (-1 : ℝ) else 1) ∈
      Matrix.orthogonalGroup (Fin n_K) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · rw [hij]; by_cases hjq : j = q <;> simp [hjq]
    · simp [hij]
  exact Submonoid.mul_mem _ hdiag
    (Matrix.givensMatrix_mem_unitaryGroup hpq (by simpa [Real.norm_eq_abs, sq_abs] using hcs))

/-- Right-multiplying `M` by `planarReflect n_K p q c s` (`p ≠ q`) updates only columns `p` and
`q`. -/
theorem mul_planarReflect_apply {m n_K : ℕ} (M : Matrix (Fin m) (Fin n_K) ℝ)
    {p q : Fin n_K} (hpq : p ≠ q) (c s : ℝ) (i : Fin m) (j : Fin n_K) :
    (M * planarReflect n_K p q c s) i j =
      if j = p then M i p * c + M i q * s
      else if j = q then M i p * s - M i q * c
      else M i j := by
  rw [Matrix.mul_apply]
  by_cases hjp : j = p
  · rw [hjp, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_add p q hpq
      (fun k _ ⟨hkp, hkq⟩ ↦ by simp [planarReflect_apply, hkp, hkq])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [planarReflect_apply, hpq.symm]
  · by_cases hjq : j = q
    · rw [hjq, ite_eq_right_iff.mpr (fun h ↦ absurd rfl (h ▸ hpq.symm)),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_add p q hpq
        (fun k _ ⟨hkp, hkq⟩ ↦ by simp [planarReflect_apply, hkp, hkq])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [planarReflect_apply, hpq.symm, sub_eq_add_neg]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjp),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hjq), Finset.sum_eq_single j
        (fun k _ hk ↦ by
          by_cases hkp : k = p
          · rw [hkp]; simp [planarReflect_apply, hjp, hjq]
          · by_cases hkq : k = q
            · rw [hkq]; simp [planarReflect_apply, hjp, hjq]
            · simp [planarReflect_apply, hkp, hkq, hk])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [planarReflect_apply, hjp, hjq]

/-- Intermediate bulge-chasing stage matrix: agrees with `deflateStageMatrix` with coupling entry
`(t - 1, t)` zeroed, except at `(p, t)` (`p < t`) where it carries the active bulge `b`. -/
def bulgeStageMatrix (n₀ n_K t n' m' : ℕ) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    (d e : Fin t → ℝ) (A_trail : Matrix (Fin n') (Fin m') ℝ)
    (p : Fin t) (b : ℝ) : Matrix (Fin n₀) (Fin n_K) ℝ :=
  of fun (i : Fin n₀) (j : Fin n_K) ↦
    if (i : ℕ) = (p : ℕ) ∧ (j : ℕ) = t then b
    else deflateStageMatrix n₀ n_K t n' m' htn htm d
      (Function.update e ⟨t - 1, by have := p.2; omega⟩ 0) A_trail i j

/-- Definitional expansion of `bulgeStageMatrix`. -/
theorem bulgeStageMatrix_def (n₀ n_K t n' m' : ℕ) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    (d e : Fin t → ℝ) (A_trail : Matrix (Fin n') (Fin m') ℝ) (p : Fin t) (b : ℝ) :
    bulgeStageMatrix n₀ n_K t n' m' htn htm d e A_trail p b =
      of fun (i : Fin n₀) (j : Fin n_K) ↦
        if (i : ℕ) = (p : ℕ) ∧ (j : ℕ) = t then b
        else deflateStageMatrix n₀ n_K t n' m' htn htm d
          (Function.update e ⟨t - 1, by have := p.2; omega⟩ 0) A_trail i j := rfl

@[simp, grind =]
theorem bulgeStageMatrix_apply (n₀ n_K t n' m' : ℕ) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    (d e : Fin t → ℝ) (A_trail : Matrix (Fin n') (Fin m') ℝ)
    (p : Fin t) (b : ℝ) (i : Fin n₀) (j : Fin n_K) :
    bulgeStageMatrix n₀ n_K t n' m' htn htm d e A_trail p b i j =
      if (i : ℕ) = (p : ℕ) ∧ (j : ℕ) = t then b
      else deflateStageMatrix n₀ n_K t n' m' htn htm d
        (Function.update e ⟨t - 1, by have := p.2; omega⟩ 0) A_trail i j := rfl

/-- At `p = ⟨t - 1, _⟩` with initial bulge `e ⟨t - 1, _⟩`, `bulgeStageMatrix` equals
`deflateStageMatrix`. -/
theorem bulgeStageMatrix_init_eq_deflateStageMatrix {n₀ n_K t n' m' : ℕ}
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) (ht : 0 < t)
    (d e : Fin t → ℝ) (A_trail : Matrix (Fin n') (Fin m') ℝ) :
    bulgeStageMatrix n₀ n_K t n' m' htn htm d e A_trail ⟨t - 1, by omega⟩
        (e ⟨t - 1, by omega⟩) =
      deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail := by
  ext i j
  rw [bulgeStageMatrix_apply]
  dsimp only
  by_cases hpt : (i : ℕ) = t - 1 ∧ (j : ℕ) = t
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpt h, deflateStageMatrix_apply]
    have hi : (i : ℕ) < t := by omega
    rw [dite_eq_left hi, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
    exact congrArg e (Fin.ext hpt.1.symm)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpt, deflateStageMatrix_apply,
      deflateStageMatrix_apply]
    by_cases hi : (i : ℕ) < t
    · rw [dite_eq_left hi, dite_eq_left hi]
      by_cases h1 : (j : ℕ) = (i : ℕ)
      · simp [h1]
      · by_cases h2 : (j : ℕ) = (i : ℕ) + 1
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
          have hne : (⟨(i : ℕ), hi⟩ : Fin t) ≠ ⟨t - 1, by omega⟩ := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp at hv; exact hpt ⟨hv, by omega⟩
          exact Function.update_of_ne hne _ _
        · simp [h1, h2]
    · simp [hi]

/-- Single subtraction-free reflection parameter computation `(r, c, s)` for `(dp, b)`. -/
noncomputable def chaseZeroColStep (dp b : ℝ) : ℝ × ℝ × ℝ :=
  let r := Real.sqrt (dp ^ 2 + b ^ 2)
  (r, if r = 0 then 1 else dp / r, if r = 0 then 0 else b / r)

/-- Definitional expansion of `chaseZeroColStep`. -/
theorem chaseZeroColStep_def (dp b : ℝ) :
    chaseZeroColStep dp b =
      let r := Real.sqrt (dp ^ 2 + b ^ 2)
      (r, if r = 0 then 1 else dp / r, if r = 0 then 0 else b / r) := rfl

/-- Exact algebraic and positivity properties of `chaseZeroColStep dp b`. -/
theorem chaseZeroColStep_props {dp b : ℝ} :
    let (r, c, s) := chaseZeroColStep dp b
    c ^ 2 + s ^ 2 = 1 ∧ dp * c + b * s = r ∧ dp * s - b * c = 0 ∧
      (0 < dp → 0 < r) ∧ (0 ≤ dp → 0 ≤ c) ∧ (0 ≤ b → 0 ≤ s) := by
  dsimp only [chaseZeroColStep]
  set r := Real.sqrt (dp ^ 2 + b ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = dp ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hr0 : r = 0
  · have hdp0 : dp = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg dp, sq_nonneg b])
    have hb0 : b = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg dp, sq_nonneg b])
    subst hdp0 hb0; simp [hr0]
  · simp only [hr0, ↓reduceIte]
    refine ⟨?_, ?_, ?_, fun hdp ↦ Real.sqrt_pos.mpr (by positivity),
      fun hdp ↦ div_nonneg hdp hr_nn, fun hb ↦ div_nonneg hb hr_nn⟩
    · field_simp [hr0]; linarith [hr_sq]
    · field_simp [hr0]; linarith [hr_sq]
    · field_simp [hr0]; ring

private lemma bulgeStageMatrix_col_lt_t {n₀ n_K t n' m' : ℕ}
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) (ht1 : t + 1 ≤ n_K)
    (d e : Fin t → ℝ) (A_trail : Matrix (Fin n') (Fin m') ℝ)
    (p q : Fin t) (b : ℝ) (i : Fin n₀) :
    bulgeStageMatrix n₀ n_K t n' m' htn htm d e A_trail p b i ⟨(q : ℕ), by omega⟩ =
      if (i : ℕ) = (q : ℕ) then d q
      else if hq : (i : ℕ) + 1 = (q : ℕ) then e ⟨(i : ℕ), by omega⟩ else 0 := by
  rw [bulgeStageMatrix_apply, ite_eq_right_iff.mpr (by intro h; have := h.2; dsimp at this; omega),
    deflateStageMatrix_apply]
  dsimp only
  by_cases hi : (i : ℕ) < t
  · rw [dite_eq_left hi]
    by_cases h1 : (i : ℕ) = (q : ℕ)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1.symm h, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      exact congrArg d (Fin.ext h1)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm h1,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      by_cases h2 : (i : ℕ) + 1 = (q : ℕ)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2.symm h, dite_eq_left h2]
        have hne : (⟨(i : ℕ), hi⟩ : Fin t) ≠ ⟨t - 1, by have := p.2; omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; have := q.2; omega
        exact Function.update_of_ne hne _ _
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm h2, dite_eq_right h2]
  · rw [dite_eq_right hi, ite_eq_right_iff.mpr (by have := q.2; omega)]
    by_cases hi' : (i : ℕ) < t + n'
    · rw [dite_eq_left hi', dite_eq_right (by have := q.2; omega),
        dite_eq_right (by have := q.2; omega)]
    · rw [dite_eq_right hi', dite_eq_right (by have := q.2; omega)]

private lemma bulgeStageMatrix_col_t {n₀ n_K t n' m' : ℕ}
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) (ht1 : t + 1 ≤ n_K)
    (d e : Fin t → ℝ) (A_trail : Matrix (Fin n') (Fin m') ℝ)
    (hcol0 : ∀ (r : Fin n') (hm' : 0 < m'), A_trail r ⟨0, hm'⟩ = 0)
    (p : Fin t) (b : ℝ) (i : Fin n₀) :
    bulgeStageMatrix n₀ n_K t n' m' htn htm d e A_trail p b i ⟨t, ht1⟩ =
      if (i : ℕ) = (p : ℕ) then b else 0 := by
  rw [bulgeStageMatrix_apply]
  by_cases hip : (i : ℕ) = (p : ℕ)
  · simp [hip]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hip, ite_eq_right_iff.mpr fun h ↦ absurd h hip,
      deflateStageMatrix_apply]
    dsimp only
    by_cases hi : (i : ℕ) < t
    · rw [dite_eq_left hi, ite_eq_right_iff.mpr (by omega)]
      by_cases h2 : t = (i : ℕ) + 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        have hfin : (⟨(i : ℕ), hi⟩ : Fin t) = ⟨t - 1, by have := p.2; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin, Function.update_self]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
    · rw [dite_eq_right hi]
      by_cases hi' : (i : ℕ) < t + n'
      · rw [dite_eq_left hi']
        by_cases hj' : t ≤ t ∧ t < t + m'
        · rw [dite_eq_left hj']
          have hc0 : (⟨t - t, by omega⟩ : Fin m') = ⟨0, by omega⟩ := Fin.ext (Nat.sub_self t)
          rw [hc0, hcol0 _ (by omega)]
        · rw [dite_eq_right hj']
      · rw [dite_eq_right hi']

/-- Single bulge-chasing reflection step at `p = k' + 1 < t`: annihilates `(k' + 1, t)`, updates
`d (k' + 1) := r`, scales `e k' := c * e k'`, and creates the new bulge `s * e k'` at `(k', t)`. -/
theorem bulgeStageMatrix_mul_planarReflect_succ {n₀ n_K t n' m' k' : ℕ}
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) (ht1 : t + 1 ≤ n_K) (hk : k' + 1 < t)
    (d e : Fin t → ℝ) (A_trail : Matrix (Fin n') (Fin m') ℝ)
    (hcol0 : ∀ (r : Fin n') (hm' : 0 < m'), A_trail r ⟨0, hm'⟩ = 0) (b : ℝ) :
    let pk : Fin t := ⟨k' + 1, hk⟩
    let pk' : Fin t := ⟨k', by omega⟩
    let (r, c, s) := chaseZeroColStep (d pk) b
    bulgeStageMatrix n₀ n_K t n' m' htn htm d e A_trail pk b *
        planarReflect n_K ⟨k' + 1, by omega⟩ ⟨t, ht1⟩ c s =
      bulgeStageMatrix n₀ n_K t n' m' htn htm
        (Function.update d pk r)
        (Function.update (Function.update e ⟨t - 1, by omega⟩ 0) pk' (c * e pk'))
        A_trail pk' (s * e pk') := by
  intro pk pk'
  rcases hstep : chaseZeroColStep (d pk) b with ⟨r, c, s⟩
  dsimp only
  have hprops := chaseZeroColStep_props (dp := d pk) (b := b)
  rw [hstep] at hprops; rcases hprops with ⟨_, hd_eq, h0_eq, _, _, _⟩
  have hpq : (⟨k' + 1, by omega⟩ : Fin n_K) ≠ ⟨t, ht1⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hpk'_ne : pk' ≠ ⟨t - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp [pk'] at this; omega
  ext i j
  rw [mul_planarReflect_apply _ hpq c s i j]
  by_cases hjp : j = ⟨k' + 1, by omega⟩
  · subst hjp
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      bulgeStageMatrix_col_lt_t htn htm ht1 d e A_trail pk pk b i,
      bulgeStageMatrix_col_t htn htm ht1 d e A_trail hcol0 pk b i,
      bulgeStageMatrix_col_lt_t htn htm ht1 _ _ A_trail pk' pk (s * e pk') i]
    by_cases h1 : (i : ℕ) = k' + 1
    · simp [pk, h1, hd_eq]
    · by_cases h2 : (i : ℕ) + 1 = k' + 1
      · have hfin : (⟨(i : ℕ), by omega⟩ : Fin t) = pk' := Fin.ext (by dsimp [pk']; omega)
        simp [pk, h1, h2, hfin, mul_comm]
      · simp [pk, h1, show (i : ℕ) ≠ k' by omega]
  · by_cases hjt : j = ⟨t, ht1⟩
    · subst hjt
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjp),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        bulgeStageMatrix_col_lt_t htn htm ht1 d e A_trail pk pk b i,
        bulgeStageMatrix_col_t htn htm ht1 d e A_trail hcol0 pk b i,
        bulgeStageMatrix_col_t htn htm ht1 _ _ A_trail hcol0 pk' (s * e pk') i]
      by_cases h1 : (i : ℕ) = k' + 1
      · simp [pk, pk', h1, h0_eq]
      · by_cases h2 : (i : ℕ) = k'
        · simp [pk, pk', h2, mul_comm]
        · simp [pk, pk', h1, h2]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjp),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hjt)]
      have hjt' : (j : ℕ) ≠ t := fun h ↦ hjt (Fin.ext h)
      have hjp' : (j : ℕ) ≠ k' + 1 := fun h ↦ hjp (Fin.ext h)
      simp only [bulgeStageMatrix_apply, hjt', and_false, ↓reduceIte, deflateStageMatrix_apply]
      by_cases hi : (i : ℕ) < t
      · simp only [hi, ↓reduceDIte]
        split_ifs with hji hji1
        · exact (Function.update_of_ne (fun h ↦ hjp' (hji.trans (congrArg Fin.val h))) _ _).symm
        · have hne_pk' : (⟨(i : ℕ), hi⟩ : Fin t) ≠ pk' := fun h ↦ by
            have := congrArg Fin.val h; dsimp [pk'] at this; omega
          have hne_last : (⟨(i : ℕ), hi⟩ : Fin t) ≠ ⟨t - 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [Function.update_of_ne hne_last, Function.update_of_ne hne_last,
            Function.update_of_ne hne_pk', Function.update_of_ne hne_last]
        · rfl
      · simp [hi]

/-- Final bulge-chasing reflection step at `p = 0`: annihilates `(0, t)` and returns a clean
`deflateStageMatrix` with coupling entry `(t - 1, t)` equal to `0`. -/
theorem bulgeStageMatrix_mul_planarReflect_zero {n₀ n_K t n' m' : ℕ}
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) (ht1 : t + 1 ≤ n_K) (ht : 0 < t)
    (d e : Fin t → ℝ) (A_trail : Matrix (Fin n') (Fin m') ℝ)
    (hcol0 : ∀ (r : Fin n') (hm' : 0 < m'), A_trail r ⟨0, hm'⟩ = 0) (b : ℝ) :
    let p0 : Fin t := ⟨0, ht⟩
    let (r, c, s) := chaseZeroColStep (d p0) b
    bulgeStageMatrix n₀ n_K t n' m' htn htm d e A_trail p0 b *
        planarReflect n_K ⟨0, by omega⟩ ⟨t, ht1⟩ c s =
      deflateStageMatrix n₀ n_K t n' m' htn htm
        (Function.update d p0 r) (Function.update e ⟨t - 1, by omega⟩ 0) A_trail := by
  intro p0
  rcases hstep : chaseZeroColStep (d p0) b with ⟨r, c, s⟩
  dsimp only
  have hprops := chaseZeroColStep_props (dp := d p0) (b := b)
  rw [hstep] at hprops; rcases hprops with ⟨_, hd_eq, h0_eq, _, _, _⟩
  have hpq : (⟨0, by omega⟩ : Fin n_K) ≠ ⟨t, ht1⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hrhs_eq : deflateStageMatrix n₀ n_K t n' m' htn htm (Function.update d p0 r)
        (Function.update e ⟨t - 1, by omega⟩ 0) A_trail =
      bulgeStageMatrix n₀ n_K t n' m' htn htm (Function.update d p0 r)
        (Function.update e ⟨t - 1, by omega⟩ 0) A_trail p0 0 := by
    ext i j; rw [bulgeStageMatrix_apply, Function.update_idem]
    dsimp only [p0]
    by_cases h0t : (i : ℕ) = 0 ∧ (j : ℕ) = t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0t h, deflateStageMatrix_apply,
        dite_eq_left (by omega : (i : ℕ) < t), ite_eq_right_iff.mpr (by omega)]
      by_cases h2 : (j : ℕ) = (i : ℕ) + 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        have hfin : (⟨(i : ℕ), by omega⟩ : Fin t) = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin, Function.update_self]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0t]
  rw [hrhs_eq]
  ext i j
  rw [mul_planarReflect_apply _ hpq c s i j]
  by_cases hjp : j = ⟨0, by omega⟩
  · subst hjp
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      bulgeStageMatrix_col_lt_t htn htm ht1 d e A_trail p0 p0 b i,
      bulgeStageMatrix_col_t htn htm ht1 d e A_trail hcol0 p0 b i,
      bulgeStageMatrix_col_lt_t htn htm ht1 _ _ A_trail p0 p0 0 i]
    by_cases h1 : (i : ℕ) = 0
    · simp [p0, h1, hd_eq]
    · simp [p0, h1]
  · by_cases hjt : j = ⟨t, ht1⟩
    · subst hjt
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjp),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        bulgeStageMatrix_col_lt_t htn htm ht1 d e A_trail p0 p0 b i,
        bulgeStageMatrix_col_t htn htm ht1 d e A_trail hcol0 p0 b i,
        bulgeStageMatrix_col_t htn htm ht1 _ _ A_trail hcol0 p0 0 i]
      by_cases h1 : (i : ℕ) = 0
      · simp [p0, h1, h0_eq]
      · simp [p0, h1]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjp),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hjt)]
      have hjt' : (j : ℕ) ≠ t := fun h ↦ hjt (Fin.ext h)
      have hjp' : (j : ℕ) ≠ 0 := fun h ↦ hjp (Fin.ext h)
      simp only [bulgeStageMatrix_apply, Function.update_idem, hjt', and_false, ↓reduceIte,
        deflateStageMatrix_apply]
      by_cases hi : (i : ℕ) < t
      · simp only [hi, ↓reduceDIte]
        split_ifs with hji hji1
        · exact (Function.update_of_ne (fun h ↦ hjp' (hji.trans (congrArg Fin.val h))) _ _).symm
        · rfl
        · rfl
      · simp [hi]

/-- Structural recursion running `chaseZeroColStep` downward from `k < t` to `0`, accumulating the
right orthogonal factor `R`. -/
noncomputable def chaseZeroColLoop (n_K t : ℕ) (htm : t + 1 ≤ n_K) :
    ∀ (k : ℕ), k < t → (Fin t → ℝ) → (Fin t → ℝ) → ℝ → Matrix (Fin n_K) (Fin n_K) ℝ →
      (Fin t → ℝ) × (Fin t → ℝ) × Matrix (Fin n_K) (Fin n_K) ℝ
  | 0, hk, d, e, b, R =>
    let p0 : Fin t := ⟨0, hk⟩
    let (r, c, s) := chaseZeroColStep (d p0) b
    (Function.update d p0 r, e, R * planarReflect n_K ⟨0, by omega⟩ ⟨t, htm⟩ c s)
  | k' + 1, hk, d, e, b, R =>
    let pk : Fin t := ⟨k' + 1, hk⟩
    let pk' : Fin t := ⟨k', by omega⟩
    let (r, c, s) := chaseZeroColStep (d pk) b
    chaseZeroColLoop n_K t htm k' (by omega)
      (Function.update d pk r) (Function.update e pk' (c * e pk')) (s * e pk')
      (R * planarReflect n_K ⟨k' + 1, by omega⟩ ⟨t, htm⟩ c s)

/-- Base-case equation lemma for `chaseZeroColLoop` at `k = 0`. -/
theorem chaseZeroColLoop_zero (n_K t : ℕ) (htm : t + 1 ≤ n_K) (hk : 0 < t)
    (d e : Fin t → ℝ) (b : ℝ) (R : Matrix (Fin n_K) (Fin n_K) ℝ) :
    chaseZeroColLoop n_K t htm 0 hk d e b R =
      let p0 : Fin t := ⟨0, hk⟩
      let (r, c, s) := chaseZeroColStep (d p0) b
      (Function.update d p0 r, e, R * planarReflect n_K ⟨0, by omega⟩ ⟨t, htm⟩ c s) := by rfl

/-- Recursive step equation lemma for `chaseZeroColLoop` at `k = k' + 1`. -/
theorem chaseZeroColLoop_succ (n_K t : ℕ) (htm : t + 1 ≤ n_K) (k' : ℕ) (hk : k' + 1 < t)
    (d e : Fin t → ℝ) (b : ℝ) (R : Matrix (Fin n_K) (Fin n_K) ℝ) :
    chaseZeroColLoop n_K t htm (k' + 1) hk d e b R =
      let pk : Fin t := ⟨k' + 1, hk⟩
      let pk' : Fin t := ⟨k', by omega⟩
      let (r, c, s) := chaseZeroColStep (d pk) b
      chaseZeroColLoop n_K t htm k' (by omega)
        (Function.update d pk r) (Function.update e pk' (c * e pk')) (s * e pk')
        (R * planarReflect n_K ⟨k' + 1, by omega⟩ ⟨t, htm⟩ c s) := by rfl

/-- Subtraction-free zero-column bulge-chasing routine: runs `p` from `t - 1` down to `0` using
`planarReflect` on columns `(p, t)` to absorb the coupling entry `e ⟨t - 1, _⟩` into the positive
diagonal `d`, returning `(d', e', R_chase)`. -/
noncomputable def chaseZeroCol (n_K t : ℕ) (htm : t + 1 ≤ n_K) (d e : Fin t → ℝ) :
    (Fin t → ℝ) × (Fin t → ℝ) × Matrix (Fin n_K) (Fin n_K) ℝ :=
  if ht : 0 < t then
    chaseZeroColLoop n_K t htm (t - 1) (by omega) d
      (Function.update e ⟨t - 1, by omega⟩ 0) (e ⟨t - 1, by omega⟩) 1
  else (d, e, 1)

/-- Definitional expansion of `chaseZeroCol`. -/
theorem chaseZeroCol_def (n_K t : ℕ) (htm : t + 1 ≤ n_K) (d e : Fin t → ℝ) :
    chaseZeroCol n_K t htm d e =
      if ht : 0 < t then
        chaseZeroColLoop n_K t htm (t - 1) (by omega) d
          (Function.update e ⟨t - 1, by omega⟩ 0) (e ⟨t - 1, by omega⟩) 1
      else (d, e, 1) := rfl

@[simp]
theorem chaseZeroCol_zero (n_K : ℕ) (htm : 1 ≤ n_K) (d e : Fin 0 → ℝ) :
    chaseZeroCol n_K 0 htm d e = (d, e, 1) := rfl

private lemma mul_planarReflect_id_above {n_K t p : ℕ} (htm : t + 1 ≤ n_K) (hp : p < t)
    {R : Matrix (Fin n_K) (Fin n_K) ℝ}
    (hR : ∀ (i j : Fin n_K), t < (i : ℕ) ∨ t < (j : ℕ) →
      R i j = (1 : Matrix (Fin n_K) (Fin n_K) ℝ) i j) (c s : ℝ)
    (i j : Fin n_K) (hij : t < (i : ℕ) ∨ t < (j : ℕ)) :
    (R * planarReflect n_K ⟨p, by omega⟩ ⟨t, htm⟩ c s) i j =
      (1 : Matrix (Fin n_K) (Fin n_K) ℝ) i j := by
  have hpq : (⟨p, by omega⟩ : Fin n_K) ≠ ⟨t, htm⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  rw [mul_planarReflect_apply R hpq c s i j]
  rcases hij with hi | hj
  · rw [hR i ⟨p, by omega⟩ (Or.inl hi), hR i ⟨t, htm⟩ (Or.inl hi)]
    have hip : i ≠ ⟨p, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hit : i ≠ ⟨t, htm⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    simp only [Matrix.one_apply_ne hip, Matrix.one_apply_ne hit, zero_mul, add_zero, sub_zero]
    split_ifs with hjp hjt
    · rw [hjp]; exact (Matrix.one_apply_ne hip).symm
    · rw [hjt]; exact (Matrix.one_apply_ne hit).symm
    · exact hR i j (Or.inl hi)
  · have hjp : j ≠ ⟨p, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hjt : j ≠ ⟨t, htm⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    simp [hjp, hjt, hR i j (Or.inr hj)]

private lemma chaseZeroColLoop_spec {n₀ n_K t n' m' : ℕ}
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) (ht1 : t + 1 ≤ n_K)
    (A_trail : Matrix (Fin n') (Fin m') ℝ)
    (hcol0 : ∀ (r : Fin n') (hm' : 0 < m'), A_trail r ⟨0, hm'⟩ = 0)
    (M_init : Matrix (Fin n₀) (Fin n_K) ℝ) :
    ∀ (k : ℕ) (hk : k < t) (d e : Fin t → ℝ) (b : ℝ) (R : Matrix (Fin n_K) (Fin n_K) ℝ),
      (∀ q, 0 < d q) → (∀ q, 0 ≤ e q) → e ⟨t - 1, by omega⟩ = 0 → 0 ≤ b →
      R ∈ Matrix.orthogonalGroup (Fin n_K) ℝ →
      (∀ (i j : Fin n_K), t < (i : ℕ) ∨ t < (j : ℕ) →
        R i j = (1 : Matrix (Fin n_K) (Fin n_K) ℝ) i j) →
      M_init * R = bulgeStageMatrix n₀ n_K t n' m' htn htm d e A_trail ⟨k, hk⟩ b →
      let (d', e', R') := chaseZeroColLoop n_K t ht1 k hk d e b R
      R' ∈ Matrix.orthogonalGroup (Fin n_K) ℝ ∧
        (∀ q, 0 < d' q) ∧ (∀ q, 0 ≤ e' q) ∧ e' ⟨t - 1, by omega⟩ = 0 ∧
        (∀ (i j : Fin n_K), t < (i : ℕ) ∨ t < (j : ℕ) →
          R' i j = (1 : Matrix (Fin n_K) (Fin n_K) ℝ) i j) ∧
        M_init * R' = deflateStageMatrix n₀ n_K t n' m' htn htm d' e' A_trail
  | 0, hk, d, e, b, R, hd, he, he_last, hb, hR_orth, hR_id, hMR => by
    dsimp only [chaseZeroColLoop]
    rcases hstep : chaseZeroColStep (d ⟨0, hk⟩) b with ⟨r, c, s⟩
    have hprops := chaseZeroColStep_props (dp := d ⟨0, hk⟩) (b := b)
    rw [hstep] at hprops; rcases hprops with ⟨hcs, _, _, hr_pos, _, _⟩
    have hpq : (⟨0, by omega⟩ : Fin n_K) ≠ ⟨t, ht1⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hstep_mat := bulgeStageMatrix_mul_planarReflect_zero htn htm ht1 hk d e A_trail hcol0 b
    dsimp only at hstep_mat; rw [hstep] at hstep_mat; dsimp only at hstep_mat
    have he_upd : Function.update e ⟨t - 1, by omega⟩ 0 = e :=
      Function.update_eq_self_iff.mpr he_last.symm
    refine ⟨Submonoid.mul_mem _ hR_orth (planarReflect_mem_orthogonalGroup hpq hcs), ?_, he,
      he_last, mul_planarReflect_id_above ht1 hk hR_id c s,
      by rw [← Matrix.mul_assoc, hMR, hstep_mat, he_upd]⟩
    intro q; by_cases hq : q = ⟨0, hk⟩
    · subst hq; simp [hr_pos (hd _)]
    · simp [Function.update_of_ne hq, hd q]
  | k' + 1, hk, d, e, b, R, hd, he, he_last, hb, hR_orth, hR_id, hMR => by
    dsimp only [chaseZeroColLoop]
    let pk : Fin t := ⟨k' + 1, hk⟩
    let pk' : Fin t := ⟨k', by omega⟩
    rcases hstep : chaseZeroColStep (d pk) b with ⟨r, c, s⟩
    have hprops := chaseZeroColStep_props (dp := d pk) (b := b)
    rw [hstep] at hprops; rcases hprops with ⟨hcs, _, _, hr_pos, hc_nn, hs_nn⟩
    have hpq : (⟨k' + 1, by omega⟩ : Fin n_K) ≠ ⟨t, ht1⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hstep_mat := bulgeStageMatrix_mul_planarReflect_succ htn htm ht1 hk d e A_trail hcol0 b
    dsimp only at hstep_mat; rw [hstep] at hstep_mat; dsimp only at hstep_mat
    have he_upd : Function.update e ⟨t - 1, by omega⟩ 0 = e :=
      Function.update_eq_self_iff.mpr he_last.symm
    rw [he_upd] at hstep_mat
    have hpk'_ne : pk' ≠ ⟨t - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp [pk'] at this; omega
    exact chaseZeroColLoop_spec htn htm ht1 A_trail hcol0 M_init k' (by omega)
      (Function.update d pk r) (Function.update e pk' (c * e pk')) (s * e pk')
      (R * planarReflect n_K ⟨k' + 1, by omega⟩ ⟨t, ht1⟩ c s)
      (fun q ↦ by
        by_cases hq : q = pk
        · subst hq; simp [hr_pos (hd _)]
        · simp [Function.update_of_ne hq, hd q])
      (fun q ↦ by
        by_cases hq : q = pk'
        · subst hq; simp [mul_nonneg (hc_nn (hd pk).le) (he pk')]
        · simp [Function.update_of_ne hq, he q])
      (by simp [Function.update_of_ne hpk'_ne.symm, he_last])
      (mul_nonneg (hs_nn hb) (he pk'))
      (Submonoid.mul_mem _ hR_orth (planarReflect_mem_orthogonalGroup hpq hcs))
      (mul_planarReflect_id_above ht1 hk hR_id c s)
      (by rw [← Matrix.mul_assoc, hMR, hstep_mat])

/-- **Correctness of subtraction-free `chaseZeroCol`.** When `∀ p, 0 < d p`, `∀ p, 0 ≤ e p`, and
column `0` of `A_trail` vanishes (or `m' = 0`), `chaseZeroCol` produces an orthogonal matrix
`R_chase ∈ Matrix.orthogonalGroup (Fin n_K) ℝ` acting as `1` outside `[0, t]` such that
`deflateStageMatrix ... d e A_trail * R_chase = deflateStageMatrix ... d' e' A_trail` with `d' > 0`,
`e' ≥ 0`, `e' ⟨t - 1, _⟩ = 0`, and column `t` identically zero across all `n₀` rows. -/
theorem chaseZeroCol_spec {n₀ n_K t n' m' : ℕ}
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) (ht1 : t + 1 ≤ n_K)
    (d e : Fin t → ℝ) (A_trail : Matrix (Fin n') (Fin m') ℝ)
    (hd : ∀ p, 0 < d p) (he : ∀ p, 0 ≤ e p)
    (hcol0 : ∀ (r : Fin n') (hm' : 0 < m'), A_trail r ⟨0, hm'⟩ = 0) :
    let (d', e', R_chase) := chaseZeroCol n_K t ht1 d e
    R_chase ∈ Matrix.orthogonalGroup (Fin n_K) ℝ ∧
      (∀ p, 0 < d' p) ∧
      (∀ p, 0 ≤ e' p) ∧
      (∀ ht : 0 < t, e' ⟨t - 1, by omega⟩ = 0) ∧
      (∀ (i j : Fin n_K), t < (i : ℕ) ∨ t < (j : ℕ) →
        R_chase i j = (1 : Matrix (Fin n_K) (Fin n_K) ℝ) i j) ∧
      deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail * R_chase =
        deflateStageMatrix n₀ n_K t n' m' htn htm d' e' A_trail ∧
      (∀ i : Fin n₀,
        deflateStageMatrix n₀ n_K t n' m' htn htm d' e' A_trail i ⟨t, ht1⟩ = 0) := by
  have hzero_col : ∀ (d' e' : Fin t → ℝ), (∀ ht : 0 < t, e' ⟨t - 1, by omega⟩ = 0) →
      ∀ i : Fin n₀, deflateStageMatrix n₀ n_K t n' m' htn htm d' e' A_trail i ⟨t, ht1⟩ = 0 := by
    intro d' e' he' i; rw [deflateStageMatrix_apply]; dsimp only
    by_cases hi : (i : ℕ) < t
    · rw [dite_eq_left hi, ite_eq_right_iff.mpr (by omega)]
      by_cases h2 : t = (i : ℕ) + 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        have hfin : (⟨(i : ℕ), hi⟩ : Fin t) = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin, he' (by omega)]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
    · rw [dite_eq_right hi]
      by_cases hi' : (i : ℕ) < t + n'
      · rw [dite_eq_left hi']
        by_cases hj' : t ≤ t ∧ t < t + m'
        · rw [dite_eq_left hj']
          have hc0 : (⟨t - t, by omega⟩ : Fin m') = ⟨0, by omega⟩ := Fin.ext (Nat.sub_self t)
          rw [hc0, hcol0 _ (by omega)]
        · rw [dite_eq_right hj']
      · rw [dite_eq_right hi']
  by_cases ht : 0 < t
  · rw [chaseZeroCol_def, dite_eq_left ht]
    have hloop := chaseZeroColLoop_spec htn htm ht1 A_trail hcol0
      (deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail) (t - 1) (by omega)
      d (Function.update e ⟨t - 1, by omega⟩ 0) (e ⟨t - 1, by omega⟩) 1
      hd
      (fun q ↦ by
        by_cases hq : q = ⟨t - 1, by omega⟩
        · subst hq; simp
        · simp [Function.update_of_ne hq, he q])
      (by simp) (he _) (OneMemClass.one_mem _) (fun _ _ _ ↦ rfl)
      (by
        rw [Matrix.mul_one, ← bulgeStageMatrix_init_eq_deflateStageMatrix htn htm ht d e A_trail]
        ext i j; simp [bulgeStageMatrix_apply])
    rcases hloop_eq : chaseZeroColLoop n_K t ht1 (t - 1) (by omega) d
      (Function.update e ⟨t - 1, by omega⟩ 0) (e ⟨t - 1, by omega⟩) 1 with ⟨d', e', R_chase⟩
    rw [hloop_eq] at hloop; dsimp only at hloop ⊢
    rcases hloop with ⟨hR, hd', he', he'_last, hR_id, hmul⟩
    exact ⟨hR, hd', he', fun _ ↦ he'_last, hR_id, hmul, hzero_col d' e' fun _ ↦ he'_last⟩
  · rw [chaseZeroCol_def, dite_eq_right ht]
    exact ⟨OneMemClass.one_mem _, hd, he, fun h ↦ absurd h ht, fun _ _ _ ↦ rfl,
      Matrix.mul_one _, hzero_col d e fun h ↦ absurd h ht⟩

end ChaseZeroCol

/-! ### 3. Algorithm 2 errata counterexample witnesses on `BidiagProd` -/

section ErrataCounterexamples

/-- Explicit nonnegative `2`-factor `3 × 3` bidiagonal product evaluating to
`[[1, 1, 0], [0, 0, 1], [0, 0, 0]]`. -/
def alg2Counterexample3 : BidiagProd 2 (fun _ ↦ 3) ℝ where
  factors k :=
    if k = 0 then
      ⟨true, 0, 3, (fun p ↦ if p < 2 then 1 else 0), (fun _ ↦ 0)⟩
    else
      ⟨true, 0, 3, (fun p ↦ if p = 1 then 0 else 1), (fun p ↦ if p < 2 then 1 else 0)⟩

/-- Explicit nonnegative `2`-factor `2 × 2` bidiagonal product evaluating to
`[[1, 1], [0, 0]]`. -/
def alg2Counterexample2 : BidiagProd 2 (fun _ ↦ 2) ℝ where
  factors k :=
    if k = 0 then
      ⟨true, 0, 2, (fun p ↦ if p = 0 then 1 else 0), (fun _ ↦ 0)⟩
    else
      ⟨true, 0, 2, (fun _ ↦ 1), (fun p ↦ if p = 0 then 1 else 0)⟩

/-- **Source discrepancy witness 1 (`Fin 3`, Section 4.2 lines 745–747 & Algorithm 2 lines
812–818).**
For `P = alg2Counterexample3 : BidiagProd 2 (fun _ ↦ 3) ℝ`, `P.IsNonneg`, `P.eval.rank = 2`, and
its leading singular value is `√2`. Swapping columns `1` and `2` without chasing places `1` at
`(0, 2)` (`¬ IsUpperBidiagonal`), while deleting column `1` directly drops the leading singular
value to `1 ≠ √2`. By contrast, `chaseZeroCol` followed by the swap yields `V ∈ orthogonalGroup`
with `P.eval * V = diagonal ![√2, 1, 0]` of leading `2 × 2` rank `2`. -/
theorem alg2_unchased_col_perm_counterexample_fin_three :
    let P := alg2Counterexample3
    let Q : Matrix (Fin 3) (Fin 3) ℝ :=
      of fun i j ↦
        if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
    P.IsNonneg ∧
      P.eval = of (fun (i j : Fin 3) ↦
        if (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then (1 : ℝ) else 0) ∧
      P.eval.rank = 2 ∧
      (P.eval.toEuclideanLin).singularValues 0 = Real.sqrt 2 ∧
      Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      (P.eval * Q) 0 2 = 1 ∧
      ¬ (P.eval * Q).IsUpperBidiagonal ∧
      ((deleteCol 1 P.eval).toEuclideanLin).singularValues 0 = 1 ∧
      (1 : ℝ) ≠ Real.sqrt 2 ∧
      ∃ V ∈ Matrix.orthogonalGroup (Fin 3) ℝ,
        P.eval * V = Matrix.diagonal ![Real.sqrt 2, 1, 0] ∧
          (P.eval * V).IsUpperBidiagonal ∧
          ((P.eval * V).submatrix (Fin.castLE (by decide : 2 ≤ 3))
            (Fin.castLE (by decide : 2 ≤ 3))).rank = 2 := by
  intro P Q
  have hP_nn : P.IsNonneg := by
    intro k _; dsimp [P, alg2Counterexample3]
    split_ifs <;> rw [BidiagFactor.isNonneg_def] <;>
      exact ⟨fun p _ _ ↦ by dsimp; split_ifs <;> norm_num,
        fun p _ _ ↦ by dsimp; (try split_ifs) <;> norm_num⟩
  have hP_eval : P.eval = of (fun (i j : Fin 3) ↦
      if (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then (1 : ℝ) else 0) := by
    have hchain : P.eval = (P.factors 0).eval * (P.factors 1).eval := by
      change chainMatProd _ _ 0 2 _ = _
      rw [chainMatProd_succ_right _ _ (by omega), chainMatProd_succ_right _ _ (by omega),
        chainMatProd_self, Matrix.one_mul]
    rw [hchain]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [P, alg2Counterexample3, BidiagFactor.eval_def, rectId_self, biupp_apply]
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Q]
  have hPQ_02 : (P.eval * Q) 0 2 = 1 := by
    rw [hP_eval, Matrix.mul_apply, Fin.sum_univ_three]; simp [Q]
  have hPQ_not_bidiag : ¬ (P.eval * Q).IsUpperBidiagonal := fun h ↦ by
    linarith [hPQ_02, Matrix.isUpperBidiagonal_iff.mp h 0 2 ⟨by decide, by decide⟩]
  have h1_ne_sqrt2 : (1 : ℝ) ≠ Real.sqrt 2 := fun h ↦ by
    have hsq := congrArg (· ^ 2) h; rw [one_pow, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  have hdel_sv : ((deleteCol 1 P.eval).toEuclideanLin).singularValues 0 = 1 := by
    let D_del : Matrix.FullSVD 3 2 := ⟨1, ![1, 1], 1⟩
    have hfull : D_del.IsFullSVD (deleteCol 1 P.eval) := by
      refine ⟨OneMemClass.one_mem _, OneMemClass.one_mem _,
        fun i ↦ by fin_cases i <;> simp [D_del],
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [D_del], ?_⟩
      ext i j
      rw [Matrix.FullSVD.eval_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
        Matrix.FullSVD.sigmaMatrix_apply, deleteCol_apply, hP_eval]
      fin_cases i <;> fin_cases j <;> simp [D_del]
    simpa [D_del] using (hfull.singularValues_eq ⟨0, by decide⟩).symm
  let R_chase := (chaseZeroCol 3 1 (by decide) (fun _ ↦ 1) (fun _ ↦ 1)).2.2
  have hR_eq : R_chase = planarReflect 3 0 1 (1 / Real.sqrt 2) (1 / Real.sqrt 2) := by
    have hr : Real.sqrt ((1 : ℝ) ^ 2 + 1 ^ 2) = Real.sqrt 2 := by norm_num
    have hr_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    dsimp [R_chase, chaseZeroCol, chaseZeroColLoop, chaseZeroColStep]
    rw [hr, ite_eq_right_iff.mpr (fun h ↦ absurd h hr_ne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hr_ne), Matrix.one_mul]
  have hR_orth : R_chase ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [hR_eq]
    refine planarReflect_mem_orthogonalGroup (by decide) ?_
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; linarith
  let V := R_chase * Q
  have hV_orth : V ∈ Matrix.orthogonalGroup (Fin 3) ℝ := Submonoid.mul_mem _ hR_orth hQ_orth
  have hPV : P.eval * V = Matrix.diagonal ![Real.sqrt 2, 1, 0] := by
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hinv : (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
      field_simp [hne2]; linarith [hsq2]
    dsimp [V]; rw [← Matrix.mul_assoc, hP_eval, hR_eq]
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Q, planarReflect_apply, hinv]
  let D_P : Matrix.FullSVD 3 3 := ⟨1, ![Real.sqrt 2, 1, 0], V⟩
  have hD_P : D_P.IsFullSVD P.eval := by
    have hsqrt2_ge_1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    refine ⟨OneMemClass.one_mem _, hV_orth,
      fun i ↦ by fin_cases i <;> simp [D_P],
      fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          simp_all [D_P, Fin.le_def, Real.sqrt_nonneg], ?_⟩
    rw [Matrix.FullSVD.eval_def, Matrix.one_mul]
    have hsig : D_P.sigmaMatrix = Matrix.diagonal ![Real.sqrt 2, 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D_P, Matrix.FullSVD.sigmaMatrix_apply]
    rw [hsig, ← hPV, Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hV_orth,
      Matrix.mul_one]
  have hP_sv0 : (P.eval.toEuclideanLin).singularValues 0 = Real.sqrt 2 := by
    simpa [D_P] using (hD_P.singularValues_eq ⟨0, by decide⟩).symm
  have hP_rank : P.eval.rank = 2 := by
    rw [← hD_P.toOrderedThinSVD.card_pos_eq_rank, Matrix.FullSVD.toThin_s]
    have hpos : (Finset.univ.filter fun i : Fin (min 3 3) ↦ 0 < D_P.s i) =
        {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      ext i; fin_cases i <;> simp [D_P, Real.sqrt_pos]
    rw [hpos]; decide
  have hsub2_rank : ((P.eval * V).submatrix (Fin.castLE (by decide : 2 ≤ 3))
      (Fin.castLE (by decide : 2 ≤ 3))).rank = 2 := by
    rw [hPV]
    let B2 := (Matrix.diagonal ![Real.sqrt 2, 1, 0]).submatrix
      (Fin.castLE (by decide : 2 ≤ 3)) (Fin.castLE (by decide : 2 ≤ 3))
    refine le_antisymm ((Matrix.rank_le_card_height B2).trans_eq (Fintype.card_fin 2)) ?_
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨Function.Embedding.refl _, Function.Embedding.refl _, ?_⟩
    simp [Function.Embedding.coe_refl, Matrix.det_fin_two,
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  exact ⟨hP_nn, hP_eval, hP_rank, hP_sv0, hQ_orth, hPQ_02, hPQ_not_bidiag, hdel_sv, h1_ne_sqrt2,
    V, hV_orth, hPV, hPV ▸ Matrix.isUpperBidiagonal_diagonal _, hsub2_rank⟩

/-- **Source discrepancy witness 2 (`Fin 2`, Section 4.2 line 747 `\label{biform}`).**
For `P = alg2Counterexample2 : BidiagProd 2 (fun _ ↦ 2) ℝ`, `P.IsNonneg`, `P.eval.rank = 1`, and
its leading singular value is `√2`. Without chasing after row `1` vanishes, `P.eval 0 1 = 1 ≠ 0`
lies outside the `1 × 1` leading block of `eq:biform`, whereas `chaseZeroCol` yields
`V ∈ orthogonalGroup (Fin 2) ℝ` with `P.eval * V = diagonal ![√2, 0]`. -/
theorem alg2_trailing_zero_row_coupling_counterexample_fin_two :
    let P := alg2Counterexample2
    P.IsNonneg ∧
      P.eval = of (fun (i _ : Fin 2) ↦ if i = 0 then (1 : ℝ) else 0) ∧
      P.eval.rank = 1 ∧
      (P.eval.toEuclideanLin).singularValues 0 = Real.sqrt 2 ∧
      P.eval 0 1 = 1 ∧
      ∃ V ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
        P.eval * V = Matrix.diagonal ![Real.sqrt 2, 0] ∧
          (∀ (i j : Fin 2), 1 ≤ (i : ℕ) ∨ 1 ≤ (j : ℕ) → (P.eval * V) i j = 0) := by
  intro P
  have hP_nn : P.IsNonneg := by
    intro k _; dsimp [P, alg2Counterexample2]
    split_ifs <;> rw [BidiagFactor.isNonneg_def] <;>
      exact ⟨fun p _ _ ↦ by dsimp; (try split_ifs) <;> norm_num,
        fun p _ _ ↦ by dsimp; (try split_ifs) <;> norm_num⟩
  have hP_eval : P.eval = of (fun (i _ : Fin 2) ↦ if i = 0 then (1 : ℝ) else 0) := by
    have hchain : P.eval = (P.factors 0).eval * (P.factors 1).eval := by
      change chainMatProd _ _ 0 2 _ = _
      rw [chainMatProd_succ_right _ _ (by omega), chainMatProd_succ_right _ _ (by omega),
        chainMatProd_self, Matrix.one_mul]
    rw [hchain]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [P, alg2Counterexample2, BidiagFactor.eval_def, rectId_self, biupp_apply]
  have hspec := chaseZeroCol_spec (n₀ := 2) (n_K := 2) (t := 1) (n' := 0) (m' := 1)
    (by decide) (by decide) (by decide) (fun _ ↦ 1) (fun _ ↦ 1) 0
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_le_one) (fun r ↦ Fin.elim0 r)
  rcases hchase : chaseZeroCol 2 1 (by decide) (fun _ ↦ 1) (fun _ ↦ 1) with ⟨d', e', V⟩
  rw [hchase] at hspec; rcases hspec with ⟨hV_orth, _, _, he'0, _, hmul, _⟩
  have hd'0 : d' 0 = Real.sqrt 2 := by
    have h1 := congrArg Prod.fst hchase
    dsimp [chaseZeroCol, chaseZeroColLoop, chaseZeroColStep] at h1
    rw [← h1]; simp; norm_num
  have hstage_in : deflateStageMatrix 2 2 1 0 1 (by decide) (by decide)
      (fun _ ↦ 1) (fun _ ↦ 1) 0 = P.eval := by
    rw [hP_eval]; ext i j; fin_cases i <;> fin_cases j <;> simp [deflateStageMatrix_apply]
  have hstage_out : deflateStageMatrix 2 2 1 0 1 (by decide) (by decide) d' e' 0 =
      Matrix.diagonal ![Real.sqrt 2, 0] := by
    have he0 : e' 0 = 0 := he'0 (by decide)
    ext i j; fin_cases i <;> fin_cases j <;> simp [deflateStageMatrix_apply, hd'0, he0]
  have hPV : P.eval * V = Matrix.diagonal ![Real.sqrt 2, 0] := by
    rw [← hstage_in, hmul, hstage_out]
  let D_P : Matrix.FullSVD 2 2 := ⟨1, ![Real.sqrt 2, 0], V⟩
  have hD_P : D_P.IsFullSVD P.eval := by
    refine ⟨OneMemClass.one_mem _, hV_orth,
      fun i ↦ by fin_cases i <;> simp [D_P],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [D_P, Fin.le_def, Real.sqrt_nonneg],
      ?_⟩
    rw [Matrix.FullSVD.eval_def, Matrix.one_mul]
    have hsig : D_P.sigmaMatrix = Matrix.diagonal ![Real.sqrt 2, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D_P, Matrix.FullSVD.sigmaMatrix_apply]
    rw [hsig, ← hPV, Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hV_orth,
      Matrix.mul_one]
  have hP_sv0 : (P.eval.toEuclideanLin).singularValues 0 = Real.sqrt 2 := by
    simpa [D_P] using (hD_P.singularValues_eq ⟨0, by decide⟩).symm
  have hP_rank : P.eval.rank = 1 := by
    rw [← hD_P.toOrderedThinSVD.card_pos_eq_rank, Matrix.FullSVD.toThin_s]
    have hpos : (Finset.univ.filter fun i : Fin (min 2 2) ↦ 0 < D_P.s i) =
        {⟨0, by decide⟩} := by
      ext i; fin_cases i <;> simp [D_P, Real.sqrt_pos]
    rw [hpos]; decide
  exact ⟨hP_nn, hP_eval, hP_rank, hP_sv0, by rw [hP_eval]; simp, V, hV_orth, hPV,
    fun i j hij ↦ by rw [hPV]; fin_cases i <;> fin_cases j <;> simp_all⟩

end ErrataCounterexamples

end Papers.arxiv_2510_10502
