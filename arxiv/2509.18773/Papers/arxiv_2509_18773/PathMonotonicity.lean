/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enide Andrade, Geir Dahl, "Doubly
   Stochastic Matrices and Modified Laplacian Matrices of Graphs", arXiv:2509.18773 (v1),
   https://arxiv.org/abs/2509.18773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2509_18773.Basic
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Path-Graph $d$-Monotonicity and Exponential Off-Diagonal Decay

Auxiliary tridiagonal determinant recurrences, $d$-monotonicity, exponential off-diagonal decay,
pendant equalities, and the tightened interior decay factor $5 / 2$ for the doubly stochastic
inverse matrix $B_{P_n} = \tilde{L}_{P_n}^{-1}$ of path graphs $P_n$, formalizing Section 2
(Example 1, Lemma 2.1, Theorem 2.2) and the Section 3 path-bound tightening remark of Enide
Andrade and Geir Dahl, *Doubly Stochastic Matrices and Modified Laplacian Matrices of Graphs*
(`arXiv:2509.18773v1`).

## Main declarations

- **Modified Laplacian entries and auxiliary tridiagonal matrices for paths**:
  - `pathGraph_modLapMatrix_one_apply`, `pathGraph_modLapMatrix_diag_zero`,
    `pathGraph_modLapMatrix_diag_last`, `pathGraph_modLapMatrix_diag_interior`,
    `pathGraph_modLapMatrix_of_adj`, `pathGraph_modLapMatrix_of_ne_of_not_adj`,
    `pathGraph_modLapMatrix_val`: piecewise entries of $\tilde{L}_{P_n}$.
  - `pathAuxM`, `pathAuxMTilde`, `pathAuxMTilde_eq_submatrix_rev`, `det_pathAuxMTilde`,
    `det_pathAuxM_one`, `det_pathAuxM_two`, `pathGraph_four_modLapMatrix`, `pathAuxM_four`,
    `pathAuxMTilde_four`: auxiliary $k \times k$ tridiagonal matrices $M_k$ and $\tilde{M}_k$
    and Example 1.
  - `det_pathAuxM_add_two`, `fib_odd_three_term`, `det_pathAuxM_eq_fib`,
    `det_pathGraph_modLapMatrix`, `two_mul_det_pathAuxM_lt`: three-term recurrence, Fibonacci
    closed forms $\det M_k = f_{2k+1}$ and $\det \tilde{L}_{P_n} = f_{2n}$, and Lemma 2.1.
- **$d$-monotonicity, exponential off-diagonal decay, and pendant equalities on paths**:
  - `pathGraph_doublyStochMatrix_penultimate_eq`, `pathGraph_doublyStochMatrix_second_eq`,
    `pathGraph_doublyStochMatrix_ge_two_mul_succ`, `pathGraph_doublyStochMatrix_ge_two_mul_pred`,
    `isDMonotone_pathGraph_doublyStochMatrix`: Theorem 2.2 exponential decay, $d$-monotonicity,
    and pendant equalities for $B_{P_n}$.
  - `pathGraph_doublyStochMatrix_ge_five_halves_mul_succ`,
    `pathGraph_doublyStochMatrix_ge_five_halves_mul_pred`: Section 3 tightened interior decay
    factor $5 / 2$ on paths.

## Source correspondence

- `DoublyStoch_ModLaplacianGraphs_V1.tex`:
  - Section 2 (`\label{se:mono}`, lines 255–300, Example 1): `pathAuxM`, `pathAuxMTilde`,
    `pathAuxMTilde_eq_submatrix_rev`, `det_pathAuxMTilde`, `det_pathAuxM_one`,
    `det_pathAuxM_two`, `pathGraph_four_modLapMatrix`, `pathAuxM_four`, `pathAuxMTilde_four`.
  - Lemma 2.1:
    `det_pathAuxM_add_two`, `det_pathAuxM_eq_fib`, `det_pathGraph_modLapMatrix`,
    `two_mul_det_pathAuxM_lt`.
  - Theorem 2.2 (`\label{thm:B_monotone}`, lines 332–403, and Section 3
    tightened path bound on line 803): `pathGraph_doublyStochMatrix_ge_two_mul_succ`,
    `pathGraph_doublyStochMatrix_ge_two_mul_pred`, `isDMonotone_pathGraph_doublyStochMatrix`,
    `pathGraph_doublyStochMatrix_penultimate_eq`, `pathGraph_doublyStochMatrix_second_eq`,
    `pathGraph_doublyStochMatrix_ge_five_halves_mul_succ`,
    `pathGraph_doublyStochMatrix_ge_five_halves_mul_pred`.

## Formalization notes

None (the $n = 1$ boundary note for Proposition 2.3 is formalized in
`Papers.arxiv_2509_18773.PathFactorization`).
-/

public section

namespace Papers.arxiv_2509_18773

open Finset Matrix SimpleGraph

/-! ### Neighborhoods, degrees, and modified Laplacian entries of `pathGraph n` -/

section PathGraphModLap

private lemma pathGraph_neighborFinset_one (i : Fin 1) : (pathGraph 1).neighborFinset i = ∅ := by
  ext j; fin_cases i; fin_cases j; simp

private lemma pathGraph_degree_one (i : Fin 1) : (pathGraph 1).degree i = 0 := by
  rw [← card_neighborFinset_eq_degree, pathGraph_neighborFinset_one, card_empty]

private lemma pathGraph_neighborFinset_zero {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).neighborFinset ⟨0, Nat.zero_lt_of_lt hn⟩ = {⟨1, hn⟩} := by
  ext j; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]; omega

private lemma pathGraph_degree_zero {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨0, Nat.zero_lt_of_lt hn⟩ = 1 := by
  rw [← card_neighborFinset_eq_degree, pathGraph_neighborFinset_zero hn, card_singleton]

private lemma pathGraph_neighborFinset_last {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).neighborFinset ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn) zero_lt_one⟩ =
      {⟨n - 2, Nat.sub_lt (Nat.zero_lt_of_lt hn) (by decide)⟩} := by
  ext j; have := j.isLt
  simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]; omega

private lemma pathGraph_degree_last {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn) zero_lt_one⟩ = 1 := by
  rw [← card_neighborFinset_eq_degree, pathGraph_neighborFinset_last hn, card_singleton]

private lemma pathGraph_neighborFinset_interior {n : ℕ} {i : Fin n}
    (hi₀ : 0 < (i : ℕ)) (hi₁ : (i : ℕ) + 1 < n) :
    (pathGraph n).neighborFinset i =
      {⟨(i : ℕ) - 1, Nat.sub_lt_of_lt i.isLt⟩, ⟨(i : ℕ) + 1, hi₁⟩} := by
  ext j; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]; omega

private lemma pathGraph_degree_interior {n : ℕ} {i : Fin n}
    (hi₀ : 0 < (i : ℕ)) (hi₁ : (i : ℕ) + 1 < n) :
    (pathGraph n).degree i = 2 := by
  have hne : (⟨(i : ℕ) - 1, Nat.sub_lt_of_lt i.isLt⟩ : Fin n) ≠ ⟨(i : ℕ) + 1, hi₁⟩ := by
    simp only [ne_eq, Fin.ext_iff]; omega
  rw [← card_neighborFinset_eq_degree, pathGraph_neighborFinset_interior hi₀ hi₁, card_pair hne]

/-- On the $1$-vertex path `pathGraph 1`, the unique entry of `modLapMatrix` equals `1`. -/
theorem pathGraph_modLapMatrix_one_apply : (pathGraph 1).modLapMatrix 0 0 = 1 := by
  rw [(pathGraph 1).modLapMatrix_diag 0, pathGraph_degree_one]; norm_num

/-- For `2 ≤ n`, the first diagonal entry `(0, 0)` of `(pathGraph n).modLapMatrix` equals `2`. -/
theorem pathGraph_modLapMatrix_diag_zero {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).modLapMatrix ⟨0, Nat.zero_lt_of_lt hn⟩ ⟨0, Nat.zero_lt_of_lt hn⟩ = 2 := by
  rw [(pathGraph n).modLapMatrix_diag, pathGraph_degree_zero hn]; norm_num

/-- For `2 ≤ n`, the last diagonal entry `(n - 1, n - 1)` of `(pathGraph n).modLapMatrix`
equals `2`. -/
theorem pathGraph_modLapMatrix_diag_last {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).modLapMatrix ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn) zero_lt_one⟩
      ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn) zero_lt_one⟩ = 2 := by
  rw [(pathGraph n).modLapMatrix_diag, pathGraph_degree_last hn]; norm_num

/-- Every interior diagonal entry of `(pathGraph n).modLapMatrix` equals `3`. -/
theorem pathGraph_modLapMatrix_diag_interior {n : ℕ} {i : Fin n}
    (hi₀ : 0 < (i : ℕ)) (hi₁ : (i : ℕ) + 1 < n) :
    (pathGraph n).modLapMatrix i i = 3 := by
  rw [(pathGraph n).modLapMatrix_diag, pathGraph_degree_interior hi₀ hi₁]; norm_num

/-- Adjacent vertices in `pathGraph n` have modified Laplacian entry `-1`. -/
theorem pathGraph_modLapMatrix_of_adj {n : ℕ} {i j : Fin n} (hadj : (pathGraph n).Adj i j) :
    (pathGraph n).modLapMatrix i j = -1 := by
  rw [(pathGraph n).modLapMatrix_of_ne hadj.ne]; simp only [hadj, ↓reduceIte]

/-- Distinct non-adjacent vertices in `pathGraph n` have modified Laplacian entry `0`. -/
theorem pathGraph_modLapMatrix_of_ne_of_not_adj {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) (hnadj : ¬(pathGraph n).Adj i j) :
    (pathGraph n).modLapMatrix i j = 0 := by
  rw [(pathGraph n).modLapMatrix_of_ne hij]; simp only [hnadj, ↓reduceIte]

/-- Piecewise entry formula for `(pathGraph n).modLapMatrix`. -/
theorem pathGraph_modLapMatrix_val {n : ℕ} (i j : Fin n) :
    (pathGraph n).modLapMatrix i j =
      if i = j then
        if n = 1 then 1 else if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = n then 2 else 3
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -1 else 0 := by
  have hi_lt := i.isLt
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte]
    have hn_pos : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt hi_lt)
    rcases eq_or_lt_of_le hn_pos with hn1 | hn2
    · subst hn1; fin_cases i; exact pathGraph_modLapMatrix_one_apply
    · simp only [show n ≠ 1 by omega, ↓reduceIte]
      rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
      · rw [show i = ⟨0, Nat.zero_lt_of_lt hn2⟩ from Fin.ext hi0,
          pathGraph_modLapMatrix_diag_zero hn2]; simp
      · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi_lt) with hi_int | hi_last
        · simp only [show ¬((i : ℕ) = 0 ∨ (i : ℕ) + 1 = n) by omega, ↓reduceIte]
          exact pathGraph_modLapMatrix_diag_interior hipos hi_int
        · have hi_eq : i = ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn2) zero_lt_one⟩ :=
            Fin.ext (by change (i : ℕ) = n - 1; omega)
          have hi_last' : (i : ℕ) + 1 = n := hi_last
          simp only [hi_last', or_true, ↓reduceIte]
          rw [hi_eq]; exact pathGraph_modLapMatrix_diag_last hn2
  · simp only [hij, ↓reduceIte]
    rw [(pathGraph n).modLapMatrix_of_ne hij]; simp only [pathGraph_adj]

private lemma pathGraph_modLapMatrix_rev (k : ℕ) (i j : Fin k) :
    (pathGraph k).modLapMatrix i.rev j.rev = (pathGraph k).modLapMatrix i j := by
  have hre := congr_arg (fun M ↦ M (TauCeti.pathGraphRevIso k i) (TauCeti.pathGraphRevIso k j))
    (TauCeti.pathGraphRevIso k).modLapMatrix_reindex
  change (pathGraph k).modLapMatrix ((TauCeti.pathGraphRevIso k).symm (TauCeti.pathGraphRevIso k i))
    ((TauCeti.pathGraphRevIso k).symm (TauCeti.pathGraphRevIso k j)) =
    (pathGraph k).modLapMatrix (TauCeti.pathGraphRevIso k i) (TauCeti.pathGraphRevIso k j) at hre
  rw [(TauCeti.pathGraphRevIso k).symm_apply_apply, (TauCeti.pathGraphRevIso k).symm_apply_apply,
    TauCeti.pathGraphRevIso_apply, TauCeti.pathGraphRevIso_apply] at hre
  exact hre.symm

end PathGraphModLap

/-! ### Auxiliary tridiagonal matrices $M_k$ and $\tilde{M}_k$ and determinant recurrences -/

section AuxMatrices

/-- The auxiliary $k \times k$ tridiagonal matrix $M_k$ obtained from `(pathGraph k).modLapMatrix`
by adding `1` to the `(0, 0)` entry (so $M_1 = [2]$, and for $k \ge 2$ the `(0, 0)` entry becomes
`3` while all other entries coincide with $\tilde{L}_{P_k}$). -/
noncomputable def pathAuxM (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  (pathGraph k).modLapMatrix +
    Matrix.of fun i j : Fin k ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0

/-- Definitional formula for `pathAuxM`. -/
theorem pathAuxM_def (k : ℕ) :
    pathAuxM k = (pathGraph k).modLapMatrix +
      Matrix.of fun i j : Fin k ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0 := by rfl

@[simp, grind =]
theorem pathAuxM_apply (k : ℕ) (i j : Fin k) :
    pathAuxM k i j =
      (pathGraph k).modLapMatrix i j + (if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0) := by rfl

/-- The reversed auxiliary $k \times k$ tridiagonal matrix $\tilde{M}_k$ obtained from
`(pathGraph k).modLapMatrix` by adding `1` to the `(k - 1, k - 1)` entry. -/
noncomputable def pathAuxMTilde (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  (pathGraph k).modLapMatrix +
    Matrix.of fun i j : Fin k ↦ if (i : ℕ) + 1 = k ∧ (j : ℕ) + 1 = k then 1 else 0

/-- Definitional formula for `pathAuxMTilde`. -/
theorem pathAuxMTilde_def (k : ℕ) :
    pathAuxMTilde k = (pathGraph k).modLapMatrix +
      Matrix.of fun i j : Fin k ↦ if (i : ℕ) + 1 = k ∧ (j : ℕ) + 1 = k then 1 else 0 := by rfl

@[simp, grind =]
theorem pathAuxMTilde_apply (k : ℕ) (i j : Fin k) :
    pathAuxMTilde k i j =
      (pathGraph k).modLapMatrix i j +
        (if (i : ℕ) + 1 = k ∧ (j : ℕ) + 1 = k then 1 else 0) := by rfl

/-- For $k = 1$, $M_1 = [2]$ has unique entry `2`. -/
theorem pathAuxM_one_apply : pathAuxM 1 0 0 = 2 := by
  rw [pathAuxM_apply, pathGraph_modLapMatrix_one_apply]; norm_num

/-- For $k = 1$, $\tilde{M}_1 = M_1$. -/
theorem pathAuxMTilde_one_eq : pathAuxMTilde 1 = pathAuxM 1 := by
  ext i j; fin_cases i; fin_cases j; simp

/-- For `2 ≤ k`, the `(0, 0)` entry of `pathAuxM k` equals `3`. -/
theorem pathAuxM_zero_zero_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    pathAuxM k ⟨0, Nat.zero_lt_of_lt hk⟩ ⟨0, Nat.zero_lt_of_lt hk⟩ = 3 := by
  rw [pathAuxM_apply, pathGraph_modLapMatrix_diag_zero hk]; norm_num

/-- Away from `(0, 0)`, `pathAuxM k` agrees entrywise with `(pathGraph k).modLapMatrix`. -/
theorem pathAuxM_of_ne_zero_zero {k : ℕ} {i j : Fin k}
    (hij : ¬((i : ℕ) = 0 ∧ (j : ℕ) = 0)) :
    pathAuxM k i j = (pathGraph k).modLapMatrix i j := by
  simp only [pathAuxM_apply, hij, ↓reduceIte, add_zero]

/-- For `2 ≤ k`, the `(k - 1, k - 1)` entry of `pathAuxMTilde k` equals `3`. -/
theorem pathAuxMTilde_last_last_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    pathAuxMTilde k ⟨k - 1, Nat.sub_lt (Nat.zero_lt_of_lt hk) zero_lt_one⟩
      ⟨k - 1, Nat.sub_lt (Nat.zero_lt_of_lt hk) zero_lt_one⟩ = 3 := by
  rw [pathAuxMTilde_apply, pathGraph_modLapMatrix_diag_last hk]
  have hlast : (k - 1) + 1 = k := Nat.sub_add_cancel (Nat.one_le_of_lt hk)
  simp only [hlast, and_self, ↓reduceIte]; norm_num

/-- Away from `(k - 1, k - 1)`, `pathAuxMTilde k` agrees entrywise with
`(pathGraph k).modLapMatrix`. -/
theorem pathAuxMTilde_of_ne_last_last {k : ℕ} {i j : Fin k}
    (hij : ¬((i : ℕ) + 1 = k ∧ (j : ℕ) + 1 = k)) :
    pathAuxMTilde k i j = (pathGraph k).modLapMatrix i j := by
  simp only [pathAuxMTilde_apply, hij, ↓reduceIte, add_zero]

/-- Reversing the order of both rows and columns of `pathAuxM k` yields `pathAuxMTilde k`. -/
theorem pathAuxMTilde_eq_submatrix_rev (k : ℕ) :
    pathAuxMTilde k = (pathAuxM k).submatrix Fin.rev Fin.rev := by
  ext i j
  rw [submatrix_apply, pathAuxMTilde_apply, pathAuxM_apply, pathGraph_modLapMatrix_rev]
  have hi : (i.rev : ℕ) = 0 ↔ (i : ℕ) + 1 = k := by rw [Fin.val_rev]; have := i.isLt; omega
  have hj : (j.rev : ℕ) = 0 ↔ (j : ℕ) + 1 = k := by rw [Fin.val_rev]; have := j.isLt; omega
  simp only [hi, hj]

/-- The matrices `pathAuxMTilde k` and `pathAuxM k` have the same determinant. -/
theorem det_pathAuxMTilde (k : ℕ) : (pathAuxMTilde k).det = (pathAuxM k).det := by
  rw [pathAuxMTilde_eq_submatrix_rev]; exact det_reindex_self Fin.revPerm (pathAuxM k)

/-- The determinant of $M_1$ equals `2`. -/
theorem det_pathAuxM_one : (pathAuxM 1).det = 2 := by rw [det_fin_one, pathAuxM_one_apply]

/-- The determinant of $M_2$ equals `5`. -/
theorem det_pathAuxM_two : (pathAuxM 2).det = 5 := by
  rw [det_fin_two]; simp only [pathAuxM_apply, pathGraph_modLapMatrix_val]; norm_num

/-- Explicit $4 \times 4$ matrix form of $\tilde{L}_{P_4} = (pathGraph 4).modLapMatrix$. -/
theorem pathGraph_four_modLapMatrix :
    (pathGraph 4).modLapMatrix = !![2, -1, 0, 0; -1, 3, -1, 0; 0, -1, 3, -1; 0, 0, -1, 2] := by
  ext i j; rw [pathGraph_modLapMatrix_val]; fin_cases i <;> fin_cases j <;> norm_num

/-- Explicit $4 \times 4$ matrix form of the auxiliary matrix $M_4$ (`pathAuxM 4`). -/
theorem pathAuxM_four :
    pathAuxM 4 = !![3, -1, 0, 0; -1, 3, -1, 0; 0, -1, 3, -1; 0, 0, -1, 2] := by
  ext i j; rw [pathAuxM_apply,
    pathGraph_four_modLapMatrix]; fin_cases i <;> fin_cases j <;> norm_num

/-- Explicit $4 \times 4$ matrix form of the reversed auxiliary matrix $\tilde{M}_4$
(`pathAuxMTilde 4`). -/
theorem pathAuxMTilde_four :
    pathAuxMTilde 4 = !![2, -1, 0, 0; -1, 3, -1, 0; 0, -1, 3, -1; 0, 0, -1, 3] := by
  ext i j; rw [pathAuxMTilde_apply, pathGraph_four_modLapMatrix]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma modLapMatrix_pathGraph_submatrix_succ (k : ℕ) :
    ((pathGraph (k + 1)).modLapMatrix).submatrix Fin.succ Fin.succ = pathAuxM k := by
  ext u v
  have hu := u.isLt; have hv := v.isLt
  rw [submatrix_apply, pathAuxM_apply, pathGraph_modLapMatrix_val, pathGraph_modLapMatrix_val]
  rcases eq_or_ne u v with rfl | huv
  · simp only [↓reduceIte, Fin.val_succ, and_self, show (u : ℕ) + 1 ≠ 0 by omega, false_or]
    split_ifs <;> norm_num <;> omega
  · have huv_val : (u : ℕ) ≠ (v : ℕ) := Fin.val_ne_of_ne huv
    have h0 : ¬((u : ℕ) = 0 ∧ (v : ℕ) = 0) := fun ⟨h1, h2⟩ ↦ huv_val (h1.trans h2.symm)
    simp only [Fin.succ_inj, huv, h0, ↓reduceIte, add_zero, Fin.val_succ]
    split_ifs <;> norm_num <;> omega

private lemma pathAuxM_submatrix_succ (k : ℕ) :
    (pathAuxM (k + 1)).submatrix Fin.succ Fin.succ = pathAuxM k := by
  rw [← modLapMatrix_pathGraph_submatrix_succ k]; ext u v; simp [pathAuxM_apply]

private lemma det_tridiag_succ_succ {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hsub : A.submatrix Fin.succ Fin.succ = pathAuxM (k + 1))
    (h01 : A 0 1 = -1) (h10 : A 1 0 = -1)
    (h0r : ∀ r : Fin k, A 0 r.succ.succ = 0) (hr0 : ∀ r : Fin k, A r.succ.succ 0 = 0) :
    A.det = A 0 0 * (pathAuxM (k + 1)).det - (pathAuxM k).det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail0 : ∑ r : Fin k, (-1 : ℝ) ^ (r.succ.succ : ℕ) * A 0 r.succ.succ *
      (A.submatrix Fin.succ r.succ.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by rw [h0r r, mul_zero, zero_mul]
  rw [htail0, add_zero, Fin.val_zero, pow_zero, one_mul,
    show (0 : Fin (k + 2)).succAbove = Fin.succ from funext Fin.zero_succAbove, hsub]
  change A 0 0 * (pathAuxM (k + 1)).det +
    (-1 : ℝ) ^ (1 : ℕ) * A 0 1 * (A.submatrix Fin.succ (1 : Fin (k + 2)).succAbove).det = _
  rw [pow_one, h01]
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := A.submatrix Fin.succ (1 : Fin (k + 2)).succAbove
  have hBdet : B.det = -(pathAuxM k).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    have hBtail : ∑ r : Fin k, (-1 : ℝ) ^ (r.succ : ℕ) * B r.succ 0 *
        (B.submatrix r.succ.succAbove Fin.succ).det = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        change (-1 : ℝ) ^ (r.succ : ℕ) * A r.succ.succ 0 * _ = 0
        rw [hr0 r, mul_zero, zero_mul]
    have hBsub : B.submatrix Fin.succ Fin.succ = pathAuxM k := by
      rw [← pathAuxM_submatrix_succ k, ← hsub]; rfl
    rw [hBtail, add_zero, Fin.val_zero, pow_zero, one_mul,
      show B 0 0 = A 1 0 from rfl, h10,
      show (0 : Fin (k + 1)).succAbove = Fin.succ from funext Fin.zero_succAbove, hBsub]
    ring
  change A 0 0 * (pathAuxM (k + 1)).det + (-1) * (-1) * B.det = _
  rw [hBdet]; ring

/-- Three-term determinant recurrence for the auxiliary tridiagonal matrices `pathAuxM`:
$\det M_{k+2} = 3 \det M_{k+1} - \det M_k$. -/
theorem det_pathAuxM_add_two (k : ℕ) :
    (pathAuxM (k + 2)).det = 3 * (pathAuxM (k + 1)).det - (pathAuxM k).det := by
  have h00 : pathAuxM (k + 2) 0 0 = 3 := pathAuxM_zero_zero_of_two_le (Nat.le_add_left 2 k)
  rw [det_tridiag_succ_succ (pathAuxM (k + 2)) (pathAuxM_submatrix_succ (k + 1))
    (by rw [pathAuxM_of_ne_zero_zero (by simp)]
        exact pathGraph_modLapMatrix_of_adj (by simp [pathGraph_adj]))
    (by rw [pathAuxM_of_ne_zero_zero (by simp)]
        exact pathGraph_modLapMatrix_of_adj (by simp [pathGraph_adj]))
    (fun r ↦ by rw [pathAuxM_of_ne_zero_zero (by simp)]
                exact pathGraph_modLapMatrix_of_ne_of_not_adj (by simp [Fin.ext_iff])
                  (by simp [pathGraph_adj]))
    (fun r ↦ by rw [pathAuxM_of_ne_zero_zero (by simp)]
                exact pathGraph_modLapMatrix_of_ne_of_not_adj (by simp [Fin.ext_iff])
                  (by simp [pathGraph_adj])), h00]

/-- Three-term linear recurrence for odd-indexed Fibonacci numbers:
$f_{2(k+2)+1} = 3 f_{2(k+1)+1} - f_{2k+1}$. -/
theorem fib_odd_three_term (k : ℕ) :
    (Nat.fib (2 * (k + 2) + 1) : ℝ) =
      3 * (Nat.fib (2 * (k + 1) + 1) : ℝ) - (Nat.fib (2 * k + 1) : ℝ) := by
  have c1 : (Nat.fib (2 * k + 3) : ℝ) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := by
    exact_mod_cast (Nat.fib_add_two (n := 2 * k + 1))
  have c2 : (Nat.fib (2 * k + 4) : ℝ) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := by
    exact_mod_cast (Nat.fib_add_two (n := 2 * k + 2))
  have c3 : (Nat.fib (2 * k + 5) : ℝ) = Nat.fib (2 * k + 3) + Nat.fib (2 * k + 4) := by
    exact_mod_cast (Nat.fib_add_two (n := 2 * k + 3))
  rw [show 2 * (k + 2) + 1 = 2 * k + 5 by ring, show 2 * (k + 1) + 1 = 2 * k + 3 by ring]
  linarith

/-- Closed-form Fibonacci evaluation of $\det M_k$: `(pathAuxM k).det = Nat.fib (2 * k + 1)`. -/
theorem det_pathAuxM_eq_fib (k : ℕ) : (pathAuxM k).det = (Nat.fib (2 * k + 1) : ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => rw [det_pathAuxM_one]; rfl
  | more k ih0 ih1 => rw [det_pathAuxM_add_two, ih1, ih0, fib_odd_three_term]

/-- For `1 ≤ n`, the modified Laplacian of `pathGraph n` has determinant `Nat.fib (2 * n)`. -/
theorem det_pathGraph_modLapMatrix {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).modLapMatrix.det = (Nat.fib (2 * n) : ℝ) := by
  rcases Nat.exists_eq_add_of_le hn with ⟨_ | k, rfl⟩
  · rw [det_fin_one, pathGraph_modLapMatrix_one_apply]; norm_num
  · rw [show 1 + (k + 1) = k + 2 by ring]
    have h00 : (pathGraph (k + 2)).modLapMatrix 0 0 = 2 :=
      pathGraph_modLapMatrix_diag_zero (Nat.le_add_left 2 k)
    rw [det_tridiag_succ_succ (pathGraph (k + 2)).modLapMatrix
        (modLapMatrix_pathGraph_submatrix_succ (k + 1))
        (pathGraph_modLapMatrix_of_adj (by simp [pathGraph_adj]))
        (pathGraph_modLapMatrix_of_adj (by simp [pathGraph_adj]))
        (fun r ↦ pathGraph_modLapMatrix_of_ne_of_not_adj (by simp [Fin.ext_iff])
          (by simp [pathGraph_adj]))
        (fun r ↦ pathGraph_modLapMatrix_of_ne_of_not_adj (by simp [Fin.ext_iff])
          (by simp [pathGraph_adj])),
      h00, det_pathAuxM_eq_fib (k + 1), det_pathAuxM_eq_fib k]
    have c1 : (Nat.fib (2 * k + 3) : ℝ) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := by
      exact_mod_cast (Nat.fib_add_two (n := 2 * k + 1))
    have c4 : (Nat.fib (2 * k + 4) : ℝ) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := by
      exact_mod_cast (Nat.fib_add_two (n := 2 * k + 2))
    rw [show 2 * (k + 2) = 2 * k + 4 by ring, show 2 * (k + 1) + 1 = 2 * k + 3 by ring]
    linarith

/-- Strict doubling inequality for the determinants of the auxiliary path matrices $M_k$:
for every `2 ≤ k`, `2 * det M_{k-1} < det M_k`. -/
theorem two_mul_det_pathAuxM_lt {k : ℕ} (hk : 2 ≤ k) :
    2 * (pathAuxM (k - 1)).det < (pathAuxM k).det := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 + m - 1 = m + 1 by omega, show 2 + m = m + 2 by ring,
    det_pathAuxM_add_two, det_pathAuxM_eq_fib (m + 1), det_pathAuxM_eq_fib m]
  have hlt_nat : Nat.fib (2 * m + 1) < Nat.fib (2 * (m + 1) + 1) := by
    have h1 : Nat.fib (2 * m + 3) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := Nat.fib_add_two
    have hpos : 0 < Nat.fib (2 * m + 2) := Nat.fib_pos.mpr (by omega)
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring, h1]; omega
  have hlt_real : (Nat.fib (2 * m + 1) : ℝ) < (Nat.fib (2 * (m + 1) + 1) : ℝ) := by
    exact_mod_cast hlt_nat
  linarith

end AuxMatrices

/-! ### Monotonicity, exponential off-diagonal decay, and pendant equalities of $B_{P_n}$ -/

section PathMonotonicity

/-- Right-endpoint pendant equality for $B_{P_n}$: for `2 ≤ n` and `(i : ℕ) + 1 < n`,
`b_{i, n-2} = 2 b_{i, n-1}`. -/
theorem pathGraph_doublyStochMatrix_penultimate_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (hi : (i : ℕ) + 1 < n) :
    (pathGraph n).doublyStochMatrix i ⟨n - 2, Nat.sub_lt (Nat.zero_lt_of_lt hn) (by decide)⟩ =
      2 * (pathGraph n).doublyStochMatrix i
        ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn) zero_lt_one⟩ := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn) zero_lt_one⟩
  have hne : i ≠ last := fun heq ↦ by
    have hval : (i : ℕ) = n - 1 := congr_arg Fin.val heq; omega
  have hlap := (pathGraph n).doublyStochMatrix_laplace_eq i last
  rw [pathGraph_degree_last hn, pathGraph_neighborFinset_last hn, sum_singleton] at hlap
  simp only [hne, ↓reduceIte] at hlap; push_cast at hlap; linarith

/-- Left-endpoint pendant equality for $B_{P_n}$: for `2 ≤ n` and `0 < (i : ℕ)`,
`b_{i, 1} = 2 b_{i, 0}`. -/
theorem pathGraph_doublyStochMatrix_second_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (hi : 0 < (i : ℕ)) :
    (pathGraph n).doublyStochMatrix i ⟨1, hn⟩ =
      2 * (pathGraph n).doublyStochMatrix i ⟨0, Nat.zero_lt_of_lt hn⟩ := by
  have hi_lt := i.isLt
  have hirev : (i.rev : ℕ) + 1 < n := by rw [Fin.val_rev]; have _ := hi; omega
  have hpen := pathGraph_doublyStochMatrix_penultimate_eq hn i.rev hirev
  have hrev1 : (⟨1, hn⟩ : Fin n).rev =
      ⟨n - 2, Nat.sub_lt (Nat.zero_lt_of_lt hn) (by decide)⟩ :=
    Fin.ext (by change n - (1 + 1) = n - 2; rfl)
  have hrev0 : (⟨0, Nat.zero_lt_of_lt hn⟩ : Fin n).rev =
      ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn) zero_lt_one⟩ :=
    Fin.ext (by change n - (0 + 1) = n - 1; omega)
  rw [← hrev1, ← hrev0] at hpen
  have hiso1 := (TauCeti.pathGraphRevIso n).doublyStochMatrix_apply i ⟨1, hn⟩
  have hiso0 := (TauCeti.pathGraphRevIso n).doublyStochMatrix_apply i ⟨0, Nat.zero_lt_of_lt hn⟩
  simp only [TauCeti.pathGraphRevIso_apply] at hiso1 hiso0; linarith

private lemma pathGraph_doublyStochMatrix_interior_step {n : ℕ} (i j : Fin n)
    (hij : i ≤ j) (hj : (j : ℕ) + 2 < n) :
    (pathGraph n).doublyStochMatrix i j =
      3 * (pathGraph n).doublyStochMatrix i ⟨(j : ℕ) + 1, by omega⟩ -
        (pathGraph n).doublyStochMatrix i ⟨(j : ℕ) + 2, hj⟩ := by
  let v : Fin n := ⟨(j : ℕ) + 1, by omega⟩
  let w : Fin n := ⟨(j : ℕ) + 2, hj⟩
  have hv₀ : 0 < (v : ℕ) := by simp [v]
  have hv₁ : (v : ℕ) + 1 < n := by simpa [v] using hj
  have hiv : i ≠ v := fun heq ↦ by
    have := Fin.le_def.mp hij
    have hval : (i : ℕ) = (j : ℕ) + 1 := congr_arg Fin.val heq; omega
  have hlap := (pathGraph n).doublyStochMatrix_laplace_eq i v
  have hnb : (pathGraph n).neighborFinset v = {j, w} := by
    rw [pathGraph_neighborFinset_interior hv₀ hv₁]; congr 1
  have hjw : j ≠ w := by simp only [w, ne_eq, Fin.ext_iff]; omega
  rw [pathGraph_degree_interior hv₀ hv₁, hnb, sum_pair hjw] at hlap
  simp only [hiv, ↓reduceIte] at hlap; push_cast at hlap; linarith

/-- Right-of-diagonal exponential decay of $B_{P_n}$: for `i ≤ j` and `(j : ℕ) + 1 < n`,
`2 * b_{i, j+1} ≤ b_{i, j}`. -/
theorem pathGraph_doublyStochMatrix_ge_two_mul_succ {n : ℕ} (i j : Fin n)
    (hij : i ≤ j) (hj : (j : ℕ) + 1 < n) :
    2 * (pathGraph n).doublyStochMatrix i ⟨(j : ℕ) + 1, hj⟩ ≤
      (pathGraph n).doublyStochMatrix i j := by
  have haux : ∀ d : ℕ, ∀ j' : Fin n, i ≤ j' → (hj' : (j' : ℕ) + 1 < n) →
      n - 2 - (j' : ℕ) = d →
      2 * (pathGraph n).doublyStochMatrix i ⟨(j' : ℕ) + 1, hj'⟩ ≤
        (pathGraph n).doublyStochMatrix i j' := by
    intro d
    induction d with
    | zero =>
      intro j' hij' hj' hd
      have hn2 : 2 ≤ n := by omega
      have hpen := pathGraph_doublyStochMatrix_penultimate_eq hn2 i
        ((Nat.add_le_add_right (Fin.le_def.mp hij') 1).trans_lt hj')
      rw [show (⟨n - 2, Nat.sub_lt (Nat.zero_lt_of_lt hn2) (by decide)⟩ : Fin n) = j' from
          Fin.ext (by change n - 2 = (j' : ℕ); omega),
        show (⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn2) zero_lt_one⟩ : Fin n) =
          ⟨(j' : ℕ) + 1, hj'⟩ from Fin.ext (by change n - 1 = (j' : ℕ) + 1; omega)] at hpen
      linarith
    | succ d ih =>
      intro j' hij' hj' hd
      have hj'2 : (j' : ℕ) + 2 < n := by omega
      let v : Fin n := ⟨(j' : ℕ) + 1, hj'⟩
      have hv_step := ih v (hij'.trans (Fin.le_def.mpr (Nat.le_succ _))) hj'2 (by dsimp [v]; omega)
      have hlap := pathGraph_doublyStochMatrix_interior_step i j' hij' hj'2
      have hnonneg := (pathGraph n).doublyStochMatrix_nonneg i v
      dsimp [v] at hv_step hnonneg; linarith
  exact haux (n - 2 - (j : ℕ)) j hij hj rfl

/-- Left-of-diagonal exponential decay of $B_{P_n}$: for `0 < (j : ℕ)` and `j ≤ i`,
`2 * b_{i, j-1} ≤ b_{i, j}`. -/
theorem pathGraph_doublyStochMatrix_ge_two_mul_pred {n : ℕ} (i j : Fin n)
    (hj : 0 < (j : ℕ)) (hji : j ≤ i) :
    2 * (pathGraph n).doublyStochMatrix i ⟨(j : ℕ) - 1, Nat.sub_lt_of_lt j.isLt⟩ ≤
      (pathGraph n).doublyStochMatrix i j := by
  have hj_lt := j.isLt
  have hjrev : (j.rev : ℕ) + 1 < n := by rw [Fin.val_rev]; have _ := hj; omega
  have hstep := pathGraph_doublyStochMatrix_ge_two_mul_succ i.rev j.rev
    (Fin.rev_le_rev.mpr hji) hjrev
  have hpred_rev : (⟨(j.rev : ℕ) + 1, hjrev⟩ : Fin n) =
      (⟨(j : ℕ) - 1, Nat.sub_lt_of_lt j.isLt⟩ : Fin n).rev := by
    ext; simp only [Fin.val_rev]; omega
  rw [hpred_rev] at hstep
  have hiso1 := (TauCeti.pathGraphRevIso n).doublyStochMatrix_apply i
    ⟨(j : ℕ) - 1, Nat.sub_lt_of_lt j.isLt⟩
  have hiso2 := (TauCeti.pathGraphRevIso n).doublyStochMatrix_apply i j
  simp only [TauCeti.pathGraphRevIso_apply] at hiso1 hiso2; linarith

/-- Tighter right-of-diagonal interior decay bound for $B_{P_n}$: for `i ≤ j` and
`(j : ℕ) + 2 < n`, `(5 / 2) * b_{i, j+1} ≤ b_{i, j}`. -/
theorem pathGraph_doublyStochMatrix_ge_five_halves_mul_succ {n : ℕ} (i j : Fin n)
    (hij : i ≤ j) (hj : (j : ℕ) + 2 < n) :
    (5 / 2 : ℝ) * (pathGraph n).doublyStochMatrix i ⟨(j : ℕ) + 1, by omega⟩ ≤
      (pathGraph n).doublyStochMatrix i j := by
  let v : Fin n := ⟨(j : ℕ) + 1, by omega⟩
  have hv_step := pathGraph_doublyStochMatrix_ge_two_mul_succ i v
    (hij.trans (Fin.le_def.mpr (Nat.le_succ _))) (by simpa [v] using hj)
  have hlap := pathGraph_doublyStochMatrix_interior_step i j hij hj
  dsimp [v] at hv_step; linarith

/-- Tighter left-of-diagonal interior decay bound for $B_{P_n}$: for `1 < (j : ℕ)` and `j ≤ i`,
`(5 / 2) * b_{i, j-1} ≤ b_{i, j}`. -/
theorem pathGraph_doublyStochMatrix_ge_five_halves_mul_pred {n : ℕ} (i j : Fin n)
    (hj : 1 < (j : ℕ)) (hji : j ≤ i) :
    (5 / 2 : ℝ) * (pathGraph n).doublyStochMatrix i ⟨(j : ℕ) - 1, Nat.sub_lt_of_lt j.isLt⟩ ≤
      (pathGraph n).doublyStochMatrix i j := by
  have hj_lt := j.isLt
  have hjrev : (j.rev : ℕ) + 2 < n := by rw [Fin.val_rev]; omega
  have hstep := pathGraph_doublyStochMatrix_ge_five_halves_mul_succ i.rev j.rev
    (Fin.rev_le_rev.mpr hji) hjrev
  have hpred_rev : (⟨(j.rev : ℕ) + 1, by omega⟩ : Fin n) =
      (⟨(j : ℕ) - 1, Nat.sub_lt_of_lt j.isLt⟩ : Fin n).rev := by
    ext; simp only [Fin.val_rev]; omega
  rw [hpred_rev] at hstep
  have hiso1 := (TauCeti.pathGraphRevIso n).doublyStochMatrix_apply i
    ⟨(j : ℕ) - 1, Nat.sub_lt_of_lt j.isLt⟩
  have hiso2 := (TauCeti.pathGraphRevIso n).doublyStochMatrix_apply i j
  simp only [TauCeti.pathGraphRevIso_apply] at hiso1 hiso2; linarith

/-- For every `n : ℕ`, the doubly stochastic inverse matrix `B_{P_n}` of `pathGraph n` is
$d$-monotone. -/
theorem isDMonotone_pathGraph_doublyStochMatrix (n : ℕ) :
    (pathGraph n).doublyStochMatrix.IsDMonotone := by
  rw [Matrix.isDMonotone_fin_iff]
  refine ⟨fun i j hji ↦ ?_, fun i j hij hj ↦ ?_⟩
  · have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by have := i.isLt; omega)
    let j' : Fin n := ⟨(j : ℕ) + 1, Nat.lt_of_le_of_lt hji i.isLt⟩
    have hge := pathGraph_doublyStochMatrix_ge_two_mul_pred i j' (Nat.succ_pos _)
      (Fin.le_def.mpr hji)
    have hpos : 0 < (pathGraph n).doublyStochMatrix i j := hconn.doublyStochMatrix_pos i j
    rw [show (⟨(j' : ℕ) - 1, Nat.sub_lt_of_lt j'.isLt⟩ : Fin n) = j from Fin.ext (by simp [j'])]
      at hge
    linarith
  · have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
    have hge := pathGraph_doublyStochMatrix_ge_two_mul_succ i j (Fin.le_def.mpr hij) hj
    have hpos := hconn.doublyStochMatrix_pos i ⟨(j : ℕ) + 1, hj⟩
    linarith

end PathMonotonicity

end Papers.arxiv_2509_18773
