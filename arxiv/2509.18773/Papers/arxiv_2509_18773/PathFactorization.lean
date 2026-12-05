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

public import Papers.arxiv_2509_18773.PathMonotonicity

/-!
# Path-Graph Doolittle $L_1 U$ Factorization and Closed-Form Inverse

Doolittle $L_1 U$ factorization, explicit Fibonacci factor inverses $U^{-1}$ and $L_1^{-1}$,
closed-form Fibonacci entries of $B_{P_n} = \tilde{L}_{P_n}^{-1}$, and the $n = 1$ boundary
counterexample for path graphs $P_n$, formalizing Proposition 2.3, Example 2, Proposition 2.4,
Example 3, and Example 7 of Enide Andrade and Geir Dahl, *Doubly Stochastic Matrices and Modified
Laplacian Matrices of Graphs* (`arXiv:2509.18773v1`).

## Main declarations

- **Doolittle $L_1 U$ factorization and boundary analysis**:
  - `pathLowerL`, `pathLowerL_def`, `pathLowerL_apply`, `pathLowerL_diag`,
    `pathLowerL_subdiag_zero`, `pathLowerL_subdiag`, `pathLowerL_of_ne_of_ne_succ`: unit lower
    bidiagonal factor $L_1$.
  - `pathUpperU`, `pathUpperU_def`, `pathUpperU_apply`, `pathUpperU_diag_zero`,
    `pathUpperU_diag_of_lt`, `pathUpperU_diag_last`, `pathUpperU_superdiag`,
    `pathUpperU_of_ne_of_succ_ne`: upper bidiagonal factor $U$.
  - `pathGraph_modLapMatrix_eq_mul_lu`, `pathGraph_lu_factorization`,
    `not_exists_pathGraph_one_lu_with_y_one_eq_two`: unconditional and `2 ≤ n` Doolittle
    factorizations $\tilde{L}_{P_n} = L_1 U$, plus the $n = 1$ counterexample to literal clause
    `(i)` ($y_1 = 2$).
  - `pathLowerL_four`, `pathUpperU_four`, `pathGraph_four_modLapMatrix_eq_mul_lu`: Example 2
    ($4 \times 4$ factors and product identity for $P_4$).
- **Factor inverses and closed-form entries of $B_{P_n}$**:
  - `pathUpperUInv`, `pathUpperUInv_def`, `pathUpperUInv_apply`, `pathLowerLInv`,
    `pathLowerLInv_def`, `pathLowerLInv_apply`, `pathUpperU_mul_pathUpperUInv`,
    `pathUpperUInv_mul_pathUpperU`, `pathUpperU_inv`, `pathLowerL_mul_pathLowerLInv`,
    `pathLowerLInv_mul_pathLowerL`, `pathLowerL_inv`, `pathGraph_doublyStochMatrix_eq_mul_lu_inv`:
    Proposition 2.4 factor inverses $U^{-1}$, $L_1^{-1}$, and product decomposition
    $B_{P_n} = U^{-1} L_1^{-1}$.
  - `pathGraph_doublyStochMatrix_apply`, `pathGraph_four_doublyStochMatrix`,
    `pathGraph_four_doublyStochMatrix_pendant_eq`, `pathGraph_doublyStochMatrix_last_col`:
    closed-form entry formula for $B_{P_n}$, Example 3 ($B_{P_4}$ and pendant equalities), and
    Example 7 (last column of $B_{P_n}$).

## Source correspondence

- `DoublyStoch_ModLaplacianGraphs_V1.tex`:
  - Proposition 2.3 and Example 2 (`\label{Fibonacci}`, lines 435–534):
    `pathLowerL`, `pathUpperU`, `pathGraph_modLapMatrix_eq_mul_lu`, `pathGraph_lu_factorization`,
    `not_exists_pathGraph_one_lu_with_y_one_eq_two`, `pathLowerL_four`, `pathUpperU_four`,
    `pathGraph_four_modLapMatrix_eq_mul_lu`.
  - Proposition 2.4 (`\label{inverseforpath}` context, lines 568–606): `pathUpperUInv`,
    `pathLowerLInv`, `pathUpperU_mul_pathUpperUInv`, `pathUpperUInv_mul_pathUpperU`,
    `pathUpperU_inv`, `pathLowerL_mul_pathLowerLInv`, `pathLowerLInv_mul_pathLowerL`,
    `pathLowerL_inv`, `pathGraph_doublyStochMatrix_eq_mul_lu_inv`.
  - Example 3 (`\label{inverseforpath}`, lines 675–689) and Example 7 (lines 1137–1156):
    `pathGraph_doublyStochMatrix_apply`, `pathGraph_four_doublyStochMatrix`,
    `pathGraph_four_doublyStochMatrix_pendant_eq`, `pathGraph_doublyStochMatrix_last_col`.

## Formalization notes

In Proposition 2.3 (`DoublyStoch_ModLaplacianGraphs_V1.tex`, lines
435–468), clause `(i)` states $y_1 = 2$, which requires `2 ≤ n` because for $n = 1$ the unique
vertex of $P_1$ has degree $0$ and $\tilde{L}_{P_1} = [1]$ (`pathGraph_modLapMatrix_one_apply`).
The piecewise definition `pathUpperU n` handles $n = 1$ via clause `(iii)` ($y_1 = f_2 / f_1 = 1$)
so that `pathGraph_modLapMatrix_eq_mul_lu` holds unconditionally for all `n : ℕ`, while
`pathGraph_lu_factorization` records clauses `(i)`–`(iii)` for `2 ≤ n` and
`not_exists_pathGraph_one_lu_with_y_one_eq_two` refutes literal clause `(i)` at $n = 1$.
-/

public section

namespace Papers.arxiv_2509_18773

open Finset Matrix SimpleGraph

/-! ### Path graph neighborhoods and degrees -/

section PathNeighborhoods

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

end PathNeighborhoods

/-! ### Doolittle $L_1 U$ factorization of $\tilde{L}_{P_n}$ and $n = 1$ boundary analysis -/

section LUFactorization

/-- Unit lower bidiagonal Doolittle factor $L_1$ of `(pathGraph n).modLapMatrix`, with `1` on the
diagonal, `-f_{2j+1} / f_{2j+3}` on the subdiagonal `(j + 1, j)`, and `0` elsewhere. -/
noncomputable def pathLowerL (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if i = j then 1
    else if (i : ℕ) = (j : ℕ) + 1 then
      -(Nat.fib (2 * (j : ℕ) + 1) : ℝ) / (Nat.fib (2 * (j : ℕ) + 3) : ℝ)
    else 0

/-- Definitional formula for `pathLowerL`. -/
theorem pathLowerL_def (n : ℕ) :
    pathLowerL n = Matrix.of fun i j : Fin n ↦
      if i = j then 1
      else if (i : ℕ) = (j : ℕ) + 1 then
        -(Nat.fib (2 * (j : ℕ) + 1) : ℝ) / (Nat.fib (2 * (j : ℕ) + 3) : ℝ)
      else 0 := by rfl

@[simp, grind =]
theorem pathLowerL_apply (n : ℕ) (i j : Fin n) :
    pathLowerL n i j =
      if i = j then 1
      else if (i : ℕ) = (j : ℕ) + 1 then
        -(Nat.fib (2 * (j : ℕ) + 1) : ℝ) / (Nat.fib (2 * (j : ℕ) + 3) : ℝ)
      else 0 := by rfl

/-- Diagonal entries of `pathLowerL n` equal `1`. -/
theorem pathLowerL_diag {n : ℕ} (i : Fin n) : pathLowerL n i i = 1 := by simp

/-- Subdiagonal entry `x_1 = -1 / 2` of `pathLowerL n` when `2 ≤ n` (clause `(i)`). -/
theorem pathLowerL_subdiag_zero {n : ℕ} (hn : 2 ≤ n) :
    pathLowerL n ⟨1, hn⟩ ⟨0, Nat.zero_lt_of_lt hn⟩ = -1 / 2 := by
  have hne : (⟨1, hn⟩ : Fin n) ≠ ⟨0, Nat.zero_lt_of_lt hn⟩ := by simp
  have f1 : Nat.fib 1 = 1 := rfl; have f3 : Nat.fib 3 = 2 := rfl
  simp only [pathLowerL_apply, hne, ↓reduceIte, mul_zero, zero_add, f1, f3]
  norm_num

/-- Subdiagonal entry `x_{i+1} = -f_{2i+1} / f_{2i+3}` of `pathLowerL n` (clause `(ii)`). -/
theorem pathLowerL_subdiag {n : ℕ} (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    pathLowerL n ⟨(i : ℕ) + 1, hi⟩ i =
      -(Nat.fib (2 * (i : ℕ) + 1) : ℝ) / (Nat.fib (2 * (i : ℕ) + 3) : ℝ) := by
  have hne : (⟨(i : ℕ) + 1, hi⟩ : Fin n) ≠ i := by simp [Fin.ext_iff]
  simp only [pathLowerL_apply, hne, ↓reduceIte]

/-- Entries of `pathLowerL n` off the main diagonal and subdiagonal vanish. -/
theorem pathLowerL_of_ne_of_ne_succ {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) (hsucc : (i : ℕ) ≠ (j : ℕ) + 1) : pathLowerL n i j = 0 := by
  simp only [pathLowerL_apply, hij, hsucc, ↓reduceIte]

private lemma sum_pathLowerL_mul {n : ℕ} (i : Fin n) (g : Fin n → ℝ) :
    ∑ k : Fin n, pathLowerL n i k * g k =
      if 0 < (i : ℕ) then
        (-(Nat.fib (2 * ((i : ℕ) - 1) + 1) : ℝ) / (Nat.fib (2 * ((i : ℕ) - 1) + 3) : ℝ)) *
          g ⟨(i : ℕ) - 1, Nat.sub_lt_of_lt i.isLt⟩ + g i
      else g i := by
  have hi_lt := i.isLt
  split_ifs with hipos
  · let p : Fin n := ⟨(i : ℕ) - 1, Nat.sub_lt_of_lt hi_lt⟩
    have hpi : p ≠ i := by simp only [p, ne_eq, Fin.ext_iff]; omega
    have hsub : ∑ k : Fin n, pathLowerL n i k * g k =
        ∑ k ∈ ({p, i} : Finset (Fin n)), pathLowerL n i k * g k := by
      refine (Finset.sum_subset (subset_univ _) fun k _ hk ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [pathLowerL_of_ne_of_ne_succ (Ne.symm hk.2)
        (fun hEq ↦ hk.1 (Fin.ext (by dsimp [p]; omega))), zero_mul]
    have hLip : pathLowerL n i p =
        -(Nat.fib (2 * ((i : ℕ) - 1) + 1) : ℝ) / (Nat.fib (2 * ((i : ℕ) - 1) + 3) : ℝ) := by
      simp only [pathLowerL_apply, hpi.symm, p, Nat.sub_add_cancel hipos, ↓reduceIte]
    rw [hsub, sum_pair hpi, hLip, pathLowerL_diag, one_mul]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; rw [pathLowerL_of_ne_of_ne_succ hk.symm (by omega), zero_mul]
    · simp

/-- Upper bidiagonal Doolittle factor $U$ of `(pathGraph n).modLapMatrix`, with diagonal entries
`f_{2i+3} / f_{2i+1}` for `(i : ℕ) + 1 < n` and `f_{2n} / f_{2n-1}` at `i = n - 1`, superdiagonal
entries `-1`, and `0` elsewhere. -/
noncomputable def pathUpperU (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if i = j ∧ (i : ℕ) + 1 = n then (Nat.fib (2 * n) : ℝ) / (Nat.fib (2 * n - 1) : ℝ)
    else if i = j ∧ (i : ℕ) + 1 < n then
      (Nat.fib (2 * (i : ℕ) + 3) : ℝ) / (Nat.fib (2 * (i : ℕ) + 1) : ℝ)
    else if (i : ℕ) + 1 = (j : ℕ) then -1 else 0

/-- Definitional formula for `pathUpperU`. -/
theorem pathUpperU_def (n : ℕ) :
    pathUpperU n = Matrix.of fun i j : Fin n ↦
      if i = j ∧ (i : ℕ) + 1 = n then (Nat.fib (2 * n) : ℝ) / (Nat.fib (2 * n - 1) : ℝ)
      else if i = j ∧ (i : ℕ) + 1 < n then
        (Nat.fib (2 * (i : ℕ) + 3) : ℝ) / (Nat.fib (2 * (i : ℕ) + 1) : ℝ)
      else if (i : ℕ) + 1 = (j : ℕ) then -1 else 0 := by rfl

@[simp, grind =]
theorem pathUpperU_apply (n : ℕ) (i j : Fin n) :
    pathUpperU n i j =
      if i = j ∧ (i : ℕ) + 1 = n then (Nat.fib (2 * n) : ℝ) / (Nat.fib (2 * n - 1) : ℝ)
      else if i = j ∧ (i : ℕ) + 1 < n then
        (Nat.fib (2 * (i : ℕ) + 3) : ℝ) / (Nat.fib (2 * (i : ℕ) + 1) : ℝ)
      else if (i : ℕ) + 1 = (j : ℕ) then -1 else 0 := by rfl

/-- First diagonal entry `y_1 = 2` of `pathUpperU n` when `2 ≤ n` (clause `(i)`). -/
theorem pathUpperU_diag_zero {n : ℕ} (hn : 2 ≤ n) :
    pathUpperU n ⟨0, Nat.zero_lt_of_lt hn⟩ ⟨0, Nat.zero_lt_of_lt hn⟩ = 2 := by
  have f1 : Nat.fib 1 = 1 := rfl; have f3 : Nat.fib 3 = 2 := rfl
  simp only [pathUpperU_apply, true_and, show ¬(0 + 1 = n) by omega, ↓reduceIte,
    show 0 + 1 < n from hn, mul_zero, zero_add, f1, f3]
  norm_num

/-- Diagonal entry `y_{i+1} = f_{2i+3} / f_{2i+1}` of `pathUpperU n` for `(i : ℕ) + 1 < n`
(clause `(ii)`). -/
theorem pathUpperU_diag_of_lt {n : ℕ} (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    pathUpperU n i i =
      (Nat.fib (2 * (i : ℕ) + 3) : ℝ) / (Nat.fib (2 * (i : ℕ) + 1) : ℝ) := by
  simp only [pathUpperU_apply, true_and, hi.ne, hi, ↓reduceIte]

/-- Final diagonal entry `y_n = f_{2n} / f_{2n-1}` of `pathUpperU n` when `1 ≤ n`
(clause `(iii)`). -/
theorem pathUpperU_diag_last {n : ℕ} (hn : 1 ≤ n) :
    pathUpperU n ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      (Nat.fib (2 * n) : ℝ) / (Nat.fib (2 * n - 1) : ℝ) := by
  simp only [pathUpperU_apply, Nat.sub_add_cancel hn, and_self, ↓reduceIte]

/-- Superdiagonal entries `(i, i + 1)` of `pathUpperU n` equal `-1`. -/
theorem pathUpperU_superdiag {n : ℕ} (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    pathUpperU n i ⟨(i : ℕ) + 1, hi⟩ = -1 := by
  have hne : i ≠ ⟨(i : ℕ) + 1, hi⟩ := by simp [Fin.ext_iff]
  simp only [pathUpperU_apply, hne, false_and, ↓reduceIte]

/-- Entries of `pathUpperU n` off the main diagonal and superdiagonal vanish. -/
theorem pathUpperU_of_ne_of_succ_ne {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) (hsucc : (i : ℕ) + 1 ≠ (j : ℕ)) : pathUpperU n i j = 0 := by
  simp only [pathUpperU_apply, hij, false_and, hsucc, ↓reduceIte]

/-- Unconditional Doolittle $L_1 U$ factorization of `(pathGraph n).modLapMatrix` valid for every
`n : ℕ`: `(pathGraph n).modLapMatrix = pathLowerL n * pathUpperU n`. -/
theorem pathGraph_modLapMatrix_eq_mul_lu (n : ℕ) :
    (pathGraph n).modLapMatrix = pathLowerL n * pathUpperU n := by
  ext i j
  have hi_lt := i.isLt; have hj_lt := j.isLt
  rw [Matrix.mul_apply, sum_pathLowerL_mul, pathGraph_modLapMatrix_val]
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · simp only [hi0, lt_self_iff_false, ↓reduceIte, pathUpperU_apply]
    rcases eq_or_ne i j with rfl | hij
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp
      · have f1 : Nat.fib 1 = 1 := rfl; have f3 : Nat.fib 3 = 2 := rfl
        simp only [true_and, true_or, hn1, show ¬(0 + 1 = n) by omega,
          show 0 + 1 < n by omega, ↓reduceIte, mul_zero, zero_add, f1, f3]
        norm_num
    · simp only [hij, false_and, show ¬((j : ℕ) + 1 = 0) by omega, or_false, ↓reduceIte]
  · simp only [hipos, ↓reduceIte]
    let p : Fin n := ⟨(i : ℕ) - 1, Nat.sub_lt_of_lt hi_lt⟩
    have hpi : p ≠ i := by simp only [p, ne_eq, Fin.ext_iff]; omega
    have hip_succ : (p : ℕ) + 1 = (i : ℕ) := Nat.sub_add_cancel hipos
    have hf1_pos : (0 : ℝ) < Nat.fib (2 * ((i : ℕ) - 1) + 1) :=
      Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
    have hf3_pos : (0 : ℝ) < Nat.fib (2 * ((i : ℕ) - 1) + 3) :=
      Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
    rcases eq_or_ne j p with rfl | hjp
    · rw [pathUpperU_diag_of_lt p (by omega),
        pathUpperU_of_ne_of_succ_ne hpi.symm (by omega), add_zero]
      simp only [hpi.symm, hip_succ, or_true, ↓reduceIte, p]
      field_simp [hf1_pos.ne', hf3_pos.ne']
    · rcases eq_or_ne j i with rfl | hji
      · have hUpi : pathUpperU n p j = -1 := by
          simp only [pathUpperU_apply, hpi, false_and, hip_succ, ↓reduceIte]
        rw [hUpi]
        simp only [↓reduceIte, show n ≠ 1 by omega, show (j : ℕ) ≠ 0 by omega, false_or]
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj_lt) with hj_lt' | hj_last
        · simp only [hj_lt'.ne, ↓reduceIte, pathUpperU_diag_of_lt j hj_lt']
          have hfib3 := fib_odd_three_term ((j : ℕ) - 1)
          rw [show 2 * (j : ℕ) + 1 = 2 * ((j : ℕ) - 1) + 3 by omega,
            show 2 * (j : ℕ) + 3 = 2 * (((j : ℕ) - 1) + 2) + 1 by omega]
          rw [show 2 * (((j : ℕ) - 1) + 1) + 1 = 2 * ((j : ℕ) - 1) + 3 by ring] at hfib3
          field_simp [hf3_pos.ne']; linarith
        · have hj_last' : (j : ℕ) + 1 = n := hj_last
          simp only [hj_last', pathUpperU_apply, and_self, ↓reduceIte]
          rw [show 2 * n - 1 = 2 * ((j : ℕ) - 1) + 3 by omega,
            show 2 * n = 2 * ((j : ℕ) - 1) + 4 by omega]
          have cf1 : (Nat.fib (2 * ((j : ℕ) - 1) + 3) : ℝ) =
              Nat.fib (2 * ((j : ℕ) - 1) + 1) + Nat.fib (2 * ((j : ℕ) - 1) + 2) := by
            exact_mod_cast (Nat.fib_add_two (n := 2 * ((j : ℕ) - 1) + 1))
          have cf2 : (Nat.fib (2 * ((j : ℕ) - 1) + 4) : ℝ) =
              Nat.fib (2 * ((j : ℕ) - 1) + 2) + Nat.fib (2 * ((j : ℕ) - 1) + 3) := by
            exact_mod_cast (Nat.fib_add_two (n := 2 * ((j : ℕ) - 1) + 2))
          field_simp [hf3_pos.ne']; linarith
      · rw [pathUpperU_of_ne_of_succ_ne (Ne.symm hjp) (by omega), mul_zero, zero_add,
          pathUpperU_apply]
        have hnot_ji : ¬((j : ℕ) + 1 = (i : ℕ)) := fun hEq ↦ hjp (Fin.ext (by dsimp [p]; omega))
        simp only [Ne.symm hji, false_and, hnot_ji, or_false, ↓reduceIte]

/-- Doolittle $L_1 U$ factorization of `(pathGraph n).modLapMatrix` for `2 ≤ n` together with the
three explicit Fibonacci entry clauses `(i)`, `(ii)`, and `(iii)`. -/
theorem pathGraph_lu_factorization {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).modLapMatrix = pathLowerL n * pathUpperU n ∧
      (pathLowerL n ⟨1, hn⟩ ⟨0, Nat.zero_lt_of_lt hn⟩ = -1 / 2 ∧
        pathUpperU n ⟨0, Nat.zero_lt_of_lt hn⟩ ⟨0, Nat.zero_lt_of_lt hn⟩ = 2) ∧
      (∀ i : Fin n, 1 ≤ (i : ℕ) → (hi : (i : ℕ) + 1 < n) →
        pathLowerL n ⟨(i : ℕ) + 1, hi⟩ i =
          -(Nat.fib (2 * (i : ℕ) + 1) : ℝ) / (Nat.fib (2 * (i : ℕ) + 3) : ℝ) ∧
        pathUpperU n i i =
          (Nat.fib (2 * (i : ℕ) + 3) : ℝ) / (Nat.fib (2 * (i : ℕ) + 1) : ℝ)) ∧
      pathUpperU n ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn) zero_lt_one⟩
        ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn) zero_lt_one⟩ =
        (Nat.fib (2 * n) : ℝ) / (Nat.fib (2 * n - 1) : ℝ) :=
  ⟨pathGraph_modLapMatrix_eq_mul_lu n,
    ⟨pathLowerL_subdiag_zero hn, pathUpperU_diag_zero hn⟩,
    fun i _ hi ↦ ⟨pathLowerL_subdiag i hi, pathUpperU_diag_of_lt i hi⟩,
    pathUpperU_diag_last (Nat.one_le_of_lt hn)⟩

/-- Boundary counterexample at `n = 1` for literal clause `(i)` (`y_1 = 2`): no `1 × 1` matrices
`L₁, U` with `L₁ 0 0 = 1` and `U 0 0 = 2` satisfy `(pathGraph 1).modLapMatrix = L₁ * U`, because
the unique vertex of `P_1` has degree `0` so `(pathGraph 1).modLapMatrix 0 0 = 1`. -/
theorem not_exists_pathGraph_one_lu_with_y_one_eq_two :
    ¬ ∃ L₁ U : Matrix (Fin 1) (Fin 1) ℝ,
      L₁ 0 0 = 1 ∧ U 0 0 = 2 ∧ (pathGraph 1).modLapMatrix = L₁ * U := by
  rintro ⟨L₁, U, hL, hU, heq⟩
  have h00 := congr_arg (fun M ↦ M 0 0) heq
  rw [pathGraph_modLapMatrix_one_apply, Matrix.mul_apply, Fintype.sum_unique,
    Fin.default_eq_zero, hL, hU] at h00
  norm_num at h00

/-- Explicit $4 \times 4$ matrix form of the unit lower bidiagonal factor `pathLowerL 4`. -/
theorem pathLowerL_four :
    pathLowerL 4 = !![1, 0, 0, 0; -1 / 2, 1, 0, 0; 0, -2 / 5, 1, 0; 0, 0, -5 / 13, 1] := by
  have f1 : Nat.fib 1 = 1 := rfl; have f3 : Nat.fib 3 = 2 := rfl
  have f5 : Nat.fib 5 = 5 := rfl; have f7 : Nat.fib 7 = 13 := rfl
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [pathLowerL_apply, f1, f3, f5, f7]

/-- Explicit $4 \times 4$ matrix form of the upper bidiagonal factor `pathUpperU 4`. -/
theorem pathUpperU_four :
    pathUpperU 4 = !![2, -1, 0, 0; 0, 5 / 2, -1, 0; 0, 0, 13 / 5, -1; 0, 0, 0, 21 / 13] := by
  have f1 : Nat.fib 1 = 1 := rfl; have f3 : Nat.fib 3 = 2 := rfl
  have f5 : Nat.fib 5 = 5 := rfl; have f7 : Nat.fib 7 = 13 := rfl; have f8 : Nat.fib 8 = 21 := rfl
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [pathUpperU_apply, f1, f3, f5, f7, f8]

/-- Explicit $4 \times 4$ Doolittle $L_1 U$ factorization of `(pathGraph 4).modLapMatrix`
(Example 2). -/
theorem pathGraph_four_modLapMatrix_eq_mul_lu :
    (pathGraph 4).modLapMatrix =
      !![1, 0, 0, 0; -1 / 2, 1, 0, 0; 0, -2 / 5, 1, 0; 0, 0, -5 / 13, 1] *
        !![2, -1, 0, 0; 0, 5 / 2, -1, 0; 0, 0, 13 / 5, -1; 0, 0, 0, 21 / 13] := by
  rw [← pathLowerL_four, ← pathUpperU_four, ← pathGraph_modLapMatrix_eq_mul_lu]

end LUFactorization

/-! ### Explicit factor inverses $U^{-1}$, $L_1^{-1}$, and closed-form entries of $B_{P_n}$ -/

section FactorInversesAndClosedForm

/-- Upper triangular Fibonacci matrix $U^{-1}$ inverting `pathUpperU n`. -/
noncomputable def pathUpperUInv (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if i ≤ j then
      if (j : ℕ) + 1 = n then (Nat.fib (2 * (i : ℕ) + 1) : ℝ) / (Nat.fib (2 * n) : ℝ)
      else (Nat.fib (2 * (i : ℕ) + 1) : ℝ) / (Nat.fib (2 * (j : ℕ) + 3) : ℝ)
    else 0

/-- Definitional formula for `pathUpperUInv`. -/
theorem pathUpperUInv_def (n : ℕ) :
    pathUpperUInv n = Matrix.of fun i j : Fin n ↦
      if i ≤ j then
        if (j : ℕ) + 1 = n then (Nat.fib (2 * (i : ℕ) + 1) : ℝ) / (Nat.fib (2 * n) : ℝ)
        else (Nat.fib (2 * (i : ℕ) + 1) : ℝ) / (Nat.fib (2 * (j : ℕ) + 3) : ℝ)
      else 0 := by rfl

@[simp, grind =]
theorem pathUpperUInv_apply (n : ℕ) (i j : Fin n) :
    pathUpperUInv n i j =
      if i ≤ j then
        if (j : ℕ) + 1 = n then (Nat.fib (2 * (i : ℕ) + 1) : ℝ) / (Nat.fib (2 * n) : ℝ)
        else (Nat.fib (2 * (i : ℕ) + 1) : ℝ) / (Nat.fib (2 * (j : ℕ) + 3) : ℝ)
      else 0 := by rfl

/-- Unit lower triangular Fibonacci matrix $L_1^{-1}$ inverting `pathLowerL n`. -/
noncomputable def pathLowerLInv (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if j ≤ i then (Nat.fib (2 * (j : ℕ) + 1) : ℝ) / (Nat.fib (2 * (i : ℕ) + 1) : ℝ) else 0

/-- Definitional formula for `pathLowerLInv`. -/
theorem pathLowerLInv_def (n : ℕ) :
    pathLowerLInv n = Matrix.of fun i j : Fin n ↦
      if j ≤ i then (Nat.fib (2 * (j : ℕ) + 1) : ℝ) / (Nat.fib (2 * (i : ℕ) + 1) : ℝ) else 0 := by
        rfl

@[simp, grind =]
theorem pathLowerLInv_apply (n : ℕ) (i j : Fin n) :
    pathLowerLInv n i j =
      if j ≤ i then (Nat.fib (2 * (j : ℕ) + 1) : ℝ) / (Nat.fib (2 * (i : ℕ) + 1) : ℝ) else 0 := by
  rfl

/-- Right-inverse identity `pathUpperU n * pathUpperUInv n = 1`. -/
@[simp]
theorem pathUpperU_mul_pathUpperUInv (n : ℕ) : pathUpperU n * pathUpperUInv n = 1 := by
  ext i j
  have hi_lt := i.isLt; have hj_lt := j.isLt
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi_lt) with hi_lt' | hi_last
  · let s : Fin n := ⟨(i : ℕ) + 1, hi_lt'⟩
    have his : i ≠ s := by simp [s, Fin.ext_iff]
    have hsum : ∑ k : Fin n, pathUpperU n i k * pathUpperUInv n k j =
        pathUpperU n i i * pathUpperUInv n i j + pathUpperU n i s * pathUpperUInv n s j := by
      have hsub : ∑ k : Fin n, pathUpperU n i k * pathUpperUInv n k j =
          ∑ k ∈ ({i, s} : Finset (Fin n)), pathUpperU n i k * pathUpperUInv n k j := by
        refine (Finset.sum_subset (subset_univ _) fun k _ hk ↦ ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [pathUpperU_of_ne_of_succ_ne (Ne.symm hk.1) (fun hEq ↦ hk.2 (Fin.ext hEq.symm)),
          zero_mul]
      rw [hsub, sum_pair his]
    rw [hsum, pathUpperU_diag_of_lt i hi_lt', pathUpperU_superdiag i hi_lt']
    have hf1_pos : (0 : ℝ) < Nat.fib (2 * (i : ℕ) + 1) :=
      Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
    have hf3_pos : (0 : ℝ) < Nat.fib (2 * (i : ℕ) + 3) :=
      Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
    rcases lt_trichotomy i j with hij_lt | rfl | hij_gt
    · have hsj_le : s ≤ j := Fin.le_def.mpr (Fin.lt_def.mp hij_lt)
      simp only [hij_lt.ne, hij_lt.le, hsj_le, pathUpperUInv_apply, ↓reduceIte]
      rw [show 2 * (s : ℕ) + 1 = 2 * (i : ℕ) + 3 by dsimp [s]; ring]
      split_ifs
      · have hfn_pos : (0 : ℝ) < Nat.fib (2 * n) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
        field_simp [hf1_pos.ne', hfn_pos.ne']; ring
      · have hfj_pos : (0 : ℝ) < Nat.fib (2 * (j : ℕ) + 3) :=
          Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
        field_simp [hf1_pos.ne', hfj_pos.ne']; ring
    · have hnot_le : ¬(s ≤ i) := by simp only [s, Fin.le_def]; omega
      simp only [pathUpperUInv_apply, le_rfl, hi_lt'.ne, hnot_le, ↓reduceIte, mul_zero, add_zero]
      field_simp [hf1_pos.ne', hf3_pos.ne']
    · have hnot_s : ¬(s ≤ j) := by have := Fin.lt_def.mp hij_gt; simp only [s, Fin.le_def]; omega
      simp only [hij_gt.ne', not_le_of_gt hij_gt, hnot_s, pathUpperUInv_apply, ↓reduceIte,
        mul_zero, add_zero]
  · have hi_last' : (i : ℕ) + 1 = n := hi_last
    have hsum : ∑ k : Fin n, pathUpperU n i k * pathUpperUInv n k j =
        pathUpperU n i i * pathUpperUInv n i j := by
      rw [Finset.sum_eq_single i]
      · intro k _ hki
        rw [pathUpperU_of_ne_of_succ_ne hki.symm (by have := k.isLt; omega), zero_mul]
      · simp
    rw [hsum, pathUpperU_apply, pathUpperUInv_apply]
    simp only [true_and, hi_last', ↓reduceIte]
    rcases eq_or_ne i j with rfl | hij
    · simp only [le_rfl, hi_last', ↓reduceIte, show 2 * (i : ℕ) + 1 = 2 * n - 1 by omega]
      have hfn_pos : (0 : ℝ) < Nat.fib (2 * n) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
      have hfn1_pos : (0 : ℝ) < Nat.fib (2 * n - 1) :=
        Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
      field_simp [hfn_pos.ne', hfn1_pos.ne']
    · have hnot_le : ¬(i ≤ j) := by
        simp only [Fin.le_def]; have := Fin.val_ne_of_ne hij; omega
      simp only [hij, hnot_le, ↓reduceIte, mul_zero]

/-- Left-inverse identity `pathUpperUInv n * pathUpperU n = 1`. -/
@[simp]
theorem pathUpperUInv_mul_pathUpperU (n : ℕ) : pathUpperUInv n * pathUpperU n = 1 :=
  mul_eq_one_comm.mp (pathUpperU_mul_pathUpperUInv n)

/-- Matrix inverse of `pathUpperU n` equals `pathUpperUInv n`. -/
@[simp]
theorem pathUpperU_inv (n : ℕ) : (pathUpperU n)⁻¹ = pathUpperUInv n :=
  inv_eq_right_inv (pathUpperU_mul_pathUpperUInv n)

/-- Right-inverse identity `pathLowerL n * pathLowerLInv n = 1`. -/
@[simp]
theorem pathLowerL_mul_pathLowerLInv (n : ℕ) : pathLowerL n * pathLowerLInv n = 1 := by
  ext i j
  have hi_lt := i.isLt; have hj_lt := j.isLt
  rw [Matrix.mul_apply, sum_pathLowerL_mul, Matrix.one_apply]
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · simp only [hi0, lt_self_iff_false, ↓reduceIte, pathLowerLInv_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp [hi0]
    · have hnot_le : ¬(j ≤ i) := by
        simp only [Fin.le_def]; have := Fin.val_ne_of_ne hij; omega
      simp only [hnot_le, hij, ↓reduceIte]
  · simp only [hipos, ↓reduceIte]
    let p : Fin n := ⟨(i : ℕ) - 1, Nat.sub_lt_of_lt hi_lt⟩
    have hf1_pos : (0 : ℝ) < Nat.fib (2 * ((i : ℕ) - 1) + 1) :=
      Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
    have hf3_pos : (0 : ℝ) < Nat.fib (2 * ((i : ℕ) - 1) + 3) :=
      Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
    rcases lt_trichotomy j i with hji_lt | rfl | hji_gt
    · have hjp_le : j ≤ p := by have := Fin.lt_def.mp hji_lt; simp only [p, Fin.le_def]; omega
      simp only [hji_lt.ne', hjp_le, hji_lt.le, pathLowerLInv_apply, p, ↓reduceIte,
        show 2 * (i : ℕ) + 1 = 2 * ((i : ℕ) - 1) + 3 by omega]
      field_simp [hf1_pos.ne', hf3_pos.ne']; ring
    · have hnot_le : ¬(j ≤ p) := by simp only [p, Fin.le_def]; omega
      simp only [pathLowerLInv_apply, hnot_le, le_rfl, p, ↓reduceIte, mul_zero, zero_add,
        show 2 * (j : ℕ) + 1 = 2 * ((j : ℕ) - 1) + 3 by omega, div_self hf3_pos.ne']
    · have hnot_p : ¬(j ≤ p) := by have := Fin.lt_def.mp hji_gt; simp only [p, Fin.le_def]; omega
      simp only [hji_gt.ne, not_le_of_gt hji_gt, hnot_p, pathLowerLInv_apply, p, ↓reduceIte,
        mul_zero, add_zero]

/-- Left-inverse identity `pathLowerLInv n * pathLowerL n = 1`. -/
@[simp]
theorem pathLowerLInv_mul_pathLowerL (n : ℕ) : pathLowerLInv n * pathLowerL n = 1 :=
  mul_eq_one_comm.mp (pathLowerL_mul_pathLowerLInv n)

/-- Matrix inverse of `pathLowerL n` equals `pathLowerLInv n`. -/
@[simp]
theorem pathLowerL_inv (n : ℕ) : (pathLowerL n)⁻¹ = pathLowerLInv n :=
  inv_eq_right_inv (pathLowerL_mul_pathLowerLInv n)

/-- Product formula expressing the doubly stochastic inverse matrix `B_{P_n}` as
`pathUpperUInv n * pathLowerLInv n` (Proposition 2.4). -/
theorem pathGraph_doublyStochMatrix_eq_mul_lu_inv (n : ℕ) :
    (pathGraph n).doublyStochMatrix = pathUpperUInv n * pathLowerLInv n := by
  refine right_inv_eq_right_inv (pathGraph n).modLapMatrix_mul_doublyStochMatrix ?_
  rw [pathGraph_modLapMatrix_eq_mul_lu, Matrix.mul_assoc, ← Matrix.mul_assoc (pathUpperU n),
    pathUpperU_mul_pathUpperUInv, Matrix.one_mul, pathLowerL_mul_pathLowerLInv]

private lemma pathClosedForm_endpoint_eq {n : ℕ} (hn2 : 2 ≤ n) (j : Fin n) :
    (2 : ℝ) * ((Nat.fib 1 : ℝ) * (Nat.fib (2 * (n - 1 - (j : ℕ)) + 1) : ℝ)) -
      (Nat.fib (2 * min 1 (j : ℕ) + 1) : ℝ) *
        (Nat.fib (2 * (n - 1 - max 1 (j : ℕ)) + 1) : ℝ) =
      if (0 : ℕ) = (j : ℕ) then (Nat.fib (2 * n) : ℝ) else 0 := by
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
  · simp only [hj0, ↓reduceIte, Nat.sub_zero, min_eq_right (Nat.zero_le 1),
      max_eq_left (Nat.zero_le 1), mul_zero, zero_add, Nat.fib_one, Nat.cast_one, one_mul]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn2
    have c1 : (Nat.fib (2 * m + 3) : ℝ) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := by
      exact_mod_cast (Nat.fib_add_two (n := 2 * m + 1))
    have c2 : (Nat.fib (2 * m + 4) : ℝ) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := by
      exact_mod_cast (Nat.fib_add_two (n := 2 * m + 2))
    rw [show 2 * (2 + m - 1) + 1 = 2 * m + 3 by omega,
      show 2 * (2 + m - 1 - 1) + 1 = 2 * m + 1 by omega,
      show 2 * (2 + m) = 2 * m + 4 by ring]
    linarith
  · have hj1 : 1 ≤ (j : ℕ) := Nat.succ_le_of_lt hjpos
    have f3 : Nat.fib (2 * 1 + 1) = 2 := rfl
    simp only [hjpos.ne, ↓reduceIte, min_eq_left hj1, max_eq_right hj1, Nat.fib_one, f3,
      Nat.cast_one, Nat.cast_ofNat]
    ring

private lemma pathClosedForm_interior_eq {n : ℕ} (u j : Fin n)
    (hupos : 0 < (u : ℕ)) (hu_lt : (u : ℕ) + 1 < n) :
    let f : ℕ → ℝ := fun k ↦
      (Nat.fib (2 * min k (j : ℕ) + 1) : ℝ) *
        (Nat.fib (2 * (n - 1 - max k (j : ℕ)) + 1) : ℝ)
    (3 : ℝ) * f (u : ℕ) - (f ((u : ℕ) - 1) + f ((u : ℕ) + 1)) =
      if u = j then (Nat.fib (2 * n) : ℝ) else 0 := by
  intro f
  rcases lt_trichotomy u j with huj_lt | rfl | huj_gt
  · have huj_val : (u : ℕ) + 1 ≤ (j : ℕ) := Fin.lt_def.mp huj_lt
    simp only [huj_lt.ne, ↓reduceIte, f, min_eq_left (by omega : (u : ℕ) - 1 ≤ (j : ℕ)),
      min_eq_left (by omega : (u : ℕ) ≤ (j : ℕ)), min_eq_left huj_val,
      max_eq_right (by omega : (u : ℕ) - 1 ≤ (j : ℕ)),
      max_eq_right (by omega : (u : ℕ) ≤ (j : ℕ)), max_eq_right huj_val]
    let p : ℕ := (u : ℕ) - 1
    rw [show 2 * ((u : ℕ) - 1) + 1 = 2 * p + 1 by dsimp [p],
      show 2 * (u : ℕ) + 1 = 2 * (p + 1) + 1 by dsimp [p]; omega,
      show 2 * ((u : ℕ) + 1) + 1 = 2 * (p + 2) + 1 by dsimp [p]; omega,
      fib_odd_three_term p]
    ring
  · simp only [↓reduceIte, f, min_self, max_self, min_eq_left (by omega : (u : ℕ) - 1 ≤ (u : ℕ)),
      max_eq_right (by omega : (u : ℕ) - 1 ≤ (u : ℕ)), min_eq_right (Nat.le_succ (u : ℕ)),
      max_eq_left (Nat.le_succ (u : ℕ))]
    let a : ℕ := (u : ℕ) - 1; let b : ℕ := n - 2 - (u : ℕ)
    rw [show 2 * ((u : ℕ) - 1) + 1 = 2 * a + 1 by dsimp [a],
      show 2 * (u : ℕ) + 1 = 2 * a + 3 by dsimp [a]; omega,
      show 2 * (n - 1 - (u : ℕ)) + 1 = 2 * b + 3 by dsimp [b]; omega,
      show 2 * (n - 1 - ((u : ℕ) + 1)) + 1 = 2 * b + 1 by dsimp [b]; omega,
      show 2 * n = (2 * a + 2) + (2 * b + 3) + 1 by dsimp [a, b]; omega]
    have hfadd : (Nat.fib ((2 * a + 2) + (2 * b + 3) + 1) : ℝ) =
        (Nat.fib (2 * a + 2) : ℝ) * (Nat.fib (2 * b + 3) : ℝ) +
          (Nat.fib (2 * a + 3) : ℝ) * (Nat.fib (2 * b + 4) : ℝ) := by
      exact_mod_cast Nat.fib_add (2 * a + 2) (2 * b + 3)
    have hfa : (Nat.fib (2 * a + 3) : ℝ) = Nat.fib (2 * a + 1) + Nat.fib (2 * a + 2) := by
      exact_mod_cast (Nat.fib_add_two (n := 2 * a + 1))
    have hfb1 : (Nat.fib (2 * b + 3) : ℝ) = Nat.fib (2 * b + 1) + Nat.fib (2 * b + 2) := by
      exact_mod_cast (Nat.fib_add_two (n := 2 * b + 1))
    have hfb2 : (Nat.fib (2 * b + 4) : ℝ) = Nat.fib (2 * b + 2) + Nat.fib (2 * b + 3) := by
      exact_mod_cast (Nat.fib_add_two (n := 2 * b + 2))
    nlinarith
  · have hju_val : (j : ℕ) ≤ (u : ℕ) - 1 := by have := Fin.lt_def.mp huj_gt; omega
    simp only [huj_gt.ne', ↓reduceIte, f, min_eq_right hju_val,
      min_eq_right (by omega : (j : ℕ) ≤ (u : ℕ)),
      min_eq_right (by omega : (j : ℕ) ≤ (u : ℕ) + 1), max_eq_left hju_val,
      max_eq_left (by omega : (j : ℕ) ≤ (u : ℕ)),
      max_eq_left (by omega : (j : ℕ) ≤ (u : ℕ) + 1)]
    let q : ℕ := n - 2 - (u : ℕ)
    rw [show 2 * (n - 1 - ((u : ℕ) - 1)) + 1 = 2 * (q + 2) + 1 by dsimp [q]; omega,
      show 2 * (n - 1 - (u : ℕ)) + 1 = 2 * (q + 1) + 1 by dsimp [q]; omega,
      show 2 * (n - 1 - ((u : ℕ) + 1)) + 1 = 2 * q + 1 by dsimp [q]; omega,
      fib_odd_three_term q]
    ring

/-- Closed-form Fibonacci entry formula for `B_{P_n} = (pathGraph n).doublyStochMatrix` (`1 ≤ n`):
$$b_{i,j} = \frac{f_{2 \min(i,j) + 1}\, f_{2(n - 1 - \max(i,j)) + 1}}{f_{2n}}.$$ -/
theorem pathGraph_doublyStochMatrix_apply {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    (pathGraph n).doublyStochMatrix i j =
      (Nat.fib (2 * min (i : ℕ) (j : ℕ) + 1) : ℝ) *
        (Nat.fib (2 * (n - 1 - max (i : ℕ) (j : ℕ)) + 1) : ℝ) /
        (Nat.fib (2 * n) : ℝ) := by
  let num : Fin n → ℝ := fun u ↦
    (Nat.fib (2 * min (u : ℕ) (j : ℕ) + 1) : ℝ) *
      (Nat.fib (2 * (n - 1 - max (u : ℕ) (j : ℕ)) + 1) : ℝ)
  let c : Fin n → ℝ := fun u ↦ num u / (Nat.fib (2 * n) : ℝ)
  have hfn_pos : (0 : ℝ) < Nat.fib (2 * n) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (Nat.mul_pos two_pos hn))
  have hsol : (pathGraph n).modLapMatrix *ᵥ c = Pi.single j 1 := by
    ext u
    have hu_bound := u.isLt; have hj_bound := j.isLt
    rw [(pathGraph n).modLapMatrix_mulVec_apply]
    have hnum_eq : ((pathGraph n).degree u + 1 : ℝ) * num u -
        ∑ v ∈ (pathGraph n).neighborFinset u, num v =
        if u = j then (Nat.fib (2 * n) : ℝ) else 0 := by
      rcases eq_or_lt_of_le hn with hn1 | hn2
      · subst hn1; fin_cases u; fin_cases j
        rw [pathGraph_degree_one, pathGraph_neighborFinset_one, sum_empty]; simp [num]
      · rcases Nat.eq_zero_or_pos (u : ℕ) with hu0 | hupos
        · rw [show u = ⟨0, Nat.zero_lt_of_lt hn2⟩ from Fin.ext hu0, pathGraph_degree_zero hn2,
            pathGraph_neighborFinset_zero hn2, sum_singleton]
          simp only [num, zero_min, zero_max, mul_zero, zero_add, Fin.ext_iff]
          convert pathClosedForm_endpoint_eq hn2 j using 2; norm_num
        · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hu_bound) with hu_lt | hu_last
          · let p : Fin n := ⟨(u : ℕ) - 1, Nat.sub_lt_of_lt hu_bound⟩
            let s : Fin n := ⟨(u : ℕ) + 1, hu_lt⟩
            have hps : p ≠ s := by simp only [p, s, ne_eq, Fin.ext_iff]; omega
            rw [pathGraph_degree_interior hupos hu_lt,
              show (pathGraph n).neighborFinset u = {p, s} from
                pathGraph_neighborFinset_interior hupos hu_lt, sum_pair hps]
            dsimp only [num, p, s]
            convert pathClosedForm_interior_eq u j hupos hu_lt using 2; norm_num
          · have hu_eq : u = ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn2) zero_lt_one⟩ :=
              Fin.ext (by change (u : ℕ) = n - 1; omega)
            rw [hu_eq, pathGraph_degree_last hn2, pathGraph_neighborFinset_last hn2, sum_singleton]
            have hrev := pathClosedForm_endpoint_eq hn2 j.rev
            have hmin0 : min (n - 1) (j : ℕ) = n - 1 - (j.rev : ℕ) := by rw [Fin.val_rev]; omega
            have hmax0 : max (n - 1) (j : ℕ) = n - 1 := by omega
            have hmin1 : min (n - 2) (j : ℕ) = n - 1 - max 1 (j.rev : ℕ) := by
              rw [Fin.val_rev]; omega
            have hmax1 : n - 1 - max (n - 2) (j : ℕ) = min 1 (j.rev : ℕ) := by
              rw [Fin.val_rev]; omega
            have heq_iff : (⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn2) zero_lt_one⟩ : Fin n) = j ↔
                (0 : ℕ) = (j.rev : ℕ) := by rw [Fin.ext_iff, Fin.val_rev]; dsimp; omega
            simp only [num, hmin0, hmax0, Nat.sub_self, mul_zero, zero_add, hmin1, hmax1, heq_iff]
            have hf1 : (Nat.fib 1 : ℝ) = 1 := Nat.cast_one
            rw [hf1] at hrev ⊢
            rw [← hrev]; push_cast; ring
    have hc_lhs : ((pathGraph n).degree u + 1 : ℝ) * c u -
        ∑ v ∈ (pathGraph n).neighborFinset u, c v =
        (((pathGraph n).degree u + 1 : ℝ) * num u -
          ∑ v ∈ (pathGraph n).neighborFinset u, num v) / (Nat.fib (2 * n) : ℝ) := by
      simp only [c, ← sum_div]; ring
    rw [hc_lhs, hnum_eq]
    rcases eq_or_ne u j with rfl | huj
    · simp [div_self hfn_pos.ne']
    · simp [huj]
  exact (congrFun (((pathGraph n).modLapMatrix_mulVec_eq_single_iff c j).mp hsol) i).symm

/-- Explicit $4 \times 4$ matrix form of $B_{P_4} = (\tilde{L}_{P_4})^{-1}$ (Example 3). -/
theorem pathGraph_four_doublyStochMatrix :
    (pathGraph 4).doublyStochMatrix =
      (1 / 21 : ℝ) • !![13, 5, 2, 1; 5, 10, 4, 2; 2, 4, 10, 5; 1, 2, 5, 13] := by
  have f1 : Nat.fib 1 = 1 := rfl; have f3 : Nat.fib 3 = 2 := rfl
  have f5 : Nat.fib 5 = 5 := rfl; have f7 : Nat.fib 7 = 13 := rfl; have f8 : Nat.fib 8 = 21 := rfl
  ext i j
  rw [pathGraph_doublyStochMatrix_apply (by decide) i j]
  fin_cases i <;> fin_cases j <;> norm_num [f1, f3, f5, f7, f8]

/-- Explicit pendant-entry equalities $b_{0,2} = 2 b_{0,3}$, $b_{1,2} = 2 b_{1,3}$,
$b_{2,1} = 2 b_{2,0}$, and $b_{3,1} = 2 b_{3,0}$ on $P_4$ (Example 3). -/
theorem pathGraph_four_doublyStochMatrix_pendant_eq :
    (pathGraph 4).doublyStochMatrix 0 2 = 2 * (pathGraph 4).doublyStochMatrix 0 3 ∧
      (pathGraph 4).doublyStochMatrix 1 2 = 2 * (pathGraph 4).doublyStochMatrix 1 3 ∧
      (pathGraph 4).doublyStochMatrix 2 1 = 2 * (pathGraph 4).doublyStochMatrix 2 0 ∧
      (pathGraph 4).doublyStochMatrix 3 1 = 2 * (pathGraph 4).doublyStochMatrix 3 0 :=
  ⟨pathGraph_doublyStochMatrix_penultimate_eq (by decide) 0 (by decide),
    pathGraph_doublyStochMatrix_penultimate_eq (by decide) 1 (by decide),
    pathGraph_doublyStochMatrix_second_eq (by decide) 2 (by decide),
    pathGraph_doublyStochMatrix_second_eq (by decide) 3 (by decide)⟩

/-- Last-column Fibonacci formula for $B_{P_n}$ (`1 ≤ n`): the `(j, n - 1)` entry equals
`f_{2j + 1} / f_{2n}` (Example 7). -/
theorem pathGraph_doublyStochMatrix_last_col {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    (pathGraph n).doublyStochMatrix j ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      (Nat.fib (2 * (j : ℕ) + 1) : ℝ) / (Nat.fib (2 * n) : ℝ) := by
  rw [pathGraph_doublyStochMatrix_apply hn j ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩]
  have hj_le : (j : ℕ) ≤ n - 1 := by have := j.isLt; omega
  simp [min_eq_left hj_le, max_eq_right hj_le]

end FactorInversesAndClosedForm

end Papers.arxiv_2509_18773
