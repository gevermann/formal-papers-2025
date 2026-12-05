module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Assunção, Flávio Figueiredo,
   Francisco N. Tinoco Júnior, Léo M. de Sá-Freire, Fábio Silva, "An Interpretable Measure for
   Quantifying Predictive Dependence between Continuous Random Variables -- Extended Version",
   arXiv:2501.10815 (v1), https://arxiv.org/abs/2501.10815. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Goodman–Kruskal $\tau_b$ Association Measure for Contingency Tables

Discrete contingency-table foundations of Goodman–Kruskal $\tau_b$, proved under standard Lean
axioms from `main.tex` (`arXiv:2501.10815v1`, Section 3 lines
189–203 and Appendix A lines 504–558, Table `\label{tab:notsymmetricGK}`).

## Main declarations

* `tableTotal`, `rowTotal`, `colTotal`, `cellProp`, `rowProp`, `colProp`:
  contingency table totals and empirical proportions on `ι` (rows $Y$) and `κ` (columns $X$).
* `gkUncondError`, `gkCondError`, `gkTauB`, `gkTauBSwap`, `pearsonChiSq`:
  unconditional/conditional errors $A, B$, $\tau_b = (A - B) / A$, $\tau_b(X \mid Y)$,
  and $\chi^2$.
* `gkUncondError_eq`, `gkCondError_eq`, `gkUncondError_sub_gkCondError_eq`, `gkTauB_mem_Icc`,
  `gkTauB_eq_zero_iff`, `gkTauB_eq_one_iff`, `gkUncondError_le_uniform`,
  `gkUncondError_eq_uniform_iff`, `gkTauB_smul`, `pearsonChiSq_smul`, `tabNotSymmetricGK`:
  expansions, $[0, 1]$ bounds, characterizations, uniform maximum, scale invariance vs. $\chi^2$,
  and the $3 \times 5$ asymmetry witness ($\tau_b = 1$ vs. $1/2$).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_10815

open BigOperators Finset

/-! ### 1. Contingency Table Totals and Marginal Proportions -/

/-- Total count $n_{\cdot\cdot} = \sum_{i,j} n_{ij}$ of a contingency table `n`. -/
def tableTotal {ι κ : Type*} [Fintype ι] [Fintype κ] (n : ι → κ → ℝ) : ℝ := ∑ i, ∑ j, n i j
/-- Definitional unfolding of `tableTotal`. -/
theorem tableTotal_def {ι κ : Type*} [Fintype ι] [Fintype κ] :
    (tableTotal : (ι → κ → ℝ) → ℝ) = fun n ↦ ∑ i, ∑ j, n i j := by rfl
/-- Pointwise evaluation of `tableTotal`. -/
@[simp, grind =]
theorem tableTotal_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (n : ι → κ → ℝ) :
    tableTotal n = ∑ i, ∑ j, n i j := by rfl

/-- Row marginal total $n_{i\cdot} = \sum_j n_{ij}$ for row category `i`. -/
def rowTotal {ι κ : Type*} [Fintype κ] (n : ι → κ → ℝ) (i : ι) : ℝ := ∑ j, n i j
/-- Definitional unfolding of `rowTotal`. -/
theorem rowTotal_def {ι κ : Type*} [Fintype κ] (n : ι → κ → ℝ) :
    rowTotal n = fun i ↦ ∑ j, n i j := by rfl
/-- Pointwise evaluation of `rowTotal`. -/
@[simp, grind =]
theorem rowTotal_apply {ι κ : Type*} [Fintype κ] (n : ι → κ → ℝ) (i : ι) :
    rowTotal n i = ∑ j, n i j := by rfl

/-- Column marginal total $n_{\cdot j} = \sum_i n_{ij}$ for column category `j`. -/
def colTotal {ι κ : Type*} [Fintype ι] (n : ι → κ → ℝ) (j : κ) : ℝ := ∑ i, n i j
/-- Definitional unfolding of `colTotal`. -/
theorem colTotal_def {ι κ : Type*} [Fintype ι] (n : ι → κ → ℝ) :
    colTotal n = fun j ↦ ∑ i, n i j := by rfl
/-- Pointwise evaluation of `colTotal`. -/
@[simp, grind =]
theorem colTotal_apply {ι κ : Type*} [Fintype ι] (n : ι → κ → ℝ) (j : κ) :
    colTotal n j = ∑ i, n i j := by rfl

/-- Joint cell proportion $p_{ij} = n_{ij} / n_{\cdot\cdot}$ (`0` if `tableTotal n = 0`). -/
def cellProp {ι κ : Type*} [Fintype ι] [Fintype κ] (n : ι → κ → ℝ) (i : ι) (j : κ) : ℝ :=
  n i j / tableTotal n
/-- Definitional unfolding of `cellProp`. -/
theorem cellProp_def {ι κ : Type*} [Fintype ι] [Fintype κ] (n : ι → κ → ℝ) :
    cellProp n = fun i j ↦ n i j / tableTotal n := by rfl
/-- Pointwise evaluation of `cellProp`. -/
@[simp, grind =]
theorem cellProp_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (n : ι → κ → ℝ) (i : ι) (j : κ) :
    cellProp n i j = n i j / tableTotal n := by rfl

/-- Row marginal proportion $p_{i\cdot} = n_{i\cdot} / n_{\cdot\cdot}$. -/
def rowProp {ι κ : Type*} [Fintype ι] [Fintype κ] (n : ι → κ → ℝ) (i : ι) : ℝ :=
  rowTotal n i / tableTotal n
/-- Definitional unfolding of `rowProp`. -/
theorem rowProp_def {ι κ : Type*} [Fintype ι] [Fintype κ] (n : ι → κ → ℝ) :
    rowProp n = fun i ↦ rowTotal n i / tableTotal n := by rfl
/-- Pointwise evaluation of `rowProp`. -/
@[simp, grind =]
theorem rowProp_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (n : ι → κ → ℝ) (i : ι) :
    rowProp n i = rowTotal n i / tableTotal n := by rfl

/-- Column marginal proportion $p_{\cdot j} = n_{\cdot j} / n_{\cdot\cdot}$. -/
def colProp {ι κ : Type*} [Fintype ι] [Fintype κ] (n : ι → κ → ℝ) (j : κ) : ℝ :=
  colTotal n j / tableTotal n
/-- Definitional unfolding of `colProp`. -/
theorem colProp_def {ι κ : Type*} [Fintype ι] [Fintype κ] (n : ι → κ → ℝ) :
    colProp n = fun j ↦ colTotal n j / tableTotal n := by rfl
/-- Pointwise evaluation of `colProp`. -/
@[simp, grind =]
theorem colProp_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (n : ι → κ → ℝ) (j : κ) :
    colProp n j = colTotal n j / tableTotal n := by rfl

section Marginals
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Summing row marginal totals yields the grand table total. -/
theorem sum_rowTotal_eq_tableTotal (n : ι → κ → ℝ) : ∑ i, rowTotal n i = tableTotal n := by
  simp only [rowTotal_apply, tableTotal_apply]

/-- Summing column marginal totals yields the grand table total. -/
theorem sum_colTotal_eq_tableTotal (n : ι → κ → ℝ) : ∑ j, colTotal n j = tableTotal n := by
  simp only [colTotal_apply, tableTotal_apply]; exact Finset.sum_comm

/-- Row proportions sum to `1` whenever `tableTotal n ≠ 0`. -/
theorem sum_rowProp_eq_one {n : ι → κ → ℝ} (ht : tableTotal n ≠ 0) : ∑ i, rowProp n i = 1 := by
  simp only [rowProp_apply, ← Finset.sum_div, sum_rowTotal_eq_tableTotal, div_self ht]

/-- Column proportions sum to `1` whenever `tableTotal n ≠ 0`. -/
theorem sum_colProp_eq_one {n : ι → κ → ℝ} (ht : tableTotal n ≠ 0) : ∑ j, colProp n j = 1 := by
  simp only [colProp_apply, ← Finset.sum_div, sum_colTotal_eq_tableTotal, div_self ht]

private lemma sum_cellProp_row (n : ι → κ → ℝ) (i : ι) : ∑ j, cellProp n i j = rowProp n i := by
  simp only [cellProp_apply, rowProp_apply, rowTotal_apply, Finset.sum_div]
private lemma sum_cellProp_col (n : ι → κ → ℝ) (j : κ) : ∑ i, cellProp n i j = colProp n j := by
  simp only [cellProp_apply, colProp_apply, colTotal_apply, Finset.sum_div]
private lemma tableTotal_nonneg {n : ι → κ → ℝ} (h_nn : ∀ i j, 0 ≤ n i j) : 0 ≤ tableTotal n := by
  rw [tableTotal_apply]; exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ h_nn i j
private lemma tableTotal_swap (n : ι → κ → ℝ) : tableTotal (fun j i ↦ n i j) = tableTotal n := by
  simp only [tableTotal_apply]; exact Finset.sum_comm
private lemma tableTotal_smul (n : ι → κ → ℝ) (M : ℝ) :
    tableTotal (fun i j ↦ M * n i j) = M * tableTotal n := by
  simp only [tableTotal_apply, Finset.mul_sum]
end Marginals

private lemma rowTotal_nonneg {ι κ : Type*} [Fintype κ] {n : ι → κ → ℝ}
    (h_nn : ∀ i j, 0 ≤ n i j) (i : ι) : 0 ≤ rowTotal n i := by
  rw [rowTotal_apply]; exact Finset.sum_nonneg fun j _ ↦ h_nn i j
private lemma colTotal_nonneg {ι κ : Type*} [Fintype ι] {n : ι → κ → ℝ}
    (h_nn : ∀ i j, 0 ≤ n i j) (j : κ) : 0 ≤ colTotal n j := by
  rw [colTotal_apply]; exact Finset.sum_nonneg fun i _ ↦ h_nn i j
private lemma eq_zero_of_colTotal_eq_zero {ι κ : Type*} [Fintype ι] {n : ι → κ → ℝ}
    (h_nn : ∀ i j, 0 ≤ n i j) {j : κ} (hj : colTotal n j = 0) (i : ι) : n i j = 0 := by
  rw [colTotal_apply] at hj
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ h_nn k j)).mp hj i (Finset.mem_univ i)
private lemma eq_zero_of_rowTotal_eq_zero {ι κ : Type*} [Fintype κ] {n : ι → κ → ℝ}
    (h_nn : ∀ i j, 0 ≤ n i j) {i : ι} (hi : rowTotal n i = 0) (j : κ) : n i j = 0 := by
  rw [rowTotal_apply] at hi
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ h_nn i k)).mp hi j (Finset.mem_univ j)
private lemma eq_zero_of_tableTotal_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ι → κ → ℝ}
    (h_nn : ∀ i j, 0 ≤ n i j) (ht : tableTotal n = 0) (i : ι) (j : κ) : n i j = 0 := by
  rw [← sum_rowTotal_eq_tableTotal] at ht
  exact eq_zero_of_rowTotal_eq_zero h_nn ((Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ rowTotal_nonneg h_nn k)).mp ht i (Finset.mem_univ i)) j
private lemma rowTotal_swap {ι κ : Type*} [Fintype ι] (n : ι → κ → ℝ) (j : κ) :
    rowTotal (fun j i ↦ n i j) j = colTotal n j := by rw [rowTotal_apply, colTotal_apply]
private lemma colTotal_swap {ι κ : Type*} [Fintype κ] (n : ι → κ → ℝ) (i : ι) :
    colTotal (fun j i ↦ n i j) i = rowTotal n i := by rw [colTotal_apply, rowTotal_apply]
private lemma rowTotal_smul {ι κ : Type*} [Fintype κ] (n : ι → κ → ℝ) (M : ℝ) (i : ι) :
    rowTotal (fun i j ↦ M * n i j) i = M * rowTotal n i := by
  simp only [rowTotal_apply, Finset.mul_sum]
private lemma colTotal_smul {ι κ : Type*} [Fintype ι] (n : ι → κ → ℝ) (M : ℝ) (j : κ) :
    colTotal (fun i j ↦ M * n i j) j = M * colTotal n j := by
  simp only [colTotal_apply, Finset.mul_sum]

section ContingencyTableMain
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### 2. Expected Assignment Errors, Goodman–Kruskal $\tau_b$, and Pearson $\chi^2$ -/

/-- Expected unconditional row-assignment error
$A = n_{\cdot\cdot}\sum_i p_{i\cdot}(1 - p_{i\cdot})$. -/
def gkUncondError (n : ι → κ → ℝ) : ℝ :=
  tableTotal n * ∑ i, rowProp n i * (1 - rowProp n i)
/-- Definitional unfolding of `gkUncondError`. -/
theorem gkUncondError_def : (gkUncondError : (ι → κ → ℝ) → ℝ) =
    fun n ↦ tableTotal n * ∑ i, rowProp n i * (1 - rowProp n i) := by rfl
/-- Pointwise evaluation of `gkUncondError`. -/
@[simp, grind =]
theorem gkUncondError_apply (n : ι → κ → ℝ) :
    gkUncondError n = tableTotal n * ∑ i, rowProp n i * (1 - rowProp n i) := by rfl

/-- Expected conditional row-assignment error
$B = \sum_j n_{\cdot j}\sum_i (p_{ij}/p_{\cdot j})(1 - p_{ij}/p_{\cdot j})$
(`0` on columns with `colTotal n j = 0`). -/
def gkCondError (n : ι → κ → ℝ) : ℝ :=
  ∑ j, colTotal n j *
    ∑ i, (cellProp n i j / colProp n j) * (1 - cellProp n i j / colProp n j)
/-- Definitional unfolding of `gkCondError`. -/
theorem gkCondError_def : (gkCondError : (ι → κ → ℝ) → ℝ) = fun n ↦ ∑ j, colTotal n j *
    ∑ i, (cellProp n i j / colProp n j) *
      (1 - cellProp n i j / colProp n j) := by rfl
/-- Pointwise evaluation of `gkCondError`. -/
@[simp, grind =]
theorem gkCondError_apply (n : ι → κ → ℝ) : gkCondError n = ∑ j, colTotal n j *
    ∑ i, (cellProp n i j / colProp n j) * (1 - cellProp n i j / colProp n j) := by rfl

/-- Goodman–Kruskal $\tau_b = (A - B) / A$ (`0` when `gkUncondError n = 0`). -/
def gkTauB (n : ι → κ → ℝ) : ℝ := (gkUncondError n - gkCondError n) / gkUncondError n
/-- Definitional unfolding of `gkTauB`. -/
theorem gkTauB_def : (gkTauB : (ι → κ → ℝ) → ℝ) =
    fun n ↦ (gkUncondError n - gkCondError n) / gkUncondError n := by rfl
/-- Pointwise evaluation of `gkTauB`. -/
@[simp, grind =]
theorem gkTauB_apply (n : ι → κ → ℝ) :
    gkTauB n = (gkUncondError n - gkCondError n) / gkUncondError n := by rfl

/-- Swapped Goodman–Kruskal measure $\tau_b(X \mid Y)$ predicting columns from rows. -/
def gkTauBSwap (n : ι → κ → ℝ) : ℝ := gkTauB (fun j i ↦ n i j)
/-- Definitional unfolding of `gkTauBSwap`. -/
theorem gkTauBSwap_def :
    (gkTauBSwap : (ι → κ → ℝ) → ℝ) = fun n ↦ gkTauB (fun j i ↦ n i j) := by rfl
/-- Pointwise evaluation of `gkTauBSwap`. -/
@[simp, grind =]
theorem gkTauBSwap_apply (n : ι → κ → ℝ) : gkTauBSwap n = gkTauB (fun j i ↦ n i j) := by rfl

/-- Pearson chi-square statistic
$\chi^2 = \sum_{i,j} (n_{ij} - n_{i\cdot}n_{\cdot j}/n_{\cdot\cdot})^2 /
(n_{i\cdot}n_{\cdot j}/n_{\cdot\cdot})$. -/
def pearsonChiSq (n : ι → κ → ℝ) : ℝ :=
  ∑ i, ∑ j, (n i j - rowTotal n i * colTotal n j / tableTotal n) ^ 2 /
    (rowTotal n i * colTotal n j / tableTotal n)
/-- Definitional unfolding of `pearsonChiSq`. -/
theorem pearsonChiSq_def : (pearsonChiSq : (ι → κ → ℝ) → ℝ) = fun n ↦ ∑ i, ∑ j,
    (n i j - rowTotal n i * colTotal n j / tableTotal n) ^ 2 /
      (rowTotal n i * colTotal n j / tableTotal n) := by rfl
/-- Pointwise evaluation of `pearsonChiSq`. -/
@[simp, grind =]
theorem pearsonChiSq_apply (n : ι → κ → ℝ) : pearsonChiSq n = ∑ i, ∑ j,
    (n i j - rowTotal n i * colTotal n j / tableTotal n) ^ 2 /
      (rowTotal n i * colTotal n j / tableTotal n) := by rfl

/-! ### 3. Algebraic Identities, Bounds, and Extremal Characterizations -/

private lemma cellProp_div_colProp_eq {n : ι → κ → ℝ} (ht : tableTotal n ≠ 0) (i : ι) (j : κ) :
    cellProp n i j / colProp n j = n i j / colTotal n j := by
  rw [cellProp_apply, colProp_apply, div_div_div_cancel_right₀ ht]

private lemma condTerm_nonneg {n : ι → κ → ℝ} (h_nn : ∀ i j, 0 ≤ n i j) (i : ι) (j : κ) :
    0 ≤ (cellProp n i j / colProp n j) * (1 - cellProp n i j / colProp n j) := by
  have h0 : 0 ≤ cellProp n i j / colProp n j := by
    rw [cellProp_apply, colProp_apply]
    exact div_nonneg (div_nonneg (h_nn i j) (tableTotal_nonneg h_nn))
      (div_nonneg (colTotal_nonneg h_nn j) (tableTotal_nonneg h_nn))
  refine mul_nonneg h0 (sub_nonneg.mpr ?_)
  by_cases ht : tableTotal n = 0
  · rw [cellProp_apply, ht, div_zero, zero_div]; norm_num
  · rw [cellProp_div_colProp_eq ht]
    by_cases hj : colTotal n j = 0
    · rw [hj, div_zero]; norm_num
    · rw [div_le_one ((colTotal_nonneg h_nn j).lt_of_ne' hj), colTotal_apply]
      exact Finset.single_le_sum (fun k _ ↦ h_nn k j) (Finset.mem_univ i)

private lemma sum_filter_col_ne_zero {n : ι → κ → ℝ} (f : κ → ℝ)
    (hf : ∀ j, colTotal n j = 0 → f j = 0) :
    ∑ j ∈ Finset.univ.filter (fun j : κ ↦ colTotal n j ≠ 0), f j = ∑ j, f j := by
  have hp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : κ ↦ colTotal n j ≠ 0) f
  have hz : ∑ j ∈ Finset.univ.filter (fun j : κ ↦ ¬colTotal n j ≠ 0), f j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; exact hf j hj
  linarith

private lemma sum_filter_colProp_eq_one {n : ι → κ → ℝ} (ht : tableTotal n ≠ 0) :
    ∑ j ∈ Finset.univ.filter (fun j : κ ↦ colTotal n j ≠ 0), colProp n j = 1 := by
  rw [sum_filter_col_ne_zero _ (fun j hj ↦ by rw [colProp_apply, hj, zero_div]),
    sum_colProp_eq_one ht]

/-- Expansion of unconditional error: $A = n_{\cdot\cdot} (1 - \sum_i p_{i\cdot}^2)$ when
$n_{\cdot\cdot} > 0$. -/
theorem gkUncondError_eq {n : ι → κ → ℝ} (ht : 0 < tableTotal n) :
    gkUncondError n = tableTotal n * (1 - ∑ i, rowProp n i ^ 2) := by
  rw [gkUncondError_apply]; congr 1
  rw [Finset.sum_congr rfl (fun i _ ↦ (by ring : rowProp n i * (1 - rowProp n i) =
    rowProp n i - rowProp n i ^ 2)), Finset.sum_sub_distrib, sum_rowProp_eq_one ht.ne']

/-- Expansion of conditional error:
$B = n_{\cdot\cdot} (1 - \sum_{j : n_{\cdot j} \ne 0} \sum_i p_{ij}^2 / p_{\cdot j})$ when
$n_{\cdot\cdot} > 0$. -/
theorem gkCondError_eq {n : ι → κ → ℝ} (ht : 0 < tableTotal n) :
    gkCondError n = tableTotal n * (1 - ∑ j ∈ Finset.univ.filter (fun j : κ ↦ colTotal n j ≠ 0),
      ∑ i, cellProp n i j ^ 2 / colProp n j) := by
  rw [gkCondError_apply, ← sum_filter_col_ne_zero _ (fun j hj ↦ by rw [hj, zero_mul])]
  have hterm : ∀ j ∈ Finset.univ.filter (fun j : κ ↦ colTotal n j ≠ 0),
      colTotal n j * ∑ i, (cellProp n i j / colProp n j) * (1 - cellProp n i j / colProp n j) =
        tableTotal n * (colProp n j - ∑ i, cellProp n i j ^ 2 / colProp n j) := by
    intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hcp : colProp n j ≠ 0 := by rw [colProp_apply]; exact div_ne_zero hj ht.ne'
    have hcol : colTotal n j = tableTotal n * colProp n j := by
      rw [colProp_apply]; field_simp [ht.ne']
    rw [hcol, mul_assoc]; congr 1
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ ↦ (by field_simp [hcp] : colProp n j *
      ((cellProp n i j / colProp n j) * (1 - cellProp n i j / colProp n j)) =
      cellProp n i j - cellProp n i j ^ 2 / colProp n j)), Finset.sum_sub_distrib,
      sum_cellProp_col]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_filter_colProp_eq_one ht.ne']

/-- Variance-decomposition identity for the reduction in assignment error:
$A - B = n_{\cdot\cdot} \sum_{j : n_{\cdot j} \ne 0} p_{\cdot j} \sum_i
(p_{ij}/p_{\cdot j} - p_{i\cdot})^2$. -/
theorem gkUncondError_sub_gkCondError_eq {n : ι → κ → ℝ} (h_nn : ∀ i j, 0 ≤ n i j)
    (ht : 0 < tableTotal n) :
    gkUncondError n - gkCondError n =
      tableTotal n * ∑ j ∈ Finset.univ.filter (fun j : κ ↦ colTotal n j ≠ 0),
        colProp n j * ∑ i, (cellProp n i j / colProp n j - rowProp n i) ^ 2 := by
  let s : Finset κ := Finset.univ.filter (fun j : κ ↦ colTotal n j ≠ 0)
  have hcell : ∀ i, ∑ j ∈ s, cellProp n i j = rowProp n i := fun i ↦ by
    rw [sum_filter_col_ne_zero _ (fun j hj ↦ by
      rw [cellProp_apply, eq_zero_of_colTotal_eq_zero h_nn hj i, zero_div]), sum_cellProp_row]
  have hterm : ∀ j ∈ s, colProp n j * ∑ i, (cellProp n i j / colProp n j - rowProp n i) ^ 2 =
      (∑ i, cellProp n i j ^ 2 / colProp n j) - 2 * ∑ i, cellProp n i j * rowProp n i +
        colProp n j * ∑ i, rowProp n i ^ 2 := by
    intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, s] at hj
    have hcp : colProp n j ≠ 0 := by rw [colProp_apply]; exact div_ne_zero hj ht.ne'
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ ↦ (by field_simp [hcp]; ring : colProp n j *
      (cellProp n i j / colProp n j - rowProp n i) ^ 2 = cellProp n i j ^ 2 / colProp n j -
        2 * (cellProp n i j * rowProp n i) + colProp n j * rowProp n i ^ 2)),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hcross : ∑ j ∈ s, ∑ i, cellProp n i j * rowProp n i = ∑ i, rowProp n i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, hcell i, sq]
  have hlast : ∑ j ∈ s, colProp n j * ∑ i, rowProp n i ^ 2 = ∑ i, rowProp n i ^ 2 := by
    rw [← Finset.sum_mul, sum_filter_colProp_eq_one ht.ne', one_mul]
  rw [gkUncondError_eq ht, gkCondError_eq ht, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hcross, hlast]; ring

/-- Nonnegativity of `gkUncondError` for tables with nonnegative entries. -/
theorem gkUncondError_nonneg {n : ι → κ → ℝ} (h_nn : ∀ i j, 0 ≤ n i j) :
    0 ≤ gkUncondError n := by
  rw [gkUncondError_apply]
  refine mul_nonneg (tableTotal_nonneg h_nn) (Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (by rw [rowProp_apply]; exact div_nonneg (rowTotal_nonneg h_nn i) (tableTotal_nonneg h_nn))
    (sub_nonneg.mpr ?_))
  by_cases ht : tableTotal n = 0
  · rw [rowProp_apply, ht, div_zero]; norm_num
  · rw [rowProp_apply, div_le_one ((tableTotal_nonneg h_nn).lt_of_ne' ht),
      ← sum_rowTotal_eq_tableTotal]
    exact Finset.single_le_sum (fun k _ ↦ rowTotal_nonneg h_nn k) (Finset.mem_univ i)

/-- Nonnegativity of `gkCondError` for tables with nonnegative entries. -/
theorem gkCondError_nonneg {n : ι → κ → ℝ} (h_nn : ∀ i j, 0 ≤ n i j) : 0 ≤ gkCondError n := by
  rw [gkCondError_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (colTotal_nonneg h_nn j)
    (Finset.sum_nonneg fun i _ ↦ condTerm_nonneg h_nn i j)

/-- Conditioning on columns never increases expected row-assignment error: $B \le A$. -/
theorem gkCondError_le_gkUncondError {n : ι → κ → ℝ} (h_nn : ∀ i j, 0 ≤ n i j) :
    gkCondError n ≤ gkUncondError n := by
  by_cases ht : tableTotal n = 0
  · have hn0 := eq_zero_of_tableTotal_eq_zero h_nn ht
    rw [gkCondError_apply, Finset.sum_eq_zero (fun j _ ↦ by
      rw [colTotal_apply, Finset.sum_eq_zero (fun i _ ↦ hn0 i j), zero_mul]),
      gkUncondError_apply, ht, zero_mul]
  · have ht_pos : 0 < tableTotal n := (tableTotal_nonneg h_nn).lt_of_ne' ht
    rw [← sub_nonneg, gkUncondError_sub_gkCondError_eq h_nn ht_pos]
    exact mul_nonneg ht_pos.le (Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (by rw [colProp_apply]; exact div_nonneg (colTotal_nonneg h_nn j) ht_pos.le)
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))

private lemma tableTotal_pos_of_gkUncondError_pos {n : ι → κ → ℝ} (h_nn : ∀ i j, 0 ≤ n i j)
    (hA : 0 < gkUncondError n) : 0 < tableTotal n :=
  (tableTotal_nonneg h_nn).lt_of_ne' fun ht ↦ by
    rw [gkUncondError_apply, ht, zero_mul] at hA; exact lt_irrefl 0 hA

/-- Goodman–Kruskal $\tau_b$ lies in $[0, 1]$ whenever $n_{ij} \ge 0$ and $A > 0$. -/
theorem gkTauB_mem_Icc {n : ι → κ → ℝ} (h_nn : ∀ i j, 0 ≤ n i j)
    (hA : 0 < gkUncondError n) : gkTauB n ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.mem_Icc, gkTauB_apply]
  refine ⟨div_nonneg (sub_nonneg.mpr (gkCondError_le_gkUncondError h_nn)) hA.le, ?_⟩
  rw [div_le_one hA]; linarith [gkCondError_nonneg h_nn]

/-- Under $n_{ij} \ge 0$ and $A > 0$, $\tau_b = 0$ if and only if rows and columns are
statistically independent: $n_{ij} = n_{i\cdot} n_{\cdot j} / n_{\cdot\cdot}$ for all $i, j$. -/
theorem gkTauB_eq_zero_iff {n : ι → κ → ℝ} (h_nn : ∀ i j, 0 ≤ n i j) (hA : 0 < gkUncondError n) :
    gkTauB n = 0 ↔ ∀ i j, n i j = rowTotal n i * colTotal n j / tableTotal n := by
  have ht : 0 < tableTotal n := tableTotal_pos_of_gkUncondError_pos h_nn hA
  rw [gkTauB_apply, div_eq_zero_iff, or_iff_left hA.ne',
    gkUncondError_sub_gkCondError_eq h_nn ht, mul_eq_zero, or_iff_right ht.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (by
      rw [colProp_apply]; exact div_nonneg (colTotal_nonneg h_nn j) ht.le)
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  constructor
  · intro h i j
    by_cases hj : colTotal n j = 0
    · rw [eq_zero_of_colTotal_eq_zero h_nn hj i, hj, mul_zero, zero_div]
    · have hcp : 0 < colProp n j := by
        rw [colProp_apply]; exact div_pos ((colTotal_nonneg h_nn j).lt_of_ne' hj) ht
      have hmul := h j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      rw [mul_eq_zero, or_iff_right hcp.ne', Finset.sum_sq_eq_zero_iff] at hmul
      have hi := sub_eq_zero.mp (hmul i (Finset.mem_univ i))
      rw [cellProp_div_colProp_eq ht.ne', rowProp_apply] at hi
      calc n i j = (n i j / colTotal n j) * colTotal n j := by field_simp [hj]
        _ = (rowTotal n i / tableTotal n) * colTotal n j := by rw [hi]
        _ = rowTotal n i * colTotal n j / tableTotal n := by ring
  · intro hind j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [cellProp_div_colProp_eq ht.ne', rowProp_apply, hind i j,
      (by field_simp [hj, ht.ne']; ring :
        rowTotal n i * colTotal n j / tableTotal n / colTotal n j - rowTotal n i / tableTotal n =
          0), sq, mul_zero]

/-- For $A > 0$, $\tau_b = 1$ if and only if $B = 0$. -/
theorem gkTauB_eq_one_iff_gkCondError_eq_zero {n : ι → κ → ℝ} (hA : 0 < gkUncondError n) :
    gkTauB n = 1 ↔ gkCondError n = 0 := by
  rw [gkTauB_apply, div_eq_one_iff_eq hA.ne']; constructor <;> intro h <;> linarith

/-- Under $n_{ij} \ge 0$ and $A > 0$, $\tau_b = 1$ if and only if every column category `j` is
concentrated in at most one row category `i₀`. -/
theorem gkTauB_eq_one_iff {n : ι → κ → ℝ} (h_nn : ∀ i j, 0 ≤ n i j) (hA : 0 < gkUncondError n) :
    gkTauB n = 1 ↔ ∀ j, ∃ i₀, ∀ i ≠ i₀, n i j = 0 := by
  classical
  have ht : 0 < tableTotal n := tableTotal_pos_of_gkUncondError_pos h_nn hA
  have hne : Nonempty ι := by
    by_contra h; have : IsEmpty ι := not_nonempty_iff.mp h
    rw [gkUncondError_apply, Finset.univ_eq_empty, Finset.sum_empty, mul_zero] at hA
    exact lt_irrefl 0 hA
  rw [gkTauB_eq_one_iff_gkCondError_eq_zero hA, gkCondError_apply,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (colTotal_nonneg h_nn j)
      (Finset.sum_nonneg fun i _ ↦ condTerm_nonneg h_nn i j))]
  constructor
  · intro h j
    by_cases hj : colTotal n j = 0
    · obtain ⟨i₀⟩ := hne; exact ⟨i₀, fun i _ ↦ eq_zero_of_colTotal_eq_zero h_nn hj i⟩
    · have hj_pos : 0 < colTotal n j := (colTotal_nonneg h_nn j).lt_of_ne' hj
      have hsum := h j (Finset.mem_univ j)
      rw [mul_eq_zero, or_iff_right hj_pos.ne',
        Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ condTerm_nonneg h_nn i j)] at hsum
      have hq01 : ∀ i, n i j / colTotal n j = 0 ∨ n i j / colTotal n j = 1 := fun i ↦ by
        have hi := hsum i (Finset.mem_univ i)
        rwa [cellProp_div_colProp_eq ht.ne', mul_eq_zero, sub_eq_zero,
          eq_comm (a := (1 : ℝ))] at hi
      have hsum_q : ∑ i, n i j / colTotal n j = 1 := by
        rw [← Finset.sum_div, ← colTotal_apply, div_self hj]
      have hex : ∃ i₀, n i₀ j / colTotal n j = 1 := by
        by_contra hall
        have hz : ∑ i, n i j / colTotal n j = 0 := Finset.sum_eq_zero fun i _ ↦
          (hq01 i).resolve_right fun h1 ↦ hall ⟨i, h1⟩
        linarith
      obtain ⟨i₀, hi₀⟩ := hex; refine ⟨i₀, fun i hi_ne ↦ ?_⟩
      have hrest : ∑ k ∈ Finset.univ.erase i₀, n k j / colTotal n j = 0 := by
        have hsp := Finset.add_sum_erase Finset.univ (fun k ↦ n k j / colTotal n j)
          (Finset.mem_univ i₀)
        linarith
      exact (div_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
        div_nonneg (h_nn k j) hj_pos.le)).mp hrest i
        (Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i⟩))).resolve_right hj
  · intro h j _
    by_cases hj : colTotal n j = 0
    · rw [hj, zero_mul]
    · obtain ⟨i₀, hi₀⟩ := h j
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
      rw [cellProp_div_colProp_eq ht.ne']
      by_cases hi : i = i₀
      · subst hi
        have hcol : n i j = colTotal n j := by
          rw [colTotal_apply]
          exact (Finset.sum_eq_single i (fun k _ hk ↦ hi₀ k hk)
            (fun hm ↦ False.elim (hm (Finset.mem_univ i)))).symm
        rw [hcol, div_self hj, sub_self, mul_zero]
      · rw [hi₀ i hi, zero_div, zero_mul]

/-- Exact excess of the uniform upper bound over `gkUncondError`:
$n_{\cdot\cdot}(1 - 1/|\iota|) - A = n_{\cdot\cdot} \sum_i (p_{i\cdot} - 1/|\iota|)^2$. -/
theorem gkUncondError_sub_uniform_eq [Nonempty ι] {n : ι → κ → ℝ} (ht : 0 < tableTotal n) :
    tableTotal n * (1 - (Fintype.card ι : ℝ)⁻¹) - gkUncondError n =
      tableTotal n * ∑ i, (rowProp n i - (Fintype.card ι : ℝ)⁻¹) ^ 2 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsq : ∑ i : ι, (rowProp n i - (Fintype.card ι : ℝ)⁻¹) ^ 2 =
      (∑ i, rowProp n i ^ 2) - (Fintype.card ι : ℝ)⁻¹ := by
    rw [Finset.sum_congr rfl (fun i _ ↦ (by ring : (rowProp n i - (Fintype.card ι : ℝ)⁻¹) ^ 2 =
      rowProp n i ^ 2 - 2 * (Fintype.card ι : ℝ)⁻¹ * rowProp n i + (Fintype.card ι : ℝ)⁻¹ ^ 2)),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_rowProp_eq_one ht.ne', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard]; ring
  rw [hsq, gkUncondError_eq ht]; ring

/-- For fixed $n_{\cdot\cdot} > 0$, `gkUncondError n` is at most
$n_{\cdot\cdot}(1 - 1/|\iota|)$. -/
theorem gkUncondError_le_uniform [Nonempty ι] {n : ι → κ → ℝ} (ht : 0 < tableTotal n) :
    gkUncondError n ≤ tableTotal n * (1 - (Fintype.card ι : ℝ)⁻¹) := by
  rw [← sub_nonneg, gkUncondError_sub_uniform_eq ht]
  exact mul_nonneg ht.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- For fixed $n_{\cdot\cdot} > 0$, `gkUncondError n` attains $n_{\cdot\cdot}(1 - 1/|\iota|)$
if and only if the row marginal distribution is uniform. -/
theorem gkUncondError_eq_uniform_iff [Nonempty ι] {n : ι → κ → ℝ} (ht : 0 < tableTotal n) :
    gkUncondError n = tableTotal n * (1 - (Fintype.card ι : ℝ)⁻¹) ↔
      ∀ i, rowProp n i = (Fintype.card ι : ℝ)⁻¹ := by
  rw [eq_comm, ← sub_eq_zero, gkUncondError_sub_uniform_eq ht, mul_eq_zero, or_iff_right ht.ne',
    Finset.sum_sq_eq_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, sub_eq_zero]

/-! ### 4. Scale Invariance of $\tau_b$ vs. Linear Scaling of Pearson $\chi^2$ -/

/-- Goodman–Kruskal $\tau_b$ is invariant under scaling all cell counts by $M > 0$. -/
theorem gkTauB_smul (n : ι → κ → ℝ) {M : ℝ} (hM : 0 < M) :
    gkTauB (fun i j ↦ M * n i j) = gkTauB n := by
  have hA : gkUncondError (fun i j ↦ M * n i j) = M * gkUncondError n := by
    rw [gkUncondError_apply, gkUncondError_apply, tableTotal_smul, mul_assoc]
    exact congrArg (M * ·) (congrArg (tableTotal n * ·) (Finset.sum_congr rfl fun i _ ↦ by
      rw [rowProp_apply, rowTotal_smul, tableTotal_smul, mul_div_mul_left _ _ hM.ne',
        rowProp_apply]))
  have hB : gkCondError (fun i j ↦ M * n i j) = M * gkCondError n := by
    rw [gkCondError_apply, gkCondError_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [colTotal_smul, mul_assoc]
    exact congrArg (M * ·) (congrArg (colTotal n j * ·) (Finset.sum_congr rfl fun i _ ↦ by
      rw [cellProp_apply, colProp_apply, colTotal_smul, tableTotal_smul,
        mul_div_mul_left _ _ hM.ne', mul_div_mul_left _ _ hM.ne', cellProp_apply, colProp_apply]))
  rw [gkTauB_apply, hA, hB, ← mul_sub, mul_div_mul_left _ _ hM.ne', gkTauB_apply]

/-- Swapped $\tau_b(X \mid Y)$ is invariant under scaling all cell counts by $M > 0$. -/
theorem gkTauBSwap_smul (n : ι → κ → ℝ) {M : ℝ} (hM : 0 < M) :
    gkTauBSwap (fun i j ↦ M * n i j) = gkTauBSwap n := by
  simp only [gkTauBSwap_apply]; exact gkTauB_smul (fun j i ↦ n i j) hM

/-- Nonnegativity of Pearson's $\chi^2$ statistic under nonnegative cell counts. -/
theorem pearsonChiSq_nonneg {n : ι → κ → ℝ} (h_nn : ∀ i j, 0 ≤ n i j) : 0 ≤ pearsonChiSq n := by
  rw [pearsonChiSq_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _)
    (div_nonneg (mul_nonneg (rowTotal_nonneg h_nn i) (colTotal_nonneg h_nn j))
      (tableTotal_nonneg h_nn))

/-- Under $n_{ij} \ge 0$ and $n_{\cdot\cdot} > 0$, Pearson's $\chi^2$ vanishes if and only if
rows and columns are statistically independent. -/
theorem pearsonChiSq_eq_zero_iff {n : ι → κ → ℝ} (h_nn : ∀ i j, 0 ≤ n i j)
    (ht : 0 < tableTotal n) :
    pearsonChiSq n = 0 ↔ ∀ i j, n i j = rowTotal n i * colTotal n j / tableTotal n := by
  rw [pearsonChiSq_apply]
  have hcell_nn : ∀ i k, 0 ≤ (n i k - rowTotal n i * colTotal n k / tableTotal n) ^ 2 /
      (rowTotal n i * colTotal n k / tableTotal n) := fun i k ↦ div_nonneg (sq_nonneg _)
    (div_nonneg (mul_nonneg (rowTotal_nonneg h_nn i) (colTotal_nonneg h_nn k)) ht.le)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hcell_nn i k)]
  constructor
  · intro h i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hcell_nn i k)).mp
      (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
    by_cases hri : rowTotal n i = 0
    · rw [eq_zero_of_rowTotal_eq_zero h_nn hri j, hri, zero_mul, zero_div]
    · by_cases hcj : colTotal n j = 0
      · rw [eq_zero_of_colTotal_eq_zero h_nn hcj i, hcj, mul_zero, zero_div]
      · have hden := div_ne_zero (mul_ne_zero hri hcj) ht.ne'
        rwa [div_eq_zero_iff, or_iff_left hden, sq_eq_zero_iff, sub_eq_zero] at hi
  · intro hind i _
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hind i j, sub_self, sq, mul_zero, zero_div]

/-- Scaling all cell counts by $M > 0$ multiplies Pearson's $\chi^2$ by $M$, in contrast to the
scale invariance of $\tau_b$. -/
theorem pearsonChiSq_smul (n : ι → κ → ℝ) {M : ℝ} (hM : 0 < M) :
    pearsonChiSq (fun i j ↦ M * n i j) = M * pearsonChiSq n := by
  rw [pearsonChiSq_apply, pearsonChiSq_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [rowTotal_smul, colTotal_smul, tableTotal_smul]
  have hden : (M * rowTotal n i) * (M * colTotal n j) / (M * tableTotal n) =
      M * (rowTotal n i * colTotal n j / tableTotal n) := by
    rw [(by ring : (M * rowTotal n i) * (M * colTotal n j) =
      M * (M * (rowTotal n i * colTotal n j))), mul_div_mul_left _ _ hM.ne', mul_div_assoc']
  rw [hden, (by ring : (M * n i j - M * (rowTotal n i * colTotal n j / tableTotal n)) ^ 2 =
    M ^ 2 * (n i j - rowTotal n i * colTotal n j / tableTotal n) ^ 2)]
  by_cases hd : rowTotal n i * colTotal n j / tableTotal n = 0
  · rw [hd, mul_zero, div_zero, div_zero, mul_zero]
  · field_simp [hM.ne', hd]

end ContingencyTableMain

/-! ### 5. Asymmetry Witness (`tab:notsymmetricGK`) and Independent Uniform Witness -/

/-- Contingency table from Table `\label{tab:notsymmetricGK}` (`arXiv:2501.10815v1`, Appendix A):
Row 0: `[0, 0, 2, 0, 0]`, Row 1: `[0, 2, 0, 2, 0]`, Row 2: `[2, 0, 0, 0, 2]`. -/
def tabNotSymmetricGK (i : Fin 3) (j : Fin 5) : ℝ :=
  if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ (j = 1 ∨ j = 3)) ∨ (i = 2 ∧ (j = 0 ∨ j = 4)) then 2 else 0
/-- Definitional unfolding of `tabNotSymmetricGK`. -/
theorem tabNotSymmetricGK_def :
    tabNotSymmetricGK = fun (i : Fin 3) (j : Fin 5) ↦
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ (j = 1 ∨ j = 3)) ∨ (i = 2 ∧ (j = 0 ∨ j = 4)) then 2
      else 0 := by rfl
/-- Pointwise evaluation of `tabNotSymmetricGK`. -/
@[simp, grind =]
theorem tabNotSymmetricGK_apply (i : Fin 3) (j : Fin 5) :
    tabNotSymmetricGK i j =
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ (j = 1 ∨ j = 3)) ∨ (i = 2 ∧ (j = 0 ∨ j = 4)) then 2
      else 0 := by rfl

/-- All entries of `tabNotSymmetricGK` are nonnegative. -/
theorem tabNotSymmetricGK_nonneg (i : Fin 3) (j : Fin 5) : 0 ≤ tabNotSymmetricGK i j := by
  rw [tabNotSymmetricGK_apply]; split_ifs <;> norm_num

private lemma rowTotal_tabNotSymmetricGK :
    rowTotal tabNotSymmetricGK 0 = 2 ∧
      rowTotal tabNotSymmetricGK 1 = 4 ∧ rowTotal tabNotSymmetricGK 2 = 4 := by
  simp only [rowTotal_apply, Fin.sum_univ_five, tabNotSymmetricGK_apply]; norm_num
private lemma tableTotal_tabNotSymmetricGK : tableTotal tabNotSymmetricGK = 10 := by
  rw [← sum_rowTotal_eq_tableTotal, Fin.sum_univ_three]
  linarith [rowTotal_tabNotSymmetricGK.1, rowTotal_tabNotSymmetricGK.2.1,
    rowTotal_tabNotSymmetricGK.2.2]
private lemma colTotal_tabNotSymmetricGK (j : Fin 5) : colTotal tabNotSymmetricGK j = 2 := by
  simp only [colTotal_apply, Fin.sum_univ_three, tabNotSymmetricGK_apply]
  fin_cases j <;> norm_num

/-- Predicting rows from columns in `tabNotSymmetricGK` gives $\tau_b = 1$. -/
theorem gkTauB_tabNotSymmetricGK : gkTauB tabNotSymmetricGK = 1 := by
  have hA : gkUncondError tabNotSymmetricGK = 32 / 5 := by
    rw [gkUncondError_apply, tableTotal_tabNotSymmetricGK, Fin.sum_univ_three]
    simp only [rowProp_apply, tableTotal_tabNotSymmetricGK, rowTotal_tabNotSymmetricGK.1,
      rowTotal_tabNotSymmetricGK.2.1, rowTotal_tabNotSymmetricGK.2.2]; norm_num
  have hB : gkCondError tabNotSymmetricGK = 0 := by
    rw [gkCondError_apply]
    refine Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_right _ ?_
    rw [Fin.sum_univ_three]
    simp only [cellProp_apply, colProp_apply, tableTotal_tabNotSymmetricGK,
      colTotal_tabNotSymmetricGK, tabNotSymmetricGK_apply]
    fin_cases j <;> norm_num
  rw [gkTauB_apply, hA, hB]; norm_num

/-- Predicting columns from rows in `tabNotSymmetricGK` gives $\tau_b = 1 / 2$. -/
theorem gkTauBSwap_tabNotSymmetricGK : gkTauBSwap tabNotSymmetricGK = 1 / 2 := by
  have hA : gkUncondError (fun j i ↦ tabNotSymmetricGK i j) = 8 := by
    rw [gkUncondError_apply, tableTotal_swap, tableTotal_tabNotSymmetricGK, Fin.sum_univ_five]
    simp only [rowProp_apply, rowTotal_swap, tableTotal_swap, tableTotal_tabNotSymmetricGK,
      colTotal_tabNotSymmetricGK]; norm_num
  have ht_ne : tableTotal (fun j i ↦ tabNotSymmetricGK i j) ≠ 0 := by
    rw [tableTotal_swap, tableTotal_tabNotSymmetricGK]; norm_num
  have hterm : ∀ i : Fin 3,
      colTotal (fun j i ↦ tabNotSymmetricGK i j) i *
        ∑ j, (cellProp (fun j i ↦ tabNotSymmetricGK i j) j i /
          colProp (fun j i ↦ tabNotSymmetricGK i j) i) *
            (1 - cellProp (fun j i ↦ tabNotSymmetricGK i j) j i /
              colProp (fun j i ↦ tabNotSymmetricGK i j) i) =
        rowTotal tabNotSymmetricGK i *
          ∑ j : Fin 5, (tabNotSymmetricGK i j / rowTotal tabNotSymmetricGK i) *
            (1 - tabNotSymmetricGK i j / rowTotal tabNotSymmetricGK i) := fun i ↦ by
    rw [colTotal_swap]
    exact congrArg (rowTotal tabNotSymmetricGK i * ·) (Finset.sum_congr rfl fun j _ ↦ by
      rw [cellProp_div_colProp_eq ht_ne, colTotal_swap])
  have hB : gkCondError (fun j i ↦ tabNotSymmetricGK i j) = 4 := by
    rw [gkCondError_apply, Finset.sum_congr rfl fun i _ ↦ hterm i, Fin.sum_univ_three,
      rowTotal_tabNotSymmetricGK.1, rowTotal_tabNotSymmetricGK.2.1,
      rowTotal_tabNotSymmetricGK.2.2]
    simp only [Fin.sum_univ_five, tabNotSymmetricGK_apply]; norm_num
  rw [gkTauBSwap_apply, gkTauB_apply, hA, hB]; norm_num

/-- Scaling `tabNotSymmetricGK` by `2` leaves $\tau_b = 1$ unchanged while doubling $\chi^2$ from
`20` to `40`. -/
theorem gkTauB_and_pearsonChiSq_two_mul_tabNotSymmetricGK :
    pearsonChiSq tabNotSymmetricGK = 20 ∧
      gkTauB (fun i j ↦ 2 * tabNotSymmetricGK i j) = 1 ∧
      pearsonChiSq (fun i j ↦ 2 * tabNotSymmetricGK i j) = 40 := by
  have hchi : pearsonChiSq tabNotSymmetricGK = 20 := by
    rw [pearsonChiSq_apply, Fin.sum_univ_three]
    simp only [Fin.sum_univ_five, tableTotal_tabNotSymmetricGK, colTotal_tabNotSymmetricGK,
      rowTotal_tabNotSymmetricGK.1, rowTotal_tabNotSymmetricGK.2.1,
      rowTotal_tabNotSymmetricGK.2.2, tabNotSymmetricGK_apply]; norm_num
  exact ⟨hchi, by rw [gkTauB_smul tabNotSymmetricGK (by norm_num), gkTauB_tabNotSymmetricGK],
    by rw [pearsonChiSq_smul tabNotSymmetricGK (by norm_num), hchi]; norm_num⟩

/-- Independent uniform $2 \times 2$ table witnessing `gkUncondError = 2 > 0`, attainment of the
uniform maximum, and $\tau_b = 0$ with $\chi^2 = 0$. -/
theorem uniformTwoByTwo_witness :
    let u : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    (∀ i j, 0 ≤ u i j) ∧ 0 < gkUncondError u ∧
      gkUncondError u = tableTotal u * (1 - (Fintype.card (Fin 2) : ℝ)⁻¹) ∧
      gkTauB u = 0 ∧ pearsonChiSq u = 0 := by
  intro u
  have h_nn : ∀ i j, 0 ≤ u i j := fun _ _ ↦ by norm_num
  have ht : tableTotal u = 4 := by simp only [u, tableTotal_apply, Fin.sum_univ_two]; norm_num
  have hr : ∀ i, rowTotal u i = 2 := fun _ ↦ by
    simp only [u, rowTotal_apply, Fin.sum_univ_two]; norm_num
  have hA : gkUncondError u = 2 := by
    simp only [gkUncondError_apply, rowProp_apply, ht, hr, Fin.sum_univ_two]; norm_num
  have htau : gkTauB u = 0 := by
    rw [gkTauB_eq_zero_iff h_nn (by linarith)]
    intro i j; have hc : colTotal u j = 2 := by
      simp only [u, colTotal_apply, Fin.sum_univ_two]; norm_num
    rw [ht, hr i, hc]; norm_num [u]
  exact ⟨h_nn, by linarith, by rw [hA, ht]; norm_num, htau,
    (pearsonChiSq_eq_zero_iff h_nn (by rw [ht]; norm_num)).mpr
      ((gkTauB_eq_zero_iff h_nn (by linarith)).mp htau)⟩

end Papers.arxiv_2501_10815
