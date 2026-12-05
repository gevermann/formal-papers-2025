module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeck Lim, Akshat Mudgal, Cosmin Pohoata,
   Xuancheng Shao, "On exponential Freiman dimension", arXiv:2512.14403,
   https://arxiv.org/abs/2512.14403. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14403.Defs

import Papers.arxiv_2512_14403.Parallelepiped
import Papers.arxiv_2512_14403.Preliminary
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Base Cases and Small Dimensions ($1 \le d \le 5$) for Theorem 1.2

This module proves Theorem 1.2 of *On exponential Freiman dimension*
(`arXiv:2512.14403`) in the boundary cases $k = 0$ and $k = d - 1$ for all $d \ge 1$, as well as
for all $0 \le k < d \le 5$.

## Main declarations

* `Papers.arxiv_2512_14403.mainIneq_k_zero`: the boundary case $k = 0$ for all $d \ge 1$.
* `Papers.arxiv_2512_14403.mainIneq_k_pred`: the boundary case $k = d - 1$ for all $d \ge 1$.
* `Papers.arxiv_2512_14403.mainIneq_d_three`,
  `Papers.arxiv_2512_14403.mainIneq_d_four`,
  `Papers.arxiv_2512_14403.mainIneq_d_five`,
  `Papers.arxiv_2512_14403.mainIneq_of_le_five`: Theorem 1.2 for $1 \le d \le 5$.

## Source correspondence

From `A+A_cubes_arxiv.tex`, Section 3:
* Line 493: $k = 0$ case (`mainIneq_k_zero`).
* Equation `\eqref{eq:k=d-1}` (lines 530--533): $k = d - 1$ case (`mainIneq_k_pred`).
* Subsections 3.1--3.3 (`\label{cased3}`, lines 586--609): $d = 3, 4, 5$ cases
  (`mainIneq_d_three`, `mainIneq_d_four`, `mainIneq_d_five`, `mainIneq_of_le_five`).

## Source notes

None (in Subsection 3.3 for $d = 5, k = 3$, the source writes $24 X_3$ instead of
$D_3 X_3 = 25 X_3$; the true coefficient $25 \ge 24 > 81/8$ makes the inequality stronger).
-/

public section

namespace Papers.arxiv_2512_14403

private theorem mainIneq_of_avgIneq {d k : ℕ} (hkd : k < d)
    (hcoeff : expFreimanConst d ≤ 2 * ((3 : ℝ) / 2) ^ k + (2 : ℝ) ^ (d - k) - 2)
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y) :
    expFreimanConst d * ∑ u : Fin k → Fin 2, (x u) ^ (d - k) ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (d - k) := by
  have hsum_nonneg : 0 ≤ ∑ u : Fin k → Fin 2, (x u) ^ (d - k) :=
    Finset.sum_nonneg fun u _ ↦ pow_nonneg (h.x_nonneg u) _
  exact (mul_le_mul_of_nonneg_right hcoeff hsum_nonneg).trans (avgIneq hkd h)

private theorem mainIneq_of_strongIneq {d k : ℕ} (hkd : k < d)
    (hcoeff : ∀ s ∈ Finset.range (k + 1), expFreimanConst d ≤ strongCoeff d k s)
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y) :
    expFreimanConst d * ∑ u : Fin k → Fin 2, (x u) ^ (d - k) ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (d - k) := by
  rw [← sum_sliceSum_eq k (d - k) x, Finset.mul_sum]
  refine (Finset.sum_le_sum fun s hs ↦ ?_).trans (strongIneq hkd h)
  exact mul_le_mul_of_nonneg_right (hcoeff s hs) (sliceSum_nonneg h.x_nonneg s)

/-- Base case $k = 0$ of Theorem 1.2 for all $d \ge 1$. -/
theorem mainIneq_k_zero {d : ℕ} (hd : 1 ≤ d)
    {x : (Fin 0 → Fin 2) → ℝ} {y : (Fin 0 → Fin 3) → ℝ} (h : ValidCubeSeq 0 x y) :
    expFreimanConst d * ∑ u : Fin 0 → Fin 2, (x u) ^ d ≤
      ∑ w : Fin 0 → Fin 3, (y w) ^ d := by
  rw [Fintype.sum_eq_single (0 : Fin 0 → Fin 2) fun u hu ↦ False.elim (hu (Subsingleton.elim u 0)),
    Fintype.sum_eq_single (0 : Fin 0 → Fin 3) fun w hw ↦ False.elim (hw (Subsingleton.elim w 0))]
  have hgrid : toGrid (0 : Fin 0 → Fin 2) + toGrid (0 : Fin 0 → Fin 2) = 0 :=
    Subsingleton.elim _ _
  have hxy : 2 * x 0 ≤ y 0 := by
    have hsum := h.sum_le 0 0
    rw [hgrid] at hsum
    linarith
  have hpow : (2 : ℝ) ^ d * (x 0) ^ d ≤ (y 0) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (h.x_nonneg 0)) hxy d
  have hCd : expFreimanConst d * (x 0) ^ d ≤ (2 : ℝ) ^ d * (x 0) ^ d :=
    mul_le_mul_of_nonneg_right (expFreimanConst_le_two_pow hd) (pow_nonneg (h.x_nonneg 0) d)
  exact hCd.trans hpow

/-- Boundary case $k = d - 1$ of Theorem 1.2 for all $d \ge 1$. -/
theorem mainIneq_k_pred {d : ℕ} (hd : 1 ≤ d)
    {x : (Fin (d - 1) → Fin 2) → ℝ} {y : (Fin (d - 1) → Fin 3) → ℝ}
    (h : ValidCubeSeq (d - 1) x y) :
    expFreimanConst d * ∑ u : Fin (d - 1) → Fin 2, (x u) ^ (d - (d - 1)) ≤
      ∑ w : Fin (d - 1) → Fin 3, (y w) ^ (d - (d - 1)) := by
  refine mainIneq_of_avgIneq (by omega) ?_ h
  rw [show d - (d - 1) = 1 by omega, pow_one]
  linarith [expFreimanConst_le_two_mul_three_halves hd]

/-- Theorem 1.2 for $d = 3$ and $0 \le k < 3$. -/
theorem mainIneq_d_three {k : ℕ} (hk : k < 3)
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y) :
    expFreimanConst 3 * ∑ u : Fin k → Fin 2, (x u) ^ (3 - k) ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (3 - k) := by
  interval_cases k
  · exact mainIneq_k_zero (by omega) h
  · refine mainIneq_of_avgIneq (by omega) ?_ h
    rw [expFreimanConst_three]
    norm_num
  · exact mainIneq_k_pred (d := 3) (by omega) h

/-- Theorem 1.2 for $d = 4$ and $0 \le k < 4$. -/
theorem mainIneq_d_four {k : ℕ} (hk : k < 4)
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y) :
    expFreimanConst 4 * ∑ u : Fin k → Fin 2, (x u) ^ (4 - k) ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (4 - k) := by
  interval_cases k
  · exact mainIneq_k_zero (by omega) h
  · refine mainIneq_of_avgIneq (by omega) ?_ h
    rw [expFreimanConst_four]
    norm_num
  · refine mainIneq_of_strongIneq (by omega) (fun s hs ↦ ?_) h
    rw [Finset.mem_range] at hs
    rw [expFreimanConst_four, strongCoeff_def]
    interval_cases s <;> norm_num
  · exact mainIneq_k_pred (d := 4) (by omega) h

/-- Theorem 1.2 for $d = 5$ and $0 \le k < 5$. -/
theorem mainIneq_d_five {k : ℕ} (hk : k < 5)
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y) :
    expFreimanConst 5 * ∑ u : Fin k → Fin 2, (x u) ^ (5 - k) ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (5 - k) := by
  interval_cases k
  · exact mainIneq_k_zero (by omega) h
  · refine mainIneq_of_avgIneq (by omega) ?_ h
    rw [expFreimanConst_five]
    norm_num
  · refine mainIneq_of_strongIneq (by omega) (fun s hs ↦ ?_) h
    rw [Finset.mem_range] at hs
    rw [expFreimanConst_five, strongCoeff_def]
    interval_cases s <;> norm_num
  · have hsi := strongIneq (d := 5) (k := 3) (by omega) h
    have hred := redistribution_mul (r := 2) h 0
    have hsum := sum_sliceSum_eq 3 2 x
    have hx0 : 0 ≤ sliceSum 3 2 x 0 := sliceSum_nonneg h.x_nonneg 0
    have hx2 : 0 ≤ sliceSum 3 2 x 2 := sliceSum_nonneg h.x_nonneg 2
    have hx3 : 0 ≤ sliceSum 3 2 x 3 := sliceSum_nonneg h.x_nonneg 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsi hsum
    norm_num [strongCoeff_def] at hsi
    norm_num at hred
    rw [expFreimanConst_five, ← hsum]
    linarith
  · exact mainIneq_k_pred (d := 5) (by omega) h

/-- Theorem 1.2 for all small dimensions $1 \le d \le 5$ and
$0 \le k < d$. -/
theorem mainIneq_of_le_five {d k : ℕ} (hd1 : 1 ≤ d) (hd5 : d ≤ 5) (hkd : k < d)
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y) :
    expFreimanConst d * ∑ u : Fin k → Fin 2, (x u) ^ (d - k) ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (d - k) := by
  interval_cases d
  · obtain rfl : k = 0 := by omega
    exact mainIneq_k_zero (by omega) h
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact mainIneq_k_zero (by omega) h
    · exact mainIneq_k_pred (d := 2) (by omega) h
  · exact mainIneq_d_three hkd h
  · exact mainIneq_d_four hkd h
  · exact mainIneq_d_five hkd h

end Papers.arxiv_2512_14403
