/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Blanco, Miguel A. Pozo, Justo
   Puerto, Alberto Torrejon, "Linear, nested, and quadratic ordered measures: Computation and
   incorporation into optimization problems", arXiv:2503.18097,
   https://arxiv.org/abs/2503.18097. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2503_18097.Defs
public import Papers.arxiv_2503_18097.OrderAssignment

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quadratic Ordered Measures, Variance Examples, McCormick Linearization, and Convexity

Formalization of Section 4 of `arXiv:2503.18097`: matrix representations of squared-deviation,
sample variance, trimmed variance, and winsorized variance as `qMeasure`; the quadratic integer
programming formulation `q0Obj` (`\label{cons:Q_0}`) over `IsOrderAssignment`; the McCormick
envelope linearization (`IsMcCormickProduct`, `IsQLinearizedFeasible`, `qLinearizedObj`,
`\label{form:Q_linearized}`); the combined linear-quadratic formulations (`combinedQObj`,
`combinedQLinearizedObj`, `\label{eq:opt_pb2}`); Weyl-chamber convexity for positive semidefinite
matrices (`convexOn_qMeasure_monotone`); and non-vacuity witnesses on `Fin 3` and `Fin 6`.

## Main declarations

- **Classical quadratic ordered measures (Examples 2–5 & Table 2)**: `sqDevMatrix`,
  `sum_sub_lMeasure_sq_eq_qMeasure`, `meanSqDevMatrix`, `meanSqDev_eq_qMeasure`,
  `varianceMatrix`, `varianceMatrix_eq_meanSqDevMatrix`, `variance_eq_qMeasure`,
  `trimmedVarianceMatrix`, `trimmedVariance_eq_qMeasure`, `winsorizedMean`,
  `winsorizedVarianceMatrix`, `winsorizedVariance_eq_qMeasure`.
- **Quadratic integer formulation (`\label{cons:Q_0}`)**: `q0Obj`, `q0Obj_eq_sum_col`,
  `q0Obj_comp_perm`, `q0Obj_eq_qMeasure_of_isOrderAssignment`, `isLeast_q0Obj`.
- **McCormick linearization (`\label{form:Q_linearized}`)**: `IsMcCormickProduct`,
  `mccormickProduct_eq_mul`, `IsQLinearizedFeasible`, `qLinearizedObj`,
  `qLinearizedObj_eq_qMeasure_of_isQLinearizedFeasible`, `exists_isQLinearizedFeasible`,
  `isLeast_qLinearizedObj`.
- **Combined linear–quadratic (`\label{eq:opt_pb2}`)**: `combinedQObj`,
  `combinedQObj_eq_combinedQMeasure_of_isOrderAssignment`, `isLeast_combinedQObj`,
  `combinedQLinearizedObj`, `combinedQLinearizedObj_eq_combinedQMeasure_of_isQLinearizedFeasible`,
  `isLeast_combinedQLinearizedObj`.
- **Matrix symmetrization & Weyl-chamber convexity**: `qMeasure_transpose`, `qMeasure_symmetrize`,
  `convexOn_qMeasure_monotone`, `strictConvexOn_qMeasure_monotone`, `convexOn_qMeasure_perm`,
  `not_convexOn_qMeasure_univ_fin2`.
- **Non-vacuity benchmarks**: `isQLinearizedFeasible_fin3_benchmark`,
  `winsorizedVariance_fin6_benchmark`.

## Source correspondence

Formalized from Victor Blanco, Miguel A. Pozo, Justo Puerto, Alberto Torrejon,
*Linear, nested, and quadratic ordered measures: Computation and incorporation into optimization
problems* (`arXiv:2503.18097`), Section 4, inside `namespace Papers.«arxiv-2503.18097»`:
- Line 754: `qMeasure_transpose`, `qMeasure_symmetrize`, `convexOn_qMeasure_monotone`,
  `strictConvexOn_qMeasure_monotone`, `convexOn_qMeasure_perm`, `not_convexOn_qMeasure_univ_fin2`.
- Examples 2–5 (`\label{ex:2}`, `\label{eq:trim-variance}`, `\label{eq:win-variance}`) &
  `\label{table:dispersion_lambdas}`: `sqDevMatrix`, `sum_sub_lMeasure_sq_eq_qMeasure`,
  `meanSqDevMatrix`, `meanSqDev_eq_qMeasure`, `varianceMatrix`, `varianceMatrix_eq_meanSqDevMatrix`,
  `variance_eq_qMeasure`, `trimmedVarianceMatrix`, `trimmedVariance_eq_qMeasure`, `winsorizedMean`,
  `winsorizedVarianceMatrix`, `winsorizedVariance_eq_qMeasure`.
- Formulations `\label{cons:Q_0}`, `\label{form:Q_linearized}`, `\label{eq:opt_pb2}`:
  `q0Obj`, `q0Obj_eq_qMeasure_of_isOrderAssignment`, `isLeast_q0Obj`, `IsMcCormickProduct`,
  `mccormickProduct_eq_mul`, `IsQLinearizedFeasible`, `qLinearizedObj`,
  `qLinearizedObj_eq_qMeasure_of_isQLinearizedFeasible`, `exists_isQLinearizedFeasible`,
  `isLeast_qLinearizedObj`, `combinedQObj`,
  `combinedQObj_eq_combinedQMeasure_of_isOrderAssignment`, `isLeast_combinedQObj`,
  `combinedQLinearizedObj`, `isLeast_combinedQLinearizedObj`.
-/

@[expose] public section

namespace Papers.arxiv_2503_18097

/-! ### 1. Matrix Representations of Classical Quadratic Measures (Examples 2–5) -/

section Examples

private lemma card_filter_ico_eq {n r s : ℕ} (hrs : r + s < n) :
    ((Finset.univ.filter fun i : Fin n ↦ r ≤ i.val ∧ i.val < n - s).card : ℝ) =
      (n : ℝ) - r - s := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ r ≤ i.val ∧ i.val < n - s
  have himg : S.image Fin.val = Finset.Ico r (n - s) := by
    ext k
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨fun ⟨_, hi, hki⟩ ↦ hki ▸ hi, fun hk ↦ ⟨⟨k, by omega⟩, hk, rfl⟩⟩
  have hcard : S.card = n - r - s := by
    rw [← Finset.card_image_of_injective S Fin.val_injective, himg, Nat.card_Ico]; omega
  rw [hcard, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]

private lemma sum_ite_eq_diag_mul {n : ℕ} (a : Fin n → ℝ) (b : Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (if i = j then a i else 0) * b i j = ∑ i : Fin n, a i * b i i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl fun j _ ↦ show (if i = j then a i else 0) * b i j =
    if i = j then a i * b i j else 0 from by split_ifs <;> ring, Finset.sum_ite_eq]
  simp

private lemma weighted_sq_dev_eq_qForm {n : ℕ} (c y : Fin n → ℝ) {m : ℝ}
    (hsum : ∑ i : Fin n, c i = m) (hm : m ≠ 0) :
    ∑ i : Fin n, c i * (y i - (∑ j : Fin n, c j * y j) / m) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        ((if i = j then c i else 0) - c i * c j / m) * (y i * y j) := by
  let S : ℝ := ∑ j : Fin n, c j * y j
  let W : ℝ := S / m
  have hlhs : ∑ i : Fin n, c i * (y i - W) ^ 2 = (∑ i : Fin n, c i * (y i * y i)) - S * S / m := by
    simp_rw [show ∀ i : Fin n, c i * (y i - W) ^ 2 = c i * (y i * y i) - 2 * W * (c i * y i) +
      W ^ 2 * c i from fun i ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    change (∑ i : Fin n, c i * (y i * y i)) - 2 * W * S + W ^ 2 * (∑ i : Fin n, c i) = _
    rw [hsum]; dsimp [W]; field_simp [hm]; ring
  have hoff : ∑ i : Fin n, ∑ j : Fin n, (c i * c j / m) * (y i * y j) = S * S / m := by
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      show (c i * c j / m) * (y i * y j) = (c i * y i) * (c j * y j) / m by ring]
    simp_rw [← Finset.sum_div, ← Finset.sum_mul_sum]; rfl
  rw [hlhs]; simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [sum_ite_eq_diag_mul c (fun i j ↦ y i * y j), hoff]

/-- Matrix for squared deviation from an `L`-measure (`\label{ex:2}`):
`m_{ii} = 1 + n * lam i ^ 2 - 2 * lam i` on the diagonal and
`m_{ij} = n * lam i * lam j - 2 * lam j` off the diagonal. -/
noncomputable def sqDevMatrix {n : ℕ} (lam : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 + (n : ℝ) * (lam i) ^ 2 - 2 * lam i
    else (n : ℝ) * lam i * lam j - 2 * lam j

theorem sqDevMatrix_def {n : ℕ} (lam : Fin n → ℝ) :
    sqDevMatrix lam = Matrix.of fun i j ↦
      if i = j then 1 + (n : ℝ) * (lam i) ^ 2 - 2 * lam i
      else (n : ℝ) * lam i * lam j - 2 * lam j := rfl

@[simp, grind =]
theorem sqDevMatrix_apply {n : ℕ} (lam : Fin n → ℝ) (i j : Fin n) :
    sqDevMatrix lam i j =
      if i = j then 1 + (n : ℝ) * (lam i) ^ 2 - 2 * lam i
      else (n : ℝ) * lam i * lam j - 2 * lam j := rfl

/-- Example 2 (`\label{ex:2}`): sum of squared deviations from `lMeasure x lam` equals
`qMeasure x (sqDevMatrix lam)`. -/
theorem sum_sub_lMeasure_sq_eq_qMeasure {n : ℕ} (x lam : Fin n → ℝ) :
    ∑ i : Fin n, (x i - lMeasure x lam) ^ 2 = qMeasure x (sqDevMatrix lam) := by
  let y : Fin n → ℝ := fun i ↦ TauCeti.orderStatistic i x
  let L : ℝ := ∑ j : Fin n, lam j * y j
  have hsort : ∑ i : Fin n, (x i - lMeasure x lam) ^ 2 = ∑ i : Fin n, (y i - L) ^ 2 := by
    rw [show lMeasure x lam = L by rw [lMeasure_def]]
    refine ((Tuple.sort x).sum_comp Finset.univ (fun i ↦ (x i - L) ^ 2) (by simp)).symm.trans ?_
    exact Finset.sum_congr rfl fun i _ ↦ by simp [y, TauCeti.orderStatistic_def]
  have hdiag : ∑ i : Fin n, y i * y i =
      ∑ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * (y i * y j) := by
    simpa only [one_mul] using (sum_ite_eq_diag_mul (fun _ ↦ (1 : ℝ)) (fun i j ↦ y i * y j)).symm
  have hcross : ∑ i : Fin n, 2 * L * y i =
      ∑ i : Fin n, ∑ j : Fin n, (2 * lam j) * (y i * y j) := Finset.sum_congr rfl fun i _ ↦ by
    dsimp [L]; rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hconst : ∑ _i : Fin n, L * L =
      ∑ i : Fin n, ∑ j : Fin n, ((n : ℝ) * lam i * lam j) * (y i * y j) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [L]; rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsort]
  simp_rw [show ∀ i : Fin n, (y i - L) ^ 2 = y i * y i - 2 * L * y i + L * L from fun i ↦ by ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hdiag, hcross, hconst, qMeasure_def]
  simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [sqDevMatrix_apply, hij, y] <;> ring

/-- Variance matrix (Example 3): `(1 / n) * (1 - 1 / n)` on the diagonal and `-(1 / n ^ 2)`
off the diagonal. -/
noncomputable def varianceMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) else -(1 / (n : ℝ) ^ 2)

theorem varianceMatrix_def (n : ℕ) :
    varianceMatrix n = Matrix.of fun i j ↦
      if i = j then (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) else -(1 / (n : ℝ) ^ 2) := rfl

@[simp, grind =]
theorem varianceMatrix_apply (n : ℕ) (i j : Fin n) :
    varianceMatrix n i j =
      if i = j then (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) else -(1 / (n : ℝ) ^ 2) := rfl

/-- Example 3: the sample variance equals `qMeasure x (varianceMatrix n)` for `n ≠ 0`. -/
theorem variance_eq_qMeasure {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    (∑ i : Fin n, (x i - (∑ j : Fin n, x j) / n) ^ 2) / n = qMeasure x (varianceMatrix n) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmean : (∑ j : Fin n, x j) / n = lMeasure x (meanWeights n) := (lMeasure_meanWeights x).symm
  have hmat : varianceMatrix n = (1 / (n : ℝ)) • sqDevMatrix (meanWeights n) := by
    ext i j
    simp only [varianceMatrix_apply, Matrix.smul_apply, smul_eq_mul, sqDevMatrix_apply,
      meanWeights_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; field_simp [hn]; ring
    · simp only [hij, ↓reduceIte]; field_simp [hn]; ring
  rw [hmean, div_eq_mul_one_div, mul_comm, sum_sub_lMeasure_sq_eq_qMeasure, ← qMeasure_smul, ← hmat]

/-- Normalized mean squared-deviation matrix `(1 / n) • sqDevMatrix lam`, representing
`(∑ i, (x i - lMeasure x lam) ^ 2) / n` as `qMeasure x (meanSqDevMatrix lam)`
(`\label{table:dispersion_lambdas}`). -/
noncomputable def meanSqDevMatrix {n : ℕ} (lam : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / (n : ℝ)) • sqDevMatrix lam

theorem meanSqDevMatrix_def {n : ℕ} (lam : Fin n → ℝ) :
    meanSqDevMatrix lam = (1 / (n : ℝ)) • sqDevMatrix lam := rfl

@[simp, grind =]
theorem meanSqDevMatrix_apply {n : ℕ} (lam : Fin n → ℝ) (i j : Fin n) :
    meanSqDevMatrix lam i j = (1 / (n : ℝ)) * sqDevMatrix lam i j := rfl

/-- The mean squared deviation `(∑ i, (x i - lMeasure x lam) ^ 2) / n` equals
`qMeasure x (meanSqDevMatrix lam)` for every `n : ℕ`. -/
theorem meanSqDev_eq_qMeasure {n : ℕ} (x lam : Fin n → ℝ) :
    (∑ i : Fin n, (x i - lMeasure x lam) ^ 2) / n = qMeasure x (meanSqDevMatrix lam) := by
  rw [meanSqDevMatrix_def, qMeasure_smul, ← sum_sub_lMeasure_sq_eq_qMeasure, div_eq_mul_one_div,
    mul_comm]

/-- For `n ≠ 0`, `varianceMatrix n` equals `meanSqDevMatrix (meanWeights n)`. -/
theorem varianceMatrix_eq_meanSqDevMatrix {n : ℕ} [NeZero n] :
    varianceMatrix n = meanSqDevMatrix (meanWeights n) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [meanSqDevMatrix_def]
  ext i j
  simp only [varianceMatrix_apply, Matrix.smul_apply, smul_eq_mul, sqDevMatrix_apply,
    meanWeights_apply]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]; field_simp [hn]; ring
  · simp only [hij, ↓reduceIte]; field_simp [hn]; ring

/-- Matrix for the `(r, s)`-trimmed variance (Example 4): `1 - 1 / (n - r - s)` on the diagonal
and `-(1 / (n - r - s))` off the diagonal over indices `r ≤ i, j < n - s`, and `0` elsewhere. -/
noncomputable def trimmedVarianceMatrix (n r s : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if r ≤ i.val ∧ i.val < n - s ∧ r ≤ j.val ∧ j.val < n - s then
      if i = j then 1 - 1 / ((n : ℝ) - r - s) else -(1 / ((n : ℝ) - r - s))
    else 0

theorem trimmedVarianceMatrix_def (n r s : ℕ) :
    trimmedVarianceMatrix n r s = Matrix.of fun i j ↦
      if r ≤ i.val ∧ i.val < n - s ∧ r ≤ j.val ∧ j.val < n - s then
        if i = j then 1 - 1 / ((n : ℝ) - r - s) else -(1 / ((n : ℝ) - r - s))
      else 0 := rfl

@[simp, grind =]
theorem trimmedVarianceMatrix_apply (n r s : ℕ) (i j : Fin n) :
    trimmedVarianceMatrix n r s i j =
      if r ≤ i.val ∧ i.val < n - s ∧ r ≤ j.val ∧ j.val < n - s then
        if i = j then 1 - 1 / ((n : ℝ) - r - s) else -(1 / ((n : ℝ) - r - s))
      else 0 := rfl

/-- Example 4 (`\label{eq:trim-variance}`): for `r + s < n`, the `(r, s)`-trimmed variance sum
equals `qMeasure x (trimmedVarianceMatrix n r s)`. -/
theorem trimmedVariance_eq_qMeasure {n r s : ℕ} (hrs : r + s < n) (x : Fin n → ℝ) :
    ∑ i : Fin n with r ≤ i.val ∧ i.val < n - s,
      (TauCeti.orderStatistic i x -
        (∑ j : Fin n with r ≤ j.val ∧ j.val < n - s, TauCeti.orderStatistic j x) /
          ((n : ℝ) - r - s)) ^ 2 =
      qMeasure x (trimmedVarianceMatrix n r s) := by
  let c : Fin n → ℝ := fun i ↦ if r ≤ i.val ∧ i.val < n - s then 1 else 0
  let y : Fin n → ℝ := fun i ↦ TauCeti.orderStatistic i x
  let m : ℝ := (n : ℝ) - r - s
  have hm_pos : 0 < m := by
    have hlt : (r : ℝ) + s < n := by exact_mod_cast hrs
    dsimp [m]; linarith
  have hsum_c : ∑ i : Fin n, c i = m := by
    simpa only [c, Finset.sum_boole] using card_filter_ico_eq hrs
  have hc_mul : ∀ f : Fin n → ℝ, ∑ i : Fin n, c i * f i =
      ∑ i : Fin n with r ≤ i.val ∧ i.val < n - s, f i := fun f ↦ by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [c]; split_ifs <;> ring
  rw [← hc_mul y, ← hc_mul (fun i ↦ (y i - (∑ j : Fin n, c j * y j) / m) ^ 2)]
  rw [weighted_sq_dev_eq_qForm c y hsum_c hm_pos.ne', qMeasure_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoeff : ((if i = j then c i else 0) - c i * c j / m) = trimmedVarianceMatrix n r s i j := by
    rw [trimmedVarianceMatrix_apply]
    dsimp [c, m]
    by_cases hi : r ≤ i.val ∧ i.val < n - s <;> by_cases hj : r ≤ j.val ∧ j.val < n - s <;>
      by_cases hij : i = j <;> simp [hi, hj, hij]
  rw [hcoeff]

/-- The `(r, s)`-winsorized mean `lMeasure x (winsorizedMeanWeights n r s)`. -/
noncomputable def winsorizedMean (n r s : ℕ) (x : Fin n → ℝ) : ℝ :=
  lMeasure x (winsorizedMeanWeights n r s)

theorem winsorizedMean_def (n r s : ℕ) (x : Fin n → ℝ) :
    winsorizedMean n r s x = lMeasure x (winsorizedMeanWeights n r s) := rfl

/-- Matrix for the `(r, s)`-winsorized variance (Example 5), using `0`-indexed boundary
position `n - s - 1` (equivalently `j.val + 1 + s = n`, repairing the `j = n - 1` typo in the
source). -/
noncomputable def winsorizedVarianceMatrix (n r s : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.val = r ∧ j.val = r then 1 + (r : ℝ) - ((r : ℝ) + 1) ^ 2 / n
    else if i.val + 1 + s = n ∧ j.val + 1 + s = n then 1 + (s : ℝ) - ((s : ℝ) + 1) ^ 2 / n
    else if r < i.val ∧ i.val + 1 + s < n ∧ i = j then 1 - 1 / (n : ℝ)
    else if (i.val = r ∧ j.val + 1 + s = n) ∨ (j.val = r ∧ i.val + 1 + s = n) then
      -((r : ℝ) * s + r + s + 1) / n
    else if (i.val = r ∧ r < j.val ∧ j.val + 1 + s < n) ∨
        (j.val = r ∧ r < i.val ∧ i.val + 1 + s < n) then -((r : ℝ) + 1) / n
    else if (i.val + 1 + s = n ∧ r < j.val ∧ j.val + 1 + s < n) ∨
        (j.val + 1 + s = n ∧ r < i.val ∧ i.val + 1 + s < n) then -((s : ℝ) + 1) / n
    else if r < i.val ∧ i.val + 1 + s < n ∧ r < j.val ∧ j.val + 1 + s < n ∧ i ≠ j then
      -(1 / (n : ℝ))
    else 0

theorem winsorizedVarianceMatrix_def (n r s : ℕ) :
    winsorizedVarianceMatrix n r s = Matrix.of fun i j ↦
      if i.val = r ∧ j.val = r then 1 + (r : ℝ) - ((r : ℝ) + 1) ^ 2 / n
      else if i.val + 1 + s = n ∧ j.val + 1 + s = n then 1 + (s : ℝ) - ((s : ℝ) + 1) ^ 2 / n
      else if r < i.val ∧ i.val + 1 + s < n ∧ i = j then 1 - 1 / (n : ℝ)
      else if (i.val = r ∧ j.val + 1 + s = n) ∨ (j.val = r ∧ i.val + 1 + s = n) then
        -((r : ℝ) * s + r + s + 1) / n
      else if (i.val = r ∧ r < j.val ∧ j.val + 1 + s < n) ∨
          (j.val = r ∧ r < i.val ∧ i.val + 1 + s < n) then -((r : ℝ) + 1) / n
      else if (i.val + 1 + s = n ∧ r < j.val ∧ j.val + 1 + s < n) ∨
          (j.val + 1 + s = n ∧ r < i.val ∧ i.val + 1 + s < n) then -((s : ℝ) + 1) / n
      else if r < i.val ∧ i.val + 1 + s < n ∧ r < j.val ∧ j.val + 1 + s < n ∧ i ≠ j then
        -(1 / (n : ℝ))
      else 0 := rfl

@[simp, grind =]
theorem winsorizedVarianceMatrix_apply (n r s : ℕ) (i j : Fin n) :
    winsorizedVarianceMatrix n r s i j =
      if i.val = r ∧ j.val = r then 1 + (r : ℝ) - ((r : ℝ) + 1) ^ 2 / n
      else if i.val + 1 + s = n ∧ j.val + 1 + s = n then 1 + (s : ℝ) - ((s : ℝ) + 1) ^ 2 / n
      else if r < i.val ∧ i.val + 1 + s < n ∧ i = j then 1 - 1 / (n : ℝ)
      else if (i.val = r ∧ j.val + 1 + s = n) ∨ (j.val = r ∧ i.val + 1 + s = n) then
        -((r : ℝ) * s + r + s + 1) / n
      else if (i.val = r ∧ r < j.val ∧ j.val + 1 + s < n) ∨
          (j.val = r ∧ r < i.val ∧ i.val + 1 + s < n) then -((r : ℝ) + 1) / n
      else if (i.val + 1 + s = n ∧ r < j.val ∧ j.val + 1 + s < n) ∨
          (j.val + 1 + s = n ∧ r < i.val ∧ i.val + 1 + s < n) then -((s : ℝ) + 1) / n
      else if r < i.val ∧ i.val + 1 + s < n ∧ r < j.val ∧ j.val + 1 + s < n ∧ i ≠ j then
        -(1 / (n : ℝ))
      else 0 := rfl

private def winsorizedCount (n r s : ℕ) (k : Fin n) : ℝ :=
  (if k.val = r then (r : ℝ) else 0) +
    (if r ≤ k.val ∧ k.val < n - s then 1 else 0) +
    (if k.val + 1 + s = n then (s : ℝ) else 0)

private lemma winsorizedCount_eq_cases {n r s : ℕ} (hrs : r + s + 1 < n) (k : Fin n) :
    winsorizedCount n r s k =
      if k.val = r then (r : ℝ) + 1
      else if k.val + 1 + s = n then (s : ℝ) + 1
      else if r < k.val ∧ k.val + 1 + s < n then 1
      else 0 := by
  dsimp [winsorizedCount]
  split_ifs <;> (first | ring1 | (exfalso; omega))

private lemma winsorizedZone_cases {n r s : ℕ} (hrs : r + s + 1 < n) (k : Fin n) :
    ((k.val = r) = True ∧ (k.val + 1 + s = n) = False ∧
      (r < k.val ∧ k.val + 1 + s < n) = False) ∨
    ((k.val = r) = False ∧ (k.val + 1 + s = n) = True ∧
      (r < k.val ∧ k.val + 1 + s < n) = False) ∨
    ((k.val = r) = False ∧ (k.val + 1 + s = n) = False ∧
      (r < k.val ∧ k.val + 1 + s < n) = True) ∨
    ((k.val = r) = False ∧ (k.val + 1 + s = n) = False ∧
      (r < k.val ∧ k.val + 1 + s < n) = False) := by
  by_cases h1 : k.val = r <;> by_cases h2 : k.val + 1 + s = n <;>
    by_cases h3 : r < k.val ∧ k.val + 1 + s < n <;> simp <;> omega

private lemma winsorizedVarianceMatrix_eq_rankOne {n r s : ℕ} (hrs : r + s + 1 < n)
    (i j : Fin n) :
    winsorizedVarianceMatrix n r s i j =
      (if i = j then winsorizedCount n r s i else 0) -
        winsorizedCount n r s i * winsorizedCount n r s j / n := by
  rw [winsorizedVarianceMatrix_apply, winsorizedCount_eq_cases hrs i,
    winsorizedCount_eq_cases hrs j]
  rcases winsorizedZone_cases hrs i with ⟨hi1, hi2, hi3⟩ | ⟨hi1, hi2, hi3⟩ |
      ⟨hi1, hi2, hi3⟩ | ⟨hi1, hi2, hi3⟩ <;>
    rcases winsorizedZone_cases hrs j with ⟨hj1, hj2, hj3⟩ | ⟨hj1, hj2, hj3⟩ |
        ⟨hj1, hj2, hj3⟩ | ⟨hj1, hj2, hj3⟩ <;>
    rcases (by by_cases h : i = j <;> simp [h] : (i = j) = True ∨ (i = j) = False) with
      hij | hij
  all_goals
    simp only [ne_eq, hi1, hi2, hi3, hj1, hj2, hj3, hij,
      and_true, and_false, or_true, or_false, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    first | ring1 | (exfalso; simp only [eq_iff_iff, iff_true, iff_false, Fin.ext_iff] at *; omega)

/-- Example 5 (`\label{eq:win-variance}`): for `r + s + 1 < n`, the `(r, s)`-winsorized variance
equals `qMeasure x (winsorizedVarianceMatrix n r s)`. -/
theorem winsorizedVariance_eq_qMeasure {n r s : ℕ} (hrs : r + s + 1 < n) (x : Fin n → ℝ) :
    (r : ℝ) * (TauCeti.orderStatistic ⟨r, by omega⟩ x - winsorizedMean n r s x) ^ 2 +
      (∑ k : Fin n with r ≤ k.val ∧ k.val < n - s,
        (TauCeti.orderStatistic k x - winsorizedMean n r s x) ^ 2) +
      (s : ℝ) * (TauCeti.orderStatistic ⟨n - s - 1, by omega⟩ x - winsorizedMean n r s x) ^ 2 =
      qMeasure x (winsorizedVarianceMatrix n r s) := by
  let y : Fin n → ℝ := fun k ↦ TauCeti.orderStatistic k x
  let qr : Fin n := ⟨r, by omega⟩
  let qs : Fin n := ⟨n - s - 1, by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hr_iff : ∀ k : Fin n, k.val = r ↔ k = qr := fun k ↦ by simp [qr, Fin.ext_iff]
  have hs_iff : ∀ k : Fin n, k.val + 1 + s = n ↔ k = qs := fun k ↦ by
    rw [Fin.ext_iff]; change k.val + 1 + s = n ↔ k.val = n - s - 1; omega
  have hsum_c : ∑ k : Fin n, winsorizedCount n r s k = n := by
    simp only [winsorizedCount, Finset.sum_add_distrib, hr_iff, hs_iff,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_ico_eq (by omega : r + s < n)]
    ring
  have hdot : ∀ f : Fin n → ℝ, ∑ k : Fin n, winsorizedCount n r s k * f k =
      (r : ℝ) * f qr + (∑ k : Fin n with r ≤ k.val ∧ k.val < n - s, f k) + (s : ℝ) * f qs := by
    intro f
    rw [Finset.sum_congr rfl fun k _ ↦ show winsorizedCount n r s k * f k =
        (if k = qr then (r : ℝ) * f k else 0) + (if r ≤ k.val ∧ k.val < n - s then f k else 0) +
          (if k = qs then (s : ℝ) * f k else 0) by
      dsimp [winsorizedCount]; simp only [hr_iff k, hs_iff k]; split_ifs <;> ring]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      ← Finset.sum_filter]; simp
  have hW : winsorizedMean n r s x = (∑ k : Fin n, winsorizedCount n r s k * y k) / n := by
    rw [winsorizedMean_def, lMeasure_winsorizedMeanWeights hrs x, hdot y]
  rw [← hdot (fun k ↦ (y k - winsorizedMean n r s x) ^ 2), hW,
    weighted_sq_dev_eq_qForm (winsorizedCount n r s) y hsum_c hn_pos.ne', qMeasure_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [winsorizedVarianceMatrix_eq_rankOne hrs i j]

end Examples

/-! ### 2. Quadratic Integer Programming Formulation (`\label{cons:Q_0}`) -/

section Q0Formulation

/-- Quadratic integer programming objective function for `qMeasure` (`\label{cons:Q_0}`):
`∑ i, ∑ k, ∑ j, ∑ l, M k l * x i * x j * z i k * z j l`. -/
def q0Obj {n : ℕ} (x : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n, M k l * x i * x j * z i k * z j l

theorem q0Obj_def {n : ℕ} (x : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) :
    q0Obj x M z =
      ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        M k l * x i * x j * z i k * z j l := rfl

/-- Regroups `q0Obj x M z` by sorted position indices `(k, l)` as
`∑ k, ∑ l, M k l * ((∑ i, z i k * x i) * (∑ j, z j l * x j))`. -/
theorem q0Obj_eq_sum_col {n : ℕ} (x : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) :
    q0Obj x M z =
      ∑ k : Fin n, ∑ l : Fin n,
        M k l * ((∑ i : Fin n, z i k * x i) * (∑ j : Fin n, z j l * x j)) := by
  rw [q0Obj_def]
  calc ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n, M k l * x i * x j * z i k * z j l
      = ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          M k l * ((z i k * x i) * (z j l * x j)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ k : Fin n, ∑ l : Fin n,
          M k l * ((∑ i : Fin n, z i k * x i) * (∑ j : Fin n, z j l * x j)) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        symm; rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]

/-- `q0Obj` is invariant under simultaneous coordinate permutation of `x` and left multiplication
of `z` by `τ.permMatrix ℝ`. -/
theorem q0Obj_comp_perm {n : ℕ} (x : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) (τ : Equiv.Perm (Fin n)) :
    q0Obj (x ∘ τ) M (τ.permMatrix ℝ * z) = q0Obj x M z := by
  rw [q0Obj_eq_sum_col, q0Obj_eq_sum_col, PEquiv.toMatrix_toPEquiv_mul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Matrix.submatrix_apply, id_eq, Function.comp_apply]
  rw [τ.sum_comp Finset.univ (fun i ↦ z i k * x i) (by simp),
    τ.sum_comp Finset.univ (fun j ↦ z j l * x j) (by simp)]

/-- Every feasible order assignment `z` satisfying `IsOrderAssignment x z` evaluates `q0Obj` to
`qMeasure x M`. -/
theorem q0Obj_eq_qMeasure_of_isOrderAssignment {n : ℕ} {x : Fin n → ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {z : Matrix (Fin n) (Fin n) ℝ}
    (hz : IsOrderAssignment x z) :
    q0Obj x M z = qMeasure x M := by
  rw [q0Obj_eq_sum_col, qMeasure_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [sum_mul_eq_orderStatistic_of_isOrderAssignment hz k,
    sum_mul_eq_orderStatistic_of_isOrderAssignment hz l]

/-- Quadratic integer programming characterization of `qMeasure x M` over `IsOrderAssignment x`
(`\label{cons:Q_0}`). -/
theorem isLeast_q0Obj {n : ℕ} (x : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    IsLeast {r | ∃ z, IsOrderAssignment x z ∧ r = q0Obj x M z} (qMeasure x M) := by
  refine ⟨⟨sortingAssignmentMatrix x, isOrderAssignment_sortingMatrix x, ?_⟩, ?_⟩
  · exact (q0Obj_eq_qMeasure_of_isOrderAssignment (isOrderAssignment_sortingMatrix x)).symm
  · rintro r ⟨z, hz, rfl⟩
    exact (q0Obj_eq_qMeasure_of_isOrderAssignment hz).ge

end Q0Formulation

/-! ### 3. McCormick Linearization (`\label{form:Q_linearized}`) -/

section McCormickLinearization

/-- McCormick envelope constraints linearizing the product `y = a * b`:
`y ≤ a`, `y ≤ b`, `a + b - 1 ≤ y`, and `0 ≤ y` (`\label{cons:Qlin_1}`–`\label{cons:Qlin_4}`). -/
def IsMcCormickProduct (a b y : ℝ) : Prop :=
  y ≤ a ∧ y ≤ b ∧ a + b - 1 ≤ y ∧ 0 ≤ y

theorem isMcCormickProduct_def (a b y : ℝ) :
    IsMcCormickProduct a b y = (y ≤ a ∧ y ≤ b ∧ a + b - 1 ≤ y ∧ 0 ≤ y) := rfl

@[simp, grind =]
theorem isMcCormickProduct_iff (a b y : ℝ) :
    IsMcCormickProduct a b y ↔ y ≤ a ∧ y ≤ b ∧ a + b - 1 ≤ y ∧ 0 ≤ y := Iff.rfl

/-- Exactness of the McCormick envelope for binary `a, b ∈ {0, 1}`: `y` satisfies
`IsMcCormickProduct a b y` (without assuming `IsBinary y`) if and only if `y = a * b`. -/
theorem mccormickProduct_eq_mul {a b y : ℝ}
    (ha : Optimization.IsBinary a) (hb : Optimization.IsBinary b) :
    IsMcCormickProduct a b y ↔ y = a * b := by
  rw [Optimization.isBinary_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp only [isMcCormickProduct_iff] <;>
    exact ⟨fun h ↦ by linarith, fun h ↦ by subst h; norm_num⟩

/-- Feasibility predicate for the McCormick-linearized quadratic formulation
(`\label{form:Q_linearized}`): `z` is a feasible order assignment for `x` and `y i j k l`
satisfies the McCormick envelope for `z i k * z j l` for all `i, j, k, l`. -/
def IsQLinearizedFeasible {n : ℕ} (x : Fin n → ℝ) (z : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → Fin n → Fin n → Fin n → ℝ) : Prop :=
  IsOrderAssignment x z ∧ ∀ i j k l, IsMcCormickProduct (z i k) (z j l) (y i j k l)

theorem isQLinearizedFeasible_def {n : ℕ} (x : Fin n → ℝ) (z : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → Fin n → Fin n → Fin n → ℝ) :
    IsQLinearizedFeasible x z y =
      (IsOrderAssignment x z ∧ ∀ i j k l, IsMcCormickProduct (z i k) (z j l) (y i j k l)) :=
  rfl

@[simp, grind =]
theorem isQLinearizedFeasible_iff {n : ℕ} (x : Fin n → ℝ) (z : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → Fin n → Fin n → Fin n → ℝ) :
    IsQLinearizedFeasible x z y ↔
      IsOrderAssignment x z ∧ ∀ i j k l, IsMcCormickProduct (z i k) (z j l) (y i j k l) :=
  Iff.rfl

/-- The `z`-component of a feasible McCormick linearization is an order assignment. -/
theorem IsQLinearizedFeasible.isOrderAssignment {n : ℕ} {x : Fin n → ℝ}
    {z : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h : IsQLinearizedFeasible x z y) : IsOrderAssignment x z :=
  h.1

/-- Every 4-index variable `y i j k l` in a feasible McCormick linearization equals
`z i k * z j l`. -/
theorem IsQLinearizedFeasible.y_eq_mul {n : ℕ} {x : Fin n → ℝ}
    {z : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h : IsQLinearizedFeasible x z y) (i j k l : Fin n) :
    y i j k l = z i k * z j l :=
  (mccormickProduct_eq_mul (h.isOrderAssignment.isBinary i k)
    (h.isOrderAssignment.isBinary j l)).mp (h.2 i j k l)

/-- Objective function of the McCormick-linearized quadratic formulation
(`\label{cons:Qlin_0}`): `∑ i, ∑ j, ∑ k, ∑ l, M k l * x i * x j * y i j k l`. -/
def qLinearizedObj {n : ℕ} (x : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → Fin n → Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, M k l * x i * x j * y i j k l

theorem qLinearizedObj_def {n : ℕ} (x : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → Fin n → Fin n → Fin n → ℝ) :
    qLinearizedObj x M y =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        M k l * x i * x j * y i j k l := rfl

/-- Every feasible McCormick linearization `(z, y)` evaluates `qLinearizedObj` to `qMeasure x M`. -/
theorem qLinearizedObj_eq_qMeasure_of_isQLinearizedFeasible {n : ℕ} {x : Fin n → ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {z : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin n → Fin n → Fin n → Fin n → ℝ} (h : IsQLinearizedFeasible x z y) :
    qLinearizedObj x M y = qMeasure x M := by
  have hobj : qLinearizedObj x M y = q0Obj x M z := by
    rw [qLinearizedObj_def, q0Obj_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    rw [h.y_eq_mul i j k l]; ring
  rw [hobj, q0Obj_eq_qMeasure_of_isOrderAssignment h.isOrderAssignment]

/-- Existence of a feasible McCormick linearization for every vector `x : Fin n → ℝ`. -/
theorem exists_isQLinearizedFeasible {n : ℕ} (x : Fin n → ℝ) :
    ∃ z y, IsQLinearizedFeasible x z y := by
  let z := sortingAssignmentMatrix x
  let hz := isOrderAssignment_sortingMatrix x
  refine ⟨z, fun i j k l ↦ z i k * z j l, hz, fun i j k l ↦ ?_⟩
  exact (mccormickProduct_eq_mul (hz.isBinary i k) (hz.isBinary j l)).mpr rfl

/-- Exactness of the McCormick-linearized MILP formulation for `qMeasure x M`
(`\label{form:Q_linearized}`). -/
theorem isLeast_qLinearizedObj {n : ℕ} (x : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    IsLeast {r | ∃ z y, IsQLinearizedFeasible x z y ∧ r = qLinearizedObj x M y}
      (qMeasure x M) := by
  obtain ⟨z, y, hzy⟩ := exists_isQLinearizedFeasible x
  refine ⟨⟨z, y, hzy, (qLinearizedObj_eq_qMeasure_of_isQLinearizedFeasible hzy).symm⟩, ?_⟩
  rintro r ⟨z', y', hzy', rfl⟩
  exact (qLinearizedObj_eq_qMeasure_of_isQLinearizedFeasible hzy').ge

end McCormickLinearization

/-! ### 4. Combined Linear–Quadratic Formulation (`\label{eq:opt_pb2}`) -/

section CombinedFormulation

/-- Combined quadratic integer programming objective for `combinedQMeasure` (`\label{eq:opt_pb2}`):
`l1Obj x lam z + q0Obj x M z`. -/
def combinedQObj {n : ℕ} (x lam : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  l1Obj x lam z + q0Obj x M z

theorem combinedQObj_def {n : ℕ} (x lam : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) :
    combinedQObj x lam M z = l1Obj x lam z + q0Obj x M z := rfl

/-- Every feasible order assignment `z` evaluates `combinedQObj` to `combinedQMeasure x lam M`. -/
theorem combinedQObj_eq_combinedQMeasure_of_isOrderAssignment {n : ℕ} {x lam : Fin n → ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {z : Matrix (Fin n) (Fin n) ℝ}
    (hz : IsOrderAssignment x z) :
    combinedQObj x lam M z = combinedQMeasure x lam M := by
  rw [combinedQObj_def, combinedQMeasure_def, l1Obj_eq_lMeasure_of_isOrderAssignment hz,
    q0Obj_eq_qMeasure_of_isOrderAssignment hz]

/-- Quadratic integer programming characterization of `combinedQMeasure x lam M`
(`\label{eq:opt_pb2}`). -/
theorem isLeast_combinedQObj {n : ℕ} (x lam : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    IsLeast {r | ∃ z, IsOrderAssignment x z ∧ r = combinedQObj x lam M z}
      (combinedQMeasure x lam M) := by
  refine ⟨⟨sortingAssignmentMatrix x, isOrderAssignment_sortingMatrix x, ?_⟩, ?_⟩
  · exact (combinedQObj_eq_combinedQMeasure_of_isOrderAssignment
      (isOrderAssignment_sortingMatrix x)).symm
  · rintro r ⟨z, hz, rfl⟩
    exact (combinedQObj_eq_combinedQMeasure_of_isOrderAssignment hz).ge

/-- McCormick-linearized objective for `combinedQMeasure`: `l1Obj x lam z + qLinearizedObj x M y`.
-/
def combinedQLinearizedObj {n : ℕ} (x lam : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin n → Fin n → Fin n → ℝ) : ℝ :=
  l1Obj x lam z + qLinearizedObj x M y

theorem combinedQLinearizedObj_def {n : ℕ} (x lam : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Fin n → Fin n → Fin n → ℝ) :
    combinedQLinearizedObj x lam M z y = l1Obj x lam z + qLinearizedObj x M y := rfl

/-- Every feasible McCormick linearization `(z, y)` evaluates `combinedQLinearizedObj` to
`combinedQMeasure x lam M`. -/
theorem combinedQLinearizedObj_eq_combinedQMeasure_of_isQLinearizedFeasible {n : ℕ}
    {x lam : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℝ} {z : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin n → Fin n → Fin n → Fin n → ℝ} (h : IsQLinearizedFeasible x z y) :
    combinedQLinearizedObj x lam M z y = combinedQMeasure x lam M := by
  rw [combinedQLinearizedObj_def, combinedQMeasure_def,
    l1Obj_eq_lMeasure_of_isOrderAssignment h.isOrderAssignment,
    qLinearizedObj_eq_qMeasure_of_isQLinearizedFeasible h]

/-- Exactness of the McCormick-linearized MILP formulation for `combinedQMeasure x lam M`. -/
theorem isLeast_combinedQLinearizedObj {n : ℕ} (x lam : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    IsLeast {r | ∃ z y, IsQLinearizedFeasible x z y ∧ r = combinedQLinearizedObj x lam M z y}
      (combinedQMeasure x lam M) := by
  obtain ⟨z, y, hzy⟩ := exists_isQLinearizedFeasible x
  refine ⟨⟨z, y, hzy,
    (combinedQLinearizedObj_eq_combinedQMeasure_of_isQLinearizedFeasible hzy).symm⟩, ?_⟩
  rintro r ⟨z', y', hzy', rfl⟩
  exact (combinedQLinearizedObj_eq_combinedQMeasure_of_isQLinearizedFeasible hzy').ge

end CombinedFormulation

/-! ### 5. Weyl-Chamber Convexity Theorem -/

section Convexity

open Matrix

private lemma convex_monotone_comp {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Convex ℝ {x : Fin n → ℝ | Monotone (x ∘ σ)} := by
  intro x hx y hy a b ha hb _ i j hij
  simp only [Set.mem_ofPred_eq, Function.comp_apply] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx hij) ha)
    (mul_le_mul_of_nonneg_left (hy hij) hb)

private lemma quadForm_eq_dotProduct_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, M i j * (x i * x j)) = star x ⬝ᵥ (M *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma quadForm_convex_comb_sub {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * (∑ i : Fin n, ∑ j : Fin n, M i j * (x i * x j)) +
        b * (∑ i : Fin n, ∑ j : Fin n, M i j * (y i * y j)) -
        (∑ i : Fin n, ∑ j : Fin n, M i j * ((a • x + b • y) i * (a • x + b • y) j)) =
      a * b * (∑ i : Fin n, ∑ j : Fin n, M i j * ((x - y) i * (x - y) j)) := by
  have ha' : a - a ^ 2 = a * b :=
    eq_of_sub_eq_zero (by rw [show a - a ^ 2 - a * b = a * (1 - (a + b)) by ring, hab]; simp)
  have hb' : b - b ^ 2 = a * b :=
    eq_of_sub_eq_zero (by rw [show b - b ^ 2 - a * b = b * (1 - (a + b)) by ring, hab]; simp)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  calc a * (M i j * (x i * x j)) + b * (M i j * (y i * y j)) -
        M i j * ((a * x i + b * y i) * (a * x j + b * y j))
      = (a - a ^ 2) * (M i j * (x i * x j)) + (b - b ^ 2) * (M i j * (y i * y j)) -
          a * b * (M i j * (x i * y j + y i * x j)) := by ring
    _ = a * b * (M i j * ((x i - y i) * (x j - y j))) := by rw [ha', hb']; ring

private lemma convex_monotone {n : ℕ} : Convex ℝ {x : Fin n → ℝ | Monotone x} := by
  simpa only [Equiv.Perm.coe_one, Function.comp_id] using convex_monotone_comp (n := n) 1

/-- Transposing the weight matrix preserves `qMeasure`: `qMeasure x Mᵀ = qMeasure x M`. -/
@[simp, grind =]
theorem qMeasure_transpose {n : ℕ} (x : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    qMeasure x Mᵀ = qMeasure x M := by
  rw [qMeasure_def, qMeasure_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.transpose_apply]; ring

/-- Symmetrizing `M` as `(1 / 2 : ℝ) • (M + Mᵀ)` preserves `qMeasure x M` (Section 4). -/
theorem qMeasure_symmetrize {n : ℕ} (x : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    qMeasure x ((1 / 2 : ℝ) • (M + Mᵀ)) = qMeasure x M := by
  rw [qMeasure_smul, qMeasure_add, qMeasure_transpose]; ring

/-- Weyl-chamber convexity of `qMeasure` on the monotone cone `{x : Fin n → ℝ | Monotone x}`:
whenever `M` is positive semidefinite, `fun x ↦ qMeasure x M` is convex on
`{x : Fin n → ℝ | Monotone x}`. -/
theorem convexOn_qMeasure_monotone {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) :
    ConvexOn ℝ {x : Fin n → ℝ | Monotone x} (fun x ↦ qMeasure x M) := by
  have hQ : ConvexOn ℝ {x : Fin n → ℝ | Monotone x}
      (fun x ↦ ∑ i : Fin n, ∑ j : Fin n, M i j * (x i * x j)) := by
    refine ⟨convex_monotone, fun x _ y _ a b ha hb hab ↦ ?_⟩
    rw [smul_eq_mul, smul_eq_mul, ← sub_nonneg, quadForm_convex_comb_sub M x y hab,
      quadForm_eq_dotProduct_mulVec]
    exact mul_nonneg (mul_nonneg ha hb) (hM.dotProduct_mulVec_nonneg (x - y))
  exact hQ.congr fun _ hx ↦ (qMeasure_of_monotone hx M).symm

/-- Strict Weyl-chamber convexity on `{x : Fin n → ℝ | Monotone x}` when `M` is positive
definite. -/
theorem strictConvexOn_qMeasure_monotone {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    StrictConvexOn ℝ {x : Fin n → ℝ | Monotone x} (fun x ↦ qMeasure x M) := by
  have hQ : StrictConvexOn ℝ {x : Fin n → ℝ | Monotone x}
      (fun x ↦ ∑ i : Fin n, ∑ j : Fin n, M i j * (x i * x j)) := by
    refine ⟨convex_monotone, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    rw [smul_eq_mul, smul_eq_mul, ← sub_pos, quadForm_convex_comb_sub M x y hab,
      quadForm_eq_dotProduct_mulVec]
    exact mul_pos (mul_pos ha hb) (hM.dotProduct_mulVec_pos (sub_ne_zero.mpr hxy))
  exact hQ.congr fun _ hx ↦ (qMeasure_of_monotone hx M).symm

/-- Weyl-chamber convexity on any permuted chamber `{x : Fin n → ℝ | Monotone (x ∘ σ)}` whenever
`M` is positive semidefinite. -/
theorem convexOn_qMeasure_perm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (σ : Equiv.Perm (Fin n)) :
    ConvexOn ℝ {x : Fin n → ℝ | Monotone (x ∘ σ)} (fun x ↦ qMeasure x M) := by
  refine ⟨convex_monotone_comp σ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx' : x ∘ σ ∈ {u : Fin n → ℝ | Monotone u} := hx
  have hy' : y ∘ σ ∈ {u : Fin n → ℝ | Monotone u} := hy
  have hconv := (convexOn_qMeasure_monotone hM).2 hx' hy' ha hb hab
  have hlin : (a • x + b • y) ∘ σ = a • (x ∘ σ) + b • (y ∘ σ) := by ext i; simp
  simpa only [← hlin, qMeasure_comp_perm] using hconv

/-- Counterexample showing `qMeasure` need not be globally convex on `Fin 2 → ℝ` even when `M` is
positive semidefinite: for `M = Matrix.diagonal ![1, 0]`, `qMeasure x M = (min (x 0) (x 1)) ^ 2`
violates midpoint convexity between `![1, 0]` and `![0, 1]`. -/
theorem not_convexOn_qMeasure_univ_fin2 :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    M.PosSemidef ∧ ¬ ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ qMeasure x M) := by
  intro M
  refine ⟨Matrix.PosSemidef.diagonal (fun i ↦ by fin_cases i <;> norm_num), fun hconv ↦ ?_⟩
  let x : Fin 2 → ℝ := ![1, 0]
  let y : Fin 2 → ℝ := ![0, 1]
  have hy_mono : Monotone y := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [y]
  have hx_perm : x = y ∘ Equiv.swap 0 1 := by ext i; fin_cases i <;> simp [x, y]
  have hm_mono : Monotone ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [x, y]
  have hqy : qMeasure y M = 0 := by
    rw [qMeasure_of_monotone hy_mono M]; simp [Fin.sum_univ_two, M, y]
  have hqx : qMeasure x M = 0 := by rw [hx_perm, qMeasure_comp_perm, hqy]
  have hqm : qMeasure ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) M = 1 / 4 := by
    rw [qMeasure_of_monotone hm_mono M]
    simp only [Fin.sum_univ_two, M, Matrix.diagonal_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, x, y]; norm_num
  have hmid := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hmid; rw [hqx, hqy, hqm] at hmid; norm_num at hmid

end Convexity

/-! ### 6. Non-Vacuity Benchmarks on `Fin 3` and `Fin 6` -/

section Benchmarks

/-- Concrete `Fin 3` benchmark on unsorted `![3, 1, 4]`: exhibits explicit `z` and `y`
satisfying `IsQLinearizedFeasible x z y`, verifies `qLinearizedObj x M y = 58` and
`combinedQLinearizedObj x ![2, -1, 5] M z y = 77`, and exhibits negative witnesses for
`IsMcCormickProduct` and `IsQLinearizedFeasible`. -/
theorem isQLinearizedFeasible_fin3_benchmark :
    let x : Fin 3 → ℝ := ![3, 1, 4]
    let lam : Fin 3 → ℝ := ![2, -1, 5]
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 2, 0], ![0, 3, -1], ![1, 0, 2]]
    let z : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
    let y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k l ↦ z i k * z j l
    IsQLinearizedFeasible x z y ∧ qLinearizedObj x M y = 58 ∧ q0Obj x M z = 58 ∧
      combinedQObj x lam M z = 77 ∧ combinedQLinearizedObj x lam M z y = 77 ∧
      ¬ IsMcCormickProduct 1 0 (1 / 2) ∧ ¬ IsQLinearizedFeasible x z (fun _ _ _ _ ↦ 1 / 2) := by
  intro x lam M z y
  have hz : IsOrderAssignment x z := isOrderAssignment_fin3_benchmark.1
  have hzy : IsQLinearizedFeasible x z y :=
    ⟨hz, fun i j k l ↦ (mccormickProduct_eq_mul (hz.isBinary i k) (hz.isBinary j l)).mpr rfl⟩
  have hq : qLinearizedObj x M y = 58 :=
    (qLinearizedObj_eq_qMeasure_of_isQLinearizedFeasible hzy).trans qMeasure_fin3_benchmark
  have hq0 : q0Obj x M z = 58 :=
    (q0Obj_eq_qMeasure_of_isOrderAssignment hz).trans qMeasure_fin3_benchmark
  have hcomb0 : combinedQObj x lam M z = 77 := by
    rw [combinedQObj_def, l1Obj_eq_lMeasure_of_isOrderAssignment hz, lMeasure_fin3_benchmark, hq0]
    norm_num
  have hcombLin : combinedQLinearizedObj x lam M z y = 77 := by
    rw [combinedQLinearizedObj_def, l1Obj_eq_lMeasure_of_isOrderAssignment hz,
      lMeasure_fin3_benchmark, hq]
    norm_num
  have hneg1 : ¬ IsMcCormickProduct 1 0 (1 / 2) := by rw [isMcCormickProduct_iff]; norm_num
  have hneg2 : ¬ IsQLinearizedFeasible x z (fun _ _ _ _ ↦ 1 / 2) := fun hbad ↦ by
    have h0 := hbad.2 0 0 0 0
    simp only [z, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, isMcCormickProduct_iff] at h0
    norm_num at h0
  exact ⟨hzy, hq, hq0, hcomb0, hcombLin, hneg1, hneg2⟩

/-- Concrete `Fin 6` benchmark (`r = 1, s = 2`) verifying `winsorizedVariance_eq_qMeasure` on
unsorted `![10, 2, 8, 4, 12, 6]`, with both sides evaluating to `58 / 3`. -/
theorem winsorizedVariance_fin6_benchmark :
    let x : Fin 6 → ℝ := ![10, 2, 8, 4, 12, 6]
    (1 : ℝ) * (TauCeti.orderStatistic ⟨1, by omega⟩ x - winsorizedMean 6 1 2 x) ^ 2 +
      (∑ k : Fin 6 with 1 ≤ k.val ∧ k.val < 6 - 2,
        (TauCeti.orderStatistic k x - winsorizedMean 6 1 2 x) ^ 2) +
      (2 : ℝ) * (TauCeti.orderStatistic ⟨6 - 2 - 1, by omega⟩ x - winsorizedMean 6 1 2 x) ^ 2 =
      58 / 3 ∧
      qMeasure x (winsorizedVarianceMatrix 6 1 2) = 58 / 3 := by
  intro x
  let y : Fin 6 → ℝ := ![2, 4, 6, 8, 10, 12]
  let σ : Equiv.Perm (Fin 6) :=
    ⟨![4, 0, 3, 1, 5, 2], ![1, 3, 5, 2, 0, 4],
      fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have hy_mono : Monotone y := (Fin.monotone_iff_le_succ).mpr fun i ↦ by
    fin_cases i <;> simp [y] <;> norm_num
  have hx_eq : x = y ∘ σ := by ext i; fin_cases i <;> simp [x, y, σ]
  have hord : ∀ k : Fin 6, TauCeti.orderStatistic k x = y k := fun k ↦ by
    rw [hx_eq, TauCeti.orderStatistic_comp_perm, orderStatistic_eq_of_monotone hy_mono]
  have hW : winsorizedMean 6 1 2 x = 19 / 3 := by
    rw [winsorizedMean_def, lMeasure_winsorizedMeanWeights (by omega : 1 + 2 + 1 < 6) x]
    simp only [Finset.sum_filter, Fin.sum_univ_six, hord]; norm_num [y]
  have hlhs : (1 : ℝ) * (TauCeti.orderStatistic ⟨1, by omega⟩ x - winsorizedMean 6 1 2 x) ^ 2 +
      (∑ k : Fin 6 with 1 ≤ k.val ∧ k.val < 6 - 2,
        (TauCeti.orderStatistic k x - winsorizedMean 6 1 2 x) ^ 2) +
      (2 : ℝ) * (TauCeti.orderStatistic ⟨6 - 2 - 1, by omega⟩ x - winsorizedMean 6 1 2 x) ^ 2 =
      58 / 3 := by
    simp only [Finset.sum_filter, Fin.sum_univ_six, hord, hW]; norm_num [y]
  have hrhs : qMeasure x (winsorizedVarianceMatrix 6 1 2) = 58 / 3 := by
    rw [← winsorizedVariance_eq_qMeasure (by omega : 1 + 2 + 1 < 6) x]; simpa using hlhs
  exact ⟨hlhs, hrhs⟩

end Benchmarks

end Papers.arxiv_2503_18097
