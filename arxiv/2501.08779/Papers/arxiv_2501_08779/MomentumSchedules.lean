

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sydney Vernon, Eviatar Bach, Oliver R. A.
   Dunbar, "Nesterov Acceleration for Ensemble Kalman Inversion and Variants", arXiv:2501.08779v2,
   https://arxiv.org/abs/2501.08779v2, DOI: https://doi.org/10.1016/j.jcp.2025.114063. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.ConvexGradient

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Nesterov Momentum Schedules, Sharp Asymptotics, and Continuous-Time Energy Decay

This module formalizes the discrete Nesterov momentum schedules, their algebraic connection to
`TauCeti.nesterovWeight`, their sharp asymptotic expansions, the continuous-time Nesterov
accelerated gradient flow ODE with its Su–Boyd–Candès $O(1 / t^2)$ Lyapunov energy decay, and
discrete objective non-monotonicity ("temporary bumps") from Sydney Vernon, Eviatar Bach, and
Oliver R. A. Dunbar, *Nesterov Acceleration for Ensemble Kalman Inversion and Variants*
(`arXiv:2501.08779v2`, `Revised_Manuscript.tex`).

## Main declarations

* `Papers.arxiv_2501_08779.originalMomentum`, `Papers.arxiv_2501_08779.recursiveTheta`,
  `Papers.arxiv_2501_08779.recursiveMomentum`, `Papers.arxiv_2501_08779.constantMomentum`: the
  three discrete momentum schedules studied in Appendix B (`\label{sec:lambdas}`).
* `Papers.arxiv_2501_08779.recursiveTheta_eq_inv_nesterovWeight`,
  `Papers.arxiv_2501_08779.one_sub_recursiveTheta_succ_div_sq`,
  `Papers.arxiv_2501_08779.recursiveMomentum_succ_eq_nesterovWeight`: exact algebraic bridge
  identifying `recursiveTheta j` with `(TauCeti.nesterovWeight j)⁻¹` and
  `recursiveMomentum (j + 1)` with `(TauCeti.nesterovWeight j - 1) / TauCeti.nesterovWeight (j +
  1)`.
* `Papers.arxiv_2501_08779.originalMomentum_sub_one_sub_three_div`,
  `Papers.arxiv_2501_08779.isBigO_originalMomentum_sub_inv_sq`,
  `Papers.arxiv_2501_08779.isLittleO_originalMomentum_sub_inv`: exact $6 / (j (j + 2))$ remainder
  and $1 - 3 / j + O(1 / j^2)$ asymptotics for `originalMomentum`.
* `Papers.arxiv_2501_08779.nesterovWeight_le_add_one`,
  `Papers.arxiv_2501_08779.nesterovWeight_sub_half_add_two_le`,
  `Papers.arxiv_2501_08779.le_nesterovWeight_sub_half_add_two`,
  `Papers.arxiv_2501_08779.tendsto_mul_sq_recursiveMomentum_sub_atTop`,
  `Papers.arxiv_2501_08779.not_isBigO_recursiveMomentum_sub_inv_sq`,
  `Papers.arxiv_2501_08779.isBigO_recursiveMomentum_sub_log_div_sq`,
  `Papers.arxiv_2501_08779.isLittleO_recursiveMomentum_sub_inv`,
  `Papers.arxiv_2501_08779.not_isLittleO_constantMomentum_sub_inv`: two-sided logarithmic bounds on
  `TauCeti.nesterovWeight`, divergence of $j^2 (\lambda_j - (1 - 3 / j))$ refuting literal
  $O(1 / j^2)$, sharp $O((\log j) / j^2)$ and $o(1 / j)$ asymptotics for `recursiveMomentum`, and
  failure of $1 - 3 / j + o(1 / j)$ for `constantMomentum`.
* `Papers.arxiv_2501_08779.continuousNesterovCoeff`,
  `Papers.arxiv_2501_08779.IsContinuousNesterovODE`,
  `Papers.arxiv_2501_08779.suBoydCandesEnergy`,
  `Papers.arxiv_2501_08779.hasDerivAt_suBoydCandesEnergy`,
  `Papers.arxiv_2501_08779.antitoneOn_suBoydCandesEnergy`,
  `Papers.arxiv_2501_08779.sub_le_suBoydCandesEnergy_div_sq`,
  `Papers.arxiv_2501_08779.sub_nonneg_and_le_suBoydCandesEnergy_div_sq`,
  `Papers.arxiv_2501_08779.isBigO_sub_inv_sq_of_isContinuousNesterovODE`: continuous-time Nesterov
  ODE $\ddot u + \frac{3}{t} \dot u + \nabla \mathcal{J}(u) = 0$ and Su–Boyd–Candès $O(1 / t^2)$
  Lyapunov energy decay on real Hilbert spaces.
* `Papers.arxiv_2501_08779.nesterovGradState`, `Papers.arxiv_2501_08779.nesterovGradIter`,
  `Papers.arxiv_2501_08779.quadraticHalf`,
  `Papers.arxiv_2501_08779.antitone_quadraticHalf_nesterovGradIter_zero`,
  `Papers.arxiv_2501_08779.quadraticHalf_nesterovGradIter_three_lt_four`,
  `Papers.arxiv_2501_08779.quadraticHalf_nesterovGradIter_originalMomentum_five_lt_six`,
  `Papers.arxiv_2501_08779.not_antitone_quadraticHalf_originalMomentum`,
  `Papers.arxiv_2501_08779.exists_bump_quadraticHalf_recursiveMomentum`: discrete Nesterov gradient
  trajectories and rigorous witnesses of temporary objective increases on $\frac{1}{2} x^2$
  contrasted with monotonic unaccelerated gradient descent.

## Source correspondence

Read against `Revised_Manuscript.tex`:

* Section 1.3 (`\label{eq:nesterov}`, lines 233–241) and Section 2 (line 255):
  `Papers.arxiv_2501_08779.continuousNesterovCoeff`,
  `Papers.arxiv_2501_08779.IsContinuousNesterovODE`,
  `Papers.arxiv_2501_08779.suBoydCandesEnergy`,
  `Papers.arxiv_2501_08779.hasDerivAt_suBoydCandesEnergy`,
  `Papers.arxiv_2501_08779.antitoneOn_suBoydCandesEnergy`,
  `Papers.arxiv_2501_08779.sub_le_suBoydCandesEnergy_div_sq`,
  `Papers.arxiv_2501_08779.sub_nonneg_and_le_suBoydCandesEnergy_div_sq`,
  `Papers.arxiv_2501_08779.isBigO_sub_inv_sq_of_isContinuousNesterovODE`.
* Section 3.3 (line 405, non-monotonicity and temporary cost increases under Nesterov
  acceleration): `Papers.arxiv_2501_08779.nesterovGradState`,
  `Papers.arxiv_2501_08779.nesterovGradIter`, `Papers.arxiv_2501_08779.quadraticHalf`,
  `Papers.arxiv_2501_08779.antitone_quadraticHalf_nesterovGradIter_zero`,
  `Papers.arxiv_2501_08779.quadraticHalf_nesterovGradIter_three_lt_four`,
  `Papers.arxiv_2501_08779.quadraticHalf_nesterovGradIter_originalMomentum_five_lt_six`,
  `Papers.arxiv_2501_08779.not_antitone_quadraticHalf_originalMomentum`,
  `Papers.arxiv_2501_08779.exists_bump_quadraticHalf_recursiveMomentum`.
* Appendix B (`\label{sec:lambdas}`, lines 517–526):
  `Papers.arxiv_2501_08779.originalMomentum`, `Papers.arxiv_2501_08779.recursiveTheta`,
  `Papers.arxiv_2501_08779.recursiveMomentum`, `Papers.arxiv_2501_08779.constantMomentum`,
  `Papers.arxiv_2501_08779.recursiveTheta_eq_inv_nesterovWeight`,
  `Papers.arxiv_2501_08779.one_sub_recursiveTheta_succ_div_sq`,
  `Papers.arxiv_2501_08779.recursiveMomentum_succ_eq_nesterovWeight`,
  `Papers.arxiv_2501_08779.originalMomentum_sub_one_sub_three_div`,
  `Papers.arxiv_2501_08779.isBigO_originalMomentum_sub_inv_sq`,
  `Papers.arxiv_2501_08779.isLittleO_originalMomentum_sub_inv`,
  `Papers.arxiv_2501_08779.tendsto_mul_sq_recursiveMomentum_sub_atTop`,
  `Papers.arxiv_2501_08779.not_isBigO_recursiveMomentum_sub_inv_sq`,
  `Papers.arxiv_2501_08779.isBigO_recursiveMomentum_sub_log_div_sq`,
  `Papers.arxiv_2501_08779.isLittleO_recursiveMomentum_sub_inv`,
  `Papers.arxiv_2501_08779.not_isLittleO_constantMomentum_sub_inv`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2501_08779

/-! ### Discrete momentum schedules (`\label{sec:lambdas}`) -/

section DiscreteSchedules

/-- Nesterov's rational ("Original") momentum schedule `λ_j = (j - 1) / (j + 2)` (`j : ℕ`). -/
def originalMomentum (j : ℕ) : ℝ := ((j : ℝ) - 1) / ((j : ℝ) + 2)

/-- Unapplied defining formula for `Optimization.originalMomentum`. -/
theorem originalMomentum_def :
    originalMomentum = fun j : ℕ ↦ ((j : ℝ) - 1) / ((j : ℝ) + 2) := rfl

/-- Evaluation formula for `Optimization.originalMomentum`. -/
@[simp, grind =] theorem originalMomentum_apply (j : ℕ) :
    originalMomentum j = ((j : ℝ) - 1) / ((j : ℝ) + 2) := rfl

/-- At `j = 1`, `originalMomentum 1 = 0`. -/
theorem originalMomentum_one : originalMomentum 1 = 0 := by simp

/-- For every `j ≥ 1`, `0 ≤ originalMomentum j`. -/
theorem originalMomentum_nonneg {j : ℕ} (hj : 1 ≤ j) : 0 ≤ originalMomentum j := by
  rw [originalMomentum_apply]
  have hj' : (1 : ℝ) ≤ j := Nat.one_le_cast.2 hj
  exact div_nonneg (by linarith) (by positivity)

/-- For every `j ≥ 2`, `0 < originalMomentum j`. -/
theorem originalMomentum_pos_of_two_le {j : ℕ} (hj : 2 ≤ j) : 0 < originalMomentum j := by
  rw [originalMomentum_apply]
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  exact div_pos (by linarith) (by positivity)

/-- Every term of `originalMomentum` is strictly less than `1`. -/
theorem originalMomentum_lt_one (j : ℕ) : originalMomentum j < 1 := by
  rw [originalMomentum_apply, div_lt_one (by positivity)]
  linarith

/-- The rational momentum schedule `originalMomentum` is strictly increasing on `ℕ`. -/
theorem originalMomentum_strictMono : StrictMono originalMomentum := by
  intro i j hij
  have hij' : (i : ℝ) < j := Nat.cast_lt.2 hij
  have hi : originalMomentum i = 1 - 3 / ((i : ℝ) + 2) := by
    rw [originalMomentum_apply]; field_simp; ring
  have hj : originalMomentum j = 1 - 3 / ((j : ℝ) + 2) := by
    rw [originalMomentum_apply]; field_simp; ring
  rw [hi, hj]
  have hdiv : 3 / ((j : ℝ) + 2) < 3 / ((i : ℝ) + 2) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  linarith

/-- Auxiliary sequence `θ_j` for the Su–Boyd–Candès recursive momentum schedule
(`\label{sec:lambdas}`): `θ_0 = 1` and `θ_{j+1} = (1 / 2) * (√(θ_j^4 + 4 θ_j^2) - θ_j^2)`. -/
def recursiveTheta : ℕ → ℝ
  | 0 => 1
  | j + 1 =>
    (1 / 2 : ℝ) * (Real.sqrt (recursiveTheta j ^ 4 + 4 * recursiveTheta j ^ 2) -
      recursiveTheta j ^ 2)

/-- Initial value `recursiveTheta 0 = 1`. -/
@[simp, grind =] theorem recursiveTheta_zero : recursiveTheta 0 = 1 := rfl

/-- Recurrence step for `recursiveTheta (j + 1)`. -/
@[simp, grind =] theorem recursiveTheta_succ (j : ℕ) :
    recursiveTheta (j + 1) =
      (1 / 2 : ℝ) * (Real.sqrt (recursiveTheta j ^ 4 + 4 * recursiveTheta j ^ 2) -
        recursiveTheta j ^ 2) := rfl

/-- Recursive characterization of `Optimization.recursiveTheta`. -/
theorem recursiveTheta_def (j : ℕ) :
    recursiveTheta j =
      Nat.casesOn j 1 fun k ↦
        (1 / 2 : ℝ) * (Real.sqrt (recursiveTheta k ^ 4 + 4 * recursiveTheta k ^ 2) -
          recursiveTheta k ^ 2) := by
  cases j <;> rfl

/-- Su–Boyd–Candès recursive momentum schedule (`\label{sec:lambdas}`): `λ_0 = 0` and
`λ_{j+1} = θ_{j+1} (θ_j⁻¹ - 1)`. -/
def recursiveMomentum : ℕ → ℝ
  | 0 => 0
  | j + 1 => recursiveTheta (j + 1) * ((recursiveTheta j)⁻¹ - 1)

/-- Initial value `recursiveMomentum 0 = 0`. -/
@[simp, grind =] theorem recursiveMomentum_zero : recursiveMomentum 0 = 0 := rfl

/-- Successor formula `recursiveMomentum (j + 1) = θ_{j+1} * (θ_j⁻¹ - 1)`. -/
@[simp, grind =] theorem recursiveMomentum_succ (j : ℕ) :
    recursiveMomentum (j + 1) = recursiveTheta (j + 1) * ((recursiveTheta j)⁻¹ - 1) := rfl

/-- Recursive characterization of `Optimization.recursiveMomentum`. -/
theorem recursiveMomentum_def (j : ℕ) :
    recursiveMomentum j =
      Nat.casesOn j 0 fun k ↦ recursiveTheta (k + 1) * ((recursiveTheta k)⁻¹ - 1) := by
  cases j <;> rfl

/-- For every `j > 0`, `recursiveMomentum j = recursiveTheta j * ((recursiveTheta (j - 1))⁻¹ - 1)`,
matching line 521 of the paper verbatim. -/
theorem recursiveMomentum_of_pos {j : ℕ} (hj : 0 < j) :
    recursiveMomentum j = recursiveTheta j * ((recursiveTheta (j - 1))⁻¹ - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp

/-- Constant momentum schedule `λ_j = c` (`\label{sec:lambdas}`). -/
def constantMomentum (c : ℝ) : ℕ → ℝ := fun _ ↦ c

/-- Unapplied defining formula for `Optimization.constantMomentum`. -/
theorem constantMomentum_def (c : ℝ) : constantMomentum c = fun _ : ℕ ↦ c := rfl

/-- Evaluation formula for `Optimization.constantMomentum`. -/
@[simp, grind =] theorem constantMomentum_apply (c : ℝ) (j : ℕ) :
    constantMomentum c j = c := rfl

end DiscreteSchedules

/-! ### Exact algebraic bridge to `TauCeti.nesterovWeight` -/

section NesterovWeightBridge

/-- Exact reciprocal identity `recursiveTheta j = (TauCeti.nesterovWeight j)⁻¹` for all `j : ℕ`. -/
theorem recursiveTheta_eq_inv_nesterovWeight (j : ℕ) :
    recursiveTheta j = (TauCeti.nesterovWeight j)⁻¹ := by
  induction j with
  | zero => simp [TauCeti.nesterovWeight_zero]
  | succ j ih =>
    rw [recursiveTheta_succ, ih, TauCeti.nesterovWeight_succ]
    set t := TauCeti.nesterovWeight j
    have ht_pos : 0 < t := TauCeti.nesterovWeight_pos j
    have ht_ne : t ≠ 0 := ht_pos.ne'
    set s := Real.sqrt (1 + 4 * t ^ 2)
    have hs_nonneg : 0 ≤ s / t ^ 2 := by positivity
    have hs_sq : s ^ 2 = 1 + 4 * t ^ 2 := Real.sq_sqrt (by positivity)
    have hrad : t⁻¹ ^ 4 + 4 * t⁻¹ ^ 2 = (s / t ^ 2) ^ 2 := by
      rw [div_pow, hs_sq]
      field_simp
    rw [hrad, Real.sqrt_sq hs_nonneg]
    have h1s_pos : 0 < 1 + s := by positivity
    have h1s_ne : 1 + s ≠ 0 := h1s_pos.ne'
    apply eq_inv_of_mul_eq_one_left
    have hmul : (1 / 2 * (s / t ^ 2 - t⁻¹ ^ 2)) * ((1 + s) / 2) =
        (s ^ 2 - 1) / (4 * t ^ 2) := by
      field_simp
      ring
    rw [hmul, hs_sq]
    field_simp
    ring

/-- Every term of `recursiveTheta` is strictly positive. -/
theorem recursiveTheta_pos (j : ℕ) : 0 < recursiveTheta j := by
  rw [recursiveTheta_eq_inv_nesterovWeight]
  exact inv_pos.2 (TauCeti.nesterovWeight_pos j)

/-- Every term of `recursiveTheta` is nonzero. -/
theorem recursiveTheta_ne_zero (j : ℕ) : recursiveTheta j ≠ 0 :=
  (recursiveTheta_pos j).ne'

/-- Every term of `recursiveTheta` is at most `1`. -/
theorem recursiveTheta_le_one (j : ℕ) : recursiveTheta j ≤ 1 := by
  rw [recursiveTheta_eq_inv_nesterovWeight]
  exact inv_le_one_of_one_le₀ (TauCeti.one_le_nesterovWeight j)

/-- The sequence `recursiveTheta` is strictly decreasing on `ℕ`. -/
theorem recursiveTheta_strictAnti : StrictAnti recursiveTheta := by
  intro i j hij
  rw [recursiveTheta_eq_inv_nesterovWeight, recursiveTheta_eq_inv_nesterovWeight]
  exact inv_strictAnti₀ (TauCeti.nesterovWeight_pos i) (TauCeti.nesterovWeight_strictMono hij)

/-- Exact quadratic identity `(1 - θ_{j+1}) / θ_{j+1}^2 = 1 / θ_j^2` for all `j : ℕ`. -/
theorem one_sub_recursiveTheta_succ_div_sq (j : ℕ) :
    (1 - recursiveTheta (j + 1)) / recursiveTheta (j + 1) ^ 2 = 1 / recursiveTheta j ^ 2 := by
  rw [recursiveTheta_eq_inv_nesterovWeight (j + 1), recursiveTheta_eq_inv_nesterovWeight j]
  have ht0 : TauCeti.nesterovWeight j ≠ 0 := (TauCeti.nesterovWeight_pos j).ne'
  have ht1 : TauCeti.nesterovWeight (j + 1) ≠ 0 := (TauCeti.nesterovWeight_pos (j + 1)).ne'
  have hlhs : (1 - (TauCeti.nesterovWeight (j + 1))⁻¹) /
      (TauCeti.nesterovWeight (j + 1))⁻¹ ^ 2 =
      TauCeti.nesterovWeight (j + 1) ^ 2 - TauCeti.nesterovWeight (j + 1) := by
    field_simp
  have hrhs : 1 / (TauCeti.nesterovWeight j)⁻¹ ^ 2 = TauCeti.nesterovWeight j ^ 2 := by
    field_simp
  rw [hlhs, hrhs]
  exact TauCeti.nesterovWeight_sq_sub j

/-- Identification of `recursiveMomentum (j + 1)` with Nesterov's weight ratio
`(t_j - 1) / t_{j+1}`. -/
theorem recursiveMomentum_succ_eq_nesterovWeight (j : ℕ) :
    recursiveMomentum (j + 1) =
      (TauCeti.nesterovWeight j - 1) / TauCeti.nesterovWeight (j + 1) := by
  rw [recursiveMomentum_succ, recursiveTheta_eq_inv_nesterovWeight,
    recursiveTheta_eq_inv_nesterovWeight, inv_inv]
  ring

/-- At `j = 1`, `recursiveMomentum 1 = 0`. -/
theorem recursiveMomentum_one : recursiveMomentum 1 = 0 := by simp

/-- Every term of `recursiveMomentum` is nonnegative. -/
theorem recursiveMomentum_nonneg (j : ℕ) : 0 ≤ recursiveMomentum j := by
  cases j with
  | zero => simp
  | succ k =>
    rw [recursiveMomentum_succ_eq_nesterovWeight]
    exact div_nonneg (sub_nonneg.2 (TauCeti.one_le_nesterovWeight k))
      (TauCeti.nesterovWeight_pos (k + 1)).le

/-- For every `j ≥ 2`, `0 < recursiveMomentum j`. -/
theorem recursiveMomentum_pos_of_two_le {j : ℕ} (hj : 2 ≤ j) : 0 < recursiveMomentum j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [show k + 2 = (k + 1) + 1 by omega, recursiveMomentum_succ_eq_nesterovWeight]
  have hgt : 1 < TauCeti.nesterovWeight (k + 1) := by
    simpa [TauCeti.nesterovWeight_zero] using
      TauCeti.nesterovWeight_strictMono (Nat.succ_pos k)
  exact div_pos (sub_pos.2 hgt) (TauCeti.nesterovWeight_pos (k + 1 + 1))

/-- Every term of `recursiveMomentum` is strictly less than `1`. -/
theorem recursiveMomentum_lt_one (j : ℕ) : recursiveMomentum j < 1 := by
  cases j with
  | zero => simp
  | succ k =>
    rw [recursiveMomentum_succ_eq_nesterovWeight,
      div_lt_one (TauCeti.nesterovWeight_pos (k + 1))]
    have hlt := TauCeti.nesterovWeight_strictMono (Nat.lt_succ_self k)
    linarith

end NesterovWeightBridge

/-! ### Sharp asymptotic expansions and the recursive remainder discrepancy -/

section Asymptotics

/-- Exact algebraic remainder `originalMomentum j - (1 - 3 / j) = 6 / (j * (j + 2))` for `j ≠ 0`. -/
theorem originalMomentum_sub_one_sub_three_div {j : ℕ} (hj : j ≠ 0) :
    originalMomentum j - (1 - 3 / (j : ℝ)) = 6 / ((j : ℝ) * ((j : ℝ) + 2)) := by
  have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hj
  have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
  rw [originalMomentum_apply]
  field_simp
  ring

/-- The rational schedule `originalMomentum` satisfies `λ_j = 1 - 3 / j + O(1 / j^2)` as `j → ∞`. -/
theorem isBigO_originalMomentum_sub_inv_sq :
    (fun j : ℕ ↦ originalMomentum j - (1 - 3 / (j : ℝ))) =O[atTop]
      (fun j : ℕ ↦ 1 / (j : ℝ) ^ 2) := by
  refine IsBigO.of_bound 6 ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj0 : j ≠ 0 := Nat.pos_iff_ne_zero.1 hj
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 hj
  rw [originalMomentum_sub_one_sub_three_div hj0, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  have hden : (j : ℝ) ^ 2 ≤ (j : ℝ) * ((j : ℝ) + 2) := by nlinarith
  calc 6 / ((j : ℝ) * ((j : ℝ) + 2))
      ≤ 6 / (j : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ = 6 * (1 / (j : ℝ) ^ 2) := by ring

/-- The rational schedule `originalMomentum` satisfies `λ_j = 1 - 3 / j + o(1 / j)` as `j → ∞`. -/
theorem isLittleO_originalMomentum_sub_inv :
    (fun j : ℕ ↦ originalMomentum j - (1 - 3 / (j : ℝ))) =o[atTop]
      (fun j : ℕ ↦ 1 / (j : ℝ)) := by
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (6 / c)
  filter_upwards [eventually_ge_atTop (max 1 N)] with j hj
  have hj1 : 1 ≤ j := le_trans (le_max_left 1 N) hj
  have hjN : N ≤ j := le_trans (le_max_right 1 N) hj
  have hj0 : j ≠ 0 := Nat.pos_iff_ne_zero.1 hj1
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 hj1
  rw [originalMomentum_sub_one_sub_three_div hj0, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  have hcj : 6 < c * (j : ℝ) := by
    have hlt : 6 / c < (j : ℝ) := hN.trans_le (Nat.cast_le.2 hjN)
    linarith [(div_lt_iff₀ hc).1 hlt]
  have hden : (j : ℝ) ^ 2 ≤ (j : ℝ) * ((j : ℝ) + 2) := by nlinarith
  calc 6 / ((j : ℝ) * ((j : ℝ) + 2))
      ≤ 6 / (j : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ = (6 / (j : ℝ)) * (1 / (j : ℝ)) := by ring
    _ ≤ c * (1 / (j : ℝ)) := by
      gcongr
      exact (div_le_iff₀ hj_pos).2 hcj.le

/-- Linear upper bound `TauCeti.nesterovWeight k ≤ k + 1` for every `k : ℕ`. -/
theorem nesterovWeight_le_add_one (k : ℕ) : TauCeti.nesterovWeight k ≤ (k : ℝ) + 1 := by
  induction k with
  | zero => simp [TauCeti.nesterovWeight_zero]
  | succ k ih =>
    rw [TauCeti.nesterovWeight_succ, Nat.cast_add, Nat.cast_one]
    have ht_nonneg : 0 ≤ TauCeti.nesterovWeight k := (TauCeti.nesterovWeight_pos k).le
    have hrad : 1 + 4 * TauCeti.nesterovWeight k ^ 2 ≤ (2 * (k : ℝ) + 3) ^ 2 := by
      have hsq : TauCeti.nesterovWeight k ^ 2 ≤ ((k : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ ht_nonneg ih 2
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have hsqrt : Real.sqrt (1 + 4 * TauCeti.nesterovWeight k ^ 2) ≤ 2 * (k : ℝ) + 3 :=
      Real.sqrt_le_iff.2 ⟨by positivity, hrad⟩
    linarith

private lemma nesterovWeight_drift_step (k : ℕ) :
    (TauCeti.nesterovWeight (k + 1) - (((k + 1 : ℕ) : ℝ) + 2) / 2) -
        (TauCeti.nesterovWeight k - ((k : ℝ) + 2) / 2) =
      1 / (2 * (Real.sqrt (1 + 4 * TauCeti.nesterovWeight k ^ 2) +
        2 * TauCeti.nesterovWeight k)) := by
  rw [TauCeti.nesterovWeight_succ, Nat.cast_add, Nat.cast_one]
  set t := TauCeti.nesterovWeight k
  have ht_pos : 0 < t := TauCeti.nesterovWeight_pos k
  set s := Real.sqrt (1 + 4 * t ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs_sq : s ^ 2 = 1 + 4 * t ^ 2 := Real.sq_sqrt (by positivity)
  have hsum_ne : 2 * (s + 2 * t) ≠ 0 := by positivity
  rw [eq_div_iff hsum_ne]
  nlinarith [hs_sq]

private lemma inv_add_two_le_log_div (k : ℕ) :
    1 / ((k : ℝ) + 2) ≤ Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hexp := Real.add_one_le_exp (-(1 / ((k : ℝ) + 2)))
  have harg : -(1 / ((k : ℝ) + 2)) + 1 = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    field_simp; ring
  rw [harg] at hexp
  have hlog := Real.log_le_iff_le_exp (by positivity) |>.2 hexp
  have hinv : Real.log (((k : ℝ) + 1) / ((k : ℝ) + 2)) =
      -Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
    rw [Real.log_div hk1.ne' hk2.ne', Real.log_div hk2.ne' hk1.ne']
    ring
  linarith

private lemma log_div_le_inv_add_one (k : ℕ) :
    Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hexp := Real.add_one_le_exp (1 / ((k : ℝ) + 1))
  have harg : 1 / ((k : ℝ) + 1) + 1 = ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
    field_simp; ring
  rw [harg] at hexp
  exact (Real.log_le_iff_le_exp (by positivity)).2 hexp

private lemma nesterovWeight_drift_step_bounds (k : ℕ) :
    (1 / 10 : ℝ) * Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤
        (TauCeti.nesterovWeight (k + 1) - (((k + 1 : ℕ) : ℝ) + 2) / 2) -
          (TauCeti.nesterovWeight k - ((k : ℝ) + 2) / 2) ∧
      (TauCeti.nesterovWeight (k + 1) - (((k + 1 : ℕ) : ℝ) + 2) / 2) -
          (TauCeti.nesterovWeight k - ((k : ℝ) + 2) / 2) ≤
        1 / (4 * ((k : ℝ) + 2)) := by
  rw [nesterovWeight_drift_step k]
  set t := TauCeti.nesterovWeight k
  have ht_pos : 0 < t := TauCeti.nesterovWeight_pos k
  have ht_low : ((k : ℝ) + 2) / 2 ≤ t := TauCeti.half_add_two_le_nesterovWeight k
  have ht_up : t ≤ (k : ℝ) + 1 := nesterovWeight_le_add_one k
  set s := Real.sqrt (1 + 4 * t ^ 2)
  have hs_low : (k : ℝ) + 2 ≤ s := by
    refine (Real.le_sqrt (by positivity) (by positivity)).2 ?_
    have hsq : (((k : ℝ) + 2) / 2) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht_low 2
    linarith
  have hs_up : s ≤ 2 * (k : ℝ) + 3 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hsq : t ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := pow_le_pow_left₀ ht_pos.le ht_up 2
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  constructor
  · have hden_up : 2 * (s + 2 * t) ≤ 10 * ((k : ℝ) + 1) := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have h1 : 1 / (10 * ((k : ℝ) + 1)) ≤ 1 / (2 * (s + 2 * t)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hden_up
    have h2 : (1 / 10 : ℝ) * Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤
        1 / (10 * ((k : ℝ) + 1)) := by
      have hlog := log_div_le_inv_add_one k
      calc (1 / 10 : ℝ) * Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1))
          ≤ (1 / 10 : ℝ) * (1 / ((k : ℝ) + 1)) := by gcongr
        _ = 1 / (10 * ((k : ℝ) + 1)) := by field_simp
    exact h2.trans h1
  · have hden_low : 4 * ((k : ℝ) + 2) ≤ 2 * (s + 2 * t) := by linarith
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hden_low

/-- Sharp logarithmic upper bound `t_j - (j + 2) / 2 ≤ (1 / 4) * log (j + 1)` on the drift of
`TauCeti.nesterovWeight` above `(j + 2) / 2`. -/
theorem nesterovWeight_sub_half_add_two_le (j : ℕ) :
    TauCeti.nesterovWeight j - ((j : ℝ) + 2) / 2 ≤ (1 / 4 : ℝ) * Real.log ((j : ℝ) + 1) := by
  induction j with
  | zero => simp [TauCeti.nesterovWeight_zero]
  | succ k ih =>
    have hstep := (nesterovWeight_drift_step_bounds k).2
    have hlog := inv_add_two_le_log_div k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hstep_log : 1 / (4 * ((k : ℝ) + 2)) ≤
        (1 / 4 : ℝ) * (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) := by
      rw [← Real.log_div hk2.ne' hk1.ne']
      calc 1 / (4 * ((k : ℝ) + 2)) = (1 / 4 : ℝ) * (1 / ((k : ℝ) + 2)) := by field_simp
        _ ≤ (1 / 4 : ℝ) * Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by gcongr
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    linarith

/-- Logarithmic lower bound `(1 / 10) * log (j + 1) ≤ t_j - (j + 2) / 2` on the drift of
`TauCeti.nesterovWeight` above `(j + 2) / 2`. -/
theorem le_nesterovWeight_sub_half_add_two (j : ℕ) :
    (1 / 10 : ℝ) * Real.log ((j : ℝ) + 1) ≤ TauCeti.nesterovWeight j - ((j : ℝ) + 2) / 2 := by
  induction j with
  | zero => simp [TauCeti.nesterovWeight_zero]
  | succ k ih =>
    have hstep := (nesterovWeight_drift_step_bounds k).1
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [Real.log_div hk2.ne' hk1.ne'] at hstep
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    linarith

private lemma recursiveMomentum_succ_sub_decomp (k : ℕ) :
    recursiveMomentum (k + 1) - (1 - 3 / ((k + 1 : ℕ) : ℝ)) =
      (6 + 6 * (TauCeti.nesterovWeight (k + 1) - (((k + 1 : ℕ) : ℝ) + 2) / 2) -
        2 * ((k + 1 : ℕ) : ℝ) *
          ((TauCeti.nesterovWeight (k + 1) - (((k + 1 : ℕ) : ℝ) + 2) / 2) -
            (TauCeti.nesterovWeight k - ((k : ℝ) + 2) / 2))) /
        (2 * ((k + 1 : ℕ) : ℝ) * TauCeti.nesterovWeight (k + 1)) := by
  rw [recursiveMomentum_succ_eq_nesterovWeight k]
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have ht1_ne : TauCeti.nesterovWeight (k + 1) ≠ 0 := (TauCeti.nesterovWeight_pos (k + 1)).ne'
  push_cast at hk1_ne ⊢
  field_simp
  ring

private lemma recursiveMomentum_sub_bounds_of_pos {j : ℕ} (hj : 1 ≤ j) :
    (3 / 20 : ℝ) * Real.log ((j : ℝ) + 1) / (j : ℝ) ^ 2 ≤
        recursiveMomentum j - (1 - 3 / (j : ℝ)) ∧
      recursiveMomentum j - (1 - 3 / (j : ℝ)) ≤
        (6 + (3 / 2 : ℝ) * Real.log ((j : ℝ) + 1)) / (j : ℝ) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [recursiveMomentum_succ_sub_decomp k]
  set dj := TauCeti.nesterovWeight (k + 1) - (((k + 1 : ℕ) : ℝ) + 2) / 2
  set dk := TauCeti.nesterovWeight k - ((k : ℝ) + 2) / 2
  have hdj_low : (1 / 10 : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) + 1) ≤ dj :=
    le_nesterovWeight_sub_half_add_two (k + 1)
  have hdj_up : dj ≤ (1 / 4 : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) + 1) :=
    nesterovWeight_sub_half_add_two_le (k + 1)
  have hstep_pos : 0 ≤ dj - dk := by
    have hlow : (1 / 10 : ℝ) * Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤ dj - dk :=
      (nesterovWeight_drift_step_bounds k).1
    have hlog_nonneg : 0 ≤ Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) :=
      Real.log_nonneg (by rw [one_le_div (by positivity)]; linarith)
    linarith
  have hstep_up : 2 * ((k + 1 : ℕ) : ℝ) * (dj - dk) ≤ 1 / 2 := by
    have hup : dj - dk ≤ 1 / (4 * ((k : ℝ) + 2)) := (nesterovWeight_drift_step_bounds k).2
    have hj_pos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    calc 2 * ((k + 1 : ℕ) : ℝ) * (dj - dk)
        ≤ 2 * ((k + 1 : ℕ) : ℝ) * (1 / (4 * ((k : ℝ) + 2))) := by gcongr
      _ ≤ 1 / 2 := by
        push_cast
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith
  have hj_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have ht1_pos : 0 < TauCeti.nesterovWeight (k + 1) := TauCeti.nesterovWeight_pos (k + 1)
  have hlog_nonneg : 0 ≤ Real.log (((k + 1 : ℕ) : ℝ) + 1) :=
    Real.log_nonneg (by linarith)
  have ht_low : (((k + 1 : ℕ) : ℝ) + 2) / 2 ≤ TauCeti.nesterovWeight (k + 1) :=
    TauCeti.half_add_two_le_nesterovWeight (k + 1)
  have ht_up : TauCeti.nesterovWeight (k + 1) ≤ ((k + 1 : ℕ) : ℝ) + 1 :=
    nesterovWeight_le_add_one (k + 1)
  constructor
  · have hnum_low : (3 / 5 : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) + 1) ≤
        6 + 6 * dj - 2 * ((k + 1 : ℕ) : ℝ) * (dj - dk) := by linarith
    have hden_up : 2 * ((k + 1 : ℕ) : ℝ) * TauCeti.nesterovWeight (k + 1) ≤
        4 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have hj1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hj
      nlinarith
    calc (3 / 20 : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) ^ 2
        = ((3 / 5 : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) + 1)) /
            (4 * ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ ((3 / 5 : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) + 1)) /
            (2 * ((k + 1 : ℕ) : ℝ) * TauCeti.nesterovWeight (k + 1)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_up
      _ ≤ (6 + 6 * dj - 2 * ((k + 1 : ℕ) : ℝ) * (dj - dk)) /
            (2 * ((k + 1 : ℕ) : ℝ) * TauCeti.nesterovWeight (k + 1)) :=
          div_le_div_of_nonneg_right hnum_low (by positivity)
  · have hnum_up : 6 + 6 * dj - 2 * ((k + 1 : ℕ) : ℝ) * (dj - dk) ≤
        6 + (3 / 2 : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) + 1) := by nlinarith
    have hden_low : ((k + 1 : ℕ) : ℝ) ^ 2 ≤
        2 * ((k + 1 : ℕ) : ℝ) * TauCeti.nesterovWeight (k + 1) := by nlinarith
    calc (6 + 6 * dj - 2 * ((k + 1 : ℕ) : ℝ) * (dj - dk)) /
            (2 * ((k + 1 : ℕ) : ℝ) * TauCeti.nesterovWeight (k + 1))
        ≤ (6 + (3 / 2 : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) + 1)) /
            (2 * ((k + 1 : ℕ) : ℝ) * TauCeti.nesterovWeight (k + 1)) :=
          div_le_div_of_nonneg_right hnum_up (by positivity)
      _ ≤ (6 + (3 / 2 : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) + 1)) /
            ((k + 1 : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_low

/-- For the Su–Boyd–Candès recursive schedule, `j^2 * (recursiveMomentum j - (1 - 3 / j)) → +∞`
as `j → ∞` because of the `log j` growth in `TauCeti.nesterovWeight`. -/
theorem tendsto_mul_sq_recursiveMomentum_sub_atTop :
    Tendsto (fun j : ℕ ↦ (j : ℝ) ^ 2 * (recursiveMomentum j - (1 - 3 / (j : ℝ))))
      atTop atTop := by
  have hlog : Tendsto (fun j : ℕ ↦ (3 / 20 : ℝ) * Real.log ((j : ℝ) + 1)) atTop atTop := by
    refine Tendsto.const_mul_atTop (by norm_num) ?_
    exact Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 hj
  have hlow := (recursiveMomentum_sub_bounds_of_pos hj).1
  have hmul := mul_le_mul_of_nonneg_left hlow (sq_nonneg (j : ℝ))
  have hid : (j : ℝ) ^ 2 * ((3 / 20 : ℝ) * Real.log ((j : ℝ) + 1) / (j : ℝ) ^ 2) =
      (3 / 20 : ℝ) * Real.log ((j : ℝ) + 1) := by field_simp
  rwa [hid] at hmul

/-- **Refutation of literal $O(1 / j^2)$ for `recursiveMomentum` (line 525 discrepancy).**
Because `j^2 * (recursiveMomentum j - (1 - 3 / j)) → +∞`, `recursiveMomentum j - (1 - 3 / j)` is
not `O(1 / j^2)` as `j → ∞`. -/
theorem not_isBigO_recursiveMomentum_sub_inv_sq :
    ¬ ((fun j : ℕ ↦ recursiveMomentum j - (1 - 3 / (j : ℝ))) =O[atTop]
      (fun j : ℕ ↦ 1 / (j : ℝ) ^ 2)) := by
  intro hbig
  rw [isBigO_iff] at hbig
  obtain ⟨c, hc⟩ := hbig
  have hdiv := (tendsto_atTop.1 tendsto_mul_sq_recursiveMomentum_sub_atTop) (c + 1)
  obtain ⟨j, hj1, hj_bound, hj_gt⟩ :=
    (eventually_ge_atTop 1 |>.and (hc.and hdiv)).exists
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 hj1
  have hnonneg : 0 ≤ recursiveMomentum j - (1 - 3 / (j : ℝ)) := by
    have hlow := (recursiveMomentum_sub_bounds_of_pos hj1).1
    have hlog : 0 ≤ Real.log ((j : ℝ) + 1) := Real.log_nonneg (by linarith)
    exact le_trans (by positivity) hlow
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)] at hj_bound
  have hmul := mul_le_mul_of_nonneg_left hj_bound (sq_nonneg (j : ℝ))
  have hid : (j : ℝ) ^ 2 * (c * (1 / (j : ℝ) ^ 2)) = c := by field_simp
  rw [hid] at hmul
  linarith

/-- **Sharp logarithmic remainder bound for `recursiveMomentum`.** As `j → ∞`,
`recursiveMomentum j - (1 - 3 / j) = O((log j) / j^2)`. -/
theorem isBigO_recursiveMomentum_sub_log_div_sq :
    (fun j : ℕ ↦ recursiveMomentum j - (1 - 3 / (j : ℝ))) =O[atTop]
      (fun j : ℕ ↦ Real.log (j : ℝ) / (j : ℝ) ^ 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine IsBigO.of_bound (6 / Real.log 2 + 3) ?_
  filter_upwards [eventually_ge_atTop 2] with j hj
  have hj1 : 1 ≤ j := le_trans (by decide) hj
  have hj_real : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hj_pos : (0 : ℝ) < j := by positivity
  have hlogj_ge : Real.log 2 ≤ Real.log (j : ℝ) := Real.log_le_log zero_lt_two hj_real
  have hlogj_pos : 0 < Real.log (j : ℝ) := hlog2_pos.trans_le hlogj_ge
  have hlog1_pos : 0 < Real.log ((j : ℝ) + 1) := Real.log_pos (by linarith)
  have hb := recursiveMomentum_sub_bounds_of_pos hj1
  have hnonneg : 0 ≤ recursiveMomentum j - (1 - 3 / (j : ℝ)) :=
    le_trans (by positivity) hb.1
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
  have hlog_add : Real.log ((j : ℝ) + 1) ≤ 2 * Real.log (j : ℝ) := by
    have hle : (j : ℝ) + 1 ≤ 2 * (j : ℝ) := by linarith
    calc Real.log ((j : ℝ) + 1)
        ≤ Real.log (2 * (j : ℝ)) := Real.log_le_log (by positivity) hle
      _ = Real.log 2 + Real.log (j : ℝ) := Real.log_mul two_ne_zero hj_pos.ne'
      _ ≤ 2 * Real.log (j : ℝ) := by linarith
  have h6 : 6 ≤ (6 / Real.log 2) * Real.log (j : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    nlinarith
  calc recursiveMomentum j - (1 - 3 / (j : ℝ))
      ≤ (6 + (3 / 2 : ℝ) * Real.log ((j : ℝ) + 1)) / (j : ℝ) ^ 2 := hb.2
    _ ≤ ((6 / Real.log 2 + 3) * Real.log (j : ℝ)) / (j : ℝ) ^ 2 := by
        gcongr
        linarith
    _ = (6 / Real.log 2 + 3) * (Real.log (j : ℝ) / (j : ℝ) ^ 2) := by ring

/-- **Repaired first-order momentum expansion for `recursiveMomentum`.** As `j → ∞`,
`recursiveMomentum j = 1 - 3 / j + o(1 / j)`. -/
theorem isLittleO_recursiveMomentum_sub_inv :
    (fun j : ℕ ↦ recursiveMomentum j - (1 - 3 / (j : ℝ))) =o[atTop]
      (fun j : ℕ ↦ 1 / (j : ℝ)) := by
  refine isBigO_recursiveMomentum_sub_log_div_sq.trans_isLittleO ?_
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 / c) ^ 2)
  filter_upwards [eventually_ge_atTop (max 2 N)] with j hj
  have hj2 : 2 ≤ j := le_trans (le_max_left 2 N) hj
  have hjN : N ≤ j := le_trans (le_max_right 2 N) hj
  have hj_real : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  have hj_pos : (0 : ℝ) < j := by positivity
  have hlogj_pos : 0 < Real.log (j : ℝ) := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hlog_sqrt : Real.log (j : ℝ) ≤ 2 * Real.sqrt (j : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.2 hj_pos
    have hexp := Real.add_one_le_exp (Real.sqrt (j : ℝ) - 1)
    rw [sub_add_cancel] at hexp
    have h1 : Real.log (Real.sqrt (j : ℝ)) ≤ Real.sqrt (j : ℝ) - 1 :=
      (Real.log_le_iff_le_exp hsqrt_pos).2 hexp
    have h2 : Real.log (j : ℝ) = 2 * Real.log (Real.sqrt (j : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt hj_pos.le]
      rw [Real.log_pow, Nat.cast_ofNat]
    linarith
  have hsqrt_gt : 2 / c < Real.sqrt (j : ℝ) := by
    have hlt : (2 / c) ^ 2 < (j : ℝ) := hN.trans_le (Nat.cast_le.2 hjN)
    exact (Real.lt_sqrt (by positivity)).2 hlt
  have hdiv_le : Real.log (j : ℝ) / (j : ℝ) ≤ c := by
    rw [div_le_iff₀ hj_pos]
    have hmul : 2 * Real.sqrt (j : ℝ) < c * (j : ℝ) := by
      have hm := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).1 hsqrt_gt) (Real.sqrt_pos.2 hj_pos)
      calc 2 * Real.sqrt (j : ℝ)
          < (Real.sqrt (j : ℝ) * c) * Real.sqrt (j : ℝ) := hm
        _ = c * (Real.sqrt (j : ℝ) * Real.sqrt (j : ℝ)) := by ring
        _ = c * (j : ℝ) := by rw [Real.mul_self_sqrt hj_pos.le]
    linarith
  calc Real.log (j : ℝ) / (j : ℝ) ^ 2
      = (Real.log (j : ℝ) / (j : ℝ)) * (1 / (j : ℝ)) := by ring
    _ ≤ c * (1 / (j : ℝ)) := by gcongr

/-- For every tuning parameter `c : ℝ`, the constant schedule `constantMomentum c` fails the
dynamic acceleration condition `1 - 3 / j + o(1 / j)`. -/
theorem not_isLittleO_constantMomentum_sub_inv (c : ℝ) :
    ¬ ((fun j : ℕ ↦ constantMomentum c j - (1 - 3 / (j : ℝ))) =o[atTop]
      (fun j : ℕ ↦ 1 / (j : ℝ))) := by
  intro ho
  have h1 := (isLittleO_iff.1 ho) one_pos
  by_cases hc1 : c = 1
  · subst hc1
    obtain ⟨j, hj1, hjb⟩ := (eventually_ge_atTop 1 |>.and h1).exists
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 hj1
    simp only [constantMomentum_apply, sub_sub_cancel, one_mul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / j),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / j)] at hjb
    have hmul := mul_le_mul_of_nonneg_left hjb hj_pos.le
    have hid1 : (j : ℝ) * (3 / (j : ℝ)) = 3 := by field_simp
    have hid2 : (j : ℝ) * (1 / (j : ℝ)) = 1 := by field_simp
    linarith
  · have hpos : 0 < |c - 1| := abs_pos.2 (sub_ne_zero.2 hc1)
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / |c - 1|)
    obtain ⟨j, hjmax, hjb⟩ := (eventually_ge_atTop (max 1 N) |>.and h1).exists
    have hj1 : 1 ≤ j := le_trans (le_max_left 1 N) hjmax
    have hjN : N ≤ j := le_trans (le_max_right 1 N) hjmax
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 hj1
    simp only [constantMomentum_apply, one_mul, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / j)] at hjb
    have habs : |c - 1| ≤ 4 / (j : ℝ) := by
      have htri : |c - 1| ≤ |(c - 1) + 3 / (j : ℝ)| + |3 / (j : ℝ)| := by
        have hadd := abs_add_le ((c - 1) + 3 / (j : ℝ)) (-(3 / (j : ℝ)))
        rw [abs_neg] at hadd
        have hid : (c - 1 + 3 / (j : ℝ)) + -(3 / (j : ℝ)) = c - 1 := by ring
        rwa [hid] at hadd
      have hrew : c - (1 - 3 / (j : ℝ)) = (c - 1) + 3 / (j : ℝ) := by ring
      rw [hrew] at hjb
      rw [abs_of_pos (by positivity : (0 : ℝ) < 3 / j)] at htri
      calc |c - 1| ≤ |(c - 1) + 3 / (j : ℝ)| + 3 / (j : ℝ) := htri
        _ ≤ 1 / (j : ℝ) + 3 / (j : ℝ) := by linarith
        _ = 4 / (j : ℝ) := by ring
    have hgt : 4 < |c - 1| * (j : ℝ) := by
      have hlt : 4 / |c - 1| < (j : ℝ) := hN.trans_le (Nat.cast_le.2 hjN)
      have hm := (div_lt_iff₀ hpos).1 hlt
      linarith
    have hle : |c - 1| * (j : ℝ) ≤ 4 := (le_div_iff₀ hj_pos).1 habs
    linarith

end Asymptotics

/-! ### Continuous-time Nesterov ODE and Su–Boyd–Candès $O(1 / t^2)$ Lyapunov energy decay -/

section ContinuousNesterovODE

/-- The Su–Boyd–Candès continuous-time Nesterov damping coefficient `λ(t) = 3 / t`
(`\label{eq:nesterov}`, line 241). -/
def continuousNesterovCoeff (t : ℝ) : ℝ := 3 / t

/-- Unapplied defining formula for `Optimization.continuousNesterovCoeff`. -/
theorem continuousNesterovCoeff_def : continuousNesterovCoeff = fun t : ℝ ↦ 3 / t := rfl

/-- Evaluation formula for `Optimization.continuousNesterovCoeff`. -/
@[simp, grind =] theorem continuousNesterovCoeff_apply (t : ℝ) :
    continuousNesterovCoeff t = 3 / t := rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Su–Boyd–Candès continuous-time Lyapunov energy
`ℰ(t) = t^2 * (J(u(t)) - J(u^*)) + 2 * ‖u(t) - u^* + (t / 2) • u'(t)‖^2`. -/
def suBoydCandesEnergy (J : H → ℝ) (uStar : H) (u u' : ℝ → H) (t : ℝ) : ℝ :=
  t ^ 2 * (J (u t) - J uStar) + 2 * ‖u t - uStar + (t / 2) • u' t‖ ^ 2

/-- Unapplied defining formula for `Optimization.suBoydCandesEnergy`. -/
theorem suBoydCandesEnergy_def (J : H → ℝ) (uStar : H) (u u' : ℝ → H) :
    suBoydCandesEnergy J uStar u u' =
      fun t : ℝ ↦ t ^ 2 * (J (u t) - J uStar) + 2 * ‖u t - uStar + (t / 2) • u' t‖ ^ 2 := rfl

/-- Evaluation formula for `Optimization.suBoydCandesEnergy`. -/
@[simp, grind =] theorem suBoydCandesEnergy_apply (J : H → ℝ) (uStar : H) (u u' : ℝ → H) (t : ℝ) :
    suBoydCandesEnergy J uStar u u' t =
      t ^ 2 * (J (u t) - J uStar) + 2 * ‖u t - uStar + (t / 2) • u' t‖ ^ 2 := rfl

/-- At a global minimizer `uStar` (`IsMinOn J Set.univ uStar`), `suBoydCandesEnergy` is nonnegative
everywhere. -/
theorem suBoydCandesEnergy_nonneg_of_isMinOn {J : H → ℝ} {uStar : H}
    (hmin : IsMinOn J univ uStar) (u u' : ℝ → H) (t : ℝ) :
    0 ≤ suBoydCandesEnergy J uStar u u' t := by
  rw [suBoydCandesEnergy_apply]
  have hsub : 0 ≤ J (u t) - J uStar := sub_nonneg.2 (hmin (mem_univ (u t)))
  positivity

variable [CompleteSpace H]

/-- A trajectory `u : ℝ → H` with velocity `u'` and acceleration `u''` satisfies the
continuous-time Nesterov ODE `u''(t) + λ(t) • u'(t) + gradient J (u(t)) = 0` on `s : Set ℝ`
(`\label{eq:nesterov}`, line 239). -/
def IsContinuousNesterovODE (J : H → ℝ) (lam : ℝ → ℝ) (u u' u'' : ℝ → H) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt u (u' t) t ∧ HasDerivAt u' (u'' t) t ∧
    u'' t + lam t • u' t + gradient J (u t) = 0

/-- Defining formula for `Optimization.IsContinuousNesterovODE`. -/
theorem isContinuousNesterovODE_def (J : H → ℝ) (lam : ℝ → ℝ) (u u' u'' : ℝ → H) (s : Set ℝ) :
    IsContinuousNesterovODE J lam u u' u'' s =
      (∀ t ∈ s, HasDerivAt u (u' t) t ∧ HasDerivAt u' (u'' t) t ∧
        u'' t + lam t • u' t + gradient J (u t) = 0) := rfl

/-- Unfolding equivalence for `Optimization.IsContinuousNesterovODE`. -/
@[simp, grind =] theorem isContinuousNesterovODE_iff {J : H → ℝ} {lam : ℝ → ℝ}
    {u u' u'' : ℝ → H} {s : Set ℝ} :
    IsContinuousNesterovODE J lam u u' u'' s ↔
      ∀ t ∈ s, HasDerivAt u (u' t) t ∧ HasDerivAt u' (u'' t) t ∧
        u'' t + lam t • u' t + gradient J (u t) = 0 := Iff.rfl

/-- Exact time derivative of `suBoydCandesEnergy` along a solution of `IsContinuousNesterovODE`
with `continuousNesterovCoeff` (`λ(t) = 3 / t`) at any `t ∈ s` with `t ≠ 0`:
`ℰ'(t) = 2 * t * (J(u(t)) - J(u^*) - ⟪gradient J (u(t)), u(t) - u^*⟫_ℝ)`. -/
theorem hasDerivAt_suBoydCandesEnergy {J : H → ℝ} {u u' u'' : ℝ → H} {s : Set ℝ}
    (hJ_diff : Differentiable ℝ J)
    (hode : IsContinuousNesterovODE J continuousNesterovCoeff u u' u'' s)
    (uStar : H) {t : ℝ} (hts : t ∈ s) (ht0 : t ≠ 0) :
    HasDerivAt (suBoydCandesEnergy J uStar u u')
      (2 * t * (J (u t) - J uStar - ⟪gradient J (u t), u t - uStar⟫_ℝ)) t := by
  obtain ⟨hu, hu', heq⟩ := hode t hts
  rw [continuousNesterovCoeff_apply] at heq
  have hJu : HasDerivAt (fun τ ↦ J (u τ)) ⟪gradient J (u t), u' t⟫_ℝ t := by
    have hfderiv := (hJ_diff (u t)).hasGradientAt.hasFDerivAt
    simpa [Function.comp_def] using hfderiv.comp_hasDerivAt t hu
  have hterm1 : HasDerivAt (fun τ ↦ τ ^ 2 * (J (u τ) - J uStar))
      (2 * t * (J (u t) - J uStar) + t ^ 2 * ⟪gradient J (u t), u' t⟫_ℝ) t := by
    have hpow : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact hpow.mul (hJu.sub_const (J uStar))
  set w : ℝ → H := fun τ ↦ u τ - uStar + (τ / 2) • u' τ
  have hw_deriv : HasDerivAt w (-((t / 2) • gradient J (u t))) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const 2
    have hraw : HasDerivAt w (u' t + ((t / 2) • u'' t + (1 / 2 : ℝ) • u' t)) t :=
      (hu.sub_const uStar).add (hlin.smul hu')
    have hu''_eq : u'' t = -((3 / t) • u' t) - gradient J (u t) := by
      calc u'' t = (u'' t + (3 / t) • u' t + gradient J (u t)) -
            (3 / t) • u' t - gradient J (u t) := by abel
        _ = -((3 / t) • u' t) - gradient J (u t) := by rw [heq, zero_sub]
    refine hraw.congr_deriv ?_
    rw [hu''_eq, smul_sub, smul_neg, smul_smul]
    have hcoeff : t / 2 * (3 / t) = 3 / 2 := by field_simp
    rw [hcoeff]
    module
  have hnorm : HasDerivAt (fun τ ↦ 2 * ‖w τ‖ ^ 2)
      (-2 * t * ⟪gradient J (u t), u t - uStar⟫_ℝ - t ^ 2 * ⟪gradient J (u t), u' t⟫_ℝ) t := by
    have hinner := (hw_deriv.inner ℝ hw_deriv).const_mul 2
    have hfn : (fun τ ↦ 2 * ⟪w τ, w τ⟫_ℝ) = (fun τ ↦ 2 * ‖w τ‖ ^ 2) := by
      ext τ; rw [real_inner_self_eq_norm_sq]
    rw [hfn] at hinner
    refine hinner.congr_deriv ?_
    rw [real_inner_comm (w t), ← mul_two]
    dsimp only [w]
    rw [inner_neg_right, inner_smul_right, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm (u t - uStar), real_inner_comm (u' t)]
    ring
  have hsum : HasDerivAt (suBoydCandesEnergy J uStar u u')
      ((2 * t * (J (u t) - J uStar) + t ^ 2 * ⟪gradient J (u t), u' t⟫_ℝ) +
        (-2 * t * ⟪gradient J (u t), u t - uStar⟫_ℝ - t ^ 2 * ⟪gradient J (u t), u' t⟫_ℝ)) t :=
    hterm1.add hnorm
  exact hsum.congr_deriv (by ring)

/-- **Su–Boyd–Candès Lyapunov monotonicity (`line 255`).** For any convex differentiable objective
`J : H → ℝ`, any reference point `uStar : H`, and any trajectory solving `IsContinuousNesterovODE`
with `λ(t) = 3 / t` on `[t₀, ∞)` (`0 < t₀`), `suBoydCandesEnergy J uStar u u'` is antitone on
`[t₀, ∞)`. -/
theorem antitoneOn_suBoydCandesEnergy {J : H → ℝ} {u u' u'' : ℝ → H} {t₀ : ℝ}
    (hJ_conv : ConvexOn ℝ univ J) (hJ_diff : Differentiable ℝ J)
    (hode : IsContinuousNesterovODE J continuousNesterovCoeff u u' u'' (Ici t₀))
    (ht₀ : 0 < t₀) (uStar : H) :
    AntitoneOn (suBoydCandesEnergy J uStar u u') (Ici t₀) := by
  have htan := (PaperLib.Optimization.FirstOrder.convexOn_iff_tangent_le_of_hasGradientAt
    convex_univ (fun x _ ↦ (hJ_diff x).hasGradientAt)).mp hJ_conv
  have hd : ∀ t ∈ Ici t₀, HasDerivAt (suBoydCandesEnergy J uStar u u')
      (2 * t * (J (u t) - J uStar - ⟪gradient J (u t), u t - uStar⟫_ℝ)) t :=
    fun t ht ↦ hasDerivAt_suBoydCandesEnergy hJ_diff hode uStar ht (ht₀.trans_le ht).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ici t₀)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  have ht_mem : t ∈ Ici t₀ := interior_subset ht
  have ht_pos : 0 < t := ht₀.trans_le ht_mem
  rw [(hd t ht_mem).deriv]
  have hconv_step := htan (u t) (mem_univ _) uStar (mem_univ _)
  have hneg : J (u t) - J uStar - ⟪gradient J (u t), u t - uStar⟫_ℝ ≤ 0 := by
    have hflip : ⟪gradient J (u t), uStar - u t⟫_ℝ = -⟪gradient J (u t), u t - uStar⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg

/-- **Continuous-time $O(1 / t^2)$ upper bound (`line 255`).** Along any solution of
`IsContinuousNesterovODE` with `λ(t) = 3 / t` on `[t₀, ∞)` (`0 < t₀`), for every `t ≥ t₀`,
`J (u t) - J uStar ≤ suBoydCandesEnergy J uStar u u' t₀ / t ^ 2`. -/
theorem sub_le_suBoydCandesEnergy_div_sq {J : H → ℝ} {u u' u'' : ℝ → H} {t₀ t : ℝ}
    (hJ_conv : ConvexOn ℝ univ J) (hJ_diff : Differentiable ℝ J)
    (hode : IsContinuousNesterovODE J continuousNesterovCoeff u u' u'' (Ici t₀))
    (ht₀ : 0 < t₀) (uStar : H) (ht : t₀ ≤ t) :
    J (u t) - J uStar ≤ suBoydCandesEnergy J uStar u u' t₀ / t ^ 2 := by
  have ht_pos : 0 < t := ht₀.trans_le ht
  have hanti := antitoneOn_suBoydCandesEnergy hJ_conv hJ_diff hode ht₀ uStar
    (le_rfl : t₀ ∈ Ici t₀) ht ht
  rw [suBoydCandesEnergy_apply] at hanti
  rw [le_div_iff₀ (by positivity), mul_comm]
  linarith [sq_nonneg ‖u t - uStar + (t / 2) • u' t‖]

/-- **Two-sided $O(1 / t^2)$ suboptimality bound at a minimizer `uStar` (`line 255`).**
If `ConvexOn ℝ Set.univ J`, `Differentiable ℝ J`, `IsMinOn J Set.univ uStar`, and `u` solves
`IsContinuousNesterovODE J continuousNesterovCoeff u u' u'' (Set.Ici t₀)` with `0 < t₀`, then
`0 ≤ J (u t) - J uStar ≤ suBoydCandesEnergy J uStar u u' t₀ / t ^ 2` for all `t ≥ t₀`. -/
theorem sub_nonneg_and_le_suBoydCandesEnergy_div_sq {J : H → ℝ} {uStar : H} {u u' u'' : ℝ → H}
    {t₀ t : ℝ} (hJ_conv : ConvexOn ℝ univ J) (hJ_diff : Differentiable ℝ J)
    (hmin : IsMinOn J univ uStar)
    (hode : IsContinuousNesterovODE J continuousNesterovCoeff u u' u'' (Ici t₀))
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    0 ≤ J (u t) - J uStar ∧
      J (u t) - J uStar ≤ suBoydCandesEnergy J uStar u u' t₀ / t ^ 2 :=
  ⟨sub_nonneg.2 (hmin (mem_univ (u t))),
    sub_le_suBoydCandesEnergy_div_sq hJ_conv hJ_diff hode ht₀ uStar ht⟩

/-- **Asymptotic `O(1 / t^2)` convergence rate of continuous-time Nesterov acceleration
(`line 255`).** -/
theorem isBigO_sub_inv_sq_of_isContinuousNesterovODE {J : H → ℝ} {uStar : H} {u u' u'' : ℝ → H}
    {t₀ : ℝ} (hJ_conv : ConvexOn ℝ univ J) (hJ_diff : Differentiable ℝ J)
    (hmin : IsMinOn J univ uStar)
    (hode : IsContinuousNesterovODE J continuousNesterovCoeff u u' u'' (Ici t₀))
    (ht₀ : 0 < t₀) :
    (fun t : ℝ ↦ J (u t) - J uStar) =O[atTop] (fun t : ℝ ↦ 1 / t ^ 2) := by
  refine IsBigO.of_bound (suBoydCandesEnergy J uStar u u' t₀) ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  obtain ⟨hnonneg, hle⟩ :=
    sub_nonneg_and_le_suBoydCandesEnergy_div_sq hJ_conv hJ_diff hmin hode ht₀ ht
  have ht_pos : 0 < t := ht₀.trans_le ht
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
  rwa [div_eq_mul_one_div] at hle

end ContinuousNesterovODE

/-! ### Non-monotonicity ("temporary bumps") of discrete Nesterov gradient descent (`line 405`) -/

section DiscreteNonMonotonicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Coupled two-step state `(u_j, u_{j+1})` for Nesterov-accelerated gradient descent with
objective `J : H → ℝ`, momentum schedule `lam : ℕ → ℝ`, step size `h : ℝ`, and initial point
`u₀ : H`: `u_1 = u_0 - h • gradient J u_0`, and for `j ≥ 1`,
`v_j = u_j + lam j • (u_j - u_{j-1})`, `u_{j+1} = v_j - h • gradient J v_j`. -/
def nesterovGradState (J : H → ℝ) (lam : ℕ → ℝ) (h : ℝ) (u₀ : H) : ℕ → H × H
  | 0 => (u₀, u₀ - h • gradient J u₀)
  | k + 1 =>
    let p := nesterovGradState J lam h u₀ k
    let v := p.2 + lam (k + 1) • (p.2 - p.1)
    (p.2, v - h • gradient J v)

/-- Initial Nesterov gradient state `(u₀, u₀ - h • gradient J u₀)`. -/
@[simp, grind =] theorem nesterovGradState_zero (J : H → ℝ) (lam : ℕ → ℝ) (h : ℝ) (u₀ : H) :
    nesterovGradState J lam h u₀ 0 = (u₀, u₀ - h • gradient J u₀) := rfl

/-- Successor formula for `nesterovGradState`. -/
@[simp, grind =] theorem nesterovGradState_succ (J : H → ℝ) (lam : ℕ → ℝ) (h : ℝ) (u₀ : H)
    (k : ℕ) :
    nesterovGradState J lam h u₀ (k + 1) =
      let p := nesterovGradState J lam h u₀ k
      let v := p.2 + lam (k + 1) • (p.2 - p.1)
      (p.2, v - h • gradient J v) := rfl

/-- Recursive characterization of `Optimization.nesterovGradState`. -/
theorem nesterovGradState_def (J : H → ℝ) (lam : ℕ → ℝ) (h : ℝ) (u₀ : H) (j : ℕ) :
    nesterovGradState J lam h u₀ j =
      Nat.casesOn j (u₀, u₀ - h • gradient J u₀) fun k ↦
        let p := nesterovGradState J lam h u₀ k
        let v := p.2 + lam (k + 1) • (p.2 - p.1)
        (p.2, v - h • gradient J v) := by
  cases j <;> rfl

/-- Iterate sequence `u_j` of Nesterov-accelerated gradient descent starting from `u₀`. -/
def nesterovGradIter (J : H → ℝ) (lam : ℕ → ℝ) (h : ℝ) (u₀ : H) (j : ℕ) : H :=
  (nesterovGradState J lam h u₀ j).1

/-- Defining formula for `Optimization.nesterovGradIter`. -/
theorem nesterovGradIter_def (J : H → ℝ) (lam : ℕ → ℝ) (h : ℝ) (u₀ : H) (j : ℕ) :
    nesterovGradIter J lam h u₀ j = (nesterovGradState J lam h u₀ j).1 := rfl

private lemma nesterovGradState_snd (J : H → ℝ) (lam : ℕ → ℝ) (h : ℝ) (u₀ : H) (j : ℕ) :
    (nesterovGradState J lam h u₀ j).2 = nesterovGradIter J lam h u₀ (j + 1) := rfl

/-- Initial iterate `nesterovGradIter J lam h u₀ 0 = u₀`. -/
@[simp, grind =] theorem nesterovGradIter_zero (J : H → ℝ) (lam : ℕ → ℝ) (h : ℝ) (u₀ : H) :
    nesterovGradIter J lam h u₀ 0 = u₀ := rfl

/-- First iterate `nesterovGradIter J lam h u₀ 1 = u₀ - h • gradient J u₀`. -/
@[simp, grind =] theorem nesterovGradIter_one (J : H → ℝ) (lam : ℕ → ℝ) (h : ℝ) (u₀ : H) :
    nesterovGradIter J lam h u₀ 1 = u₀ - h • gradient J u₀ := rfl

/-- Accelerated step recurrence for `nesterovGradIter` (`k + 2`, i.e. `j = k + 1 ≥ 1`). -/
@[simp, grind =] theorem nesterovGradIter_add_two (J : H → ℝ) (lam : ℕ → ℝ) (h : ℝ) (u₀ : H)
    (k : ℕ) :
    nesterovGradIter J lam h u₀ (k + 2) =
      let v := nesterovGradIter J lam h u₀ (k + 1) +
        lam (k + 1) • (nesterovGradIter J lam h u₀ (k + 1) - nesterovGradIter J lam h u₀ k)
      v - h • gradient J v := rfl

end DiscreteNonMonotonicity

section QuadraticNonMonotonicity

/-- Canonical `1`-smooth `1`-strongly convex scalar quadratic objective `J(x) = (1 / 2) * x ^ 2`
(corresponding to the 1D least-squares cost `(y - G(u))^2 / (2 Γ)` with `y = 0, Γ = 1, G = id`). -/
def quadraticHalf (x : ℝ) : ℝ := (1 / 2 : ℝ) * x ^ 2

/-- Unapplied defining formula for `Optimization.quadraticHalf`. -/
theorem quadraticHalf_def : quadraticHalf = fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 := rfl

/-- Evaluation formula for `Optimization.quadraticHalf`. -/
@[simp, grind =] theorem quadraticHalf_apply (x : ℝ) : quadraticHalf x = (1 / 2 : ℝ) * x ^ 2 := rfl

/-- Exact gradient `gradient quadraticHalf x = x` for all `x : ℝ`. -/
@[simp, grind =] theorem gradient_quadraticHalf (x : ℝ) : gradient quadraticHalf x = x := by
  have hd : HasDerivAt quadraticHalf x x := by
    have hp : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) ((1 / 2 : ℝ) * (2 * x ^ 1)) x :=
      (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)
    exact hp.congr_deriv (by ring)
  exact hd.hasGradientAt'.gradient

/-- **Monotonicity of unaccelerated gradient descent (`constantMomentum 0`, line 405 contrast).**
For every step size `0 ≤ h ≤ 2` (in particular all `0 < h ≤ 1`) and every initial point `u₀ : ℝ`,
unaccelerated gradient descent is monotonically non-increasing in `quadraticHalf`. -/
theorem antitone_quadraticHalf_nesterovGradIter_zero {h : ℝ} (hh0 : 0 ≤ h) (hh2 : h ≤ 2)
    (u₀ : ℝ) :
    Antitone (fun j : ℕ ↦
      quadraticHalf (nesterovGradIter quadraticHalf (constantMomentum 0) h u₀ j)) := by
  have hstep : ∀ j : ℕ,
      nesterovGradIter quadraticHalf (constantMomentum 0) h u₀ (j + 1) =
        (1 - h) * nesterovGradIter quadraticHalf (constantMomentum 0) h u₀ j := by
    intro j
    cases j with
    | zero =>
      simp only [Nat.zero_add, nesterovGradIter_one, nesterovGradIter_zero,
        gradient_quadraticHalf, smul_eq_mul]
      ring
    | succ k =>
      rw [show k + 1 + 1 = k + 2 by omega, nesterovGradIter_add_two]
      simp only [constantMomentum_apply, gradient_quadraticHalf, smul_eq_mul]
      ring
  refine antitone_nat_of_succ_le fun j ↦ ?_
  rw [hstep j, quadraticHalf_apply, quadraticHalf_apply, mul_pow]
  have hsq : (1 - h) ^ 2 ≤ 1 := by nlinarith
  have hu_sq : 0 ≤ nesterovGradIter quadraticHalf (constantMomentum 0) h u₀ j ^ 2 := sq_nonneg _
  nlinarith

/-- **Universal overshoot bump on `quadraticHalf` (`line 405`).** For any momentum schedule `lam`
with `lam 1 = 0`, `0 < lam 2`, and `0 < lam 3`, the valid step size `h = 1 / (1 + lam 2) ∈ (0, 1)`
drives the iterate from any `u₀ ≠ 0` to the exact minimizer `u 3 = 0` (`quadraticHalf (u 3) = 0`)
and then overshoots to `u 4 ≠ 0`, producing a strict objective increase
`quadraticHalf (u 3) < quadraticHalf (u 4)`. -/
theorem quadraticHalf_nesterovGradIter_three_lt_four {lam : ℕ → ℝ}
    (h1 : lam 1 = 0) (h2 : 0 < lam 2) (h3 : 0 < lam 3) {u₀ : ℝ} (hu₀ : u₀ ≠ 0) :
    let h := 1 / (1 + lam 2)
    0 < h ∧ h < 1 ∧
      quadraticHalf (nesterovGradIter quadraticHalf lam h u₀ 3) <
        quadraticHalf (nesterovGradIter quadraticHalf lam h u₀ 4) := by
  intro h
  have h1lam2 : 1 < 1 + lam 2 := by linarith
  have hh_pos : 0 < h := div_pos one_pos (by linarith)
  have hh_lt : h < 1 := (div_lt_one (by linarith)).2 h1lam2
  set r := 1 - h
  have hr_eq : r = lam 2 / (1 + lam 2) := by
    simp only [r, h]
    field_simp
    ring
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hu1 : nesterovGradIter quadraticHalf lam h u₀ 1 = r * u₀ := by
    simp only [nesterovGradIter_one, gradient_quadraticHalf, smul_eq_mul, r]
    ring
  have hu2 : nesterovGradIter quadraticHalf lam h u₀ 2 = r ^ 2 * u₀ := by
    rw [nesterovGradIter_add_two quadraticHalf lam h u₀ 0]
    simp only [Nat.zero_add, h1, nesterovGradIter_zero, hu1, gradient_quadraticHalf, smul_eq_mul]
    simp only [r]; ring
  have hv2 : r ^ 2 * u₀ + lam 2 * (r ^ 2 * u₀ - r * u₀) = 0 := by
    rw [hr_eq]
    field_simp
    ring
  have hu3 : nesterovGradIter quadraticHalf lam h u₀ 3 = 0 := by
    rw [nesterovGradIter_add_two quadraticHalf lam h u₀ 1]
    simp only [Nat.reduceAdd, hu1, hu2, smul_eq_mul, hv2, gradient_quadraticHalf, mul_zero,
      sub_zero]
  have hu4 : nesterovGradIter quadraticHalf lam h u₀ 4 = -(lam 3 * r ^ 3 * u₀) := by
    rw [nesterovGradIter_add_two quadraticHalf lam h u₀ 2]
    simp only [Nat.reduceAdd, hu2, hu3, smul_eq_mul, gradient_quadraticHalf]
    simp only [r]; ring
  refine ⟨hh_pos, hh_lt, ?_⟩
  rw [hu3, hu4, quadraticHalf_apply, quadraticHalf_apply]
  have hne : -(lam 3 * r ^ 3 * u₀) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero (mul_ne_zero h3.ne' (pow_ne_zero 3 hr_pos.ne')) hu₀)
  have hsq_pos : 0 < (-(lam 3 * r ^ 3 * u₀)) ^ 2 := sq_pos_of_ne_zero hne
  linarith

/-- Explicit temporary bump at standard step size `h = 1 / 2` for `originalMomentum` starting from
`u₀ = 1`: `quadraticHalf (u 5) < quadraticHalf (u 6)`. -/
theorem quadraticHalf_nesterovGradIter_originalMomentum_five_lt_six :
    quadraticHalf (nesterovGradIter quadraticHalf originalMomentum (1 / 2) 1 5) <
      quadraticHalf (nesterovGradIter quadraticHalf originalMomentum (1 / 2) 1 6) := by
  have hu1 : nesterovGradIter quadraticHalf originalMomentum (1 / 2) 1 1 = 1 / 2 := by
    simp only [nesterovGradIter_one, gradient_quadraticHalf, smul_eq_mul]; norm_num
  have hu2 : nesterovGradIter quadraticHalf originalMomentum (1 / 2) 1 2 = 1 / 4 := by
    rw [nesterovGradIter_add_two _ _ _ _ 0]
    simp only [Nat.zero_add, nesterovGradIter_zero, hu1, originalMomentum_apply,
      gradient_quadraticHalf, smul_eq_mul]
    norm_num
  have hu3 : nesterovGradIter quadraticHalf originalMomentum (1 / 2) 1 3 = 3 / 32 := by
    rw [nesterovGradIter_add_two _ _ _ _ 1]
    simp only [Nat.reduceAdd, hu1, hu2, originalMomentum_apply, gradient_quadraticHalf,
      smul_eq_mul]
    norm_num
  have hu4 : nesterovGradIter quadraticHalf originalMomentum (1 / 2) 1 4 = 1 / 64 := by
    rw [nesterovGradIter_add_two _ _ _ _ 2]
    simp only [Nat.reduceAdd, hu2, hu3, originalMomentum_apply, gradient_quadraticHalf,
      smul_eq_mul]
    norm_num
  have hu5 : nesterovGradIter quadraticHalf originalMomentum (1 / 2) 1 5 = -3 / 256 := by
    rw [nesterovGradIter_add_two _ _ _ _ 3]
    simp only [Nat.reduceAdd, hu3, hu4, originalMomentum_apply, gradient_quadraticHalf,
      smul_eq_mul]
    norm_num
  have hu6 : nesterovGradIter quadraticHalf originalMomentum (1 / 2) 1 6 = -7 / 512 := by
    rw [nesterovGradIter_add_two _ _ _ _ 4]
    simp only [Nat.reduceAdd, hu4, hu5, originalMomentum_apply, gradient_quadraticHalf,
      smul_eq_mul]
    norm_num
  rw [hu5, hu6, quadraticHalf_apply, quadraticHalf_apply]
  norm_num

/-- With valid step size `h = 1 / 2 ∈ (0, 1]`, Nesterov-accelerated gradient descent with
`originalMomentum` on `quadraticHalf` is not monotonically non-increasing. -/
theorem not_antitone_quadraticHalf_originalMomentum :
    ¬ Antitone (fun j : ℕ ↦
      quadraticHalf (nesterovGradIter quadraticHalf originalMomentum (1 / 2) 1 j)) := by
  intro hanti
  have hle := hanti (by decide : (5 : ℕ) ≤ 6)
  exact not_lt_of_ge hle quadraticHalf_nesterovGradIter_originalMomentum_five_lt_six

/-- Nesterov-accelerated gradient descent with `recursiveMomentum` on `quadraticHalf` admits a valid
step size `0 < h ≤ 1` for which `quadraticHalf (u 3) < quadraticHalf (u 4)`, so the cost sequence
is not monotonically non-increasing (`line 405`). -/
theorem exists_bump_quadraticHalf_recursiveMomentum :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧
      quadraticHalf (nesterovGradIter quadraticHalf recursiveMomentum h 1 3) <
        quadraticHalf (nesterovGradIter quadraticHalf recursiveMomentum h 1 4) ∧
      ¬ Antitone (fun j : ℕ ↦
        quadraticHalf (nesterovGradIter quadraticHalf recursiveMomentum h 1 j)) := by
  obtain ⟨hh_pos, hh_lt, hbump⟩ :=
    quadraticHalf_nesterovGradIter_three_lt_four recursiveMomentum_one
      (recursiveMomentum_pos_of_two_le (by decide))
      (recursiveMomentum_pos_of_two_le (by decide)) one_ne_zero
  refine ⟨1 / (1 + recursiveMomentum 2), hh_pos, hh_lt.le, hbump, fun hanti ↦ ?_⟩
  exact not_lt_of_ge (hanti (by decide : (3 : ℕ) ≤ 4)) hbump

end QuadraticNonMonotonicity

end Papers.arxiv_2501_08779
