/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, Jalal Fadili, Dang-Khoa
   Nguyen, "The Iterates of Nesterov's Accelerated Algorithm Converge in The Critical Regimes",
   arXiv:2510.22715, https://arxiv.org/abs/2510.22715. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22715.LyapunovBoundedness

import PaperLib.Optimization.FirstOrder.AcceleratedProximal
import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Weak Convergence of Algorithm 1 Iterates in the Critical and Subquadratic Regimes

This module formalizes Section 2.3 of `arXiv:2510.22715` (`nesterovcriticalregimes20251030.tex`),
establishing the algebraic energy-difference and squared-distance identities, the Stolz–Cesàro
limit of `R_k = h_{z,k} - h_{v,k}`, uniqueness of weak cluster points, weak convergence of the
Algorithm 1 iterates `(x_k)_{k ≥ 0}` in both the critical regimes (`Theorem 1`) and the weaker
subquadratic regime (`Remark 3(iii)`), and weak convergence of the extrapolated Ravine sequence
`(y_k)_{k ≥ 1}` (`Remark 3(i)`).

## Main declarations

* `Papers.arxiv_2510_22715.halfNormSqDiff`, `Papers.arxiv_2510_22715.anchorEnergyDiff`,
  `Papers.arxiv_2510_22715.energyDiff`, `Papers.arxiv_2510_22715.distSqDiff`: half squared
  distance `h_{z,k} = (1 / 2) * ‖x k - z‖ ^ 2`, Lyapunov energy difference
  `D_k = E_{λ,z,k} - E_{λ,v,k}`, and squared-distance difference `R_k = h_{z,k} - h_{v,k}`.
* `Papers.arxiv_2510_22715.lyapunovEnergy_eq_add_halfNormSqDiff`,
  `Papers.arxiv_2510_22715.distSqDiff_eq_inner_add_half_norm_sq`,
  `Papers.arxiv_2510_22715.distSqDiff_succ_sub`,
  `Papers.arxiv_2510_22715.anchorEnergyDiff_eq_inner_add_distSqDiff`,
  `Papers.arxiv_2510_22715.anchorEnergyDiff_eq_distSqDiff_add_sub_one_mul`: algebraic
  identities `\eqref{eq:Eh}`, `\eqref{eq:R:x}`, `\eqref{eq:dR}`, and `\eqref{eq:D:E:R}`.
* `Papers.arxiv_2510_22715.cumWeight_mul_distSqDiff_succ`,
  `Papers.arxiv_2510_22715.distSqDiff_succ_eq_div_cumWeight`,
  `Papers.arxiv_2510_22715.tendsto_distSqDiff_of_stolz_cesaro`,
  `Papers.arxiv_2510_22715.tendsto_distSqDiff_of_subquadratic`: telescoping identity and
  convergence `R_k → D_*` via Stolz–Cesàro and via the direct difference recurrence.
* `Papers.arxiv_2510_22715.eq_of_weak_subseq_tendsto_of_tendsto_distSqDiff`,
  `Papers.arxiv_2510_22715.tendsto_weakSpace_of_isBounded_of_subseq_unique`: uniqueness of weak
  cluster points and full weak convergence from norm boundedness and cluster-point uniqueness.
* `Papers.arxiv_2510_22715.div_two_mul_norm_smul_sub_grad_sq_le_bregman_defect`,
  `Papers.arxiv_2510_22715.tendsto_apply_accelIter_optVal_of_isSubquadratic`,
  `Papers.arxiv_2510_22715.tendsto_weakSpace_accelIter`,
  `Papers.arxiv_2510_22715.tendsto_weakSpace_accelIter_nesterov`,
  `Papers.arxiv_2510_22715.tendsto_weakSpace_accelIter_chambolleDossal_three`,
  `Papers.arxiv_2510_22715.tendsto_weakSpace_accelIter_of_isSubquadratic`,
  `Papers.arxiv_2510_22715.tendsto_weakSpace_extrapIter`: **Theorem 1**,
  its Nesterov and Chambolle–Dossal specializations, its subquadratic generalization
  (`Remark 3(iii)`), and weak convergence of the extrapolated Ravine iterates (`Remark 3(i)`).

## Source correspondence

Read against `arXiv:2510.22715` (`nesterovcriticalregimes20251030.tex`):

* `\eqref{defi:h}`, `\eqref{eq:Eh}` (Section 2.3, lines 350–360): `halfNormSqDiff`,
  `lyapunovEnergy_eq_add_halfNormSqDiff`.
* `\label{maintheorem}`, `\eqref{defi:D}`, `\eqref{defi:R}`, `\eqref{eq:R:x}`, `\eqref{eq:dR}`,
  `\eqref{eq:D:E:R}` (Section 2.3, Theorem 1, lines 362–456): `energyDiff`, `distSqDiff`,
  `energyDiff_eq_anchorEnergyDiff`, `distSqDiff_eq_inner_add_half_norm_sq`,
  `distSqDiff_eq_inner_sub_half_norm_sq`, `distSqDiff_succ_sub`,
  `anchorEnergyDiff_eq_inner_add_distSqDiff`, `cumWeight_mul_distSqDiff_succ`,
  `distSqDiff_succ_eq_div_cumWeight`, `tendsto_distSqDiff_of_stolz_cesaro`,
  `eq_of_weak_subseq_tendsto_of_tendsto_distSqDiff`,
  `tendsto_weakSpace_of_isBounded_of_subseq_unique`, `tendsto_weakSpace_accelIter`,
  `tendsto_weakSpace_accelIter_nesterov`, `tendsto_weakSpace_accelIter_chambolleDossal_three`.
* `\label{little-o}` (Section 2.3, Remark 3(i), (iii), (iv), lines 458–498):
  `tendsto_weakSpace_extrapIter`, `tendsto_apply_accelIter_optVal_of_isSubquadratic`,
  `tendsto_weakSpace_accelIter_of_isSubquadratic`,
  `anchorEnergyDiff_eq_distSqDiff_add_sub_one_mul`, `tendsto_distSqDiff_of_subquadratic`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2510_22715

/-! ### Algebraic energy-difference and squared-distance identities -/

section Identities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Half squared distance `h_{z,k} = (1 / 2) * ‖x k - z‖ ^ 2` (`\eqref{defi:h}`). -/
def halfNormSqDiff (x : ℕ → H) (z : H) (k : ℕ) : ℝ :=
  (1 / 2) * ‖x k - z‖ ^ 2

omit [InnerProductSpace ℝ H] in
/-- Defining formula for `Papers.arxiv_2510_22715.halfNormSqDiff`. -/
theorem halfNormSqDiff_def (x : ℕ → H) (z : H) (k : ℕ) :
    halfNormSqDiff x z k = (1 / 2) * ‖x k - z‖ ^ 2 := rfl

/-- Decomposition `\eqref{eq:Eh}` of `lyapunovEnergy` in terms of `halfNormSqDiff`. -/
theorem lyapunovEnergy_eq_add_halfNormSqDiff (f : H → ℝ) (lam : ℝ) (t : ℕ → ℝ) (x : ℕ → H)
    (z : H) (k : ℕ) :
    lyapunovEnergy f lam t x z k =
      lam * t k ^ 2 * (f (x k) - optVal f) +
        (1 / 2) * (t k - 1) ^ 2 * ‖x k - x (k - 1)‖ ^ 2 +
        (t k - 1) * ⟪x k - x (k - 1), x k - z⟫ +
        halfNormSqDiff x z k := by
  have hsplit : anchorSeq t x k - z = (t k - 1) • (x k - x (k - 1)) + (x k - z) := by
    rw [anchorSeq_eq_sub_one_smul_add]
    abel
  have hnorm : ‖anchorSeq t x k - z‖ ^ 2 =
      (t k - 1) ^ 2 * ‖x k - x (k - 1)‖ ^ 2 +
        2 * (t k - 1) * ⟪x k - x (k - 1), x k - z⟫ + ‖x k - z‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left]
    ring
  rw [lyapunovEnergy_def, halfNormSqDiff_def, hnorm]
  ring

/-- Anchor squared-distance difference `(1 / 2) * ‖z_k - z‖ ^ 2 - (1 / 2) * ‖z_k - v‖ ^ 2`. -/
def anchorEnergyDiff (t : ℕ → ℝ) (x : ℕ → H) (z v : H) (k : ℕ) : ℝ :=
  (1 / 2) * ‖anchorSeq t x k - z‖ ^ 2 - (1 / 2) * ‖anchorSeq t x k - v‖ ^ 2

/-- Defining formula for `Papers.arxiv_2510_22715.anchorEnergyDiff`. -/
theorem anchorEnergyDiff_def (t : ℕ → ℝ) (x : ℕ → H) (z v : H) (k : ℕ) :
    anchorEnergyDiff t x z v k =
      (1 / 2) * ‖anchorSeq t x k - z‖ ^ 2 - (1 / 2) * ‖anchorSeq t x k - v‖ ^ 2 := rfl

/-- Lyapunov energy difference `D_k = E_{λ,z,k} - E_{λ,v,k}` (`\eqref{defi:D}`). -/
def energyDiff (f : H → ℝ) (lam : ℝ) (t : ℕ → ℝ) (x : ℕ → H) (z v : H) (k : ℕ) : ℝ :=
  lyapunovEnergy f lam t x z k - lyapunovEnergy f lam t x v k

/-- Defining formula for `Papers.arxiv_2510_22715.energyDiff`. -/
theorem energyDiff_def (f : H → ℝ) (lam : ℝ) (t : ℕ → ℝ) (x : ℕ → H) (z v : H) (k : ℕ) :
    energyDiff f lam t x z v k =
      lyapunovEnergy f lam t x z k - lyapunovEnergy f lam t x v k := rfl

/-- The potential-energy terms cancel in `energyDiff`, leaving `anchorEnergyDiff`. -/
theorem energyDiff_eq_anchorEnergyDiff (f : H → ℝ) (lam : ℝ) (t : ℕ → ℝ) (x : ℕ → H)
    (z v : H) (k : ℕ) :
    energyDiff f lam t x z v k = anchorEnergyDiff t x z v k := by
  rw [energyDiff_def, lyapunovEnergy_def, lyapunovEnergy_def, anchorEnergyDiff_def]
  ring

/-- Squared-distance difference `R_k = h_{z,k} - h_{v,k}` (`\eqref{defi:R}`). -/
def distSqDiff (x : ℕ → H) (z v : H) (k : ℕ) : ℝ :=
  halfNormSqDiff x z k - halfNormSqDiff x v k

omit [InnerProductSpace ℝ H] in
/-- Defining formula for `Papers.arxiv_2510_22715.distSqDiff`. -/
theorem distSqDiff_def (x : ℕ → H) (z v : H) (k : ℕ) :
    distSqDiff x z v k = halfNormSqDiff x z k - halfNormSqDiff x v k := rfl

/-- Inner-product representation `\eqref{eq:R:x}`: `R_k = ⟪x_k - v, v - z⟫ + (1 / 2) * ‖v - z‖ ^ 2`.
-/
theorem distSqDiff_eq_inner_add_half_norm_sq (x : ℕ → H) (z v : H) (k : ℕ) :
    distSqDiff x z v k = ⟪x k - v, v - z⟫ + (1 / 2) * ‖v - z‖ ^ 2 := by
  have hsplit : x k - z = (x k - v) + (v - z) := by abel
  rw [distSqDiff_def, halfNormSqDiff_def, halfNormSqDiff_def, hsplit, norm_add_sq_real]
  ring

/-- Symmetric inner-product representation `R_k = ⟪x_k - z, v - z⟫ - (1 / 2) * ‖v - z‖ ^ 2`. -/
theorem distSqDiff_eq_inner_sub_half_norm_sq (x : ℕ → H) (z v : H) (k : ℕ) :
    distSqDiff x z v k = ⟪x k - z, v - z⟫ - (1 / 2) * ‖v - z‖ ^ 2 := by
  have hsplit : x k - v = (x k - z) - (v - z) := by abel
  rw [distSqDiff_eq_inner_add_half_norm_sq, hsplit, inner_sub_left, real_inner_self_eq_norm_sq]
  ring

/-- First difference `\eqref{eq:dR}`: `R_{k+1} - R_k = ⟪x_{k+1} - x_k, v - z⟫`. -/
theorem distSqDiff_succ_sub (x : ℕ → H) (z v : H) (k : ℕ) :
    distSqDiff x z v (k + 1) - distSqDiff x z v k = ⟪x (k + 1) - x k, v - z⟫ := by
  rw [distSqDiff_eq_inner_add_half_norm_sq, distSqDiff_eq_inner_add_half_norm_sq,
    add_sub_add_right_eq_sub, ← inner_sub_left, sub_sub_sub_cancel_right]

/-- Backward difference `R_k - R_{k-1} = ⟪x_k - x_{k-1}, v - z⟫` for `k ≥ 1`. -/
theorem distSqDiff_sub_pred (x : ℕ → H) (z v : H) {k : ℕ} (hk : 1 ≤ k) :
    distSqDiff x z v k - distSqDiff x z v (k - 1) = ⟪x k - x (k - 1), v - z⟫ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa only [Nat.add_sub_cancel] using distSqDiff_succ_sub x z v m

/-- Cauchy–Schwarz bound `|R_{k+1} - R_k| ≤ ‖x_{k+1} - x_k‖ * ‖v - z‖`. -/
theorem abs_distSqDiff_succ_sub_le (x : ℕ → H) (z v : H) (k : ℕ) :
    |distSqDiff x z v (k + 1) - distSqDiff x z v k| ≤ ‖x (k + 1) - x k‖ * ‖v - z‖ := by
  rw [distSqDiff_succ_sub]
  exact abs_real_inner_le_norm _ _

/-- Vanishing velocity `x_{k+1} - x_k → 0` implies `R_{k+1} - R_k → 0`. -/
theorem tendsto_distSqDiff_succ_sub_zero {x : ℕ → H}
    (hvel : Filter.Tendsto (fun k ↦ x (k + 1) - x k) Filter.atTop (nhds 0)) (z v : H) :
    Filter.Tendsto (fun k ↦ distSqDiff x z v (k + 1) - distSqDiff x z v k)
      Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Filter.Tendsto (fun k ↦ ‖x (k + 1) - x k‖ * ‖v - z‖) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using (tendsto_zero_iff_norm_tendsto_zero.1 hvel).mul_const ‖v - z‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards with k
    exact norm_nonneg _
  · filter_upwards with k
    simpa only [Real.norm_eq_abs] using abs_distSqDiff_succ_sub_le x z v k

/-- Energy-difference identity `\eqref{eq:D:E:R}`:
`D_k = (t_k - 1) * ⟪x_k - x_{k-1}, v - z⟫ + R_k`. -/
theorem anchorEnergyDiff_eq_inner_add_distSqDiff (t : ℕ → ℝ) (x : ℕ → H) (z v : H) (k : ℕ) :
    anchorEnergyDiff t x z v k = (t k - 1) * ⟪x k - x (k - 1), v - z⟫ + distSqDiff x z v k := by
  have h1 : (1 / 2) * ‖anchorSeq t x k - z‖ ^ 2 =
      (1 / 2) * (t k - 1) ^ 2 * ‖x k - x (k - 1)‖ ^ 2 +
        (t k - 1) * ⟪x k - x (k - 1), x k - z⟫ + halfNormSqDiff x z k := by
    have hs : anchorSeq t x k - z = (t k - 1) • (x k - x (k - 1)) + (x k - z) := by
      rw [anchorSeq_eq_sub_one_smul_add]; abel
    rw [hs, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, halfNormSqDiff_def]
    ring
  have h2 : (1 / 2) * ‖anchorSeq t x k - v‖ ^ 2 =
      (1 / 2) * (t k - 1) ^ 2 * ‖x k - x (k - 1)‖ ^ 2 +
        (t k - 1) * ⟪x k - x (k - 1), x k - v⟫ + halfNormSqDiff x v k := by
    have hs : anchorSeq t x k - v = (t k - 1) • (x k - x (k - 1)) + (x k - v) := by
      rw [anchorSeq_eq_sub_one_smul_add]; abel
    rw [hs, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, halfNormSqDiff_def]
    ring
  have hsub : ⟪x k - x (k - 1), x k - z⟫ - ⟪x k - x (k - 1), x k - v⟫ =
      ⟪x k - x (k - 1), v - z⟫ := by
    rw [← inner_sub_right, sub_sub_sub_cancel_left]
  rw [anchorEnergyDiff_def, distSqDiff_def, h1, h2]
  linear_combination (t k - 1) * hsub

/-- First-order difference recurrence (`Remark 3(iv)`) for `k ≥ 1`:
`D_k = R_k + (t_k - 1) * (R_k - R_{k-1})`. -/
theorem anchorEnergyDiff_eq_distSqDiff_add_sub_one_mul (t : ℕ → ℝ) (x : ℕ → H) (z v : H)
    {k : ℕ} (hk : 1 ≤ k) :
    anchorEnergyDiff t x z v k =
      distSqDiff x z v k + (t k - 1) * (distSqDiff x z v k - distSqDiff x z v (k - 1)) := by
  rw [anchorEnergyDiff_eq_inner_add_distSqDiff, distSqDiff_sub_pred x z v hk]
  ring

/-! ### Telescoping identity and Stolz–Cesàro convergence of `R_k` -/

/-- One-step weighted recurrence in the critical regimes (`1 ≤ k`):
`s_{k+1} R_{k+1} = s_k R_k + t_{k+1} (D_{k+1} + θ (R_{k+1} - R_k))`. -/
theorem cumWeight_mul_distSqDiff_succ {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t)
    (x : ℕ → H) (z v : H) {k : ℕ} (hk : 1 ≤ k) :
    cumWeight θ t (k + 1) * distSqDiff x z v (k + 1) =
      cumWeight θ t k * distSqDiff x z v k +
        t (k + 1) * (anchorEnergyDiff t x z v (k + 1) +
          θ * (distSqDiff x z v (k + 1) - distSqDiff x z v k)) := by
  have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have hD := anchorEnergyDiff_eq_distSqDiff_add_sub_one_mul t x z v hk1
  simp only [Nat.add_sub_cancel] at hD
  have hsq := ht.sq_sub_sq hk
  rw [cumWeight_def, cumWeight_def, hD]
  linear_combination (distSqDiff x z v k) * hsq

/-- Exact telescoped representation of `R_{k+1}` (`1 ≤ k`) in the critical regimes
(Section 2.3, lines 430–432). -/
theorem distSqDiff_succ_eq_div_cumWeight {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t)
    (x : ℕ → H) (z v : H) {k : ℕ} (hk : 1 ≤ k) :
    distSqDiff x z v (k + 1) =
      (θ * (distSqDiff x z v 0 - distSqDiff x z v 1) - anchorEnergyDiff t x z v 1) /
        cumWeight θ t (k + 1) +
      (cumWeight θ t 1 * distSqDiff x z v 1 +
        ∑ i ∈ Finset.Icc 1 (k + 1),
          t i * (anchorEnergyDiff t x z v i +
            θ * (distSqDiff x z v i - distSqDiff x z v (i - 1)))) /
        cumWeight θ t (k + 1) := by
  have htel : ∀ m : ℕ, 1 ≤ m →
      cumWeight θ t (m + 1) * distSqDiff x z v (m + 1) =
        cumWeight θ t 1 * distSqDiff x z v 1 +
          ∑ i ∈ Finset.Icc 1 m,
            t (i + 1) * (anchorEnergyDiff t x z v (i + 1) +
              θ * (distSqDiff x z v (i + 1) - distSqDiff x z v i)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero =>
        rw [Finset.Icc_self, Finset.sum_singleton]
        exact cumWeight_mul_distSqDiff_succ ht x z v le_rfl
      | succ p =>
        have hp1 : 1 ≤ p + 1 := Nat.succ_le_succ (Nat.zero_le p)
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ p + 2), ← add_assoc, ← ih hp1]
        exact cumWeight_mul_distSqDiff_succ ht x z v (by omega : 1 ≤ p + 2)
  have hshift : ∑ i ∈ Finset.Icc 1 (k + 1),
      t i * (anchorEnergyDiff t x z v i +
        θ * (distSqDiff x z v i - distSqDiff x z v (i - 1))) =
      t 1 * (anchorEnergyDiff t x z v 1 +
        θ * (distSqDiff x z v 1 - distSqDiff x z v 0)) +
      ∑ i ∈ Finset.Icc 1 k,
        t (i + 1) * (anchorEnergyDiff t x z v (i + 1) +
          θ * (distSqDiff x z v (i + 1) - distSqDiff x z v i)) := by
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        rw [Finset.Icc_self, Finset.sum_singleton,
          Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
      | succ n =>
        have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 3), ih hn1,
          Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 2), add_assoc]
        simp
  have hs_ne : cumWeight θ t (k + 1) ≠ 0 := (ht.cumWeight_pos (by omega : 1 ≤ k + 1)).ne'
  have hcomb : cumWeight θ t (k + 1) * distSqDiff x z v (k + 1) =
      (θ * (distSqDiff x z v 0 - distSqDiff x z v 1) - anchorEnergyDiff t x z v 1) +
      (cumWeight θ t 1 * distSqDiff x z v 1 +
        ∑ i ∈ Finset.Icc 1 (k + 1),
          t i * (anchorEnergyDiff t x z v i +
            θ * (distSqDiff x z v i - distSqDiff x z v (i - 1)))) := by
    rw [htel k hk, hshift, ht.one_eq]
    ring
  rw [← add_div, eq_div_iff hs_ne, mul_comm]
  exact hcomb

/-- **Stolz–Cesàro limit of `R_k` in the critical regimes:** when `D_k → DStar` and
`x_{k+1} - x_k → 0`, `distSqDiff x z v k → DStar`. -/
theorem tendsto_distSqDiff_of_stolz_cesaro {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t)
    {x : ℕ → H} (hvel : Filter.Tendsto (fun k ↦ x (k + 1) - x k) Filter.atTop (nhds 0))
    {z v : H} {DStar : ℝ}
    (hD : Filter.Tendsto (anchorEnergyDiff t x z v) Filter.atTop (nhds DStar)) :
    Filter.Tendsto (distSqDiff x z v) Filter.atTop (nhds DStar) := by
  let b : ℕ → ℝ := fun n ↦ cumWeight θ t (n + 1)
  let c : ℝ := θ * (distSqDiff x z v 0 - distSqDiff x z v 1) - anchorEnergyDiff t x z v 1
  let a : ℕ → ℝ := fun n ↦ cumWeight θ t 1 * distSqDiff x z v 1 +
    ∑ i ∈ Finset.Icc 1 (n + 1),
      t i * (anchorEnergyDiff t x z v i +
        θ * (distSqDiff x z v i - distSqDiff x z v (i - 1)))
  have hb_mono : StrictMono b := ht.strictMono_cumWeight_succ
  have hb_top : Filter.Tendsto b Filter.atTop Filter.atTop :=
    ht.tendsto_cumWeight_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  have hincr_lim : Filter.Tendsto
      (fun n : ℕ ↦ anchorEnergyDiff t x z v (n + 2) +
        θ * (distSqDiff x z v (n + 2) - distSqDiff x z v (n + 1)))
      Filter.atTop (nhds DStar) := by
    have hD2 : Filter.Tendsto (fun n : ℕ ↦ anchorEnergyDiff t x z v (n + 2))
        Filter.atTop (nhds DStar) :=
      hD.comp (Filter.tendsto_add_atTop_nat 2)
    have hdR2 : Filter.Tendsto
        (fun n : ℕ ↦ distSqDiff x z v (n + 2) - distSqDiff x z v (n + 1))
        Filter.atTop (nhds 0) :=
      (tendsto_distSqDiff_succ_sub_zero hvel z v).comp (Filter.tendsto_add_atTop_nat 1)
    simpa only [mul_zero, add_zero] using hD2.add (hdR2.const_mul θ)
  have hquot_lim : Filter.Tendsto
      (fun n : ℕ ↦ (b (n + 1) - b n)⁻¹ • (a (n + 1) - a n))
      Filter.atTop (nhds DStar) := by
    refine hincr_lim.congr fun n ↦ ?_
    have hb_diff : b (n + 1) - b n = t (n + 2) := by
      dsimp only [b]
      rw [ht.cumWeight_succ (by omega : 1 ≤ n + 1)]
      ring
    have ha_diff : a (n + 1) - a n =
        t (n + 2) * (anchorEnergyDiff t x z v (n + 2) +
          θ * (distSqDiff x z v (n + 2) - distSqDiff x z v (n + 1))) := by
      dsimp only [a]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 2), ← add_assoc, add_sub_cancel_left]
      simp only [Nat.add_sub_cancel]
    have ht_ne : t (n + 2) ≠ 0 := (ht.pos (by omega : 1 ≤ n + 2)).ne'
    rw [hb_diff, ha_diff, smul_eq_mul, inv_mul_cancel_left₀ ht_ne]
  have hsc : Filter.Tendsto (fun n : ℕ ↦ (b n)⁻¹ • a n) Filter.atTop (nhds DStar) :=
    Filter.tendsto_stolz_cesaro_atTop hb_mono hb_top hquot_lim
  have hc_lim : Filter.Tendsto (fun n : ℕ ↦ c / b n) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hb_top
  have hsucc_lim : Filter.Tendsto (fun n : ℕ ↦ distSqDiff x z v (n + 1))
      Filter.atTop (nhds DStar) := by
    have hsum : Filter.Tendsto (fun n : ℕ ↦ c / b n + a n / b n) Filter.atTop (nhds DStar) := by
      simpa only [zero_add, smul_eq_mul, div_eq_inv_mul] using hc_lim.add hsc
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (distSqDiff_succ_eq_div_cumWeight ht x z v hn).symm
  exact (Filter.tendsto_add_atTop_iff_nat 1).1 hsucc_lim

/-- Direct recurrence proof (`Remark 3(iv)`) that `distSqDiff x z v k → DStar` for any
subquadratic weight sequence `hs : IsSubquadraticWeightSeq t`. -/
theorem tendsto_distSqDiff_of_subquadratic {t : ℕ → ℝ} (hs : IsSubquadraticWeightSeq t)
    (x : ℕ → H) {z v : H} {DStar : ℝ}
    (hD : Filter.Tendsto (anchorEnergyDiff t x z v) Filter.atTop (nhds DStar)) :
    Filter.Tendsto (distSqDiff x z v) Filter.atTop (nhds DStar) :=
  tendsto_of_sub_smul_recurrence (fun _ hk ↦ hs.one_le hk) hs.tendsto_sum_inv_atTop
    (fun _ hk ↦ anchorEnergyDiff_eq_distSqDiff_add_sub_one_mul t x z v hk) hD

end Identities

/-! ### Uniqueness of weak cluster points and full weak convergence -/

section WeakLimits

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma tendsto_inner_of_tendsto_toWeakSpace {u : ℕ → H} {z : H}
    (hu : Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) Filter.atTop (nhds (toWeakSpace ℝ H z)))
    (w : H) : Filter.Tendsto (fun n ↦ ⟪u n, w⟫) Filter.atTop (nhds ⟪z, w⟫) := by
  have heval := WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ w)
  have hcomp := (heval.tendsto (toWeakSpace ℝ H z)).comp hu
  change Filter.Tendsto (fun n ↦ ⟪w, u n⟫) Filter.atTop (nhds ⟪w, z⟫) at hcomp
  simpa only [real_inner_comm w] using hcomp

/-- If `distSqDiff x z v` converges to `DStar` while `x` has subsequences converging weakly to `z`
and `v` respectively, then `v = z`. -/
theorem eq_of_weak_subseq_tendsto_of_tendsto_distSqDiff {x : ℕ → H} {z v : H} {DStar : ℝ}
    (hR : Filter.Tendsto (distSqDiff x z v) Filter.atTop (nhds DStar))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hz : Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n))) Filter.atTop
      (nhds (toWeakSpace ℝ H z)))
    (hv : Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x (ψ n))) Filter.atTop
      (nhds (toWeakSpace ℝ H v))) : v = z := by
  have hRz : Filter.Tendsto (fun n ↦ distSqDiff x z v (φ n)) Filter.atTop (nhds DStar) :=
    hR.comp hφ.tendsto_atTop
  have hRv : Filter.Tendsto (fun n ↦ distSqDiff x z v (ψ n)) Filter.atTop (nhds DStar) :=
    hR.comp hψ.tendsto_atTop
  have hinner_z : Filter.Tendsto (fun n ↦ ⟪x (φ n) - v, v - z⟫ + (1 / 2) * ‖v - z‖ ^ 2)
      Filter.atTop (nhds (⟪z - v, v - z⟫ + (1 / 2) * ‖v - z‖ ^ 2)) := by
    have h1 := (tendsto_inner_of_tendsto_toWeakSpace hz (v - z)).sub_const ⟪v, v - z⟫
    simp_rw [← inner_sub_left] at h1
    exact h1.add_const _
  have hinner_v : Filter.Tendsto (fun n ↦ ⟪x (ψ n) - v, v - z⟫ + (1 / 2) * ‖v - z‖ ^ 2)
      Filter.atTop (nhds (⟪v - v, v - z⟫ + (1 / 2) * ‖v - z‖ ^ 2)) := by
    have h1 := (tendsto_inner_of_tendsto_toWeakSpace hv (v - z)).sub_const ⟪v, v - z⟫
    simp_rw [← inner_sub_left] at h1
    exact h1.add_const _
  simp_rw [← distSqDiff_eq_inner_add_half_norm_sq] at hinner_z hinner_v
  have hDz : DStar = -(1 / 2) * ‖v - z‖ ^ 2 := by
    have heq := tendsto_nhds_unique hRz hinner_z
    have hzv : ⟪z - v, v - z⟫ = -‖v - z‖ ^ 2 := by
      rw [show z - v = -(v - z) by abel, inner_neg_left, real_inner_self_eq_norm_sq]
    linarith
  have hDv : DStar = (1 / 2) * ‖v - z‖ ^ 2 := by
    have heq := tendsto_nhds_unique hRv hinner_v
    rw [sub_self, inner_zero_left, zero_add] at heq
    exact heq
  have hnorm_sq : ‖v - z‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_sq))

variable [CompleteSpace H]

/-- A norm-bounded sequence in a real Hilbert space whose weak subsequential limits are all equal
to `z` converges weakly to `z`. -/
theorem tendsto_weakSpace_of_isBounded_of_subseq_unique {x : ℕ → H}
    (hbdd : Bornology.IsBounded (Set.range x)) {z : H}
    (huniq : ∀ (φ : ℕ → ℕ) (v : H), StrictMono φ →
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n))) Filter.atTop
        (nhds (toWeakSpace ℝ H v)) → v = z) :
    Filter.Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) Filter.atTop (nhds (toWeakSpace ℝ H z)) := by
  rw [tendsto_atTop_nhds]
  intro U hzU hU_open
  by_contra! hnot
  have hfreq : ∃ᶠ k in Filter.atTop, toWeakSpace ℝ H (x k) ∉ U := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hkN, hkU⟩ := hnot N
    exact ⟨k, hkN, hkU⟩
  obtain ⟨φ, hφ_mono, hφ_notU⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hbdd_sub : Bornology.IsBounded (Set.range (x ∘ φ)) :=
    hbdd.subset (Set.range_comp_subset_range φ x)
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range (x ∘ φ))) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd_sub
  obtain ⟨v, ψ, hψ_mono, hlim⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ Set.mem_range_self n
  have hvz : v = z := huniq (φ ∘ ψ) v (hφ_mono.comp hψ_mono) hlim
  have hclosed : IsClosed (Uᶜ : Set (WeakSpace ℝ H)) := isClosed_compl_iff.2 hU_open
  have hmem_compl : toWeakSpace ℝ H v ∈ (Uᶜ : Set (WeakSpace ℝ H)) :=
    hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ hφ_notU (ψ n))
  rw [hvz] at hmem_compl
  exact hmem_compl hzU

end WeakLimits

/-! ### Subquadratic boundedness and Theorem 1 weak convergence -/

section MainTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Anchor bound `‖z_k - z‖ ≤ √(2 * E_{λ,z,1})` for `k ≥ 1` under `IsSubquadraticWeightSeq t`. -/
theorem norm_anchorSeq_sub_le_of_isSubquadratic {L : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L)
    (hs : IsSubquadraticWeightSeq t) {z : H} (hz : IsMinOn f Set.univ z) (x₀ x₁ : H)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖anchorSeq t (accelIter f (momentumParam t) lam x₀ x₁) k - z‖ ≤
      Real.sqrt (2 * lyapunovEnergy f lam t (accelIter f (momentumParam t) lam x₀ x₁) z 1) := by
  set x := accelIter f (momentumParam t) lam x₀ x₁
  have hE : lyapunovEnergy f lam t x z k ≤ lyapunovEnergy f lam t x z 1 :=
    antitoneOn_lyapunovEnergy_of_isSubquadratic hf_conv hf_smooth hL hlam₀ hlam₁ hs hz x₀ x₁
      (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hk) hk
  have hsub : 0 ≤ f (x k) - optVal f := sub_nonneg.2 (optVal_le_of_isMinOn hz (x k))
  have hterm : 0 ≤ lam * t k ^ 2 * (f (x k) - optVal f) := by positivity
  have hsq : ‖anchorSeq t x k - z‖ ^ 2 ≤ 2 * lyapunovEnergy f lam t x z 1 := by
    rw [lyapunovEnergy_def] at hE
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- Boundedness of iterates (`Remark 3(iii)`) under the subquadratic condition
`hs : IsSubquadraticWeightSeq t`. -/
theorem isBounded_range_accelIter_of_isSubquadratic {L : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hargmin : {z : H | IsMinOn f Set.univ z}.Nonempty)
    (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L) (hs : IsSubquadraticWeightSeq t) (x₀ x₁ : H) :
    Bornology.IsBounded (Set.range (accelIter f (momentumParam t) lam x₀ x₁)) := by
  obtain ⟨z, hz⟩ := hargmin
  set x := accelIter f (momentumParam t) lam x₀ x₁
  set C := max ‖x₀ - z‖ (Real.sqrt (2 * lyapunovEnergy f lam t x z 1))
  have hbound : ∀ k : ℕ, ‖x k - z‖ ≤ C := by
    intro k
    induction k with
    | zero =>
      dsimp only [x]
      rw [accelIter_zero]
      exact le_max_left _ _
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have htk_pos : 0 < t (m + 1) := hs.pos hm1
      have htk_ne : t (m + 1) ≠ 0 := htk_pos.ne'
      have ha_nonneg : 0 ≤ 1 - (t (m + 1))⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ (hs.one_le hm1))
      have hb_nonneg : 0 ≤ (t (m + 1))⁻¹ := inv_nonneg.2 htk_pos.le
      have hab : (1 - (t (m + 1))⁻¹) + (t (m + 1))⁻¹ = 1 := sub_add_cancel 1 _
      have hconv_id : x (m + 1) - z =
          (1 - (t (m + 1))⁻¹) • (x m - z) + (t (m + 1))⁻¹ • (anchorSeq t x (m + 1) - z) := by
        have hstep := eq_one_sub_inv_smul_add_inv_smul_anchorSeq htk_ne x (k := m + 1)
        simp only [Nat.add_sub_cancel] at hstep
        calc
          x (m + 1) - z =
              ((1 - (t (m + 1))⁻¹) • x m + (t (m + 1))⁻¹ • anchorSeq t x (m + 1)) -
                ((1 - (t (m + 1))⁻¹) + (t (m + 1))⁻¹) • z := by rw [← hstep, hab, one_smul]
          _ = (1 - (t (m + 1))⁻¹) • (x m - z) +
                (t (m + 1))⁻¹ • (anchorSeq t x (m + 1) - z) := by
              rw [add_smul, smul_sub, smul_sub]
              abel
      have hz_bd : ‖anchorSeq t x (m + 1) - z‖ ≤ C :=
        (norm_anchorSeq_sub_le_of_isSubquadratic hf_conv hf_smooth hL hlam₀ hlam₁ hs hz x₀ x₁
          hm1).trans (le_max_right _ _)
      calc
        ‖x (m + 1) - z‖ ≤
            ‖(1 - (t (m + 1))⁻¹) • (x m - z)‖ +
              ‖(t (m + 1))⁻¹ • (anchorSeq t x (m + 1) - z)‖ := by
          rw [hconv_id]; exact norm_add_le _ _
        _ = (1 - (t (m + 1))⁻¹) * ‖x m - z‖ +
              (t (m + 1))⁻¹ * ‖anchorSeq t x (m + 1) - z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha_nonneg, Real.norm_of_nonneg hb_nonneg]
        _ ≤ (1 - (t (m + 1))⁻¹) * C + (t (m + 1))⁻¹ * C :=
          add_le_add (mul_le_mul_of_nonneg_left ih ha_nonneg)
            (mul_le_mul_of_nonneg_left hz_bd hb_nonneg)
        _ = C := by rw [← add_mul, hab, one_mul]
  refine (Metric.isBounded_iff_subset_closedBall z).2 ⟨C, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hbound k

/-- Velocity decay `x_{k+1} - x_k → 0` under `IsSubquadraticWeightSeq t` when `t_k → +∞`. -/
theorem tendsto_accelIter_sub_pred_zero_of_isSubquadratic {L : ℝ} {f : H → ℝ} {t : ℕ → ℝ}
    {lam : ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f)) (hL : 0 < L)
    (hargmin : {z : H | IsMinOn f Set.univ z}.Nonempty) (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L)
    (hs : IsSubquadraticWeightSeq t) (ht_top : Filter.Tendsto t Filter.atTop Filter.atTop)
    (x₀ x₁ : H) :
    Filter.Tendsto
      (fun k ↦ accelIter f (momentumParam t) lam x₀ x₁ (k + 1) -
        accelIter f (momentumParam t) lam x₀ x₁ k)
      Filter.atTop (nhds 0) := by
  obtain ⟨z, hz⟩ := hargmin
  set x := accelIter f (momentumParam t) lam x₀ x₁
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall z).1
    (isBounded_range_accelIter_of_isSubquadratic hf_conv hf_smooth hL ⟨z, hz⟩ hlam₀ hlam₁ hs x₀ x₁)
  set C := Real.sqrt (2 * lyapunovEnergy f lam t x z 1) + max R 0
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Filter.Tendsto (fun k : ℕ ↦ C / t (k + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (ht_top.comp (Filter.tendsto_add_atTop_nat 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards with k
    exact norm_nonneg _
  · filter_upwards with k
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have htk : 0 < t (k + 1) := hs.pos hk1
    have hsmul : t (k + 1) • (x (k + 1) - x k) =
        (anchorSeq t x (k + 1) - z) - (x k - z) := by
      rw [anchorSeq_def]
      simp only [Nat.add_sub_cancel]
      abel
    have hxk_bd : ‖x k - z‖ ≤ max R 0 := by
      have hm := Metric.mem_closedBall.1 (hR (Set.mem_range_self k))
      rw [dist_eq_norm] at hm
      exact hm.trans (le_max_left R 0)
    have hz_bd : ‖anchorSeq t x (k + 1) - z‖ ≤ Real.sqrt (2 * lyapunovEnergy f lam t x z 1) :=
      norm_anchorSeq_sub_le_of_isSubquadratic hf_conv hf_smooth hL hlam₀ hlam₁ hs hz x₀ x₁ hk1
    have hprod : t (k + 1) * ‖x (k + 1) - x k‖ ≤ C := by
      calc
        t (k + 1) * ‖x (k + 1) - x k‖ = ‖t (k + 1) • (x (k + 1) - x k)‖ := by
          rw [norm_smul, Real.norm_of_nonneg htk.le]
        _ = ‖(anchorSeq t x (k + 1) - z) - (x k - z)‖ := by rw [hsmul]
        _ ≤ ‖anchorSeq t x (k + 1) - z‖ + ‖x k - z‖ := norm_sub_le _ _
        _ ≤ C := add_le_add hz_bd hxk_bd
    exact (le_div_iff₀ htk).2 (by linarith)

/-- Complement-Bregman Lipschitz-gradient defect bound for convex `L`-smooth `f`:
`(1 / (2 * L)) * ‖(L • x - ∇ f x) - (L • y - ∇ f y)‖ ^ 2 ≤
  (L / 2) * ‖y - x‖ ^ 2 - (f y - f x - ⟪∇ f x, y - x⟫)`. -/
theorem div_two_mul_norm_smul_sub_grad_sq_le_bregman_defect {L : ℝ} {f : H → ℝ}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f)) (x y : H) :
    1 / (2 * L) * ‖(L • x - ∇ f x) - (L • y - ∇ f y)‖ ^ 2 ≤
      L / 2 * ‖y - x‖ ^ 2 - (f y - f x - ⟪∇ f x, y - x⟫) := by
  let h : H → ℝ := fun u ↦ L * (‖u‖ ^ 2 / 2) - f u
  have hh_deriv : ∀ u : H, HasFDerivAt h (innerSL ℝ (L • u - ∇ f u)) u := by
    intro u
    have hd1 : HasFDerivAt (fun v : H ↦ L * (‖v‖ ^ 2 / 2)) (L • innerSL ℝ u) u :=
      (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt u).const_smul L
    have hd : HasFDerivAt h (L • innerSL ℝ u - innerSL ℝ (∇ f u)) u :=
      hd1.sub (hf_smooth.hasFDerivAt u)
    refine hd.congr_fderiv ?_
    ext v
    simp only [sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, inner_sub_left,
      real_inner_smul_left]
  have hh_id : ∀ u v : H,
      h v - h u - ⟪L • u - ∇ f u, v - u⟫ =
        L / 2 * ‖v - u‖ ^ 2 - (f v - f u - ⟪∇ f u, v - u⟫) := by
    intro u v
    have hnorm : ‖v - u‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, u⟫ + ‖u‖ ^ 2 := norm_sub_sq_real v u
    have hinner : ⟪L • u - ∇ f u, v - u⟫ =
        L * ⟪v, u⟫ - L * ‖u‖ ^ 2 - ⟪∇ f u, v - u⟫ := by
      rw [inner_sub_left, real_inner_smul_left, inner_sub_right, real_inner_comm u v,
        real_inner_self_eq_norm_sq]
      ring
    dsimp only [h]
    rw [hnorm, hinner]
    ring
  have hh_conv : ConvexOn ℝ Set.univ h := by
    refine TauCeti.convexOn_univ_of_forall_add_inner_le (g := fun u ↦ L • u - ∇ f u) fun u v ↦ ?_
    have hsm := hf_smooth.apply_le_add_inner_add_div_norm_sq u v
    linarith [hh_id u v]
  have hh_ub : ∀ u v : H, h v ≤ h u + ⟪L • u - ∇ f u, v - u⟫ + L / 2 * ‖v - u‖ ^ 2 := by
    intro u v
    have hcv := hf_conv.add_inner_le_of_hasFDerivAt (hf_smooth.hasFDerivAt u) v
    linarith [hh_id u v]
  have hbh := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hh_conv hh_deriv hh_ub x y
  rw [norm_sub_rev (L • y - ∇ f y) (L • x - ∇ f x)] at hbh
  linarith [hh_id x y]

private lemma lyapunovEnergy_succ_add_defect_le {L : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hlam₀ : 0 < lam) (hs : IsSubquadraticWeightSeq t) {z : H} (hz : IsMinOn f Set.univ z)
    (x₀ x₁ : H) {k : ℕ} (hk : 1 ≤ k) :
    lyapunovEnergy f lam t (accelIter f (momentumParam t) lam x₀ x₁) z (k + 1) +
        lam * t (k + 1) ^ 2 *
          (L / 2 * ‖accelIter f (momentumParam t) lam x₀ x₁ (k + 1) -
              extrapIter f (momentumParam t) lam x₀ x₁ k‖ ^ 2 -
            (f (accelIter f (momentumParam t) lam x₀ x₁ (k + 1)) -
              f (extrapIter f (momentumParam t) lam x₀ x₁ k) -
              ⟪∇ f (extrapIter f (momentumParam t) lam x₀ x₁ k),
                accelIter f (momentumParam t) lam x₀ x₁ (k + 1) -
                  extrapIter f (momentumParam t) lam x₀ x₁ k⟫)) +
        (1 / 2) * lam ^ 2 * t (k + 1) ^ 2 * (1 - L * lam) *
          ‖∇ f (extrapIter f (momentumParam t) lam x₀ x₁ k)‖ ^ 2 ≤
      lyapunovEnergy f lam t (accelIter f (momentumParam t) lam x₀ x₁) z k := by
  set x := accelIter f (momentumParam t) lam x₀ x₁
  set y := extrapIter f (momentumParam t) lam x₀ x₁
  have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have htk1_pos : 0 < t (k + 1) := hs.pos hk1
  have htk1_ne : t (k + 1) ≠ 0 := htk1_pos.ne'
  have hinv_le : (t (k + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hs.one_le hk1)
  have ha_nonneg : 0 ≤ 1 - (t (k + 1))⁻¹ := sub_nonneg.2 hinv_le
  have hb_nonneg : 0 ≤ (t (k + 1))⁻¹ := inv_nonneg.2 htk1_pos.le
  have hab : (1 - (t (k + 1))⁻¹) + (t (k + 1))⁻¹ = 1 := sub_add_cancel 1 _
  set w := (1 - (t (k + 1))⁻¹) • x k + (t (k + 1))⁻¹ • z
  have hfw : f w ≤ (1 - (t (k + 1))⁻¹) * f (x k) + (t (k + 1))⁻¹ * f z := by
    simpa only [smul_eq_mul] using hf_conv.2 (Set.mem_univ (x k)) (Set.mem_univ z)
      ha_nonneg hb_nonneg hab
  have hy_scale : y k - w = (t (k + 1))⁻¹ • (anchorSeq t x k - z) := by
    have hsmul : t (k + 1) • (y k - w) = anchorSeq t x k - z := by
      have hy_eq : t (k + 1) • y k = (t (k + 1) - 1) • x k + anchorSeq t x k := by
        dsimp only [y]
        rw [extrapIter_def, momentumParam_def, smul_add, smul_smul, mul_div_cancel₀ _ htk1_ne,
          anchorSeq_eq_sub_one_smul_add]
        module
      rw [smul_sub, hy_eq]
      simp only [w, smul_add, smul_smul, mul_sub, mul_one, mul_inv_cancel₀ htk1_ne, one_smul]
      abel
    rw [← hsmul, inv_smul_smul₀ htk1_ne]
  have hx_scale : x (k + 1) - w = (t (k + 1))⁻¹ • (anchorSeq t x (k + 1) - z) := by
    have hsmul : t (k + 1) • (x (k + 1) - w) = anchorSeq t x (k + 1) - z := by
      rw [anchorSeq_eq_smul_sub_sub_one_smul, Nat.add_sub_cancel]
      simp only [w, smul_sub, smul_add, smul_smul, mul_sub, mul_one, mul_inv_cancel₀ htk1_ne,
        one_smul]
      abel
    rw [← hsmul, inv_smul_smul₀ htk1_ne]
  have hxstep : x (k + 1) - y k = -lam • ∇ f (y k) := by
    dsimp only [x, y]
    rw [accelIter_succ_of_one_le hk, sub_sub_cancel_left, neg_smul]
  have hnorm_step : ‖x (k + 1) - y k‖ ^ 2 = lam ^ 2 * ‖∇ f (y k)‖ ^ 2 := by
    rw [hxstep, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hlam₀.le, mul_pow]
  have hinner_step : ⟪∇ f (y k), x (k + 1) - y k⟫ = -lam * ‖∇ f (y k)‖ ^ 2 := by
    rw [hxstep, inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm_sq : ‖x (k + 1) - w‖ ^ 2 =
      ‖y k - w‖ ^ 2 - 2 * lam * ⟪∇ f (y k), y k - w⟫ + lam ^ 2 * ‖∇ f (y k)‖ ^ 2 := by
    have hsplit : x (k + 1) - w = (y k - w) - lam • ∇ f (y k) := by
      dsimp only [x, y]
      rw [accelIter_succ_of_one_le hk]
      abel
    rw [hsplit, norm_sub_sq_real, inner_smul_right, real_inner_comm (y k - w) (∇ f (y k)),
      norm_smul, Real.norm_of_nonneg hlam₀.le, mul_pow]
    ring
  have hcv_w : f (y k) + ⟪∇ f (y k), w - y k⟫ ≤ f w :=
    hf_conv.add_inner_le_of_hasFDerivAt (hf_smooth.hasFDerivAt (y k)) w
  have hinner_w : ⟪∇ f (y k), w - y k⟫ = -⟪∇ f (y k), y k - w⟫ := by
    rw [← inner_neg_right, neg_sub]
  rw [hinner_w] at hcv_w
  have h2lam_cv := mul_le_mul_of_nonneg_left hcv_w (by positivity : 0 ≤ 2 * lam)
  have htp_exact :
      2 * lam * (f (x (k + 1)) - f w) +
        2 * lam * (L / 2 * ‖x (k + 1) - y k‖ ^ 2 -
          (f (x (k + 1)) - f (y k) - ⟪∇ f (y k), x (k + 1) - y k⟫)) +
        lam ^ 2 * (1 - L * lam) * ‖∇ f (y k)‖ ^ 2 ≤
      ‖y k - w‖ ^ 2 - ‖x (k + 1) - w‖ ^ 2 := by
    rw [hnorm_step, hinner_step, hnorm_sq]
    have halg :
        ‖y k - w‖ ^ 2 -
            (‖y k - w‖ ^ 2 - 2 * lam * ⟪∇ f (y k), y k - w⟫ + lam ^ 2 * ‖∇ f (y k)‖ ^ 2) -
          (2 * lam * (f (x (k + 1)) - f w) +
            2 * lam * (L / 2 * (lam ^ 2 * ‖∇ f (y k)‖ ^ 2) -
              (f (x (k + 1)) - f (y k) - -lam * ‖∇ f (y k)‖ ^ 2)) +
            lam ^ 2 * (1 - L * lam) * ‖∇ f (y k)‖ ^ 2) =
          2 * lam * f w - 2 * lam * (f (y k) + -⟪∇ f (y k), y k - w⟫) := by ring
    linarith [h2lam_cv, halg]
  rw [hy_scale, hx_scale, norm_smul, norm_smul, Real.norm_of_nonneg hb_nonneg, mul_pow,
    mul_pow] at htp_exact
  have hmul_tp := mul_le_mul_of_nonneg_left htp_exact (sq_nonneg (t (k + 1)))
  have hrhs_tp : t (k + 1) ^ 2 *
      ((t (k + 1))⁻¹ ^ 2 * ‖anchorSeq t x k - z‖ ^ 2 -
        (t (k + 1))⁻¹ ^ 2 * ‖anchorSeq t x (k + 1) - z‖ ^ 2) =
      ‖anchorSeq t x k - z‖ ^ 2 - ‖anchorSeq t x (k + 1) - z‖ ^ 2 := by
    field_simp [htk1_ne]
  rw [hrhs_tp] at hmul_tp
  have hfw_scaled : t (k + 1) ^ 2 * f w ≤
      (t (k + 1) ^ 2 - t (k + 1)) * f (x k) + t (k + 1) * f z := by
    have hm := mul_le_mul_of_nonneg_left hfw (sq_nonneg (t (k + 1)))
    have hid : t (k + 1) ^ 2 * ((1 - (t (k + 1))⁻¹) * f (x k) + (t (k + 1))⁻¹ * f z) =
        (t (k + 1) ^ 2 - t (k + 1)) * f (x k) + t (k + 1) * f z := by
      field_simp [htk1_ne]
    rwa [hid] at hm
  have hlin_f := mul_le_mul_of_nonneg_left hfw_scaled (by positivity : 0 ≤ 2 * lam)
  have hsub_nonneg : 0 ≤ f (x k) - f z := by
    rw [← optVal_eq_of_isMinOn hz]
    exact sub_nonneg.2 (optVal_le_of_isMinOn hz (x k))
  have hslack : 0 ≤ t k ^ 2 - (t (k + 1) ^ 2 - t (k + 1)) := by
    linarith [hs.sq_sub_sq_le hk]
  have hdrop : 0 ≤ 2 * lam * (t k ^ 2 - (t (k + 1) ^ 2 - t (k + 1))) * (f (x k) - f z) := by
    positivity
  have hdiff_id :
      2 * (lyapunovEnergy f lam t x z k -
          (lyapunovEnergy f lam t x z (k + 1) +
            lam * t (k + 1) ^ 2 *
              (L / 2 * ‖x (k + 1) - y k‖ ^ 2 -
                (f (x (k + 1)) - f (y k) - ⟪∇ f (y k), x (k + 1) - y k⟫)) +
            (1 / 2) * lam ^ 2 * t (k + 1) ^ 2 * (1 - L * lam) * ‖∇ f (y k)‖ ^ 2)) =
        ((‖anchorSeq t x k - z‖ ^ 2 - ‖anchorSeq t x (k + 1) - z‖ ^ 2) -
          t (k + 1) ^ 2 *
            (2 * lam * (f (x (k + 1)) - f w) +
              2 * lam * (L / 2 * ‖x (k + 1) - y k‖ ^ 2 -
                (f (x (k + 1)) - f (y k) - ⟪∇ f (y k), x (k + 1) - y k⟫)) +
              lam ^ 2 * (1 - L * lam) * ‖∇ f (y k)‖ ^ 2)) +
        (2 * lam * ((t (k + 1) ^ 2 - t (k + 1)) * f (x k) + t (k + 1) * f z) -
          2 * lam * (t (k + 1) ^ 2 * f w)) +
        2 * lam * (t k ^ 2 - (t (k + 1) ^ 2 - t (k + 1))) * (f (x k) - f z) := by
    rw [lyapunovEnergy_def, lyapunovEnergy_def, optVal_eq_of_isMinOn hz]
    ring
  linarith [hdiff_id, hmul_tp, hlin_f, hdrop]

/-- Objective convergence `f (x k) → optVal f` along Algorithm 1 for any subquadratic weight
sequence `hs : IsSubquadraticWeightSeq t`. -/
theorem tendsto_apply_accelIter_optVal_of_isSubquadratic {L : ℝ} {f : H → ℝ} {t : ℕ → ℝ}
    {lam : ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hargmin : {z : H | IsMinOn f Set.univ z}.Nonempty)
    (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L) (hs : IsSubquadraticWeightSeq t) (x₀ x₁ : H) :
    Filter.Tendsto (fun k ↦ f (accelIter f (momentumParam t) lam x₀ x₁ k))
      Filter.atTop (nhds (optVal f)) := by
  obtain ⟨z, hz⟩ := hargmin
  set x := accelIter f (momentumParam t) lam x₀ x₁
  set y := extrapIter f (momentumParam t) lam x₀ x₁
  obtain ⟨EStar, _, hE_lim⟩ := exists_tendsto_lyapunovEnergy_of_isSubquadratic hf_conv hf_smooth hL
    hlam₀ hlam₁ hs hz x₀ x₁
  have hE_diff : Filter.Tendsto
      (fun k ↦ lyapunovEnergy f lam t x z k - lyapunovEnergy f lam t x z (k + 1))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, sub_self] using
      hE_lim.sub (hE_lim.comp (Filter.tendsto_add_atTop_nat 1))
  let bregErr : ℕ → ℝ := fun k ↦
    L / 2 * ‖x (k + 1) - y k‖ ^ 2 -
      (f (x (k + 1)) - f (y k) - ⟪∇ f (y k), x (k + 1) - y k⟫)
  have hbreg_nonneg : ∀ k : ℕ, 0 ≤ bregErr k := fun k ↦ by
    dsimp only [bregErr]
    linarith [hf_smooth.apply_le_add_inner_add_div_norm_sq (y k) (x (k + 1))]
  have hLlam : 0 ≤ 1 - L * lam := sub_nonneg.2 (by linarith [(le_div_iff₀ hL).1 hlam₁])
  have hstep : ∀ k : ℕ, 1 ≤ k →
      lam * bregErr k + (1 / 2) * lam ^ 2 * (1 - L * lam) * ‖∇ f (y k)‖ ^ 2 ≤
        lyapunovEnergy f lam t x z k - lyapunovEnergy f lam t x z (k + 1) := by
    intro k hk
    have hdec := lyapunovEnergy_succ_add_defect_le hf_conv hf_smooth hlam₀ hs hz x₀ x₁ hk
    have htk_ge : 1 ≤ t (k + 1) ^ 2 := one_le_pow₀ (hs.one_le (by omega : 1 ≤ k + 1))
    have h1 : lam * bregErr k ≤ lam * t (k + 1) ^ 2 * bregErr k := by
      have h := mul_le_mul_of_nonneg_left htk_ge (mul_nonneg hlam₀.le (hbreg_nonneg k))
      linarith
    have h2 : (1 / 2) * lam ^ 2 * (1 - L * lam) * ‖∇ f (y k)‖ ^ 2 ≤
        (1 / 2) * lam ^ 2 * t (k + 1) ^ 2 * (1 - L * lam) * ‖∇ f (y k)‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left htk_ge
        (by positivity : 0 ≤ (1 / 2) * lam ^ 2 * (1 - L * lam) * ‖∇ f (y k)‖ ^ 2)
      linarith
    change lyapunovEnergy f lam t x z (k + 1) + lam * t (k + 1) ^ 2 * bregErr k +
        (1 / 2) * lam ^ 2 * t (k + 1) ^ 2 * (1 - L * lam) * ‖∇ f (y k)‖ ^ 2 ≤
      lyapunovEnergy f lam t x z k at hdec
    linarith
  have hbreg_lim : Filter.Tendsto bregErr Filter.atTop (nhds 0) := by
    have hdiv : Filter.Tendsto
        (fun k ↦ (lyapunovEnergy f lam t x z k - lyapunovEnergy f lam t x z (k + 1)) / lam)
        Filter.atTop (nhds 0) := by
      simpa only [zero_div] using hE_diff.div_const lam
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv ?_ ?_
    · filter_upwards with k
      exact hbreg_nonneg k
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      rw [le_div_iff₀ hlam₀]
      have hterm2 : 0 ≤ (1 / 2) * lam ^ 2 * (1 - L * lam) * ‖∇ f (y k)‖ ^ 2 := by positivity
      linarith [hstep k hk]
  have hgrady_lim : Filter.Tendsto (fun k ↦ (1 - L * lam) * ‖∇ f (y k)‖ ^ 2)
      Filter.atTop (nhds 0) := by
    set c := (1 / 2) * lam ^ 2
    have hc : 0 < c := by positivity
    have hdiv : Filter.Tendsto
        (fun k ↦ (lyapunovEnergy f lam t x z k - lyapunovEnergy f lam t x z (k + 1)) / c)
        Filter.atTop (nhds 0) := by
      simpa only [zero_div] using hE_diff.div_const c
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv ?_ ?_
    · filter_upwards with k
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      rw [le_div_iff₀ hc]
      have hterm1 : 0 ≤ lam * bregErr k := mul_nonneg hlam₀.le (hbreg_nonneg k)
      have hle := hstep k hk
      have hswap : (1 - L * lam) * ‖∇ f (y k)‖ ^ 2 * c =
          c * (1 - L * lam) * ‖∇ f (y k)‖ ^ 2 := by ring
      linarith
  have hgrad_lim : Filter.Tendsto (fun k ↦ ‖∇ f (x (k + 1))‖) Filter.atTop (nhds 0) := by
    have hpart1 : Filter.Tendsto
        (fun k ↦ Real.sqrt (2 * L * bregErr k)) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun k ↦ 2 * L * bregErr k) Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using hbreg_lim.const_mul (2 * L)
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h0
    have hpart2 : Filter.Tendsto
        (fun k ↦ Real.sqrt ((1 - L * lam) * ((1 - L * lam) * ‖∇ f (y k)‖ ^ 2)))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun k ↦ (1 - L * lam) * ((1 - L * lam) * ‖∇ f (y k)‖ ^ 2))
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using hgrady_lim.const_mul (1 - L * lam)
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h0
    have hsum : Filter.Tendsto
        (fun k ↦ Real.sqrt (2 * L * bregErr k) +
          Real.sqrt ((1 - L * lam) * ((1 - L * lam) * ‖∇ f (y k)‖ ^ 2)))
        Filter.atTop (nhds 0) := by
      simpa only [add_zero] using hpart1.add hpart2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
    · filter_upwards with k
      exact norm_nonneg _
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hsplit : ∇ f (x (k + 1)) =
          ((L • y k - ∇ f (y k)) - (L • x (k + 1) - ∇ f (x (k + 1)))) +
            (1 - L * lam) • ∇ f (y k) := by
        have hxstep : x (k + 1) = y k - lam • ∇ f (y k) := by
          dsimp only [x, y]
          exact accelIter_succ_of_one_le hk
        rw [hxstep, smul_sub, smul_smul, sub_smul, one_smul]
        abel
      have hbh := div_two_mul_norm_smul_sub_grad_sq_le_bregman_defect hL hf_conv hf_smooth
        (y k) (x (k + 1))
      have hsq1 : ‖(L • y k - ∇ f (y k)) - (L • x (k + 1) - ∇ f (x (k + 1)))‖ ^ 2 ≤
          2 * L * bregErr k := by
        have hm := mul_le_mul_of_nonneg_left hbh (by positivity : 0 ≤ 2 * L)
        have hid : 2 * L * (1 / (2 * L) *
            ‖(L • y k - ∇ f (y k)) - (L • x (k + 1) - ∇ f (x (k + 1)))‖ ^ 2) =
            ‖(L • y k - ∇ f (y k)) - (L • x (k + 1) - ∇ f (x (k + 1)))‖ ^ 2 := by
          field_simp [hL.ne']
        rw [hid] at hm
        exact hm
      have hn1 : ‖(L • y k - ∇ f (y k)) - (L • x (k + 1) - ∇ f (x (k + 1)))‖ ≤
          Real.sqrt (2 * L * bregErr k) :=
        Real.le_sqrt_of_sq_le hsq1
      have hsq2 : ‖(1 - L * lam) • ∇ f (y k)‖ ^ 2 ≤
          (1 - L * lam) * ((1 - L * lam) * ‖∇ f (y k)‖ ^ 2) := by
        rw [norm_smul, Real.norm_of_nonneg hLlam, mul_pow]
        linarith
      have hn2 : ‖(1 - L * lam) • ∇ f (y k)‖ ≤
          Real.sqrt ((1 - L * lam) * ((1 - L * lam) * ‖∇ f (y k)‖ ^ 2)) :=
        Real.le_sqrt_of_sq_le hsq2
      calc
        ‖∇ f (x (k + 1))‖
            = ‖((L • y k - ∇ f (y k)) - (L • x (k + 1) - ∇ f (x (k + 1)))) +
                (1 - L * lam) • ∇ f (y k)‖ := by conv_lhs => rw [hsplit]
        _ ≤ ‖(L • y k - ∇ f (y k)) - (L • x (k + 1) - ∇ f (x (k + 1)))‖ +
                ‖(1 - L * lam) • ∇ f (y k)‖ := norm_add_le _ _
        _ ≤ Real.sqrt (2 * L * bregErr k) +
              Real.sqrt ((1 - L * lam) * ((1 - L * lam) * ‖∇ f (y k)‖ ^ 2)) :=
            add_le_add hn1 hn2
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall z).1
    (isBounded_range_accelIter_of_isSubquadratic hf_conv hf_smooth hL ⟨z, hz⟩ hlam₀ hlam₁ hs x₀ x₁)
  set R' := max R 0
  have hupper : Filter.Tendsto (fun k ↦ optVal f + ‖∇ f (x (k + 1))‖ * R')
      Filter.atTop (nhds (optVal f)) := by
    simpa only [zero_mul, add_zero] using
      tendsto_const_nhds.add (hgrad_lim.mul_const R')
  have hsucc : Filter.Tendsto (fun k ↦ f (x (k + 1))) Filter.atTop (nhds (optVal f)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards with k
      exact optVal_le_of_isMinOn hz (x (k + 1))
    · filter_upwards with k
      have hcv := hf_conv.add_inner_le_of_hasFDerivAt (hf_smooth.hasFDerivAt (x (k + 1))) z
      have hinner : ⟪∇ f (x (k + 1)), z - x (k + 1)⟫ = -⟪∇ f (x (k + 1)), x (k + 1) - z⟫ := by
        rw [← inner_neg_right, neg_sub]
      have hcs := abs_real_inner_le_norm (∇ f (x (k + 1))) (x (k + 1) - z)
      have hle_cs : ⟪∇ f (x (k + 1)), x (k + 1) - z⟫ ≤ ‖∇ f (x (k + 1))‖ * ‖x (k + 1) - z‖ :=
        (le_abs_self _).trans hcs
      have hbd : ‖x (k + 1) - z‖ ≤ R' := by
        have hm := Metric.mem_closedBall.1 (hR (Set.mem_range_self (k + 1)))
        rw [dist_eq_norm] at hm
        exact hm.trans (le_max_left R 0)
      have hmul : ‖∇ f (x (k + 1))‖ * ‖x (k + 1) - z‖ ≤ ‖∇ f (x (k + 1))‖ * R' :=
        mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
      rw [hinner] at hcv
      rw [optVal_eq_of_isMinOn hz]
      linarith
  exact (Filter.tendsto_add_atTop_iff_nat 1).1 hsucc

/-- Weak subsequential cluster-point optimality under `IsSubquadraticWeightSeq t`. -/
theorem isMinOn_of_weak_subseq_tendsto_accelIter_of_isSubquadratic {L : ℝ} {f : H → ℝ}
    {t : ℕ → ℝ} {lam : ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f)) (hL : 0 < L)
    (hargmin : {z : H | IsMinOn f Set.univ z}.Nonempty) (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L)
    (hs : IsSubquadraticWeightSeq t) (x₀ x₁ : H) {φ : ℕ → ℕ} (hφ : StrictMono φ) {xBar : H}
    (hlim : Filter.Tendsto
      (fun n ↦ toWeakSpace ℝ H (accelIter f (momentumParam t) lam x₀ x₁ (φ n)))
      Filter.atTop (nhds (toWeakSpace ℝ H xBar))) :
    IsMinOn f Set.univ xBar := by
  have hf_lim : Filter.Tendsto (f ∘ accelIter f (momentumParam t) lam x₀ x₁)
      Filter.atTop (nhds (optVal f)) :=
    tendsto_apply_accelIter_optVal_of_isSubquadratic hf_conv hf_smooth hL hargmin hlam₀ hlam₁ hs
      x₀ x₁
  have hcluster : MapClusterPt (toWeakSpace ℝ H xBar) Filter.atTop
      (fun k ↦ toWeakSpace ℝ H (accelIter f (momentumParam t) lam x₀ x₁ k)) :=
    Filter.neBot_of_le (le_inf hlim (Filter.map_mono hφ.tendsto_atTop))
  exact isMinOn_of_tendsto_optVal_of_mapClusterPt_toWeakSpace hf_conv hf_smooth.continuous
    hargmin hf_lim hcluster

/-- **Weak convergence in the subquadratic regime (`Remark 3(iii)`):** If `(t_k)_{k ≥ 1}` satisfies
`\eqref{cond:t}` (`IsSubquadraticWeightSeq t`), then the sequence `(x_k)_{k ≥ 0}` generated by
Algorithm 1 converges weakly to a global minimizer of `f`. -/
theorem tendsto_weakSpace_accelIter_of_isSubquadratic {L : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hargmin : {z : H | IsMinOn f Set.univ z}.Nonempty)
    (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L) (hs : IsSubquadraticWeightSeq t) (x₀ x₁ : H) :
    ∃ xStar : H, IsMinOn f Set.univ xStar ∧
      Filter.Tendsto (fun k ↦ toWeakSpace ℝ H (accelIter f (momentumParam t) lam x₀ x₁ k))
        Filter.atTop (nhds (toWeakSpace ℝ H xStar)) := by
  set x := accelIter f (momentumParam t) lam x₀ x₁
  have hbdd := isBounded_range_accelIter_of_isSubquadratic hf_conv hf_smooth hL hargmin hlam₀ hlam₁
    hs x₀ x₁
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨z, φ, hφ, hz_lim⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ Set.mem_range_self n
  have hz_min : IsMinOn f Set.univ z :=
    isMinOn_of_weak_subseq_tendsto_accelIter_of_isSubquadratic hf_conv hf_smooth hL hargmin hlam₀
      hlam₁ hs x₀ x₁ hφ hz_lim
  refine ⟨z, hz_min, tendsto_weakSpace_of_isBounded_of_subseq_unique hbdd fun ψ v hψ hv_lim ↦ ?_⟩
  have hv_min : IsMinOn f Set.univ v :=
    isMinOn_of_weak_subseq_tendsto_accelIter_of_isSubquadratic hf_conv hf_smooth hL hargmin hlam₀
      hlam₁ hs x₀ x₁ hψ hv_lim
  obtain ⟨Ez, _, hEz⟩ := exists_tendsto_lyapunovEnergy_of_isSubquadratic hf_conv hf_smooth hL
    hlam₀ hlam₁ hs hz_min x₀ x₁
  obtain ⟨Ev, _, hEv⟩ := exists_tendsto_lyapunovEnergy_of_isSubquadratic hf_conv hf_smooth hL
    hlam₀ hlam₁ hs hv_min x₀ x₁
  have hD : Filter.Tendsto (anchorEnergyDiff t x z v) Filter.atTop (nhds (Ez - Ev)) := by
    have hsub := hEz.sub hEv
    refine hsub.congr fun k ↦ ?_
    exact energyDiff_eq_anchorEnergyDiff f lam t x z v k
  have hR := tendsto_distSqDiff_of_subquadratic hs x hD
  exact eq_of_weak_subseq_tendsto_of_tendsto_distSqDiff hR hφ hψ hz_lim hv_lim

/-- **Theorem 1:** Let `(t_k)_{k ≥ 1}` be a critical-regime momentum
weight sequence (`IsCriticalWeightSeq θ t` with `0 ≤ θ < 1`), and let `(x_k)_{k ≥ 0}` be the
sequence generated by Algorithm 1 with step size `0 < lam ≤ 1 / L`. Then `(x_k)_{k ≥ 0}` converges
weakly to a global minimizer `xStar` of `f`. -/
theorem tendsto_weakSpace_accelIter {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hargmin : {z : H | IsMinOn f Set.univ z}.Nonempty)
    (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L) (ht : IsCriticalWeightSeq θ t) (x₀ x₁ : H) :
    ∃ xStar : H, IsMinOn f Set.univ xStar ∧
      Filter.Tendsto (fun k ↦ toWeakSpace ℝ H (accelIter f (momentumParam t) lam x₀ x₁ k))
        Filter.atTop (nhds (toWeakSpace ℝ H xStar)) := by
  set x := accelIter f (momentumParam t) lam x₀ x₁
  have hbdd := isBounded_range_accelIter hf_conv hf_smooth hL hargmin hlam₀ hlam₁ ht x₀ x₁
  obtain ⟨z, φ, hφ, hz_lim⟩ :=
    exists_weak_subseq_tendsto_accelIter hf_conv hf_smooth hL hargmin hlam₀ hlam₁ ht x₀ x₁
  have hz_min : IsMinOn f Set.univ z :=
    isMinOn_of_weak_subseq_tendsto_accelIter hf_conv hf_smooth hL hargmin hlam₀ hlam₁ ht x₀ x₁
      hφ hz_lim
  have hvel := tendsto_accelIter_sub_pred_zero hf_conv hf_smooth hL hargmin hlam₀ hlam₁ ht x₀ x₁
  refine ⟨z, hz_min, tendsto_weakSpace_of_isBounded_of_subseq_unique hbdd fun ψ v hψ hv_lim ↦ ?_⟩
  have hv_min : IsMinOn f Set.univ v :=
    isMinOn_of_weak_subseq_tendsto_accelIter hf_conv hf_smooth hL hargmin hlam₀ hlam₁ ht x₀ x₁
      hψ hv_lim
  obtain ⟨Ez, _, hEz⟩ :=
    exists_tendsto_lyapunovEnergy hf_conv hf_smooth hL hlam₀ hlam₁ ht hz_min x₀ x₁
  obtain ⟨Ev, _, hEv⟩ :=
    exists_tendsto_lyapunovEnergy hf_conv hf_smooth hL hlam₀ hlam₁ ht hv_min x₀ x₁
  have hD : Filter.Tendsto (anchorEnergyDiff t x z v) Filter.atTop (nhds (Ez - Ev)) :=
    (hEz.sub hEv).congr fun k ↦ energyDiff_eq_anchorEnergyDiff f lam t x z v k
  have hR := tendsto_distSqDiff_of_stolz_cesaro ht hvel hD
  exact eq_of_weak_subseq_tendsto_of_tendsto_distSqDiff hR hφ hψ hz_lim hv_lim

/-- **Theorem 1 (Nesterov critical regime, `θ = 0`):** The iterates of classical Nesterov
accelerated gradient descent (`nesterovWeightSeq`) converge weakly to a global minimizer of `f`. -/
theorem tendsto_weakSpace_accelIter_nesterov {L : ℝ} {f : H → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hargmin : {z : H | IsMinOn f Set.univ z}.Nonempty)
    (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L) (x₀ x₁ : H) :
    ∃ xStar : H, IsMinOn f Set.univ xStar ∧
      Filter.Tendsto
        (fun k ↦ toWeakSpace ℝ H (accelIter f (momentumParam nesterovWeightSeq) lam x₀ x₁ k))
        Filter.atTop (nhds (toWeakSpace ℝ H xStar)) :=
  tendsto_weakSpace_accelIter hf_conv hf_smooth hL hargmin hlam₀ hlam₁
    isCriticalWeightSeq_nesterovWeightSeq x₀ x₁

/-- **Theorem 1 (Chambolle–Dossal critical regime, `α = 3`, `θ = 1 / 2`):** The iterates of
Algorithm 1 with Chambolle–Dossal weights `t_k = 1 + (k - 1) / 2` converge weakly to a global
minimizer of `f`. -/
theorem tendsto_weakSpace_accelIter_chambolleDossal_three {L : ℝ} {f : H → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hargmin : {z : H | IsMinOn f Set.univ z}.Nonempty)
    (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L) (x₀ x₁ : H) :
    ∃ xStar : H, IsMinOn f Set.univ xStar ∧
      Filter.Tendsto
        (fun k ↦ toWeakSpace ℝ H
          (accelIter f (momentumParam (chambolleDossalSeq 3)) lam x₀ x₁ k))
        Filter.atTop (nhds (toWeakSpace ℝ H xStar)) :=
  tendsto_weakSpace_accelIter hf_conv hf_smooth hL hargmin hlam₀ hlam₁
    isCriticalWeightSeq_chambolleDossalSeq_three x₀ x₁

/-- **Weak convergence of the extrapolated Ravine sequence (`Remark 3(i)`):** Under
`IsCriticalWeightSeq θ t`, the extrapolated sequence `y_k = x_k + α_k • (x_k - x_{k-1})`
converges weakly to the same global minimizer `xStar` of `f` as `(x_k)_{k ≥ 0}`. -/
theorem tendsto_weakSpace_extrapIter {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hargmin : {z : H | IsMinOn f Set.univ z}.Nonempty)
    (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L) (ht : IsCriticalWeightSeq θ t) (x₀ x₁ : H) :
    ∃ xStar : H, IsMinOn f Set.univ xStar ∧
      Filter.Tendsto (fun k ↦ toWeakSpace ℝ H (accelIter f (momentumParam t) lam x₀ x₁ k))
        Filter.atTop (nhds (toWeakSpace ℝ H xStar)) ∧
      Filter.Tendsto (fun k ↦ toWeakSpace ℝ H (extrapIter f (momentumParam t) lam x₀ x₁ k))
        Filter.atTop (nhds (toWeakSpace ℝ H xStar)) := by
  obtain ⟨xStar, hxStar, hx_lim⟩ :=
    tendsto_weakSpace_accelIter hf_conv hf_smooth hL hargmin hlam₀ hlam₁ ht x₀ x₁
  refine ⟨xStar, hxStar, hx_lim, ?_⟩
  set x := accelIter f (momentumParam t) lam x₀ x₁
  set y := extrapIter f (momentumParam t) lam x₀ x₁
  have hvel : Filter.Tendsto (fun m : ℕ ↦ x (m + 1) - x m) Filter.atTop (nhds 0) :=
    tendsto_accelIter_sub_pred_zero hf_conv hf_smooth hL hargmin hlam₀ hlam₁ ht x₀ x₁
  have hα : Filter.Tendsto (fun m : ℕ ↦ momentumParam t (m + 1)) Filter.atTop (nhds 1) :=
    ht.tendsto_momentumParam.comp (Filter.tendsto_add_atTop_nat 1)
  have hsmul : Filter.Tendsto (fun m : ℕ ↦ momentumParam t (m + 1) • (x (m + 1) - x m))
      Filter.atTop (nhds 0) := by
    simpa only [one_smul, smul_zero] using hα.smul hvel
  have hw_smul : Filter.Tendsto
      (fun m : ℕ ↦ toWeakSpace ℝ H (momentumParam t (m + 1) • (x (m + 1) - x m)))
      Filter.atTop (nhds 0) := by
    have hcont : Continuous (toWeakSpace ℝ H) := (toWeakSpaceCLM ℝ H).continuous
    simpa only [Function.comp_def, map_zero] using (hcont.tendsto 0).comp hsmul
  have hx_succ : Filter.Tendsto (fun m : ℕ ↦ toWeakSpace ℝ H (x (m + 1)))
      Filter.atTop (nhds (toWeakSpace ℝ H xStar)) :=
    hx_lim.comp (Filter.tendsto_add_atTop_nat 1)
  have hy_succ : Filter.Tendsto (fun m : ℕ ↦ toWeakSpace ℝ H (y (m + 1)))
      Filter.atTop (nhds (toWeakSpace ℝ H xStar)) := by
    have hadd := hx_succ.add hw_smul
    rw [add_zero] at hadd
    refine hadd.congr fun m ↦ ?_
    rw [← map_add]
    congr 1
  exact (Filter.tendsto_add_atTop_iff_nat 1).1 hy_succ

end MainTheorem

end Papers.arxiv_2510_22715
