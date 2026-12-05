module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen-Long Jin, Irene Martinez, "Monotone
   three-dimensional surface and equivalent formulations of the generalized bathtub model",
   arXiv:2505.10014 (v1), https://arxiv.org/abs/2505.10014v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.JumpCalculus
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Papers.arxiv_2505_10014.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset

/-!
# Trip-Based Formulations of the Generalized Bathtub Model

This module formalizes the discrete trip-based demand and trajectory formulations of the
generalized bathtub model from `arXiv:2505.10014v1` (Section 6 and Figure 8) under standard Lean
axioms.

## Main declarations

* `tripCharDist`, `discreteCumulDemand`, `discreteTotalEntering`, `discreteCumulFlow`,
  `discreteCompletedTrips`, `discreteActiveTrips`, `IsDiscreteGBM`: discrete trip characteristic
  distances $\theta_m = x_m + z(t_m)$, staircase cumulative demand $F(t, x)$ and total entering
  trips $F(t)$, cumulative trips ahead $N(t, x)$, completed trips $G(t) = N(t, 0)$, active trips
  $\lambda(t) = F(t) - G(t)$, and the discrete generalized bathtub model governing ODE
  $\frac{\mathrm{d}}{\mathrm{d}t} z(t) = v(t) = V(\lambda(t) / L)$.
* `discreteCumulDemand_mono_time`, `discreteCumulDemand_mono_space`,
  `discreteCumulFlow_mono_space`, `discreteCumulFlow_mono_time`,
  `discreteCumulFlow_le_discreteTotalEntering`, `discreteActiveTrips_nonneg`,
  `discreteCompletedTrips_eq_sum_filter`, `discreteActiveTrips_eq_sum_filter`: monotonicity,
  staircase finiteness and cellwise constancy, non-negativity, and finite-sum filter
  characterizations of completed and active trips.
* `tripRemDist`, `tripTimeAtRemDist`, `tripCumulOrder`, `tripCumulOrderAtRemDist`,
  `tripRemDistOfZ`, `tripTravelDistAtRemDist`, `tripCumulOrderOfZ`: extended individual trip
  trajectories $X_m(t) = \theta_m - z(t)$, spatial arrival times $T_m(x) = \tau(\theta_m - x)$,
  cumulative order $N_m(t) = N(t, X_m(t))$, unchanging relative ordering in $t$ and $\theta_m$,
  antitone spatial cumulative order $N_m^x(x) = N(T_m(x), x)$, and travel-distance coordinate
  counterparts $X_m(\tau(z))$, $Z_m(x) = \theta_m - x$, and $N_m(\tau(z))$.
* `discreteCompletedTrips_eq_priorityQueue`, `tripExitTime`, `tripExitTime_eq`,
  `networkTravelDist_eq_linear_between_events`: priority-queue active-trip rank and completed-trip
  identities, exit-time characterization $T_m(0) = \tau(\theta_m)$, and piecewise-linear network
  travel distance evolution between consecutive entry/exit events.

## Source correspondence

* `WA20-01_v13-arxiv.tex` (`arXiv:2505.10014v1`):
  * Section 6.1 (`\label{def:F_trip}`, Eqs. 32–34c, lines 599–630):
    `tripCharDist`, `discreteCumulDemand`, `discreteTotalEntering`, `discreteCumulFlow`,
    `discreteCompletedTrips`, `discreteActiveTrips`, `IsDiscreteGBM`, monotonicity and staircase
    theorems, non-invertibility of $N(t, x)$, and flow-coordinate representations in $(z, x)$,
    $(t, \theta)$, $(x, \theta)$, and $(z, \theta)$.
  * Section 6.2 (`\label{def:X_m}`, Eqs. 35–37, lines 633–661):
    `tripRemDist`, `tripTimeAtRemDist`, `tripCumulOrder`, `tripCumulOrder_eq`,
    `tripCumulOrder_mono_time`, `tripCumulOrder_mono_charDist`, `tripCumulOrderAtRemDist`,
    `tripRemDistOfZ`, `tripTravelDistAtRemDist`, `tripCumulOrderOfZ`,
    `discreteCompletedTrips_eq_priorityQueue`, `tripExitTime`, `tripExitTime_eq`, and
    `networkTravelDist_eq_linear_between_events`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_10014

open Set

/-! ### 1. Discrete Demand and Cumulative Flow Definitions -/

section DiscreteDefs

/-- Characteristic distance $\theta_m = x_m + z(t_m)$ of discrete trip `m`. -/
def tripCharDist {ι : Type*} (v : ℝ → ℝ) (tEnter tripLen : ι → ℝ) (m : ι) : ℝ :=
  tripLen m + networkTravelDist v (tEnter m)

theorem tripCharDist_def {ι : Type*} (v : ℝ → ℝ) (tEnter tripLen : ι → ℝ) :
    tripCharDist v tEnter tripLen = fun m ↦ tripLen m + networkTravelDist v (tEnter m) := by rfl

theorem tripCharDist_apply {ι : Type*} (v : ℝ → ℝ) (tEnter tripLen : ι → ℝ) (m : ι) :
    tripCharDist v tEnter tripLen m = tripLen m + networkTravelDist v (tEnter m) := by rfl

/-- `tripCharDist` equals `charDist` evaluated at `(tEnter m, tripLen m)`. -/
theorem tripCharDist_eq_charDist {ι : Type*} (v : ℝ → ℝ) (tEnter tripLen : ι → ℝ) (m : ι) :
    tripCharDist v tEnter tripLen m = charDist v (tEnter m) (tripLen m) := by rfl

/-- Cumulative number of discrete trips entering by time `t` with trip length at most `x`:
$F(t, x) = \sum_m F_m H(t - t_m) H(x - x_m)$. -/
def discreteCumulDemand {ι : Type*} [Fintype ι] (tEnter tripLen weight : ι → ℝ) (t x : ℝ) : ℝ :=
  ∑ m, weight m * heavisideStep (t - tEnter m) * heavisideStep (x - tripLen m)

theorem discreteCumulDemand_def {ι : Type*} [Fintype ι] (tEnter tripLen weight : ι → ℝ) :
    discreteCumulDemand tEnter tripLen weight =
      fun t x ↦ ∑ m, weight m * heavisideStep (t - tEnter m) * heavisideStep (x - tripLen m) := by
  rfl

theorem discreteCumulDemand_apply {ι : Type*} [Fintype ι] (tEnter tripLen weight : ι → ℝ)
    (t x : ℝ) :
    discreteCumulDemand tEnter tripLen weight t x =
      ∑ m, weight m * heavisideStep (t - tEnter m) * heavisideStep (x - tripLen m) := by rfl

/-- Total number of discrete trips having entered the network by time `t`:
$F(t) = \sum_m F_m H(t - t_m)$. -/
def discreteTotalEntering {ι : Type*} [Fintype ι] (tEnter weight : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ m, weight m * heavisideStep (t - tEnter m)

theorem discreteTotalEntering_def {ι : Type*} [Fintype ι] (tEnter weight : ι → ℝ) :
    discreteTotalEntering tEnter weight =
      fun t ↦ ∑ m, weight m * heavisideStep (t - tEnter m) := by rfl

theorem discreteTotalEntering_apply {ι : Type*} [Fintype ι] (tEnter weight : ι → ℝ) (t : ℝ) :
    discreteTotalEntering tEnter weight t = ∑ m, weight m * heavisideStep (t - tEnter m) := by rfl

/-- Cumulative number of discrete trips entering by time `t` and ahead of remaining distance `x`:
$N(t, x) = \sum_m F_m H(t - t_m) H(x + z(t) - \theta_m)$. -/
def discreteCumulFlow {ι : Type*} [Fintype ι] (v : ℝ → ℝ) (tEnter tripLen weight : ι → ℝ)
    (t x : ℝ) : ℝ :=
  ∑ m, weight m * heavisideStep (t - tEnter m) *
    heavisideStep (x + networkTravelDist v t - tripCharDist v tEnter tripLen m)

theorem discreteCumulFlow_def {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) :
    discreteCumulFlow v tEnter tripLen weight = fun t x ↦
      ∑ m, weight m * heavisideStep (t - tEnter m) *
        heavisideStep (x + networkTravelDist v t - tripCharDist v tEnter tripLen m) := by rfl

theorem discreteCumulFlow_apply {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) (t x : ℝ) :
    discreteCumulFlow v tEnter tripLen weight t x =
      ∑ m, weight m * heavisideStep (t - tEnter m) *
        heavisideStep (x + networkTravelDist v t - tripCharDist v tEnter tripLen m) := by rfl

/-- Number of completed discrete trips at time `t`: $G(t) = N(t, 0)$. -/
def discreteCompletedTrips {ι : Type*} [Fintype ι] (v : ℝ → ℝ) (tEnter tripLen weight : ι → ℝ)
    (t : ℝ) : ℝ :=
  discreteCumulFlow v tEnter tripLen weight t 0

theorem discreteCompletedTrips_def {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) :
    discreteCompletedTrips v tEnter tripLen weight =
      fun t ↦ discreteCumulFlow v tEnter tripLen weight t 0 := by rfl

theorem discreteCompletedTrips_apply {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) (t : ℝ) :
    discreteCompletedTrips v tEnter tripLen weight t =
      discreteCumulFlow v tEnter tripLen weight t 0 := by rfl

/-- Explicit Heaviside sum formula $G(t) = \sum_m F_m H(t - t_m) H(z(t) - \theta_m)$. -/
theorem discreteCompletedTrips_eq_sum {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) (t : ℝ) :
    discreteCompletedTrips v tEnter tripLen weight t =
      ∑ m, weight m * heavisideStep (t - tEnter m) *
        heavisideStep (networkTravelDist v t - tripCharDist v tEnter tripLen m) := by
  simp [discreteCompletedTrips_apply, discreteCumulFlow_apply]

/-- Number of active discrete trips in the network at time `t`: $\lambda(t) = F(t) - G(t)$. -/
def discreteActiveTrips {ι : Type*} [Fintype ι] (v : ℝ → ℝ) (tEnter tripLen weight : ι → ℝ)
    (t : ℝ) : ℝ :=
  discreteTotalEntering tEnter weight t - discreteCompletedTrips v tEnter tripLen weight t

theorem discreteActiveTrips_def {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) :
    discreteActiveTrips v tEnter tripLen weight = fun t ↦
      discreteTotalEntering tEnter weight t -
        discreteCompletedTrips v tEnter tripLen weight t := by rfl

theorem discreteActiveTrips_apply {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) (t : ℝ) :
    discreteActiveTrips v tEnter tripLen weight t =
      discreteTotalEntering tEnter weight t -
        discreteCompletedTrips v tEnter tripLen weight t := by rfl

/-- Governing ordinary differential equation of the discrete generalized bathtub model on `I`:
$\frac{\mathrm{d}}{\mathrm{d}t} z(t) = v(t) = V(\lambda(t) / L)$ for all $t \in I$. -/
def IsDiscreteGBM {ι : Type*} [Fintype ι] (V : ℝ → ℝ) (L : ℝ) (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt (networkTravelDist v) (v t) t ∧
    v t = V (discreteActiveTrips v tEnter tripLen weight t / L)

@[simp]
theorem isDiscreteGBM_iff {ι : Type*} [Fintype ι] (V : ℝ → ℝ) (L : ℝ) (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) (I : Set ℝ) :
    IsDiscreteGBM V L v tEnter tripLen weight I ↔
      ∀ t ∈ I, HasDerivAt (networkTravelDist v) (v t) t ∧
        v t = V (discreteActiveTrips v tEnter tripLen weight t / L) := by rfl

/-- At $t = 0$, when all trip entering times satisfy $t_m \ge 0$, discrete cumulative flow agrees
with discrete cumulative demand: $N(0, x) = F(0, x)$. -/
theorem discreteCumulFlow_zero_time {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    {tEnter tripLen weight : ι → ℝ} (htEnter : ∀ m, 0 ≤ tEnter m) (x : ℝ) :
    discreteCumulFlow v tEnter tripLen weight 0 x =
      discreteCumulDemand tEnter tripLen weight 0 x := by
  rw [discreteCumulFlow_apply, discreteCumulDemand_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rcases eq_or_lt_of_le (htEnter m) with hm0 | hm_pos
  · simp [← hm0, tripCharDist_apply]
  · have hneg : 0 - tEnter m < 0 := by linarith
    rw [heavisideStep_of_neg hneg]; simp

end DiscreteDefs

/-! ### 2. Monotonicity, Staircase Structure, and Filter Characterizations -/

section MonotonicityAndFilters

private theorem monotone_heavisideStep : Monotone heavisideStep := fun a b hab ↦ by
  rcases lt_or_ge a 0 with ha | ha
  · rw [heavisideStep_of_neg ha]; exact heavisideStep_nonneg b
  · rw [heavisideStep_of_nonneg ha, heavisideStep_of_nonneg (ha.trans hab)]

private theorem mul_heavisideStep_sub_eq_ite (w a b : ℝ) :
    w * heavisideStep (b - a) = if a ≤ b then w else 0 := by
  by_cases h : a ≤ b
  · simp [h, sub_nonneg.mpr h]
  · simp [h, heavisideStep_of_neg (sub_neg.mpr (lt_of_not_ge h))]

private theorem mul_two_heavisideStep_sub_eq_ite (w a₁ b₁ a₂ b₂ : ℝ) :
    w * heavisideStep (b₁ - a₁) * heavisideStep (b₂ - a₂) =
      if a₁ ≤ b₁ ∧ a₂ ≤ b₂ then w else 0 := by
  by_cases h₁ : a₁ ≤ b₁ <;> by_cases h₂ : a₂ ≤ b₂
  · simp [h₁, h₂, sub_nonneg.mpr h₁, sub_nonneg.mpr h₂]
  · simp [h₁, h₂, heavisideStep_of_neg (sub_neg.mpr (lt_of_not_ge h₂))]
  · simp [h₁, h₂, heavisideStep_of_neg (sub_neg.mpr (lt_of_not_ge h₁))]
  · simp [h₁, h₂, heavisideStep_of_neg (sub_neg.mpr (lt_of_not_ge h₁))]

/-- Finite-sum filter representation of discrete cumulative demand $F(t, x)$. -/
theorem discreteCumulDemand_eq_sum_filter {ι : Type*} [Fintype ι]
    (tEnter tripLen weight : ι → ℝ) (t x : ℝ) :
    discreteCumulDemand tEnter tripLen weight t x =
      ∑ m ∈ Finset.univ.filter (fun m ↦ tEnter m ≤ t ∧ tripLen m ≤ x), weight m := by
  rw [discreteCumulDemand_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun m _ ↦
    mul_two_heavisideStep_sub_eq_ite (weight m) (tEnter m) t (tripLen m) x

/-- Finite-sum filter representation of discrete total entering trips $F(t)$. -/
theorem discreteTotalEntering_eq_sum_filter {ι : Type*} [Fintype ι] (tEnter weight : ι → ℝ)
    (t : ℝ) :
    discreteTotalEntering tEnter weight t =
      ∑ m ∈ Finset.univ.filter (fun m ↦ tEnter m ≤ t), weight m := by
  rw [discreteTotalEntering_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun m _ ↦ mul_heavisideStep_sub_eq_ite (weight m) (tEnter m) t

/-- Finite-sum filter representation of discrete cumulative flow $N(t, x)$. -/
theorem discreteCumulFlow_eq_sum_filter {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) (t x : ℝ) :
    discreteCumulFlow v tEnter tripLen weight t x =
      ∑ m ∈ Finset.univ.filter
        (fun m ↦ tEnter m ≤ t ∧ tripCharDist v tEnter tripLen m ≤ x + networkTravelDist v t),
        weight m := by
  rw [discreteCumulFlow_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun m _ ↦ mul_two_heavisideStep_sub_eq_ite (weight m)
    (tEnter m) t (tripCharDist v tEnter tripLen m) (x + networkTravelDist v t)

/-- Completed trips equal $G(t) = \sum_{m : t_m \le t \wedge \theta_m \le z(t)} F_m$. -/
theorem discreteCompletedTrips_eq_sum_filter {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) (t : ℝ) :
    discreteCompletedTrips v tEnter tripLen weight t =
      ∑ m ∈ Finset.univ.filter
        (fun m ↦ tEnter m ≤ t ∧ tripCharDist v tEnter tripLen m ≤ networkTravelDist v t),
        weight m := by
  simpa [discreteCompletedTrips_apply] using
    discreteCumulFlow_eq_sum_filter v tEnter tripLen weight t 0

/-- Active trips equal $\lambda(t) = \sum_{m : t_m \le t \wedge z(t) < \theta_m} F_m$. -/
theorem discreteActiveTrips_eq_sum_filter {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) (t : ℝ) :
    discreteActiveTrips v tEnter tripLen weight t =
      ∑ m ∈ Finset.univ.filter
        (fun m ↦ tEnter m ≤ t ∧ networkTravelDist v t < tripCharDist v tEnter tripLen m),
        weight m := by
  rw [discreteActiveTrips_apply, discreteTotalEntering_eq_sum_filter,
    discreteCompletedTrips_eq_sum_filter]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := Finset.univ.filter (fun m ↦ tEnter m ≤ t))
    (p := fun m ↦ tripCharDist v tEnter tripLen m ≤ networkTravelDist v t) weight
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have hnot : Finset.univ.filter (fun m ↦ tEnter m ≤ t ∧
      ¬ tripCharDist v tEnter tripLen m ≤ networkTravelDist v t) =
    Finset.univ.filter (fun m ↦ tEnter m ≤ t ∧
      networkTravelDist v t < tripCharDist v tEnter tripLen m) := by ext m; simp [not_le]
  rw [hnot] at hsplit; linarith

/-- Discrete cumulative demand $F(t, x)$ is nondecreasing in time when trip weights are
nonnegative. -/
theorem discreteCumulDemand_mono_time {ι : Type*} [Fintype ι] {tEnter tripLen weight : ι → ℝ}
    (hw : ∀ m, 0 ≤ weight m) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (x : ℝ) :
    discreteCumulDemand tEnter tripLen weight t₁ x ≤
      discreteCumulDemand tEnter tripLen weight t₂ x := by
  rw [discreteCumulDemand_apply, discreteCumulDemand_apply]
  refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right ?_ (heavisideStep_nonneg _)
  exact mul_le_mul_of_nonneg_left (monotone_heavisideStep (sub_le_sub_right ht _)) (hw m)

/-- Discrete cumulative demand $F(t, x)$ is nondecreasing in space when trip weights are
nonnegative. -/
theorem discreteCumulDemand_mono_space {ι : Type*} [Fintype ι] {tEnter tripLen weight : ι → ℝ}
    (hw : ∀ m, 0 ≤ weight m) (t : ℝ) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    discreteCumulDemand tEnter tripLen weight t x₁ ≤
      discreteCumulDemand tEnter tripLen weight t x₂ := by
  rw [discreteCumulDemand_apply, discreteCumulDemand_apply]
  refine Finset.sum_le_sum fun m _ ↦
    mul_le_mul_of_nonneg_left (monotone_heavisideStep (sub_le_sub_right hx _)) ?_
  exact mul_nonneg (hw m) (heavisideStep_nonneg _)

/-- Discrete total entering trips $F(t)$ is nondecreasing in time when trip weights are
nonnegative. -/
theorem discreteTotalEntering_mono {ι : Type*} [Fintype ι] {tEnter weight : ι → ℝ}
    (hw : ∀ m, 0 ≤ weight m) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    discreteTotalEntering tEnter weight t₁ ≤ discreteTotalEntering tEnter weight t₂ := by
  rw [discreteTotalEntering_apply, discreteTotalEntering_apply]
  exact Finset.sum_le_sum fun m _ ↦
    mul_le_mul_of_nonneg_left (monotone_heavisideStep (sub_le_sub_right ht _)) (hw m)

/-- Discrete cumulative flow $N(t, x)$ is nondecreasing in space when trip weights are
nonnegative. -/
theorem discreteCumulFlow_mono_space {ι : Type*} [Fintype ι] {v : ℝ → ℝ}
    {tEnter tripLen weight : ι → ℝ} (hw : ∀ m, 0 ≤ weight m) (t : ℝ) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    discreteCumulFlow v tEnter tripLen weight t x₁ ≤
      discreteCumulFlow v tEnter tripLen weight t x₂ := by
  rw [discreteCumulFlow_apply, discreteCumulFlow_apply]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have harg : x₁ + networkTravelDist v t - tripCharDist v tEnter tripLen m ≤
      x₂ + networkTravelDist v t - tripCharDist v tEnter tripLen m := by linarith
  exact mul_le_mul_of_nonneg_left (monotone_heavisideStep harg)
    (mul_nonneg (hw m) (heavisideStep_nonneg _))

/-- Discrete cumulative flow $N(t, x)$ is nondecreasing in time whenever trip weights are
nonnegative and cumulative network travel distance satisfies $z(t_1) \le z(t_2)$. -/
theorem discreteCumulFlow_mono_time {ι : Type*} [Fintype ι] {v : ℝ → ℝ}
    {tEnter tripLen weight : ι → ℝ} (hw : ∀ m, 0 ≤ weight m) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hz : networkTravelDist v t₁ ≤ networkTravelDist v t₂) (x : ℝ) :
    discreteCumulFlow v tEnter tripLen weight t₁ x ≤
      discreteCumulFlow v tEnter tripLen weight t₂ x := by
  rw [discreteCumulFlow_apply, discreteCumulFlow_apply]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have harg : x + networkTravelDist v t₁ - tripCharDist v tEnter tripLen m ≤
      x + networkTravelDist v t₂ - tripCharDist v tEnter tripLen m := by linarith
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (monotone_heavisideStep (sub_le_sub_right ht _)) (hw m))
    (monotone_heavisideStep harg) (heavisideStep_nonneg _)
    (mul_nonneg (hw m) (heavisideStep_nonneg _))

/-- Completed discrete trips $G(t)$ is nondecreasing in time when trip weights are nonnegative and
$z(t_1) \le z(t_2)$. -/
theorem discreteCompletedTrips_mono {ι : Type*} [Fintype ι] {v : ℝ → ℝ}
    {tEnter tripLen weight : ι → ℝ} (hw : ∀ m, 0 ≤ weight m) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hz : networkTravelDist v t₁ ≤ networkTravelDist v t₂) :
    discreteCompletedTrips v tEnter tripLen weight t₁ ≤
      discreteCompletedTrips v tEnter tripLen weight t₂ :=
  discreteCumulFlow_mono_time hw ht hz 0

/-- Discrete cumulative flow never exceeds discrete total entering trips: $N(t, x) \le F(t)$. -/
theorem discreteCumulFlow_le_discreteTotalEntering {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    {tEnter tripLen weight : ι → ℝ} (hw : ∀ m, 0 ≤ weight m) (t x : ℝ) :
    discreteCumulFlow v tEnter tripLen weight t x ≤ discreteTotalEntering tEnter weight t := by
  rw [discreteCumulFlow_apply, discreteTotalEntering_apply]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  simpa using mul_le_mul_of_nonneg_left
    (heavisideStep_le_one (x + networkTravelDist v t - tripCharDist v tEnter tripLen m))
    (mul_nonneg (hw m) (heavisideStep_nonneg _))

/-- Active discrete trips are everywhere nonnegative when trip weights are nonnegative. -/
theorem discreteActiveTrips_nonneg {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    {tEnter tripLen weight : ι → ℝ} (hw : ∀ m, 0 ≤ weight m) (t : ℝ) :
    0 ≤ discreteActiveTrips v tEnter tripLen weight t := by
  rw [discreteActiveTrips_apply, discreteCompletedTrips_apply, sub_nonneg]
  exact discreteCumulFlow_le_discreteTotalEntering v hw t 0

/-- Staircase property of $F(t, x)$: `discreteCumulDemand` takes only finitely many values on
$\mathbb{R} \times \mathbb{R}$. -/
theorem finite_range_discreteCumulDemand {ι : Type*} [Fintype ι] (tEnter tripLen weight : ι → ℝ) :
    (range (Function.uncurry (discreteCumulDemand tEnter tripLen weight))).Finite := by
  classical
  refine (finite_range (fun S : Finset ι ↦ ∑ m ∈ S, weight m)).subset ?_
  rintro _ ⟨⟨t, x⟩, rfl⟩
  exact ⟨_, (discreteCumulDemand_eq_sum_filter tEnter tripLen weight t x).symm⟩

/-- Staircase property of $N(t, x)$: `discreteCumulFlow` takes only finitely many values on
$\mathbb{R} \times \mathbb{R}$. -/
theorem finite_range_discreteCumulFlow {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) :
    (range (Function.uncurry (discreteCumulFlow v tEnter tripLen weight))).Finite := by
  classical
  refine (finite_range (fun S : Finset ι ↦ ∑ m ∈ S, weight m)).subset ?_
  rintro _ ⟨⟨t, x⟩, rfl⟩
  exact ⟨_, (discreteCumulFlow_eq_sum_filter v tEnter tripLen weight t x).symm⟩

/-- Cellwise constancy of $N(t, x)$ across any space-time region preserving entry and
characteristic-distance thresholds. -/
theorem discreteCumulFlow_eq_of_iff {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) {t₁ x₁ t₂ x₂ : ℝ}
    (ht : ∀ m, tEnter m ≤ t₁ ↔ tEnter m ≤ t₂)
    (hx : ∀ m, tripCharDist v tEnter tripLen m ≤ x₁ + networkTravelDist v t₁ ↔
      tripCharDist v tEnter tripLen m ≤ x₂ + networkTravelDist v t₂) :
    discreteCumulFlow v tEnter tripLen weight t₁ x₁ =
      discreteCumulFlow v tEnter tripLen weight t₂ x₂ := by
  rw [discreteCumulFlow_eq_sum_filter, discreteCumulFlow_eq_sum_filter]
  congr 1; ext m; simp [ht m, hx m]

private theorem not_injOn_Ioo_of_sum_filter {ι : Type*} [Finite ι] {f : ℝ → ℝ}
    {S : ℝ → Finset ι} {weight : ι → ℝ} (hf : ∀ r, f r = ∑ i ∈ S r, weight i) {a b : ℝ}
    (hab : a < b) : ¬ InjOn f (Ioo a b) := by
  classical
  cases nonempty_fintype ι
  intro hinj
  set K := Fintype.card (Finset ι)
  let pts : Fin (K + 1) → ℝ := fun k ↦ a + ((k : ℕ) + 1 : ℝ) / ((K : ℝ) + 2) * (b - a)
  have hmem : ∀ k, pts k ∈ Ioo a b := fun k ↦ by
    have hk : ((k : ℕ) : ℝ) < K + 1 := by exact_mod_cast k.isLt
    have hden : (0 : ℝ) < (K : ℝ) + 2 := by positivity
    have hpos : 0 < (((k : ℕ) + 1 : ℝ) / ((K : ℝ) + 2)) * (b - a) :=
      mul_pos (div_pos (by positivity) hden) (sub_pos.mpr hab)
    have hlt1 : ((k : ℕ) + 1 : ℝ) / ((K : ℝ) + 2) < 1 := (div_lt_one hden).mpr (by linarith)
    have hmul : (((k : ℕ) + 1 : ℝ) / ((K : ℝ) + 2)) * (b - a) < 1 * (b - a) :=
      mul_lt_mul_of_pos_right hlt1 (sub_pos.mpr hab)
    exact ⟨by dsimp [pts]; linarith, by dsimp [pts]; linarith⟩
  obtain ⟨j, k, hjk_ne, hSeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (K + 1) ↦ S (pts k)) (by simp [K])
  have hfeq : f (pts j) = f (pts k) := by rw [hf, hf, hSeq]
  have hpt_eq : pts j = pts k := hinj (hmem j) (hmem k) hfeq
  dsimp [pts] at hpt_eq
  have hden_ne : ((K : ℝ) + 2) ≠ 0 := by positivity
  have hdiv_eq : ((j : ℕ) + 1 : ℝ) / ((K : ℝ) + 2) = ((k : ℕ) + 1 : ℝ) / ((K : ℝ) + 2) :=
    mul_right_cancel₀ (sub_ne_zero.mpr hab.ne') (add_left_cancel hpt_eq)
  have hnum_eq : ((j : ℕ) : ℝ) + 1 = (k : ℕ) + 1 := (div_left_inj₀ hden_ne).mp hdiv_eq
  have hnat_eq : (j : ℕ) = (k : ℕ) := by exact_mod_cast (by linarith : ((j : ℕ) : ℝ) = (k : ℕ))
  exact hjk_ne (Fin.ext hnat_eq)

/-- Because $x \mapsto N(t, x)$ is piecewise constant, it is not injective on any non-empty open
interval $(a, b)$, so no spatial inverse $X(t, n)$ exists. -/
theorem not_injOn_discreteCumulFlow_space {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) (t : ℝ) {a b : ℝ} (hab : a < b) :
    ¬ InjOn (discreteCumulFlow v tEnter tripLen weight t) (Ioo a b) :=
  not_injOn_Ioo_of_sum_filter (discreteCumulFlow_eq_sum_filter v tEnter tripLen weight t) hab

/-- Because $t \mapsto N(t, x)$ is piecewise constant, it is not injective on any non-empty open
interval $(a, b)$, so no temporal inverse $T(n, x)$ exists. -/
theorem not_injOn_discreteCumulFlow_time {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) (x : ℝ) {a b : ℝ} (hab : a < b) :
    ¬ InjOn (fun t ↦ discreteCumulFlow v tEnter tripLen weight t x) (Ioo a b) :=
  not_injOn_Ioo_of_sum_filter
    (fun t ↦ discreteCumulFlow_eq_sum_filter v tEnter tripLen weight t x) hab

end MonotonicityAndFilters

/-! ### 3. Flow Coordinates and Individual Trip Trajectories -/

section TripTrajectories

/-- Discrete cumulative flow in $(z, x)$ coordinates for $z_0 \in [0, z(T)]$. -/
theorem discreteCumulFlow_travelTime_eq {ι : Type*} [Fintype ι] {v : ℝ → ℝ} {T z₀ : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hz : z₀ ∈ Icc 0 (networkTravelDist v T)) (tEnter tripLen weight : ι → ℝ) (x : ℝ) :
    discreteCumulFlow v tEnter tripLen weight (travelTime v T z₀) x =
      ∑ m, weight m * heavisideStep (travelTime v T z₀ - tEnter m) *
        heavisideStep (x + z₀ - tripCharDist v tEnter tripLen m) := by
  rw [discreteCumulFlow_apply, networkTravelDist_travelTime_eq hT hv hv_pos hz]

/-- Discrete cumulative flow in $(t, \theta)$ coordinates at $x = \theta - z(t)$. -/
theorem discreteCumulFlow_charCoord_eq {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) (t θ : ℝ) :
    discreteCumulFlow v tEnter tripLen weight t (θ - networkTravelDist v t) =
      ∑ m, weight m * heavisideStep (t - tEnter m) *
        heavisideStep (θ - tripCharDist v tEnter tripLen m) := by
  rw [discreteCumulFlow_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [sub_add_cancel]

/-- Discrete cumulative flow in $(x, \theta)$ coordinates for $\theta - x \in [0, z(T)]$. -/
theorem discreteCumulFlow_remCharCoord_eq {ι : Type*} [Fintype ι] {v : ℝ → ℝ} {T x θ : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hθx : θ - x ∈ Icc 0 (networkTravelDist v T)) (tEnter tripLen weight : ι → ℝ) :
    discreteCumulFlow v tEnter tripLen weight (travelTime v T (θ - x)) x =
      ∑ m, weight m * heavisideStep (travelTime v T (θ - x) - tEnter m) *
        heavisideStep (θ - tripCharDist v tEnter tripLen m) := by
  rw [discreteCumulFlow_travelTime_eq hT hv hv_pos hθx]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [add_sub_cancel]

/-- Discrete cumulative flow in $(z, \theta)$ coordinates for $z_0 \in [0, z(T)]$. -/
theorem discreteCumulFlow_travelCharCoord_eq {ι : Type*} [Fintype ι] {v : ℝ → ℝ} {T z₀ θ : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hz : z₀ ∈ Icc 0 (networkTravelDist v T)) (tEnter tripLen weight : ι → ℝ) :
    discreteCumulFlow v tEnter tripLen weight (travelTime v T z₀) (θ - z₀) =
      ∑ m, weight m * heavisideStep (travelTime v T z₀ - tEnter m) *
        heavisideStep (θ - tripCharDist v tEnter tripLen m) := by
  rw [discreteCumulFlow_travelTime_eq hT hv hv_pos hz]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [sub_add_cancel]

/-- Extended remaining distance trajectory $X_m(t) = \theta_m - z(t)$ of discrete trip `m`. -/
def tripRemDist {ι : Type*} (v : ℝ → ℝ) (tEnter tripLen : ι → ℝ) (m : ι) (t : ℝ) : ℝ :=
  tripCharDist v tEnter tripLen m - networkTravelDist v t

theorem tripRemDist_def {ι : Type*} (v : ℝ → ℝ) (tEnter tripLen : ι → ℝ) (m : ι) :
    tripRemDist v tEnter tripLen m =
      fun t ↦ tripCharDist v tEnter tripLen m - networkTravelDist v t := by rfl

theorem tripRemDist_apply {ι : Type*} (v : ℝ → ℝ) (tEnter tripLen : ι → ℝ) (m : ι) (t : ℝ) :
    tripRemDist v tEnter tripLen m t =
      tripCharDist v tEnter tripLen m - networkTravelDist v t := by rfl

@[simp]
theorem tripRemDist_at_enter {ι : Type*} (v : ℝ → ℝ) (tEnter tripLen : ι → ℝ) (m : ι) :
    tripRemDist v tEnter tripLen m (tEnter m) = tripLen m := by
  rw [tripRemDist_apply, tripCharDist_apply]; ring

/-- Trip `m` has nonpositive remaining distance at time `t` if and only if $\theta_m \le z(t)$. -/
theorem tripRemDist_le_zero_iff {ι : Type*} (v : ℝ → ℝ) (tEnter tripLen : ι → ℝ) (m : ι) (t : ℝ) :
    tripRemDist v tEnter tripLen m t ≤ 0 ↔
      tripCharDist v tEnter tripLen m ≤ networkTravelDist v t := by
  rw [tripRemDist_apply, sub_nonpos]

/-- Time-invariance of the separation $X_{m_2}(t) - X_{m_1}(t) = \theta_{m_2} - \theta_{m_1}$
between any two extended trip trajectories. -/
theorem tripRemDist_sub_tripRemDist {ι : Type*} (v : ℝ → ℝ) (tEnter tripLen : ι → ℝ)
    (m₁ m₂ : ι) (t : ℝ) :
    tripRemDist v tEnter tripLen m₂ t - tripRemDist v tEnter tripLen m₁ t =
      tripCharDist v tEnter tripLen m₂ - tripCharDist v tEnter tripLen m₁ := by
  rw [tripRemDist_apply, tripRemDist_apply]; ring

/-- Unchanging relative ordering of discrete trips: $X_{m_1}(t) \le X_{m_2}(t)$ holds if and only
if $\theta_{m_1} \le \theta_{m_2}$, independently of time `t`. -/
@[simp]
theorem tripRemDist_le_tripRemDist_iff {ι : Type*} (v : ℝ → ℝ) (tEnter tripLen : ι → ℝ)
    (m₁ m₂ : ι) (t : ℝ) :
    tripRemDist v tEnter tripLen m₁ t ≤ tripRemDist v tEnter tripLen m₂ t ↔
      tripCharDist v tEnter tripLen m₁ ≤ tripCharDist v tEnter tripLen m₂ :=
  sub_le_sub_iff_right (networkTravelDist v t)

/-- Time $T_m(x) = \tau(\theta_m - x)$ at which discrete trip `m` has remaining distance `x`. -/
def tripTimeAtRemDist {ι : Type*} (v : ℝ → ℝ) (T : ℝ) (tEnter tripLen : ι → ℝ) (m : ι) (x : ℝ) :
    ℝ :=
  travelTime v T (tripCharDist v tEnter tripLen m - x)

theorem tripTimeAtRemDist_def {ι : Type*} (v : ℝ → ℝ) (T : ℝ) (tEnter tripLen : ι → ℝ) (m : ι) :
    tripTimeAtRemDist v T tEnter tripLen m =
      fun x ↦ travelTime v T (tripCharDist v tEnter tripLen m - x) := by rfl

theorem tripTimeAtRemDist_apply {ι : Type*} (v : ℝ → ℝ) (T : ℝ) (tEnter tripLen : ι → ℝ)
    (m : ι) (x : ℝ) :
    tripTimeAtRemDist v T tEnter tripLen m x =
      travelTime v T (tripCharDist v tEnter tripLen m - x) := by rfl

/-- Right-inverse identity $X_m(T_m(x)) = x$ when $\theta_m - x \in [0, z(T)]$. -/
theorem tripRemDist_tripTimeAtRemDist {ι : Type*} {v : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (tEnter tripLen : ι → ℝ) (m : ι) {x : ℝ}
    (hx : tripCharDist v tEnter tripLen m - x ∈ Icc 0 (networkTravelDist v T)) :
    tripRemDist v tEnter tripLen m (tripTimeAtRemDist v T tEnter tripLen m x) = x := by
  rw [tripRemDist_apply, tripTimeAtRemDist_apply, networkTravelDist_travelTime_eq hT hv hv_pos hx]
  ring

/-- Left-inverse identity $T_m(X_m(t)) = t$ for $t \in [0, T]$. -/
theorem tripTimeAtRemDist_tripRemDist {ι : Type*} {v : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (tEnter tripLen : ι → ℝ) (m : ι) {t : ℝ} (ht : t ∈ Icc 0 T) :
    tripTimeAtRemDist v T tEnter tripLen m (tripRemDist v tEnter tripLen m t) = t := by
  have hsub : tripCharDist v tEnter tripLen m - tripRemDist v tEnter tripLen m t =
      networkTravelDist v t := by rw [tripRemDist_apply]; ring
  rw [tripTimeAtRemDist_apply, hsub, travelTime_networkTravelDist_eq hT hv hv_pos ht]

/-- Cumulative number of discrete trips entering by time `t` and ahead of trip `m`:
$N_m(t) = N(t, X_m(t))$. -/
def tripCumulOrder {ι : Type*} [Fintype ι] (v : ℝ → ℝ) (tEnter tripLen weight : ι → ℝ)
    (m : ι) (t : ℝ) : ℝ :=
  discreteCumulFlow v tEnter tripLen weight t (tripRemDist v tEnter tripLen m t)

theorem tripCumulOrder_def {ι : Type*} [Fintype ι] (v : ℝ → ℝ) (tEnter tripLen weight : ι → ℝ)
    (m : ι) :
    tripCumulOrder v tEnter tripLen weight m =
      fun t ↦ discreteCumulFlow v tEnter tripLen weight t (tripRemDist v tEnter tripLen m t) := by
  rfl

theorem tripCumulOrder_apply {ι : Type*} [Fintype ι] (v : ℝ → ℝ) (tEnter tripLen weight : ι → ℝ)
    (m : ι) (t : ℝ) :
    tripCumulOrder v tEnter tripLen weight m t =
      discreteCumulFlow v tEnter tripLen weight t (tripRemDist v tEnter tripLen m t) := by rfl

/-- Closed-form Heaviside sum $N_m(t) = \sum_i F_i H(t - t_i) H(\theta_m - \theta_i)$. -/
theorem tripCumulOrder_eq {ι : Type*} [Fintype ι] (v : ℝ → ℝ) (tEnter tripLen weight : ι → ℝ)
    (m : ι) (t : ℝ) :
    tripCumulOrder v tEnter tripLen weight m t =
      ∑ i, weight i * heavisideStep (t - tEnter i) *
        heavisideStep (tripCharDist v tEnter tripLen m - tripCharDist v tEnter tripLen i) := by
  rw [tripCumulOrder_apply, tripRemDist_apply, discreteCumulFlow_charCoord_eq]

/-- Finite-sum filter representation of $N_m(t)$. -/
theorem tripCumulOrder_eq_sum_filter {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) (m : ι) (t : ℝ) :
    tripCumulOrder v tEnter tripLen weight m t =
      ∑ i ∈ Finset.univ.filter
        (fun i ↦ tEnter i ≤ t ∧
          tripCharDist v tEnter tripLen i ≤ tripCharDist v tEnter tripLen m), weight i := by
  rw [tripCumulOrder_eq, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ mul_two_heavisideStep_sub_eq_ite (weight i)
    (tEnter i) t (tripCharDist v tEnter tripLen i) (tripCharDist v tEnter tripLen m)

/-- Piecewise constancy (finiteness of range) of $t \mapsto N_m(t)$. -/
theorem finite_range_tripCumulOrder {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) (m : ι) :
    (range (tripCumulOrder v tEnter tripLen weight m)).Finite := by
  classical
  refine (finite_range (fun S : Finset ι ↦ ∑ i ∈ S, weight i)).subset ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨_, (tripCumulOrder_eq_sum_filter v tEnter tripLen weight m t).symm⟩

/-- `tripCumulOrder` $N_m(t)$ is nondecreasing in time when trip weights are nonnegative. -/
theorem tripCumulOrder_mono_time {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    {tEnter tripLen weight : ι → ℝ} (hw : ∀ i, 0 ≤ weight i) (m : ι) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    tripCumulOrder v tEnter tripLen weight m t₁ ≤
      tripCumulOrder v tEnter tripLen weight m t₂ := by
  rw [tripCumulOrder_eq, tripCumulOrder_eq]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (heavisideStep_nonneg _)
  exact mul_le_mul_of_nonneg_left (monotone_heavisideStep (sub_le_sub_right ht _)) (hw i)

/-- `tripCumulOrder` $N_m(t)$ is nondecreasing with respect to characteristic distance $\theta_m$
when trip weights are nonnegative: a trip with longer characteristic distance always has at least
as many trips ahead of it. -/
theorem tripCumulOrder_mono_charDist {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    {tEnter tripLen weight : ι → ℝ} (hw : ∀ i, 0 ≤ weight i) {m₁ m₂ : ι}
    (hθ : tripCharDist v tEnter tripLen m₁ ≤ tripCharDist v tEnter tripLen m₂) (t : ℝ) :
    tripCumulOrder v tEnter tripLen weight m₁ t ≤
      tripCumulOrder v tEnter tripLen weight m₂ t := by
  rw [tripCumulOrder_eq, tripCumulOrder_eq]
  refine Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (monotone_heavisideStep (sub_le_sub_right hθ _)) ?_
  exact mul_nonneg (hw i) (heavisideStep_nonneg _)

/-- Because $t \mapsto N_m(t)$ is piecewise constant, it is never strictly monotone on any
non-empty open interval $(a, b)$, so $T_m(n)$ cannot be defined as an inverse of $N_m(t)$. -/
theorem not_strictMonoOn_tripCumulOrder {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) (m : ι) {a b : ℝ} (hab : a < b) :
    ¬ StrictMonoOn (tripCumulOrder v tEnter tripLen weight m) (Ioo a b) := fun hsm ↦
  not_injOn_Ioo_of_sum_filter (tripCumulOrder_eq_sum_filter v tEnter tripLen weight m) hab
    hsm.injOn

/-- Cumulative number of discrete trips entering by time $T_m(x)$ and ahead of trip `m`:
$N_m^x(x) = N(T_m(x), x)$. -/
def tripCumulOrderAtRemDist {ι : Type*} [Fintype ι] (v : ℝ → ℝ) (T : ℝ)
    (tEnter tripLen weight : ι → ℝ) (m : ι) (x : ℝ) : ℝ :=
  discreteCumulFlow v tEnter tripLen weight (tripTimeAtRemDist v T tEnter tripLen m x) x

theorem tripCumulOrderAtRemDist_def {ι : Type*} [Fintype ι] (v : ℝ → ℝ) (T : ℝ)
    (tEnter tripLen weight : ι → ℝ) (m : ι) :
    tripCumulOrderAtRemDist v T tEnter tripLen weight m =
      fun x ↦ discreteCumulFlow v tEnter tripLen weight
        (tripTimeAtRemDist v T tEnter tripLen m x) x := by rfl

theorem tripCumulOrderAtRemDist_apply {ι : Type*} [Fintype ι] (v : ℝ → ℝ) (T : ℝ)
    (tEnter tripLen weight : ι → ℝ) (m : ι) (x : ℝ) :
    tripCumulOrderAtRemDist v T tEnter tripLen weight m x =
      discreteCumulFlow v tEnter tripLen weight
        (tripTimeAtRemDist v T tEnter tripLen m x) x := by rfl

/-- Explicit Heaviside sum formula for $N_m^x(x) = N(T_m(x), x)$ when
$\theta_m - x \in [0, z(T)]$. -/
theorem tripCumulOrderAtRemDist_eq {ι : Type*} [Fintype ι] {v : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (tEnter tripLen weight : ι → ℝ) (m : ι) {x : ℝ}
    (hx : tripCharDist v tEnter tripLen m - x ∈ Icc 0 (networkTravelDist v T)) :
    tripCumulOrderAtRemDist v T tEnter tripLen weight m x =
      ∑ i, weight i * heavisideStep (travelTime v T (tripCharDist v tEnter tripLen m - x) -
          tEnter i) *
        heavisideStep (tripCharDist v tEnter tripLen m - tripCharDist v tEnter tripLen i) := by
  have hrem := tripRemDist_tripTimeAtRemDist hT hv hv_pos tEnter tripLen m hx
  calc tripCumulOrderAtRemDist v T tEnter tripLen weight m x
      = discreteCumulFlow v tEnter tripLen weight (tripTimeAtRemDist v T tEnter tripLen m x)
          (tripRemDist v tEnter tripLen m (tripTimeAtRemDist v T tEnter tripLen m x)) := by
        rw [tripCumulOrderAtRemDist_apply, hrem]
    _ = tripCumulOrder v tEnter tripLen weight m (tripTimeAtRemDist v T tEnter tripLen m x) :=
        (tripCumulOrder_apply _ _ _ _ _ _).symm
    _ = _ := by rw [tripCumulOrder_eq, tripTimeAtRemDist_apply]

/-- Spatial cumulative order $x \mapsto N(T_m(x), x)$ is antitone on
$[\theta_m - z(T), \theta_m]$. -/
theorem antitoneOn_tripCumulOrderAtRemDist {ι : Type*} [Fintype ι] {v : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    {tEnter tripLen weight : ι → ℝ} (hw : ∀ i, 0 ≤ weight i) (m : ι) :
    AntitoneOn (tripCumulOrderAtRemDist v T tEnter tripLen weight m)
      (Icc (tripCharDist v tEnter tripLen m - networkTravelDist v T)
        (tripCharDist v tEnter tripLen m)) := by
  intro x₁ hx₁ x₂ hx₂ hxle
  have hz₁ : tripCharDist v tEnter tripLen m - x₁ ∈ Icc 0 (networkTravelDist v T) :=
    ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩
  have hz₂ : tripCharDist v tEnter tripLen m - x₂ ∈ Icc 0 (networkTravelDist v T) :=
    ⟨by linarith [hx₂.2], by linarith [hx₂.1]⟩
  have hτ : travelTime v T (tripCharDist v tEnter tripLen m - x₂) ≤
      travelTime v T (tripCharDist v tEnter tripLen m - x₁) :=
    (strictMonoOn_travelTime hT hv hv_pos).monotoneOn hz₂ hz₁ (sub_le_sub_left hxle _)
  rw [tripCumulOrderAtRemDist_eq hT hv hv_pos tEnter tripLen weight m hz₁,
    tripCumulOrderAtRemDist_eq hT hv hv_pos tEnter tripLen weight m hz₂,
    ← tripCumulOrder_eq, ← tripCumulOrder_eq]
  exact tripCumulOrder_mono_time v hw m hτ

/-- Remaining distance $X_m(\tau(z_0))$ of trip `m` parameterized by network travel distance. -/
def tripRemDistOfZ {ι : Type*} (v : ℝ → ℝ) (T : ℝ) (tEnter tripLen : ι → ℝ) (m : ι) (z₀ : ℝ) :
    ℝ :=
  tripRemDist v tEnter tripLen m (travelTime v T z₀)

theorem tripRemDistOfZ_def {ι : Type*} (v : ℝ → ℝ) (T : ℝ) (tEnter tripLen : ι → ℝ) (m : ι) :
    tripRemDistOfZ v T tEnter tripLen m =
      fun z₀ ↦ tripRemDist v tEnter tripLen m (travelTime v T z₀) := by rfl

theorem tripRemDistOfZ_apply {ι : Type*} (v : ℝ → ℝ) (T : ℝ) (tEnter tripLen : ι → ℝ) (m : ι)
    (z₀ : ℝ) :
    tripRemDistOfZ v T tEnter tripLen m z₀ =
      tripRemDist v tEnter tripLen m (travelTime v T z₀) := by rfl

/-- In network travel-distance coordinates, $X_m(\tau(z_0)) = \theta_m - z_0$ for
$z_0 \in [0, z(T)]$. -/
theorem tripRemDistOfZ_eq {ι : Type*} {v : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (tEnter tripLen : ι → ℝ) (m : ι) {z₀ : ℝ} (hz : z₀ ∈ Icc 0 (networkTravelDist v T)) :
    tripRemDistOfZ v T tEnter tripLen m z₀ = tripCharDist v tEnter tripLen m - z₀ := by
  rw [tripRemDistOfZ_apply, tripRemDist_apply, networkTravelDist_travelTime_eq hT hv hv_pos hz]

/-- Network travel distance $Z_m(x) = \theta_m - x$ when trip `m` has remaining distance `x`. -/
def tripTravelDistAtRemDist {ι : Type*} (v : ℝ → ℝ) (tEnter tripLen : ι → ℝ) (m : ι) (x : ℝ) :
    ℝ :=
  tripCharDist v tEnter tripLen m - x

theorem tripTravelDistAtRemDist_def {ι : Type*} (v : ℝ → ℝ) (tEnter tripLen : ι → ℝ) (m : ι) :
    tripTravelDistAtRemDist v tEnter tripLen m = fun x ↦ tripCharDist v tEnter tripLen m - x := by
  rfl

theorem tripTravelDistAtRemDist_apply {ι : Type*} (v : ℝ → ℝ) (tEnter tripLen : ι → ℝ)
    (m : ι) (x : ℝ) :
    tripTravelDistAtRemDist v tEnter tripLen m x = tripCharDist v tEnter tripLen m - x := by rfl

/-- Left-inverse identity $Z_m(X_m(\tau(z_0))) = z_0$ for $z_0 \in [0, z(T)]$. -/
theorem tripTravelDistAtRemDist_tripRemDistOfZ {ι : Type*} {v : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (tEnter tripLen : ι → ℝ) (m : ι) {z₀ : ℝ} (hz : z₀ ∈ Icc 0 (networkTravelDist v T)) :
    tripTravelDistAtRemDist v tEnter tripLen m (tripRemDistOfZ v T tEnter tripLen m z₀) = z₀ := by
  rw [tripRemDistOfZ_eq hT hv hv_pos tEnter tripLen m hz, tripTravelDistAtRemDist_apply]; ring

/-- Right-inverse identity $X_m(\tau(Z_m(x))) = x$ when $Z_m(x) \in [0, z(T)]$. -/
theorem tripRemDistOfZ_tripTravelDistAtRemDist {ι : Type*} {v : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (tEnter tripLen : ι → ℝ) (m : ι) {x : ℝ}
    (hx : tripTravelDistAtRemDist v tEnter tripLen m x ∈ Icc 0 (networkTravelDist v T)) :
    tripRemDistOfZ v T tEnter tripLen m (tripTravelDistAtRemDist v tEnter tripLen m x) = x := by
  rw [tripRemDistOfZ_eq hT hv hv_pos tEnter tripLen m hx, tripTravelDistAtRemDist_apply]; ring

/-- Cumulative order $N_m(\tau(z_0))$ of trip `m` parameterized by network travel distance. -/
def tripCumulOrderOfZ {ι : Type*} [Fintype ι] (v : ℝ → ℝ) (T : ℝ)
    (tEnter tripLen weight : ι → ℝ) (m : ι) (z₀ : ℝ) : ℝ :=
  tripCumulOrder v tEnter tripLen weight m (travelTime v T z₀)

theorem tripCumulOrderOfZ_def {ι : Type*} [Fintype ι] (v : ℝ → ℝ) (T : ℝ)
    (tEnter tripLen weight : ι → ℝ) (m : ι) :
    tripCumulOrderOfZ v T tEnter tripLen weight m =
      fun z₀ ↦ tripCumulOrder v tEnter tripLen weight m (travelTime v T z₀) := by rfl

theorem tripCumulOrderOfZ_apply {ι : Type*} [Fintype ι] (v : ℝ → ℝ) (T : ℝ)
    (tEnter tripLen weight : ι → ℝ) (m : ι) (z₀ : ℝ) :
    tripCumulOrderOfZ v T tEnter tripLen weight m z₀ =
      tripCumulOrder v tEnter tripLen weight m (travelTime v T z₀) := by rfl

/-- Explicit Heaviside sum formula for $N_m(\tau(z_0))$. -/
theorem tripCumulOrderOfZ_eq {ι : Type*} [Fintype ι] (v : ℝ → ℝ) (T : ℝ)
    (tEnter tripLen weight : ι → ℝ) (m : ι) (z₀ : ℝ) :
    tripCumulOrderOfZ v T tEnter tripLen weight m z₀ =
      ∑ i, weight i * heavisideStep (travelTime v T z₀ - tEnter i) *
        heavisideStep (tripCharDist v tEnter tripLen m - tripCharDist v tEnter tripLen i) := by
  rw [tripCumulOrderOfZ_apply, tripCumulOrder_eq]

/-- $z_0 \mapsto N_m(\tau(z_0))$ is monotone on $[0, z(T)]$ when trip weights are nonnegative. -/
theorem monotoneOn_tripCumulOrderOfZ {ι : Type*} [Fintype ι] {v : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    {tEnter tripLen weight : ι → ℝ} (hw : ∀ i, 0 ≤ weight i) (m : ι) :
    MonotoneOn (tripCumulOrderOfZ v T tEnter tripLen weight m)
      (Icc 0 (networkTravelDist v T)) := fun _ hz₁ _ hz₂ hzle ↦
  tripCumulOrder_mono_time v hw m ((strictMonoOn_travelTime hT hv hv_pos).monotoneOn hz₁ hz₂ hzle)

end TripTrajectories

/-! ### 4. Priority-Queue and Event-Based Formulations -/

section PriorityQueueAndEvents

/-- For any active trip `m` ($z(t) < \theta_m$), $N_m(t) - G(t)$ equals the total weight of active
trips whose characteristic distances do not exceed $\theta_m$. -/
theorem tripCumulOrder_sub_discreteCompletedTrips {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) {m : ι} {t : ℝ}
    (hact : networkTravelDist v t < tripCharDist v tEnter tripLen m) :
    tripCumulOrder v tEnter tripLen weight m t -
        discreteCompletedTrips v tEnter tripLen weight t =
      ∑ i ∈ Finset.univ.filter
        (fun i ↦ tEnter i ≤ t ∧ networkTravelDist v t < tripCharDist v tEnter tripLen i ∧
          tripCharDist v tEnter tripLen i ≤ tripCharDist v tEnter tripLen m), weight i := by
  rw [tripCumulOrder_eq_sum_filter, discreteCompletedTrips_eq_sum_filter]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := Finset.univ.filter
      (fun i ↦ tEnter i ≤ t ∧ tripCharDist v tEnter tripLen i ≤ tripCharDist v tEnter tripLen m))
    (p := fun i ↦ tripCharDist v tEnter tripLen i ≤ networkTravelDist v t) weight
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have hle : Finset.univ.filter (fun i ↦ (tEnter i ≤ t ∧
      tripCharDist v tEnter tripLen i ≤ tripCharDist v tEnter tripLen m) ∧
      tripCharDist v tEnter tripLen i ≤ networkTravelDist v t) =
    Finset.univ.filter (fun i ↦ tEnter i ≤ t ∧
      tripCharDist v tEnter tripLen i ≤ networkTravelDist v t) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hact.le⟩, h.2⟩⟩
  have hgt : Finset.univ.filter (fun i ↦ (tEnter i ≤ t ∧
      tripCharDist v tEnter tripLen i ≤ tripCharDist v tEnter tripLen m) ∧
      ¬ tripCharDist v tEnter tripLen i ≤ networkTravelDist v t) =
    Finset.univ.filter (fun i ↦ tEnter i ≤ t ∧
      networkTravelDist v t < tripCharDist v tEnter tripLen i ∧
      tripCharDist v tEnter tripLen i ≤ tripCharDist v tEnter tripLen m) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; tauto
  rw [hle, hgt] at hsplit; linarith

/-- Priority-queue characterization once all trips have entered ($\forall i, t_i \le t$). -/
theorem discreteCompletedTrips_eq_priorityQueue {ι : Type*} [Fintype ι] (v : ℝ → ℝ)
    (tEnter tripLen weight : ι → ℝ) {t : ℝ} (henter : ∀ i, tEnter i ≤ t) :
    discreteCompletedTrips v tEnter tripLen weight t =
        (∑ i ∈ Finset.univ.filter
          (fun i ↦ tripCharDist v tEnter tripLen i ≤ networkTravelDist v t), weight i) ∧
      ∀ m, networkTravelDist v t < tripCharDist v tEnter tripLen m →
        tripCumulOrder v tEnter tripLen weight m t -
            discreteCompletedTrips v tEnter tripLen weight t =
          ∑ i ∈ Finset.univ.filter
            (fun i ↦ networkTravelDist v t < tripCharDist v tEnter tripLen i ∧
              tripCharDist v tEnter tripLen i ≤ tripCharDist v tEnter tripLen m), weight i := by
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [discreteCompletedTrips_eq_sum_filter]; congr 1; ext i; simp [henter i]
  · rw [tripCumulOrder_sub_discreteCompletedTrips v tEnter tripLen weight hm]
    congr 1; ext i; simp [henter i]

/-- Exit time $T_m(0) = \tau(\theta_m)$ at which discrete trip `m` completes its trip. -/
def tripExitTime {ι : Type*} (v : ℝ → ℝ) (T : ℝ) (tEnter tripLen : ι → ℝ) (m : ι) : ℝ :=
  tripTimeAtRemDist v T tEnter tripLen m 0

theorem tripExitTime_def {ι : Type*} (v : ℝ → ℝ) (T : ℝ) (tEnter tripLen : ι → ℝ) :
    tripExitTime v T tEnter tripLen = fun m ↦ tripTimeAtRemDist v T tEnter tripLen m 0 := by rfl

@[simp]
theorem tripExitTime_apply {ι : Type*} (v : ℝ → ℝ) (T : ℝ) (tEnter tripLen : ι → ℝ) (m : ι) :
    tripExitTime v T tEnter tripLen m = tripTimeAtRemDist v T tEnter tripLen m 0 := by rfl

/-- Between consecutive entry/exit events where $\lambda(t) = \mu$ is constant on $(t_a, t_b)$
under the discrete generalized bathtub model, $z(t) = z(t_a) + V(\mu / L) (t - t_a)$. -/
theorem networkTravelDist_eq_linear_between_events {ι : Type*} [Fintype ι] {V : ℝ → ℝ} {L : ℝ}
    {v : ℝ → ℝ} {tEnter tripLen weight : ι → ℝ} {t_a t_b μ : ℝ}
    (hz_cont : ContinuousOn (networkTravelDist v) (Icc t_a t_b))
    (hgbm : IsDiscreteGBM V L v tEnter tripLen weight (Ioo t_a t_b))
    (hconst : ∀ s ∈ Ioo t_a t_b, discreteActiveTrips v tEnter tripLen weight s = μ)
    {t : ℝ} (ht : t ∈ Icc t_a t_b) :
    networkTravelDist v t = networkTravelDist v t_a + V (μ / L) * (t - t_a) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
  · ring
  · set v_k : ℝ := V (μ / L)
    set g : ℝ → ℝ := fun s ↦ networkTravelDist v s - v_k * (s - t_a)
    have hg_cont : ContinuousOn g (Icc t_a t) :=
      (hz_cont.mono (Icc_subset_Icc_right ht.2)).sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hg_deriv : ∀ s ∈ Ioo t_a t, HasDerivAt g 0 s := fun s hs ↦ by
      have hs_ab : s ∈ Ioo t_a t_b := ⟨hs.1, hs.2.trans_le ht.2⟩
      obtain ⟨hz_s, hv_s⟩ := hgbm s hs_ab
      rw [hconst s hs_ab] at hv_s; rw [hv_s] at hz_s
      have hlin : HasDerivAt (fun r ↦ v_k * (r - t_a)) v_k s := by
        simpa using ((hasDerivAt_id s).sub_const t_a).const_mul v_k
      simpa [g, v_k, Pi.sub_def] using hz_s.sub hlin
    obtain ⟨c, _, hc_slope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) ht_gt hg_cont hg_deriv
    have hdiff : g t - g t_a = 0 :=
      (div_eq_zero_iff.mp hc_slope.symm).resolve_right (sub_ne_zero.mpr ht_gt.ne')
    have hgt : g t = g t_a := sub_eq_zero.mp hdiff
    dsimp [g] at hgt; linarith

/-- Event-based exit-time characterization for discrete trip `m`: when the characteristic distance
$\theta_m$ lies in $[0, z(T)]$, `tripExitTime v T tEnter tripLen m` equals $\tau(\theta_m)$,
satisfies $z(T_m(0)) = \theta_m$, and reduces the trip's remaining distance $X_m(T_m(0))$ to
zero. -/
theorem tripExitTime_eq {ι : Type*} {v : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (tEnter tripLen : ι → ℝ) (m : ι)
    (hθ : tripCharDist v tEnter tripLen m ∈ Icc 0 (networkTravelDist v T)) :
    tripExitTime v T tEnter tripLen m =
        travelTime v T (tripCharDist v tEnter tripLen m) ∧
      networkTravelDist v (tripExitTime v T tEnter tripLen m) =
        tripCharDist v tEnter tripLen m ∧
      tripRemDist v tEnter tripLen m (tripExitTime v T tEnter tripLen m) = 0 := by
  have hz : networkTravelDist v (travelTime v T (tripCharDist v tEnter tripLen m)) =
      tripCharDist v tEnter tripLen m :=
    networkTravelDist_travelTime_eq hT hv hv_pos hθ
  refine ⟨by simp [tripExitTime_apply, tripTimeAtRemDist_apply], ?_, ?_⟩
  · simpa [tripExitTime_apply, tripTimeAtRemDist_apply] using hz
  · simp [tripRemDist_apply, tripExitTime_apply, tripTimeAtRemDist_apply, hz]

/-- When neither a trip entry nor a trip completion occurs on $(t_a, t_b]$, the number of active
trips $\lambda(t)$ remains constant across $[t_a, t_b]$. -/
theorem discreteActiveTrips_const_between_events {ι : Type*} [Fintype ι] {v : ℝ → ℝ}
    {t_a t_b : ℝ} (hz_mono : MonotoneOn (networkTravelDist v) (Icc t_a t_b))
    {tEnter tripLen weight : ι → ℝ}
    (hno_enter : ∀ m, ¬ (t_a < tEnter m ∧ tEnter m ≤ t_b))
    (hno_exit : ∀ m, ¬ (networkTravelDist v t_a < tripCharDist v tEnter tripLen m ∧
      tripCharDist v tEnter tripLen m ≤ networkTravelDist v t_b))
    {t : ℝ} (ht : t ∈ Icc t_a t_b) :
    discreteActiveTrips v tEnter tripLen weight t =
      discreteActiveTrips v tEnter tripLen weight t_a := by
  have hab : t_a ≤ t_b := ht.1.trans ht.2
  have hza : networkTravelDist v t_a ≤ networkTravelDist v t :=
    hz_mono (left_mem_Icc.mpr hab) ht ht.1
  have hzb : networkTravelDist v t ≤ networkTravelDist v t_b :=
    hz_mono ht (right_mem_Icc.mpr hab) ht.2
  rw [discreteActiveTrips_eq_sum_filter, discreteActiveTrips_eq_sum_filter]
  congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hm ↦ ⟨?_, hza.trans_lt hm.2⟩, fun hm ↦ ⟨hm.1.trans ht.1, ?_⟩⟩
  · by_contra hlt; exact hno_enter m ⟨lt_of_not_ge hlt, hm.1.trans ht.2⟩
  · by_contra hle; exact hno_exit m ⟨hm.2, (le_of_not_gt hle).trans hzb⟩

/-- Concrete two-trip (`Fin 2`) witness satisfying `IsDiscreteGBM` on $(0, 1)$ with a strictly
decreasing linear Greenshields speed-density relation $V(\rho) = 2 - \rho$. -/
theorem exists_fin2_discreteGBM_witness :
    ∃ (V : ℝ → ℝ) (L T : ℝ) (v : ℝ → ℝ) (tEnter tripLen weight : Fin 2 → ℝ),
      StrictAnti V ∧ 0 < L ∧ 0 < T ∧ ContinuousOn v (Icc 0 T) ∧
      (∀ s ∈ Ioo 0 T, 0 < v s) ∧ (∀ m, 0 < weight m) ∧
      tripCharDist v tEnter tripLen 0 < tripCharDist v tEnter tripLen 1 ∧
      IsDiscreteGBM V L v tEnter tripLen weight (Ioo 0 T) := by
  refine ⟨fun ρ ↦ 2 - ρ, 10, 1, fun _ ↦ (9 : ℝ) / 5, fun _ ↦ 0, ![2, 3], fun _ ↦ 1,
    fun _ _ hlt ↦ by linarith, by norm_num, by norm_num, continuousOn_const,
    fun _ _ ↦ by norm_num, fun _ ↦ by norm_num, ?_, ?_⟩
  · simp [tripCharDist_apply]; norm_num
  · intro t ht
    have hz : networkTravelDist (fun _ ↦ (9 : ℝ) / 5) t = (9 : ℝ) / 5 * t := by
      simp [networkTravelDist_apply]; ring
    refine ⟨hasDerivAt_networkTravelDist (by norm_num) continuousOn_const ht, ?_⟩
    have hact : discreteActiveTrips (fun _ ↦ (9 : ℝ) / 5) (fun _ ↦ 0) ![2, 3] (fun _ ↦ 1) t =
        2 := by
      rw [discreteActiveTrips_apply, discreteTotalEntering_apply, discreteCompletedTrips_eq_sum,
        Fin.sum_univ_two, Fin.sum_univ_two, hz]
      have ht0 : 0 ≤ t - 0 := by linarith [ht.1]
      have hc0 : (9 : ℝ) / 5 * t - tripCharDist (fun _ ↦ (9 : ℝ) / 5) (fun _ ↦ 0) ![2, 3] 0 <
          0 := by simp [tripCharDist_apply]; linarith [ht.2]
      have hc1 : (9 : ℝ) / 5 * t - tripCharDist (fun _ ↦ (9 : ℝ) / 5) (fun _ ↦ 0) ![2, 3] 1 <
          0 := by simp [tripCharDist_apply]; linarith [ht.2]
      rw [heavisideStep_of_nonneg ht0, heavisideStep_of_neg hc0, heavisideStep_of_neg hc1]
      norm_num
    rw [hact]; norm_num

end PriorityQueueAndEvents

end Papers.arxiv_2505_10014

end
