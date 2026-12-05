module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moustapha Pemy, Na Zhang, "Minimal
   Shortfall Strategies for Liquidation of a Basket of Stocks using Reinforcement Learning",
   arXiv:2502.07868 (v1), https://arxiv.org/abs/2502.07868v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2502_07868.TradingModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Minimal Shortfall Execution, Tracking Error Dynamics, and Bellman Q-Functions

This module formalizes Section 3 (`The Minimal Shortfall Execution`, equations (4)–(11)) and the
shortfall eventual-stabilization and uniform-boundedness argument in the proof of Theorem 3.2 of
Moustapha Pemy and Na Zhang, *Minimal Shortfall Strategies for Liquidation of a Basket of Stocks
using Reinforcement Learning* (`arXiv:2502.07868v1`), under standard Lean axioms:

1. **Expected implementation shortfall and tracking error dynamics** (`stockExpectedShortfall`,
   `basketExpectedShortfall`, `trackingError`, `trackingErrorStep`, `trackingError_recurrence`,
   `stockExpectedShortfall_eq_trackingError`): cumulative expected shortfall `F_{i,k}` and basket
   total `F_k` relative to the arrival price vector `sBar`, the discrete-time tracking error
   recurrence for `x_{i,k} = S_{i,k} - sBar_i`, and the shortfall-tracking-error identity.
2. **Eventual stabilization and uniform boundedness of shortfall**
   (`stockExpectedShortfall_eq_of_vanish`, `basketExpectedShortfall_eq_of_vanish`,
   `basketExpectedShortfall_increment_eq_zero_of_vanish`,
   `exists_bound_basketExpectedShortfall_of_vanish`): when trading vanishes after a finite
   liquidation horizon `K` (`a ω j i = 0` for `j > K`), all subsequent shortfall increments vanish
   and the sequence `(F_k)_{k ≥ 0}` is uniformly bounded.
3. **Finite- and infinite-horizon state-action value functions and Bellman optimality**
   (`horizonPolicyV`, `horizonPolicyQ`, `infinitePolicyQ`, `tendsto_horizonPolicyQ`,
   `horizonOptV`, `horizonOptQ`, `infiniteOptQ`, `horizonOptQ_succ`, `tendsto_horizonOptQ`):
   finite-horizon dynamic programming iterations and their geometric convergence to the
   infinite-horizon discounted state-action value functions on a finite MDP (passing from
   minimizing shortfall cost `F` to maximizing reward `r = -F` via
   `ProbabilityTheory.optBellmanOp`).

## Main declarations

- `stockExpectedShortfall`, `basketExpectedShortfall`, `trackingError`, `trackingErrorStep`,
  `trackingError_recurrence`, `stockExpectedShortfall_eq_trackingError`,
  `basketExpectedShortfall_eq_trackingError`.
- `stockExpectedShortfall_eq_of_vanish`, `basketExpectedShortfall_eq_of_vanish`,
  `basketExpectedShortfall_increment_eq_zero_of_vanish`,
  `exists_bound_basketExpectedShortfall_of_vanish`.
- `horizonPolicyV`, `horizonPolicyQ`, `infinitePolicyQ`,
  `abs_horizonPolicyQ_sub_infinitePolicyQ_le`, `tendsto_horizonPolicyV`,
  `tendsto_horizonPolicyQ`.
- `horizonOptV`, `horizonOptQ`, `infiniteOptQ`, `horizonOptQ_succ`,
  `abs_horizonOptQ_sub_infiniteOptQ_le`, `tendsto_horizonOptV`, `tendsto_horizonOptQ`,
  `horizonPolicyQ_le_horizonOptQ`, `infinitePolicyQ_le_infiniteOptQ`.

## Source correspondence

Corresponds to `LiquidationBasketofStocks.tex` (Section 3,
lines 404–502, and the shortfall boundedness step at line 594, `arXiv:2502.07868v1`):
- Equations,: `stockExpectedShortfall`,
  `basketExpectedShortfall`.
- Equation: `trackingError`, `trackingErrorStep`,
  `trackingError_recurrence`.
- Equation: `stockExpectedShortfall_eq_trackingError`,
  `basketExpectedShortfall_eq_trackingError`.
- Proof of Theorem 3.2 (line 594): `basketExpectedShortfall_increment_eq_zero_of_vanish`,
  `exists_bound_basketExpectedShortfall_of_vanish`.
- Definition 3.1, Equations,,,,:
  `horizonPolicyV`, `horizonPolicyQ`, `infinitePolicyQ`, `tendsto_horizonPolicyQ`,
  `horizonOptV`, `horizonOptQ`, `infiniteOptQ`, `horizonOptQ_succ`, `tendsto_horizonOptQ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07868

/-! ### 1. Expected Shortfall and Tracking Error Dynamics -/

/-- Expected implementation shortfall `F_{i,k} = ∑_{j=1}^k 𝔼[a_{i,j} (S_{i,j} - sBar_i)]` of
stock `i` up to trading period `k` relative to arrival price `sBar i`. -/
def stockExpectedShortfall {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    {n : ℕ} (a S : Ω → ℕ → Fin n → ℝ) (sBar : Fin n → ℝ) (i : Fin n) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, ∫ ω, a ω j i * (S ω j i - sBar i) ∂P

/-- Definitional unfolding of `stockExpectedShortfall`. -/
theorem stockExpectedShortfall_def {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    {n : ℕ} (a S : Ω → ℕ → Fin n → ℝ) (sBar : Fin n → ℝ) (i : Fin n) (k : ℕ) :
    stockExpectedShortfall P a S sBar i k =
      ∑ j ∈ Finset.Icc 1 k, ∫ ω, a ω j i * (S ω j i - sBar i) ∂P := by
  rfl

/-- Evaluation formula for `stockExpectedShortfall`. -/
@[simp]
theorem stockExpectedShortfall_apply {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    {n : ℕ} (a S : Ω → ℕ → Fin n → ℝ) (sBar : Fin n → ℝ) (i : Fin n) (k : ℕ) :
    stockExpectedShortfall P a S sBar i k =
      ∑ j ∈ Finset.Icc 1 k, ∫ ω, a ω j i * (S ω j i - sBar i) ∂P := by
  rfl

theorem stockExpectedShortfall_zero {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    {n : ℕ} (a S : Ω → ℕ → Fin n → ℝ) (sBar : Fin n → ℝ) (i : Fin n) :
    stockExpectedShortfall P a S sBar i 0 = 0 := by
  simp [stockExpectedShortfall_apply]

theorem stockExpectedShortfall_succ {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    {n : ℕ} (a S : Ω → ℕ → Fin n → ℝ) (sBar : Fin n → ℝ) (i : Fin n) (k : ℕ) :
    stockExpectedShortfall P a S sBar i (k + 1) =
      stockExpectedShortfall P a S sBar i k +
        ∫ ω, a ω (k + 1) i * (S ω (k + 1) i - sBar i) ∂P := by
  simp only [stockExpectedShortfall_apply]
  exact Finset.sum_Icc_succ_top (Nat.succ_pos k) _

/-- Overall expected implementation shortfall `F_k = ∑_{i=1}^n F_{i,k}` for the basket of stocks
up to trading period `k`. -/
def basketExpectedShortfall {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    {n : ℕ} (a S : Ω → ℕ → Fin n → ℝ) (sBar : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, stockExpectedShortfall P a S sBar i k

/-- Definitional unfolding of `basketExpectedShortfall`. -/
theorem basketExpectedShortfall_def {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    {n : ℕ} (a S : Ω → ℕ → Fin n → ℝ) (sBar : Fin n → ℝ) (k : ℕ) :
    basketExpectedShortfall P a S sBar k =
      ∑ i : Fin n, stockExpectedShortfall P a S sBar i k := by
  rfl

/-- Evaluation formula for `basketExpectedShortfall`. -/
@[simp]
theorem basketExpectedShortfall_apply {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    {n : ℕ} (a S : Ω → ℕ → Fin n → ℝ) (sBar : Fin n → ℝ) (k : ℕ) :
    basketExpectedShortfall P a S sBar k =
      ∑ i : Fin n, stockExpectedShortfall P a S sBar i k := by
  rfl

theorem basketExpectedShortfall_zero {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    {n : ℕ} (a S : Ω → ℕ → Fin n → ℝ) (sBar : Fin n → ℝ) :
    basketExpectedShortfall P a S sBar 0 = 0 := by
  simp [basketExpectedShortfall_apply]

theorem basketExpectedShortfall_succ {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    {n : ℕ} (a S : Ω → ℕ → Fin n → ℝ) (sBar : Fin n → ℝ) (k : ℕ) :
    basketExpectedShortfall P a S sBar (k + 1) =
      basketExpectedShortfall P a S sBar k +
        ∑ i : Fin n, ∫ ω, a ω (k + 1) i * (S ω (k + 1) i - sBar i) ∂P := by
  simp only [basketExpectedShortfall_apply, stockExpectedShortfall_succ, Finset.sum_add_distrib]

/-- Shortfall tracking error `x_{i,k} = S_{i,k} - sBar_i` for stock `i` at trading time `k`. -/
def trackingError {n : ℕ} (S : ℕ → Fin n → ℝ) (sBar : Fin n → ℝ) (k : ℕ) (i : Fin n) : ℝ :=
  S k i - sBar i

/-- Definitional unfolding of `trackingError`. -/
theorem trackingError_def {n : ℕ} (S : ℕ → Fin n → ℝ) (sBar : Fin n → ℝ) (k : ℕ) (i : Fin n) :
    trackingError S sBar k i = S k i - sBar i := by
  rfl

/-- Evaluation formula for `trackingError`. -/
@[simp]
theorem trackingError_apply {n : ℕ} (S : ℕ → Fin n → ℝ) (sBar : Fin n → ℝ) (k : ℕ) (i : Fin n) :
    trackingError S sBar k i = S k i - sBar i := by
  rfl

theorem trackingError_eq_zero_iff {n : ℕ} (S : ℕ → Fin n → ℝ) (sBar : Fin n → ℝ)
    (k : ℕ) (i : Fin n) :
    trackingError S sBar k i = 0 ↔ S k i = sBar i := by
  simp [trackingError_apply, sub_eq_zero]

/-- One-step tracking error transition operator mapping `x_k = S_k - sBar` to `x_{k+1}`. -/
def trackingErrorStep {n : ℕ} (p : BasketPriceParams n) (sBar x a xi : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ x i + p.τ * (linearImpact (p.lam i) (a i) + p.mu i) * x i +
    Real.sqrt p.τ * (∑ j : Fin n, p.sigma i j * xi j) * x i +
    p.τ * sBar i * (linearImpact (p.lam i) (a i) + p.mu i) +
    sBar i * Real.sqrt p.τ * (∑ j : Fin n, p.sigma i j * xi j)

/-- Definitional unfolding of `trackingErrorStep`. -/
theorem trackingErrorStep_def {n : ℕ} (p : BasketPriceParams n) (sBar x a xi : Fin n → ℝ) :
    trackingErrorStep p sBar x a xi =
      fun i ↦ x i + p.τ * (linearImpact (p.lam i) (a i) + p.mu i) * x i +
        Real.sqrt p.τ * (∑ j : Fin n, p.sigma i j * xi j) * x i +
        p.τ * sBar i * (linearImpact (p.lam i) (a i) + p.mu i) +
        sBar i * Real.sqrt p.τ * (∑ j : Fin n, p.sigma i j * xi j) := by
  rfl

/-- Evaluation formula for `trackingErrorStep` at stock `i`. -/
@[simp]
theorem trackingErrorStep_apply {n : ℕ} (p : BasketPriceParams n)
    (sBar x a xi : Fin n → ℝ) (i : Fin n) :
    trackingErrorStep p sBar x a xi i =
      x i + p.τ * (p.lam i * a i + p.mu i) * x i +
        Real.sqrt p.τ * (∑ j : Fin n, p.sigma i j * xi j) * x i +
        p.τ * sBar i * (p.lam i * a i + p.mu i) +
        sBar i * Real.sqrt p.τ * (∑ j : Fin n, p.sigma i j * xi j) := by
  simp [trackingErrorStep_def]

/-- Initial condition and one-step recurrence for the shortfall tracking error along
`priceTrajectory`. -/
theorem trackingError_recurrence {n : ℕ} (p : BasketPriceParams n) (s₀ sBar : Fin n → ℝ)
    (a xi : ℕ → Fin n → ℝ) :
    (∀ i : Fin n, trackingError (priceTrajectory p s₀ a xi) sBar 0 i = s₀ i - sBar i) ∧
      ∀ (k : ℕ) (i : Fin n),
        trackingError (priceTrajectory p s₀ a xi) sBar (k + 1) i =
          trackingErrorStep p sBar (trackingError (priceTrajectory p s₀ a xi) sBar k)
            (a k) (xi k) i := by
  refine ⟨fun i ↦ ?_, fun k i ↦ ?_⟩
  · simp [trackingError_apply, priceTrajectory_zero]
  · simp only [trackingError_apply, priceTrajectory_succ, trackingErrorStep_apply]
    rw [priceStep_sub_arrival]
    ring

/-- Expected shortfall of stock `i` expressed in terms of the tracking error process. -/
theorem stockExpectedShortfall_eq_trackingError {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) {n : ℕ} (a S : Ω → ℕ → Fin n → ℝ) (sBar : Fin n → ℝ)
    (i : Fin n) (k : ℕ) :
    stockExpectedShortfall P a S sBar i k =
      ∑ j ∈ Finset.Icc 1 k, ∫ ω, a ω j i * trackingError (S ω) sBar j i ∂P := by
  rfl

/-- Overall basket expected shortfall expressed in terms of the tracking error process. -/
theorem basketExpectedShortfall_eq_trackingError {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) {n : ℕ} (a S : Ω → ℕ → Fin n → ℝ) (sBar : Fin n → ℝ) (k : ℕ) :
    basketExpectedShortfall P a S sBar k =
      ∑ i : Fin n, ∑ j ∈ Finset.Icc 1 k, ∫ ω, a ω j i * trackingError (S ω) sBar j i ∂P := by
  rfl

/-! ### 2. Eventual Stabilization and Uniform Boundedness of Shortfall -/

/-- If stock `i` is not traded after step `K`, its cumulative expected shortfall stabilizes at
`stockExpectedShortfall P a S sBar i K`. -/
theorem stockExpectedShortfall_eq_of_vanish {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) {n : ℕ} (a S : Ω → ℕ → Fin n → ℝ) (sBar : Fin n → ℝ)
    (i : Fin n) {K : ℕ} (hvanish : ∀ ω, ∀ j > K, ∀ r : Fin n, a ω j r = 0)
    {m : ℕ} (hm : K ≤ m) :
    stockExpectedShortfall P a S sBar i m = stockExpectedShortfall P a S sBar i K := by
  simp only [stockExpectedShortfall_apply]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hm) fun j _ hjK ↦ ?_
  have hgt : K < j := by
    by_contra hle
    exact hjK (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ‹_›).1, Nat.not_lt.mp hle⟩)
  have hzero : (fun ω ↦ a ω j i * (S ω j i - sBar i)) = 0 := by
    funext ω
    simp [hvanish ω j hgt i]
  rw [hzero]
  simp

/-- If no stock is traded after step `K`, the basket expected shortfall stabilizes at
`basketExpectedShortfall P a S sBar K`. -/
theorem basketExpectedShortfall_eq_of_vanish {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) {n : ℕ} (a S : Ω → ℕ → Fin n → ℝ) (sBar : Fin n → ℝ)
    {K : ℕ} (hvanish : ∀ ω, ∀ j > K, ∀ i : Fin n, a ω j i = 0) {m : ℕ} (hm : K ≤ m) :
    basketExpectedShortfall P a S sBar m = basketExpectedShortfall P a S sBar K := by
  simp only [basketExpectedShortfall_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact stockExpectedShortfall_eq_of_vanish P a S sBar i hvanish hm

/-- Once liquidation finishes by period `K`, the basket expected shortfall equals `F_K` for every
`m > K` and every subsequent single-period increment vanishes. -/
theorem basketExpectedShortfall_increment_eq_zero_of_vanish {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) {n : ℕ} (a S : Ω → ℕ → Fin n → ℝ) (sBar : Fin n → ℝ)
    {K : ℕ} (hvanish : ∀ ω, ∀ j > K, ∀ i : Fin n, a ω j i = 0) {m : ℕ} (hm : K < m) :
    basketExpectedShortfall P a S sBar m = basketExpectedShortfall P a S sBar K ∧
      basketExpectedShortfall P a S sBar (m + 1) -
        basketExpectedShortfall P a S sBar m = 0 := by
  have hm₁ : basketExpectedShortfall P a S sBar m = basketExpectedShortfall P a S sBar K :=
    basketExpectedShortfall_eq_of_vanish P a S sBar hvanish hm.le
  have hm₂ : basketExpectedShortfall P a S sBar (m + 1) =
      basketExpectedShortfall P a S sBar K :=
    basketExpectedShortfall_eq_of_vanish P a S sBar hvanish (Nat.le_succ_of_le hm.le)
  exact ⟨hm₁, by linarith⟩

/-- Uniform boundedness of `(F_k)_{k ≥ 0}` when liquidation completes within a finite
horizon `K`. -/
theorem exists_bound_basketExpectedShortfall_of_vanish {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) {n : ℕ} (a S : Ω → ℕ → Fin n → ℝ) (sBar : Fin n → ℝ)
    {K : ℕ} (hvanish : ∀ ω, ∀ j > K, ∀ i : Fin n, a ω j i = 0) :
    ∃ B : ℝ, ∀ k : ℕ, |basketExpectedShortfall P a S sBar k| ≤ B := by
  refine ⟨(Finset.Iic K).sup' Finset.nonempty_Iic
    (fun j ↦ |basketExpectedShortfall P a S sBar j|), fun k ↦ ?_⟩
  by_cases hk : k ≤ K
  · exact Finset.le_sup' (fun j ↦ |basketExpectedShortfall P a S sBar j|) (Finset.mem_Iic.mpr hk)
  · have hle : K ≤ k := Nat.le_of_not_ge hk
    rw [basketExpectedShortfall_eq_of_vanish P a S sBar hvanish hle]
    exact Finset.le_sup' (fun j ↦ |basketExpectedShortfall P a S sBar j|)
      (Finset.mem_Iic.mpr le_rfl)

/-! ### 3. Finite- and Infinite-Horizon Q-Functions and Bellman Equation -/

/-- `p`-step policy evaluation iterate `V^d_p` starting from `V^d_0 = 0` under deterministic
stationary policy `d`. -/
def horizonPolicyV {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)
    (γ : ℝ) (d : S → A) : ℕ → S → ℝ
  | 0 => 0
  | p + 1 => ProbabilityTheory.policyBellmanOp P r γ d (horizonPolicyV P r γ d p)

/-- Definitional unfolding of `horizonPolicyV`. -/
theorem horizonPolicyV_def {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)
    (γ : ℝ) (d : S → A) :
    horizonPolicyV P r γ d =
      Nat.rec 0 (fun _ prev ↦ ProbabilityTheory.policyBellmanOp P r γ d prev) := by
  funext p
  induction p with
  | zero => rfl
  | succ p ih => simp [horizonPolicyV, ih]

@[simp]
theorem horizonPolicyV_zero {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)
    (γ : ℝ) (d : S → A) :
    horizonPolicyV P r γ d 0 = 0 := by
  rfl

@[simp]
theorem horizonPolicyV_succ {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)
    (γ : ℝ) (d : S → A) (p : ℕ) :
    horizonPolicyV P r γ d (p + 1) =
      ProbabilityTheory.policyBellmanOp P r γ d (horizonPolicyV P r γ d p) := by
  rfl

theorem horizonPolicyV_eq_iterate {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)
    (γ : ℝ) (d : S → A) (p : ℕ) :
    horizonPolicyV P r γ d p = (ProbabilityTheory.policyBellmanOp P r γ d)^[p] 0 := by
  induction p with
  | zero => rfl
  | succ p ih => rw [horizonPolicyV_succ, ih, Function.iterate_succ_apply']

/-- Finite-horizon state-action value function `Q^d_p(s, a)` after `p` value-iteration steps. -/
def horizonPolicyQ {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)
    (γ : ℝ) (d : S → A) (p : ℕ) (s : S) (a : A) : ℝ :=
  ProbabilityTheory.bellmanActionVal P r γ (horizonPolicyV P r γ d p) s a

/-- Definitional unfolding of `horizonPolicyQ`. -/
theorem horizonPolicyQ_def {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)
    (γ : ℝ) (d : S → A) (p : ℕ) (s : S) (a : A) :
    horizonPolicyQ P r γ d p s a =
      ProbabilityTheory.bellmanActionVal P r γ (horizonPolicyV P r γ d p) s a := by
  rfl

/-- Evaluation formula for `horizonPolicyQ`. -/
@[simp]
theorem horizonPolicyQ_apply {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)
    (γ : ℝ) (d : S → A) (p : ℕ) (s : S) (a : A) :
    horizonPolicyQ P r γ d p s a =
      ProbabilityTheory.bellmanActionVal P r γ (horizonPolicyV P r γ d p) s a := by
  rfl

theorem horizonPolicyQ_zero {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)
    (γ : ℝ) (d : S → A) (s : S) (a : A) :
    horizonPolicyQ P r γ d 0 s a = r s a := by
  simp [horizonPolicyQ_apply]

theorem horizonPolicyQ_succ {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)
    (γ : ℝ) (d : S → A) (p : ℕ) (s : S) (a : A) :
    horizonPolicyQ P r γ d (p + 1) s a =
      r s a + γ * ∑ s' : S, (P s a s').toReal * horizonPolicyQ P r γ d p s' (d s') := by
  simp only [horizonPolicyQ_apply, horizonPolicyV_succ, ProbabilityTheory.bellmanActionVal_def,
    ProbabilityTheory.policyBellmanOp_apply]

/-- Infinite-horizon discounted state-action value function `Q^d(s, a)` of policy `d`. -/
def infinitePolicyQ {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) (s : S) (a : A) : ℝ :=
  ProbabilityTheory.bellmanActionVal P r γ (ProbabilityTheory.policyValue P r hγ₀ hγ₁ d) s a

/-- Definitional unfolding of `infinitePolicyQ`. -/
theorem infinitePolicyQ_def {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) (s : S) (a : A) :
    infinitePolicyQ P r hγ₀ hγ₁ d s a =
      ProbabilityTheory.bellmanActionVal P r γ
        (ProbabilityTheory.policyValue P r hγ₀ hγ₁ d) s a := by
  rfl

/-- Evaluation formula for `infinitePolicyQ`. -/
@[simp]
theorem infinitePolicyQ_apply {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) (s : S) (a : A) :
    infinitePolicyQ P r hγ₀ hγ₁ d s a =
      ProbabilityTheory.bellmanActionVal P r γ
        (ProbabilityTheory.policyValue P r hγ₀ hγ₁ d) s a := by
  rfl

/-- Bellman evaluation fixed-point equation for `infinitePolicyQ`. -/
theorem infinitePolicyQ_eq_bellman {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) (s : S) (a : A) :
    infinitePolicyQ P r hγ₀ hγ₁ d s a =
      r s a + γ * ∑ s' : S, (P s a s').toReal * infinitePolicyQ P r hγ₀ hγ₁ d s' (d s') := by
  simp only [infinitePolicyQ_apply, ProbabilityTheory.bellmanActionVal_def]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  have hfp := congrFun (ProbabilityTheory.policyBellmanOp_policyValue P r hγ₀ hγ₁ d) s'
  rw [ProbabilityTheory.policyBellmanOp_apply, ProbabilityTheory.bellmanActionVal_def] at hfp
  rw [← hfp]

/-- Explicit geometric rate bound between `horizonPolicyQ P r γ d p s a` and `infinitePolicyQ`. -/
theorem abs_horizonPolicyQ_sub_infinitePolicyQ_le {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (d : S → A) (p : ℕ) (s : S) (a : A) :
    |horizonPolicyQ P r γ d p s a - infinitePolicyQ P r hγ₀ hγ₁ d s a| ≤
      γ * (γ ^ p / (1 - γ) * ‖ProbabilityTheory.policyBellmanOp P r γ d 0 - 0‖) := by
  have hdiff : horizonPolicyQ P r γ d p s a - infinitePolicyQ P r hγ₀ hγ₁ d s a =
      γ * ∑ s' : S, (P s a s').toReal *
        (horizonPolicyV P r γ d p s' - ProbabilityTheory.policyValue P r hγ₀ hγ₁ d s') := by
    simp only [horizonPolicyQ_apply, infinitePolicyQ_apply, ProbabilityTheory.bellmanActionVal_def]
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    ring
  rw [hdiff, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  have hsum_le : |∑ s' : S, (P s a s').toReal *
        (horizonPolicyV P r γ d p s' - ProbabilityTheory.policyValue P r hγ₀ hγ₁ d s')| ≤
      ∑ s' : S, (P s a s').toReal *
        ‖horizonPolicyV P r γ d p - ProbabilityTheory.policyValue P r hγ₀ hγ₁ d‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hn := norm_le_pi_norm
      (horizonPolicyV P r γ d p - ProbabilityTheory.policyValue P r hγ₀ hγ₁ d) s'
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using hn
  have hsum_eq : ∑ s' : S, (P s a s').toReal *
        ‖horizonPolicyV P r γ d p - ProbabilityTheory.policyValue P r hγ₀ hγ₁ d‖ =
      ‖horizonPolicyV P r γ d p - ProbabilityTheory.policyValue P r hγ₀ hγ₁ d‖ := by
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hf := ProbabilityTheory.contractingWith_policyBellmanOp P r hγ₀ hγ₁ d
  have hdist := hf.apriori_dist_iterate_fixedPoint_le 0 p
  rw [dist_eq_norm, dist_comm 0, dist_eq_norm] at hdist
  calc |∑ s' : S, (P s a s').toReal *
          (horizonPolicyV P r γ d p s' - ProbabilityTheory.policyValue P r hγ₀ hγ₁ d s')|
      ≤ ‖horizonPolicyV P r γ d p - ProbabilityTheory.policyValue P r hγ₀ hγ₁ d‖ :=
        hsum_le.trans_eq hsum_eq
    _ ≤ γ ^ p / (1 - γ) * ‖ProbabilityTheory.policyBellmanOp P r γ d 0 - 0‖ := by
        rw [horizonPolicyV_eq_iterate, ProbabilityTheory.policyValue_def]
        change ‖(ProbabilityTheory.policyBellmanOp P r γ d)^[p] 0 -
          (ProbabilityTheory.contractingWith_policyBellmanOp P r hγ₀ hγ₁ d).fixedPoint
            (ProbabilityTheory.policyBellmanOp P r γ d)‖ ≤
          ‖ProbabilityTheory.policyBellmanOp P r γ d 0 - 0‖ * γ ^ p / (1 - γ) at hdist
        exact hdist.trans_eq (by ring)

/-- Convergence of finite-horizon policy value iterates `V^d_p` to `V^d` as `p → ∞`. -/
theorem tendsto_horizonPolicyV {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) :
    Filter.Tendsto (horizonPolicyV P r γ d) Filter.atTop
      (nhds (ProbabilityTheory.policyValue P r hγ₀ hγ₁ d)) := by
  have hiter : horizonPolicyV P r γ d =
      fun p ↦ (ProbabilityTheory.policyBellmanOp P r γ d)^[p] 0 :=
    funext (horizonPolicyV_eq_iterate P r γ d)
  rw [hiter, ProbabilityTheory.policyValue_def]
  exact
    (ProbabilityTheory.contractingWith_policyBellmanOp P r hγ₀ hγ₁ d).tendsto_iterate_fixedPoint 0

/-- Convergence of finite-horizon policy state-action value functions `Q^d_p(s, a)` to
`Q^d(s, a)` as `p → ∞`. -/
theorem tendsto_horizonPolicyQ {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) (s : S) (a : A) :
    Filter.Tendsto (fun p ↦ horizonPolicyQ P r γ d p s a) Filter.atTop
      (nhds (infinitePolicyQ P r hγ₀ hγ₁ d s a)) := by
  refine tendsto_sub_nhds_zero_iff.mp ?_
  have hlim : Filter.Tendsto
      (fun p : ℕ ↦ γ * (γ ^ p / (1 - γ) * ‖ProbabilityTheory.policyBellmanOp P r γ d 0 - 0‖))
      Filter.atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁
    have h1 := ((hpow.div_const (1 - γ)).mul_const
      ‖ProbabilityTheory.policyBellmanOp P r γ d 0 - 0‖).const_mul γ
    simpa using h1
  refine squeeze_zero_norm (fun p ↦ ?_) hlim
  rw [Real.norm_eq_abs]
  exact abs_horizonPolicyQ_sub_infinitePolicyQ_le P r hγ₀ hγ₁ d p s a

/-- `p`-step optimal Bellman value iteration `V_p` starting from `V_0 = 0`. -/
def horizonOptV {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) : ℕ → S → ℝ
  | 0 => 0
  | p + 1 => ProbabilityTheory.optBellmanOp P r γ (horizonOptV P r γ p)

/-- Definitional unfolding of `horizonOptV`. -/
theorem horizonOptV_def {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) :
    horizonOptV P r γ = Nat.rec 0 (fun _ prev ↦ ProbabilityTheory.optBellmanOp P r γ prev) := by
  funext p
  induction p with
  | zero => rfl
  | succ p ih => simp [horizonOptV, ih]

@[simp]
theorem horizonOptV_zero {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) :
    horizonOptV P r γ 0 = 0 := by
  rfl

@[simp]
theorem horizonOptV_succ {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (p : ℕ) :
    horizonOptV P r γ (p + 1) = ProbabilityTheory.optBellmanOp P r γ (horizonOptV P r γ p) := by
  rfl

theorem horizonOptV_eq_iterate {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (p : ℕ) :
    horizonOptV P r γ p = (ProbabilityTheory.optBellmanOp P r γ)^[p] 0 := by
  induction p with
  | zero => rfl
  | succ p ih => rw [horizonOptV_succ, ih, Function.iterate_succ_apply']

/-- Finite-horizon optimal state-action value function `Q_p(s, a)` after `p` Bellman backups. -/
def horizonOptQ {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (p : ℕ) (s : S) (a : A) : ℝ :=
  ProbabilityTheory.bellmanActionVal P r γ (horizonOptV P r γ p) s a

/-- Definitional unfolding of `horizonOptQ`. -/
theorem horizonOptQ_def {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (p : ℕ) (s : S) (a : A) :
    horizonOptQ P r γ p s a =
      ProbabilityTheory.bellmanActionVal P r γ (horizonOptV P r γ p) s a := by
  rfl

/-- Evaluation formula for `horizonOptQ`. -/
@[simp]
theorem horizonOptQ_apply {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (p : ℕ) (s : S) (a : A) :
    horizonOptQ P r γ p s a =
      ProbabilityTheory.bellmanActionVal P r γ (horizonOptV P r γ p) s a := by
  rfl

theorem horizonOptQ_zero {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (s : S) (a : A) :
    horizonOptQ P r γ 0 s a = r s a := by
  simp [horizonOptQ_apply]

/-- Infinite-horizon optimal state-action value function `Q*(s, a)`. -/
def infiniteOptQ {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) (a : A) : ℝ :=
  ProbabilityTheory.bellmanActionVal P r γ (ProbabilityTheory.optValue P r hγ₀ hγ₁) s a

/-- Definitional unfolding of `infiniteOptQ`. -/
theorem infiniteOptQ_def {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) (a : A) :
    infiniteOptQ P r hγ₀ hγ₁ s a =
      ProbabilityTheory.bellmanActionVal P r γ (ProbabilityTheory.optValue P r hγ₀ hγ₁) s a := by
  rfl

/-- Evaluation formula for `infiniteOptQ`. -/
@[simp]
theorem infiniteOptQ_apply {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) (a : A) :
    infiniteOptQ P r hγ₀ hγ₁ s a =
      ProbabilityTheory.bellmanActionVal P r γ (ProbabilityTheory.optValue P r hγ₀ hγ₁) s a := by
  rfl

/-- Dynamic programming recursion
`Q_{p+1}(s, a) = r(s, a) + γ ∑_{s'} P(s' | s, a) sup_{a'} Q_p(s', a')` for the finite-horizon
optimal `Q`-functions. -/
theorem horizonOptQ_succ {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (p : ℕ) (s : S) (a : A) :
    horizonOptQ P r γ (p + 1) s a =
      r s a + γ * ∑ s' : S, (P s a s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ horizonOptQ P r γ p s' a') := by
  simp only [horizonOptQ_apply, horizonOptV_succ, ProbabilityTheory.bellmanActionVal_def,
    ProbabilityTheory.optBellmanOp_apply]

/-- Bellman optimality fixed-point equation for `infiniteOptQ`. -/
theorem infiniteOptQ_eq_bellman {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) (a : A) :
    infiniteOptQ P r hγ₀ hγ₁ s a =
      r s a + γ * ∑ s' : S, (P s a s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ infiniteOptQ P r hγ₀ hγ₁ s' a') := by
  rw [infiniteOptQ_apply, ProbabilityTheory.bellmanActionVal_def]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  have hfp := congrFun (ProbabilityTheory.optBellmanOp_optValue P r hγ₀ hγ₁) s'
  rw [ProbabilityTheory.optBellmanOp_apply] at hfp
  simp only [infiniteOptQ_apply]
  rw [hfp]

/-- Explicit geometric rate bound between `horizonOptQ P r γ p s a` and `infiniteOptQ`. -/
theorem abs_horizonOptQ_sub_infiniteOptQ_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (p : ℕ) (s : S) (a : A) :
    |horizonOptQ P r γ p s a - infiniteOptQ P r hγ₀ hγ₁ s a| ≤
      γ * (γ ^ p / (1 - γ) * ‖ProbabilityTheory.optBellmanOp P r γ 0 - 0‖) := by
  have hdiff : horizonOptQ P r γ p s a - infiniteOptQ P r hγ₀ hγ₁ s a =
      γ * ∑ s' : S, (P s a s').toReal *
        (horizonOptV P r γ p s' - ProbabilityTheory.optValue P r hγ₀ hγ₁ s') := by
    simp only [horizonOptQ_apply, infiniteOptQ_apply, ProbabilityTheory.bellmanActionVal_def]
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    ring
  rw [hdiff, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  have hsum_le : |∑ s' : S, (P s a s').toReal *
        (horizonOptV P r γ p s' - ProbabilityTheory.optValue P r hγ₀ hγ₁ s')| ≤
      ∑ s' : S, (P s a s').toReal *
        ‖horizonOptV P r γ p - ProbabilityTheory.optValue P r hγ₀ hγ₁‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hn := norm_le_pi_norm (horizonOptV P r γ p - ProbabilityTheory.optValue P r hγ₀ hγ₁) s'
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using hn
  have hsum_eq : ∑ s' : S, (P s a s').toReal *
        ‖horizonOptV P r γ p - ProbabilityTheory.optValue P r hγ₀ hγ₁‖ =
      ‖horizonOptV P r γ p - ProbabilityTheory.optValue P r hγ₀ hγ₁‖ := by
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  calc |∑ s' : S, (P s a s').toReal *
          (horizonOptV P r γ p s' - ProbabilityTheory.optValue P r hγ₀ hγ₁ s')|
      ≤ ‖horizonOptV P r γ p - ProbabilityTheory.optValue P r hγ₀ hγ₁‖ := hsum_le.trans_eq hsum_eq
    _ ≤ γ ^ p / (1 - γ) * ‖ProbabilityTheory.optBellmanOp P r γ 0 - 0‖ := by
        rw [horizonOptV_eq_iterate]
        exact ProbabilityTheory.norm_iterate_optBellmanOp_sub_optValue_le P r hγ₀ hγ₁ 0 p

/-- Convergence of finite-horizon optimal value iterates `V_p` to `V*` as `p → ∞`. -/
theorem tendsto_horizonOptV {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    Filter.Tendsto (horizonOptV P r γ) Filter.atTop
      (nhds (ProbabilityTheory.optValue P r hγ₀ hγ₁)) := by
  have hiter : horizonOptV P r γ = fun p ↦ (ProbabilityTheory.optBellmanOp P r γ)^[p] 0 :=
    funext (horizonOptV_eq_iterate P r γ)
  rw [hiter, ProbabilityTheory.optValue_def]
  exact (ProbabilityTheory.contractingWith_optBellmanOp P r hγ₀ hγ₁).tendsto_iterate_fixedPoint 0

/-- Convergence of finite-horizon optimal state-action value functions `Q_p(s, a)` to `Q*(s, a)`
as `p → ∞`. -/
theorem tendsto_horizonOptQ {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) (a : A) :
    Filter.Tendsto (fun p ↦ horizonOptQ P r γ p s a) Filter.atTop
      (nhds (infiniteOptQ P r hγ₀ hγ₁ s a)) := by
  refine tendsto_sub_nhds_zero_iff.mp ?_
  have hlim : Filter.Tendsto
      (fun p : ℕ ↦ γ * (γ ^ p / (1 - γ) * ‖ProbabilityTheory.optBellmanOp P r γ 0 - 0‖))
      Filter.atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁
    have h1 := ((hpow.div_const (1 - γ)).mul_const
      ‖ProbabilityTheory.optBellmanOp P r γ 0 - 0‖).const_mul γ
    simpa using h1
  refine squeeze_zero_norm (fun p ↦ ?_) hlim
  rw [Real.norm_eq_abs]
  exact abs_horizonOptQ_sub_infiniteOptQ_le P r hγ₀ hγ₁ p s a

/-- For `γ ≥ 0`, every finite-horizon policy `Q`-function is dominated by the optimal `p`-step
`Q`-function. -/
theorem horizonPolicyQ_le_horizonOptQ {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (d : S → A)
    (p : ℕ) (s : S) (a : A) :
    horizonPolicyQ P r γ d p s a ≤ horizonOptQ P r γ p s a := by
  have hv : horizonPolicyV P r γ d p ≤ horizonOptV P r γ p := by
    induction p with
    | zero => exact le_rfl
    | succ p ih =>
      exact (ProbabilityTheory.policyBellmanOp_mono P r hγ₀ d ih).trans
        (ProbabilityTheory.policyBellmanOp_le_optBellmanOp P r γ d (horizonOptV P r γ p))
  exact ProbabilityTheory.bellmanActionVal_mono P r hγ₀ hv s a

/-- Every stationary deterministic policy `Q`-function is dominated by `infiniteOptQ`. -/
theorem infinitePolicyQ_le_infiniteOptQ {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (d : S → A) (s : S) (a : A) :
    infinitePolicyQ P r hγ₀ hγ₁ d s a ≤ infiniteOptQ P r hγ₀ hγ₁ s a :=
  ProbabilityTheory.bellmanActionVal_mono P r hγ₀
    (ProbabilityTheory.policyValue_le_optValue P r hγ₀ hγ₁ d) s a

end Papers.arxiv_2502_07868
