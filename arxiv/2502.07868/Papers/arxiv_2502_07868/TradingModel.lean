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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete-Time Multi-Asset Liquidation Model, VWAP Benchmarks, and 6-Stock Calibration

This module formalizes Section 2 (`Trading Model`) and the 6-stock empirical parameter calibration
in Section 5 (`Application`) of Moustapha Pemy and Na Zhang, *Minimal Shortfall Strategies for
Liquidation of a Basket of Stocks using Reinforcement Learning* (`arXiv:2502.07868v1`), under
standard Lean axioms:

1. **Basket price parameters** (`BasketPriceParams`): discrete time step `τ > 0`, drift vector
   `μ ∈ ℝⁿ`, cross-asset volatility/covariance matrix `σ ∈ ℝⁿˣⁿ`, and linear market impact
   coefficients `λ ∈ (-1, 1)ⁿ`.
2. **Linear market impact and discrete-time price dynamics** (`linearImpact`, `stepGrowthFactor`,
   `priceStep`, `priceTrajectory`): one-step transition operator
   `S_{i,k+1} = S_{i,k} + τ (λ_i a_{i,k} + μ_i) S_{i,k} + √τ (∑_j σ_{ij} ξ_{j,k}) S_{i,k}`,
   trajectory recursion from initial prices `s₀`, positivity preservation, zero-action/zero-noise
   exponential drift, and arrival-price tracking-error decomposition.
3. **Admissible liquidation strategies** (`AdmissiblePolicy`, `uniformPolicy`): finitely
   supported trading sequences `(a_k)_{k ≥ 0}` satisfying `∑_{k=0}^∞ a_{i,k} = N_i` for every stock
   `i`, finite-horizon sum reduction, and existence of bounded admissible policies for arbitrary
   per-trade action thresholds `M_i > 0`.
4. **Market and trader VWAP benchmarks** (`marketVWAP`, `traderVWAP`): volume-weighted average
   prices over trading periods `1, …, k`, constant-price identities, and guarded convex-hull
   bounds `[lo, hi]` and strict positivity under nonnegative weights with positive total volume.
5. **6-stock intraday calibration** (`sixStockReturns`, `sixStockCov`, `sixStockActionBounds`,
   `sixStockImpact`, `sixStockParams`): exact calibrated returns, covariance matrix, action
   thresholds, and market impact parameters for AAPL, GOOG, IBM, T, VZ, and XOM, together with
   existence of bounded admissible liquidation policies and concrete witness verification.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07868

/-! ### 1. Basket Price Model Parameters -/

/-- Discrete-time basket price model parameters: time step `τ > 0`, expected return rates `mu`,
cross-asset volatility/covariance matrix `sigma`, and linear market impact coefficients `lam`
lying in `(-1, 1)`. -/
@[ext]
structure BasketPriceParams (n : ℕ) where
  /-- Time step elapsed between consecutive trading periods. -/
  τ : ℝ
  /-- Strict positivity of the time step. -/
  hτ : 0 < τ
  /-- Expected rate of return of each stock. -/
  mu : Fin n → ℝ
  /-- Cross-asset volatility/covariance matrix. -/
  sigma : Matrix (Fin n) (Fin n) ℝ
  /-- Linear market impact coefficient of each stock. -/
  lam : Fin n → ℝ
  /-- Each linear market impact coefficient lies strictly in `(-1, 1)`. -/
  hlam : ∀ i, lam i ∈ Set.Ioo (-1) 1

namespace BasketPriceParams

variable {n : ℕ} (p : BasketPriceParams n)

theorem neg_one_lt_lam (i : Fin n) : -1 < p.lam i := (p.hlam i).1

theorem lam_lt_one (i : Fin n) : p.lam i < 1 := (p.hlam i).2

theorem abs_lam_lt_one (i : Fin n) : |p.lam i| < 1 :=
  abs_lt.mpr (p.hlam i)

theorem sqrt_τ_pos : 0 < Real.sqrt p.τ :=
  Real.sqrt_pos.mpr p.hτ

theorem sqrt_τ_sq : Real.sqrt p.τ ^ 2 = p.τ :=
  Real.sq_sqrt p.hτ.le

end BasketPriceParams

/-! ### 2. Linear Market Impact and Discrete-Time Stock Price Dynamics -/

/-- Linear relative price impact function `f_i(x) = λ_i x` of trading `x` shares. -/
def linearImpact (lam : ℝ) (x : ℝ) : ℝ := lam * x

theorem linearImpact_def (lam x : ℝ) : linearImpact lam x = lam * x := by rfl

@[simp]
theorem linearImpact_apply (lam x : ℝ) : linearImpact lam x = lam * x := by rfl

theorem linearImpact_zero (lam : ℝ) : linearImpact lam 0 = 0 := by
  simp [linearImpact_apply]

/-- One-step multiplicative growth factor
`1 + τ (λ_i a_i + μ_i) + √τ ∑_j σ_{ij} ξ_j` for stock `i`. -/
def stepGrowthFactor {n : ℕ} (p : BasketPriceParams n) (a xi : Fin n → ℝ) (i : Fin n) : ℝ :=
  1 + p.τ * (p.lam i * a i + p.mu i) + Real.sqrt p.τ * (∑ j : Fin n, p.sigma i j * xi j)

theorem stepGrowthFactor_def {n : ℕ} (p : BasketPriceParams n) (a xi : Fin n → ℝ) (i : Fin n) :
    stepGrowthFactor p a xi i =
      1 + p.τ * (p.lam i * a i + p.mu i) + Real.sqrt p.τ * (∑ j : Fin n, p.sigma i j * xi j) := by
  rfl

@[simp]
theorem stepGrowthFactor_apply {n : ℕ} (p : BasketPriceParams n) (a xi : Fin n → ℝ) (i : Fin n) :
    stepGrowthFactor p a xi i =
      1 + p.τ * (p.lam i * a i + p.mu i) + Real.sqrt p.τ * (∑ j : Fin n, p.sigma i j * xi j) := by
  rfl

theorem stepGrowthFactor_zero_zero {n : ℕ} (p : BasketPriceParams n) (i : Fin n) :
    stepGrowthFactor p 0 0 i = 1 + p.τ * p.mu i := by
  simp [stepGrowthFactor_apply]

/-- Discrete-time one-step stock price transition operator `H(S, a, ξ)`. -/
def priceStep {n : ℕ} (p : BasketPriceParams n) (S a xi : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ S i + p.τ * (linearImpact (p.lam i) (a i) + p.mu i) * S i +
    Real.sqrt p.τ * (∑ j : Fin n, p.sigma i j * xi j) * S i

theorem priceStep_def {n : ℕ} (p : BasketPriceParams n) (S a xi : Fin n → ℝ) :
    priceStep p S a xi = fun i ↦ S i + p.τ * (linearImpact (p.lam i) (a i) + p.mu i) * S i +
      Real.sqrt p.τ * (∑ j : Fin n, p.sigma i j * xi j) * S i := by
  rfl

@[simp]
theorem priceStep_apply {n : ℕ} (p : BasketPriceParams n) (S a xi : Fin n → ℝ) (i : Fin n) :
    priceStep p S a xi i = S i + p.τ * (p.lam i * a i + p.mu i) * S i +
      Real.sqrt p.τ * (∑ j : Fin n, p.sigma i j * xi j) * S i := by
  rfl

theorem priceStep_eq_mul_stepGrowthFactor {n : ℕ} (p : BasketPriceParams n)
    (S a xi : Fin n → ℝ) (i : Fin n) :
    priceStep p S a xi i = S i * stepGrowthFactor p a xi i := by
  simp only [priceStep_apply, stepGrowthFactor_apply]
  ring

theorem priceStep_pos {n : ℕ} (p : BasketPriceParams n) {S a xi : Fin n → ℝ} {i : Fin n}
    (hS : 0 < S i) (hg : 0 < stepGrowthFactor p a xi i) :
    0 < priceStep p S a xi i := by
  rw [priceStep_eq_mul_stepGrowthFactor]
  exact mul_pos hS hg

theorem priceStep_nonneg {n : ℕ} (p : BasketPriceParams n) {S a xi : Fin n → ℝ} {i : Fin n}
    (hS : 0 ≤ S i) (hg : 0 ≤ stepGrowthFactor p a xi i) :
    0 ≤ priceStep p S a xi i := by
  rw [priceStep_eq_mul_stepGrowthFactor]
  exact mul_nonneg hS hg

theorem priceStep_zero_action_zero_noise {n : ℕ} (p : BasketPriceParams n)
    (S : Fin n → ℝ) (i : Fin n) :
    priceStep p S 0 0 i = (1 + p.τ * p.mu i) * S i := by
  rw [priceStep_eq_mul_stepGrowthFactor, stepGrowthFactor_zero_zero, mul_comm]

/-- Decomposition of the one-step arrival-price deviation `priceStep p S a xi i - sBar i` in
terms of the current deviation `S i - sBar i` and the arrival price `sBar i`. -/
theorem priceStep_sub_arrival {n : ℕ} (p : BasketPriceParams n)
    (S sBar a xi : Fin n → ℝ) (i : Fin n) :
    priceStep p S a xi i - sBar i =
      (S i - sBar i) + p.τ * (p.lam i * a i + p.mu i) * (S i - sBar i) +
      Real.sqrt p.τ * (∑ j : Fin n, p.sigma i j * xi j) * (S i - sBar i) +
      sBar i * p.τ * (p.lam i * a i + p.mu i) +
      sBar i * Real.sqrt p.τ * (∑ j : Fin n, p.sigma i j * xi j) := by
  simp only [priceStep_apply]
  ring

/-- Discrete-time stock price trajectory `(S_k)_{k ≥ 0}` starting at `s₀` under trading sequence
`a` and noise sequence `ξ`. -/
def priceTrajectory {n : ℕ} (p : BasketPriceParams n) (s₀ : Fin n → ℝ)
    (a xi : ℕ → Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => s₀
  | k + 1 => priceStep p (priceTrajectory p s₀ a xi k) (a k) (xi k)

theorem priceTrajectory_def {n : ℕ} (p : BasketPriceParams n) (s₀ : Fin n → ℝ)
    (a xi : ℕ → Fin n → ℝ) :
    priceTrajectory p s₀ a xi = Nat.rec s₀
      (fun k prev ↦ priceStep p prev (a k) (xi k)) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [priceTrajectory, ih]

@[simp]
theorem priceTrajectory_zero {n : ℕ} (p : BasketPriceParams n) (s₀ : Fin n → ℝ)
    (a xi : ℕ → Fin n → ℝ) :
    priceTrajectory p s₀ a xi 0 = s₀ := by
  rfl

@[simp]
theorem priceTrajectory_succ {n : ℕ} (p : BasketPriceParams n) (s₀ : Fin n → ℝ)
    (a xi : ℕ → Fin n → ℝ) (k : ℕ) :
    priceTrajectory p s₀ a xi (k + 1) =
      priceStep p (priceTrajectory p s₀ a xi k) (a k) (xi k) := by
  rfl

theorem priceTrajectory_pos {n : ℕ} (p : BasketPriceParams n) {s₀ : Fin n → ℝ}
    {a xi : ℕ → Fin n → ℝ} {i : Fin n} (hs₀ : 0 < s₀ i)
    (hg : ∀ k : ℕ, 0 < stepGrowthFactor p (a k) (xi k) i) (k : ℕ) :
    0 < priceTrajectory p s₀ a xi k i := by
  induction k with
  | zero => exact hs₀
  | succ k ih => exact priceStep_pos p ih (hg k)

theorem priceTrajectory_nonneg {n : ℕ} (p : BasketPriceParams n) {s₀ : Fin n → ℝ}
    {a xi : ℕ → Fin n → ℝ} {i : Fin n} (hs₀ : 0 ≤ s₀ i)
    (hg : ∀ k : ℕ, 0 ≤ stepGrowthFactor p (a k) (xi k) i) (k : ℕ) :
    0 ≤ priceTrajectory p s₀ a xi k i := by
  induction k with
  | zero => exact hs₀
  | succ k ih => exact priceStep_nonneg p ih (hg k)

theorem priceTrajectory_zero_action_zero_noise {n : ℕ} (p : BasketPriceParams n)
    (s₀ : Fin n → ℝ) (k : ℕ) (i : Fin n) :
    priceTrajectory p s₀ (fun _ ↦ 0) (fun _ ↦ 0) k i = (1 + p.τ * p.mu i) ^ k * s₀ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [priceTrajectory_succ, priceStep_zero_action_zero_noise, ih, pow_succ']
    ring

/-! ### 3. Admissible Trading Strategies / Liquidation Policies -/

/-- A trading sequence `a : ℕ → Fin n → ℝ` is an admissible liquidation policy for target share
quantities `N : Fin n → ℝ` if all trades vanish after some finite step `K` and the total traded
shares of stock `i` equal `N i` for every `i`. -/
def AdmissiblePolicy {n : ℕ} (N : Fin n → ℝ) (a : ℕ → Fin n → ℝ) : Prop :=
  (∃ K : ℕ, ∀ k > K, ∀ i : Fin n, a k i = 0) ∧ ∀ i : Fin n, ∑' k : ℕ, a k i = N i

theorem admissiblePolicy_def {n : ℕ} (N : Fin n → ℝ) (a : ℕ → Fin n → ℝ) :
    AdmissiblePolicy N a =
      ((∃ K : ℕ, ∀ k > K, ∀ i : Fin n, a k i = 0) ∧ ∀ i : Fin n, ∑' k : ℕ, a k i = N i) := by
  rfl

@[simp]
theorem admissiblePolicy_iff {n : ℕ} (N : Fin n → ℝ) (a : ℕ → Fin n → ℝ) :
    AdmissiblePolicy N a ↔
      (∃ K : ℕ, ∀ k > K, ∀ i : Fin n, a k i = 0) ∧ ∀ i : Fin n, ∑' k : ℕ, a k i = N i := by
  rfl

/-- An infinite series over `ℕ` vanishing for `k > K` equals the finite sum over `range (K + 1)`. -/
theorem tsum_eq_sum_range_of_vanish {f : ℕ → ℝ} {K : ℕ} (hf : ∀ k > K, f k = 0) :
    ∑' k : ℕ, f k = ∑ k ∈ Finset.range (K + 1), f k := by
  refine tsum_eq_sum fun k hk ↦ hf k ?_
  rw [Finset.mem_range, not_lt] at hk
  exact Nat.lt_of_succ_le hk

namespace AdmissiblePolicy

variable {n : ℕ} {N : Fin n → ℝ} {a : ℕ → Fin n → ℝ}

theorem exists_horizon (ha : AdmissiblePolicy N a) :
    ∃ K : ℕ, ∀ k > K, ∀ i : Fin n, a k i = 0 := ha.1

theorem tsum_eq (ha : AdmissiblePolicy N a) (i : Fin n) :
    ∑' k : ℕ, a k i = N i := ha.2 i

theorem tsum_eq_sum_range (_ha : AdmissiblePolicy N a) {K : ℕ}
    (hK : ∀ k > K, ∀ i : Fin n, a k i = 0) (i : Fin n) :
    ∑' k : ℕ, a k i = ∑ k ∈ Finset.range (K + 1), a k i :=
  tsum_eq_sum_range_of_vanish fun k hk ↦ hK k hk i

theorem sum_range_eq (ha : AdmissiblePolicy N a) {K : ℕ}
    (hK : ∀ k > K, ∀ i : Fin n, a k i = 0) (i : Fin n) :
    ∑ k ∈ Finset.range (K + 1), a k i = N i := by
  rw [← ha.tsum_eq_sum_range hK i, ha.tsum_eq i]

theorem summable (ha : AdmissiblePolicy N a) (i : Fin n) :
    Summable (fun k ↦ a k i) := by
  obtain ⟨K, hK⟩ := ha.exists_horizon
  refine summable_of_ne_finset_zero (s := Finset.range (K + 1)) fun k hk ↦ hK k ?_ i
  rw [Finset.mem_range, not_lt] at hk
  exact Nat.lt_of_succ_le hk

end AdmissiblePolicy

/-- Uniform liquidation policy executing `N i / (K + 1)` shares at steps `0, …, K` and `0`
thereafter. -/
def uniformPolicy {n : ℕ} (N : Fin n → ℝ) (K : ℕ) (k : ℕ) (i : Fin n) : ℝ :=
  if k ≤ K then N i / ((K : ℝ) + 1) else 0

theorem uniformPolicy_def {n : ℕ} (N : Fin n → ℝ) (K : ℕ) :
    uniformPolicy N K = fun k i ↦ if k ≤ K then N i / ((K : ℝ) + 1) else 0 := by
  rfl

@[simp]
theorem uniformPolicy_apply {n : ℕ} (N : Fin n → ℝ) (K k : ℕ) (i : Fin n) :
    uniformPolicy N K k i = if k ≤ K then N i / ((K : ℝ) + 1) else 0 := by
  rfl

theorem uniformPolicy_apply_of_le {n : ℕ} (N : Fin n → ℝ) {K k : ℕ} (hk : k ≤ K) (i : Fin n) :
    uniformPolicy N K k i = N i / ((K : ℝ) + 1) := by
  rw [uniformPolicy_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hk h

theorem uniformPolicy_apply_of_gt {n : ℕ} (N : Fin n → ℝ) {K k : ℕ} (hk : K < k) (i : Fin n) :
    uniformPolicy N K k i = 0 := by
  rw [uniformPolicy_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hk)

theorem uniformPolicy_admissible {n : ℕ} (N : Fin n → ℝ) (K : ℕ) :
    AdmissiblePolicy N (uniformPolicy N K) := by
  refine ⟨⟨K, fun k hk i ↦ uniformPolicy_apply_of_gt N hk i⟩, fun i ↦ ?_⟩
  rw [tsum_eq_sum_range_of_vanish fun k hk ↦ uniformPolicy_apply_of_gt N hk i]
  have hsum : ∑ k ∈ Finset.range (K + 1), uniformPolicy N K k i =
      ∑ _k ∈ Finset.range (K + 1), N i / ((K : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact uniformPolicy_apply_of_le N (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) i
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hpos : (K : ℝ) + 1 ≠ 0 := by positivity
  exact mul_div_cancel₀ (N i) hpos

theorem abs_uniformPolicy_le {n : ℕ} (N : Fin n → ℝ) (K k : ℕ) (i : Fin n) :
    |uniformPolicy N K k i| ≤ |N i| / ((K : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  by_cases hk : k ≤ K
  · rw [uniformPolicy_apply_of_le N hk i, abs_div, abs_of_pos hpos]
  · rw [uniformPolicy_apply_of_gt N (not_le.mp hk) i, abs_zero]
    exact div_nonneg (abs_nonneg _) hpos.le

theorem AdmissiblePolicy.exists_uniform_policy {n : ℕ} (N : Fin n → ℝ) (K : ℕ) :
    ∃ a : ℕ → Fin n → ℝ, AdmissiblePolicy N a ∧
      ∀ k i, |a k i| ≤ |N i| / ((K : ℝ) + 1) :=
  ⟨uniformPolicy N K, uniformPolicy_admissible N K, abs_uniformPolicy_le N K⟩

theorem AdmissiblePolicy.exists_bounded_policy {n : ℕ} (N M : Fin n → ℝ)
    (hM : ∀ i : Fin n, 0 < M i) :
    ∃ a : ℕ → Fin n → ℝ, AdmissiblePolicy N a ∧ ∀ k i, |a k i| ≤ M i := by
  obtain ⟨K, hK⟩ := exists_nat_gt (∑ i : Fin n, |N i| / M i)
  refine ⟨uniformPolicy N K, uniformPolicy_admissible N K, fun k i ↦ ?_⟩
  refine (abs_uniformPolicy_le N K k i).trans ?_
  have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hKpos]
  have hterm : |N i| / M i ≤ ∑ j : Fin n, |N j| / M j :=
    Finset.single_le_sum (fun j _ ↦ div_nonneg (abs_nonneg _) (hM j).le) (Finset.mem_univ i)
  have hle : |N i| / M i ≤ (K : ℝ) + 1 := by linarith
  have hmul := (div_le_iff₀ (hM i)).mp hle
  linarith

/-! ### 4. Market VWAP and Trader VWAP Benchmarks -/

/-- Market volume-weighted average price (VWAP) of stock `i` after `k` trading periods:
`M_{i,k} = (∑_{j=1}^k V_{i,j} S_{i,j}) / (∑_{j=1}^k V_{i,j})`. -/
def marketVWAP {n : ℕ} (V S : ℕ → Fin n → ℝ) (i : Fin n) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 k, V j i * S j i) / (∑ j ∈ Finset.Icc 1 k, V j i)

theorem marketVWAP_def {n : ℕ} (V S : ℕ → Fin n → ℝ) (i : Fin n) (k : ℕ) :
    marketVWAP V S i k =
      (∑ j ∈ Finset.Icc 1 k, V j i * S j i) / (∑ j ∈ Finset.Icc 1 k, V j i) := by
  rfl

@[simp]
theorem marketVWAP_apply {n : ℕ} (V S : ℕ → Fin n → ℝ) (i : Fin n) (k : ℕ) :
    marketVWAP V S i k =
      (∑ j ∈ Finset.Icc 1 k, V j i * S j i) / (∑ j ∈ Finset.Icc 1 k, V j i) := by
  rfl

/-- Trader volume-weighted average price (VWAP) of stock `i` after `k` trading periods:
`T_{i,k} = (∑_{j=1}^k a_{i,j} S_{i,j}) / (∑_{j=1}^k a_{i,j})`. -/
def traderVWAP {n : ℕ} (a S : ℕ → Fin n → ℝ) (i : Fin n) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 k, a j i * S j i) / (∑ j ∈ Finset.Icc 1 k, a j i)

theorem traderVWAP_def {n : ℕ} (a S : ℕ → Fin n → ℝ) (i : Fin n) (k : ℕ) :
    traderVWAP a S i k =
      (∑ j ∈ Finset.Icc 1 k, a j i * S j i) / (∑ j ∈ Finset.Icc 1 k, a j i) := by
  rfl

@[simp]
theorem traderVWAP_apply {n : ℕ} (a S : ℕ → Fin n → ℝ) (i : Fin n) (k : ℕ) :
    traderVWAP a S i k =
      (∑ j ∈ Finset.Icc 1 k, a j i * S j i) / (∑ j ∈ Finset.Icc 1 k, a j i) := by
  rfl

theorem traderVWAP_eq_marketVWAP {n : ℕ} (a S : ℕ → Fin n → ℝ) (i : Fin n) (k : ℕ) :
    traderVWAP a S i k = marketVWAP a S i k := by
  rfl

theorem marketVWAP_zero {n : ℕ} (V S : ℕ → Fin n → ℝ) (i : Fin n) :
    marketVWAP V S i 0 = 0 := by
  simp [marketVWAP_apply]

theorem traderVWAP_zero {n : ℕ} (a S : ℕ → Fin n → ℝ) (i : Fin n) :
    traderVWAP a S i 0 = 0 :=
  marketVWAP_zero a S i

theorem marketVWAP_const_price {n : ℕ} (V : ℕ → Fin n → ℝ) (c : ℝ) (i : Fin n) (k : ℕ)
    (hV : ∑ j ∈ Finset.Icc 1 k, V j i ≠ 0) :
    marketVWAP V (fun _ _ ↦ c) i k = c := by
  rw [marketVWAP_apply, ← Finset.sum_mul, mul_div_cancel_left₀ c hV]

theorem traderVWAP_const_price {n : ℕ} (a : ℕ → Fin n → ℝ) (c : ℝ) (i : Fin n) (k : ℕ)
    (ha : ∑ j ∈ Finset.Icc 1 k, a j i ≠ 0) :
    traderVWAP a (fun _ _ ↦ c) i k = c :=
  marketVWAP_const_price a c i k ha

theorem marketVWAP_mem_Icc {n : ℕ} {V S : ℕ → Fin n → ℝ} {i : Fin n} {k : ℕ} {lo hi : ℝ}
    (hV0 : ∀ j ∈ Finset.Icc 1 k, 0 ≤ V j i)
    (hVsum : 0 < ∑ j ∈ Finset.Icc 1 k, V j i)
    (hS : ∀ j ∈ Finset.Icc 1 k, lo ≤ S j i ∧ S j i ≤ hi) :
    lo ≤ marketVWAP V S i k ∧ marketVWAP V S i k ≤ hi := by
  rw [marketVWAP_apply, le_div_iff₀ hVsum, div_le_iff₀ hVsum]
  constructor
  · calc
      lo * ∑ j ∈ Finset.Icc 1 k, V j i = ∑ j ∈ Finset.Icc 1 k, V j i * lo := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ mul_comm lo (V j i)
      _ ≤ ∑ j ∈ Finset.Icc 1 k, V j i * S j i :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hS j hj).1 (hV0 j hj)
  · calc
      ∑ j ∈ Finset.Icc 1 k, V j i * S j i ≤ ∑ j ∈ Finset.Icc 1 k, V j i * hi :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hS j hj).2 (hV0 j hj)
      _ = hi * ∑ j ∈ Finset.Icc 1 k, V j i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ mul_comm (V j i) hi

theorem traderVWAP_mem_Icc {n : ℕ} {a S : ℕ → Fin n → ℝ} {i : Fin n} {k : ℕ} {lo hi : ℝ}
    (ha0 : ∀ j ∈ Finset.Icc 1 k, 0 ≤ a j i)
    (hasum : 0 < ∑ j ∈ Finset.Icc 1 k, a j i)
    (hS : ∀ j ∈ Finset.Icc 1 k, lo ≤ S j i ∧ S j i ≤ hi) :
    lo ≤ traderVWAP a S i k ∧ traderVWAP a S i k ≤ hi :=
  marketVWAP_mem_Icc ha0 hasum hS

theorem marketVWAP_pos {n : ℕ} {V S : ℕ → Fin n → ℝ} {i : Fin n} {k : ℕ}
    (hV0 : ∀ j ∈ Finset.Icc 1 k, 0 ≤ V j i)
    (hVsum : 0 < ∑ j ∈ Finset.Icc 1 k, V j i)
    (hS : ∀ j ∈ Finset.Icc 1 k, 0 < S j i) :
    0 < marketVWAP V S i k := by
  rw [marketVWAP_apply]
  refine div_pos ?_ hVsum
  have hnonneg : 0 ≤ ∑ j ∈ Finset.Icc 1 k, V j i * S j i :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (hV0 j hj) (hS j hj).le
  refine lt_of_le_of_ne hnonneg fun heq ↦ ?_
  have hzero : ∀ j ∈ Finset.Icc 1 k, V j i * S j i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
      mul_nonneg (hV0 j hj) (hS j hj).le).mp heq.symm
  have hVzero : ∑ j ∈ Finset.Icc 1 k, V j i = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rcases mul_eq_zero.mp (hzero j hj) with hVj | hSj
    · exact hVj
    · exact absurd hSj (hS j hj).ne'
  linarith

theorem traderVWAP_pos {n : ℕ} {a S : ℕ → Fin n → ℝ} {i : Fin n} {k : ℕ}
    (ha0 : ∀ j ∈ Finset.Icc 1 k, 0 ≤ a j i)
    (hasum : 0 < ∑ j ∈ Finset.Icc 1 k, a j i)
    (hS : ∀ j ∈ Finset.Icc 1 k, 0 < S j i) :
    0 < traderVWAP a S i k :=
  marketVWAP_pos ha0 hasum hS

/-! ### 5. 6-Stock Application Calibration (AAPL, GOOG, IBM, T, VZ, XOM) -/

/-- Calibrated expected mean returns `(μ₁, …, μ₆)` for AAPL, GOOG, IBM, T, VZ, and XOM from
Section 5 of the paper. -/
def sixStockReturns : Fin 6 → ℝ :=
  ![-3.53e-6, -2.16e-7, -1.49e-6, -1.06e-5, -7.66e-6, 5.94e-6]

theorem sixStockReturns_def :
    sixStockReturns = ![-3.53e-6, -2.16e-7, -1.49e-6, -1.06e-5, -7.66e-6, 5.94e-6] := by
  rfl

@[simp]
theorem sixStockReturns_apply (i : Fin 6) :
    sixStockReturns i =
      (![-3.53e-6, -2.16e-7, -1.49e-6, -1.06e-5, -7.66e-6, 5.94e-6] : Fin 6 → ℝ) i := by
  rfl

/-- Calibrated 6-stock covariance matrix `(σ_{ij})_{1 ≤ i,j ≤ 6}` for AAPL, GOOG, IBM, T, VZ,
and XOM from Section 5 of the paper. -/
def sixStockCov : Matrix (Fin 6) (Fin 6) ℝ :=
  (1e-8 : ℝ) • Matrix.of
    ![![6.5, 0.17, 0.03, -0.015, 0.26, 0.15],
      ![0.17, 6.9, -0.088, 0.15, -0.012, 0.045],
      ![0.03, -0.088, 4.46, 0.007, 0.065, 0.37],
      ![-0.015, 0.15, 0.007, 6.98, 0.011, 0.019],
      ![0.26, -0.12, 0.065, 0.011, 6.46, 0.13],
      ![0.15, 0.045, 0.37, 0.019, 0.13, 5.7]]

theorem sixStockCov_def :
    sixStockCov = (1e-8 : ℝ) • Matrix.of
      ![![6.5, 0.17, 0.03, -0.015, 0.26, 0.15],
        ![0.17, 6.9, -0.088, 0.15, -0.012, 0.045],
        ![0.03, -0.088, 4.46, 0.007, 0.065, 0.37],
        ![-0.015, 0.15, 0.007, 6.98, 0.011, 0.019],
        ![0.26, -0.12, 0.065, 0.011, 6.46, 0.13],
        ![0.15, 0.045, 0.37, 0.019, 0.13, 5.7]] := by
  rfl

@[simp]
theorem sixStockCov_apply (i j : Fin 6) :
    sixStockCov i j = (1e-8 : ℝ) *
      (![![6.5, 0.17, 0.03, -0.015, 0.26, 0.15],
         ![0.17, 6.9, -0.088, 0.15, -0.012, 0.045],
         ![0.03, -0.088, 4.46, 0.007, 0.065, 0.37],
         ![-0.015, 0.15, 0.007, 6.98, 0.011, 0.019],
         ![0.26, -0.12, 0.065, 0.011, 6.46, 0.13],
         ![0.15, 0.045, 0.37, 0.019, 0.13, 5.7]] : Fin 6 → Fin 6 → ℝ) i j := by
  rfl

/-- Per-trade execution thresholds `(M₁, …, M₆)` (`a_{i,k} ∈ [-M_i, M_i]`) for AAPL, GOOG, IBM,
T, VZ, and XOM. -/
def sixStockActionBounds : Fin 6 → ℝ := ![200, 50, 200, 500, 500, 200]

theorem sixStockActionBounds_def :
    sixStockActionBounds = ![200, 50, 200, 500, 500, 200] := by
  rfl

@[simp]
theorem sixStockActionBounds_apply (i : Fin 6) :
    sixStockActionBounds i = (![200, 50, 200, 500, 500, 200] : Fin 6 → ℝ) i := by
  rfl

theorem sixStockActionBounds_pos (i : Fin 6) : 0 < sixStockActionBounds i := by
  fin_cases i <;> simp

/-- Calibrated linear market impact coefficients `λ_i = -1 × 10⁻¹¹` for the 6-stock basket. -/
def sixStockImpact : Fin 6 → ℝ := fun _ ↦ -1e-11

theorem sixStockImpact_def : sixStockImpact = fun _ ↦ -1e-11 := by
  rfl

@[simp]
theorem sixStockImpact_apply (i : Fin 6) : sixStockImpact i = -1e-11 := by
  rfl

theorem sixStockImpact_mem_Ioo (i : Fin 6) : sixStockImpact i ∈ Set.Ioo (-1) 1 := by
  simp only [sixStockImpact_apply, Set.mem_Ioo]
  constructor <;> norm_num

/-- Calibrated `BasketPriceParams 6` instance for the 6-stock intraday liquidation experiment
(AAPL, GOOG, IBM, T, VZ, XOM) at time step `τ > 0`. -/
def sixStockParams (τ : ℝ) (hτ : 0 < τ) : BasketPriceParams 6 where
  τ := τ
  hτ := hτ
  mu := sixStockReturns
  sigma := sixStockCov
  lam := sixStockImpact
  hlam := sixStockImpact_mem_Ioo

theorem sixStockParams_def (τ : ℝ) (hτ : 0 < τ) :
    sixStockParams τ hτ =
      ⟨τ, hτ, sixStockReturns, sixStockCov, sixStockImpact, sixStockImpact_mem_Ioo⟩ := by
  rfl

@[simp]
theorem sixStockParams_τ (τ : ℝ) (hτ : 0 < τ) : (sixStockParams τ hτ).τ = τ := by
  rfl

@[simp]
theorem sixStockParams_mu (τ : ℝ) (hτ : 0 < τ) : (sixStockParams τ hτ).mu = sixStockReturns := by
  rfl

@[simp]
theorem sixStockParams_sigma (τ : ℝ) (hτ : 0 < τ) :
    (sixStockParams τ hτ).sigma = sixStockCov := by
  rfl

@[simp]
theorem sixStockParams_lam (τ : ℝ) (hτ : 0 < τ) :
    (sixStockParams τ hτ).lam = sixStockImpact := by
  rfl

/-- For any target share vector `N : Fin 6 → ℝ`, there exists an admissible liquidation policy on
the 6-stock basket respecting the per-step thresholds `|a k i| ≤ M_i`. -/
theorem exists_sixStock_admissiblePolicy (N : Fin 6 → ℝ) :
    ∃ a : ℕ → Fin 6 → ℝ, AdmissiblePolicy N a ∧ ∀ k i, |a k i| ≤ sixStockActionBounds i :=
  AdmissiblePolicy.exists_bounded_policy N sixStockActionBounds sixStockActionBounds_pos

/-- Concrete non-vacuity verification on the 6-stock calibrated model (`τ = 1`, 5-step uniform
liquidation of `![1000, 250, 1000, 2500, 2500, 1000]` shares): the policy is admissible, respects
the per-step thresholds `sixStockActionBounds`, and preserves strict price positivity under
zero noise. -/
theorem sixStock_uniform_witness :
    let p := sixStockParams 1 zero_lt_one
    let N : Fin 6 → ℝ := ![1000, 250, 1000, 2500, 2500, 1000]
    let a := uniformPolicy N 4
    AdmissiblePolicy N a ∧
      (∀ k i, |a k i| ≤ sixStockActionBounds i) ∧
      (∀ k i, 0 < stepGrowthFactor p (a k) 0 i) := by
  dsimp only
  refine ⟨uniformPolicy_admissible _ 4, fun k i ↦ ?_, fun k i ↦ ?_⟩
  · refine (abs_uniformPolicy_le _ 4 k i).trans ?_
    fin_cases i <;> simp [sixStockActionBounds_apply] <;> norm_num
  · simp only [stepGrowthFactor_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
      sixStockParams_τ, sixStockParams_lam, sixStockParams_mu, sixStockImpact_apply]
    by_cases hk : k ≤ 4
    · rw [uniformPolicy_apply_of_le _ hk i]
      fin_cases i <;> simp [sixStockReturns_apply] <;> norm_num
    · rw [uniformPolicy_apply_of_gt _ (not_le.mp hk) i]
      fin_cases i <;> simp [sixStockReturns_apply] <;> norm_num

end Papers.arxiv_2502_07868
