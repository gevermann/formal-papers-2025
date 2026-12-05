/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saverio Salzo, "The iterates of FISTA
   converge even under inexact computations and stochastic gradients", arXiv:2511.12665 (v4),
   https://arxiv.org/abs/2511.12665. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2511_12665.Defs
public import Papers.arxiv_2511_12665.ParametersAndPrep
public import Papers.arxiv_2511_12665.StochasticDefs
public import Papers.arxiv_2511_12665.StochasticFISTA
public import Papers.arxiv_2511_12665.StochasticOracle

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Polynomial-Logarithmic Stepsize Schedules and Optimal Rates (Remark 3.16)

This module formalizes Remark 3.16 from Section 3.3 (lines 1702–1753) of `arXiv:2511.12665v4` for
polynomial weights `t_k ≍ k^α` (`α ∈ (0, 1]`), polynomial-logarithmic stepsizes
`γ_k = γ / (k^q (1 + log k)^r)` (`k ≥ 1`, `q > 0`, `r ≥ 0`), and error tolerances
`δ_k = O(k^{-p})` (`p > 0`) in the noisy regime `σ > 0`:

* `stochFISTA_polylog_cond_iff`: exact characterization of the Theorem 3.13 convergence
  conditions (`γ_k t_k^2 → +∞`, `∑ t_k δ_k < +∞`, `∑ γ_k^2 t_k^2 < +∞`) via Cauchy's
  condensation test as `((α + 1/2 < q ∧ q < 2 α) ∨ (α + 1/2 = q ∧ 1/2 < α ∧ 1/2 < r))` and
  `α + 1 < p`.
* `stochFISTA_polylog_rate` and `stochFISTA_polylog_optimal_rate`: expectation convergence rate
  `E[F(x_k) - F_*] = O((1 + log k)^r / k^{2 α - q})`, specializing at `α = 1, q = 3/2, r > 1/2` to
  `O((1 + log k)^r / k^{1/2})`.
* `sum_inv_mul_one_add_log_rpow_le` and `stochFISTA_polylog_critical_half_rate`: four-case
  integral/MVT upper bound on `∑_{i=1}^k 1 / (i (1 + log i)^{2r})` for `r = 0`, `0 < r < 1/2`,
  `r = 1/2`, and `r > 1/2`, yielding
  `E[F(x_k) - F_*] = O((1 + log k)^{1/2} (1 + log(1 + log k)) / k^{1/2})` at the critical choice
  `α = 1, q = 3/2, r = 1/2`.

## Source correspondence

Read against `Iterates_of_Inexact_FISTA_v4.tex`
(`arXiv:2511.12665v4`, compiled up to `\end{document}` at line 2139):

* Remark 3.16 (lines 1702–1753): `stochFISTA_polylog_cond_iff`, `stochFISTA_polylog_rate`,
  `stochFISTA_polylog_optimal_rate`, `sum_inv_mul_one_add_log_rpow_le`,
  `stochFISTA_polylog_critical_half_rate`.

## Formalization Notes

In Remark 3.16 (`\eqref{eq:20251126a}`, lines 1712–1717 of `arXiv:2511.12665v4`), the formula
`γ_k = γ / (k^q (1 + log k)^r)` is stated for `k ∈ ℕ`, which at `k = 0` would divide by `0^q = 0`.
Following `README.md#formalization-notes`, we guard the schedule formula for `k ≥ 1` with `γ 0 > 0`.
-/

public section

noncomputable section

open Asymptotics Bornology Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2511_12665

/-! ### Helper estimates for polynomial-logarithmic sequences -/

section PolyLogHelpers

private lemma one_le_one_add_log_of_one_le {x : ℝ} (hx : 1 ≤ x) : 1 ≤ 1 + Real.log x := by
  linarith [Real.log_nonneg hx]

private lemma one_add_log_le_mul_rpow {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    1 + Real.log x ≤ (1 + 1 / ε) * x ^ ε := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hlog : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx0 hε
  have h1 : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
  calc 1 + Real.log x ≤ 1 * x ^ ε + (1 / ε) * x ^ ε := by
        have hdiv : x ^ ε / ε = (1 / ε) * x ^ ε := by ring
        linarith
    _ = (1 + 1 / ε) * x ^ ε := by ring

private lemma polylog_tendsto_atTop {β r : ℝ} (hβ : 0 < β) (hr : 0 ≤ r) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ β / (1 + Real.log k) ^ r) atTop atTop := by
  let δ : ℝ := β / (2 * (r + 1))
  have hδ : 0 < δ := by positivity
  have hδr : δ * r ≤ β / 2 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hexp : 0 < β - δ * r := by linarith
  have hbase : Tendsto (fun k : ℕ ↦ ((1 + 1 / δ) ^ r)⁻¹ * (k : ℝ) ^ (β - δ * r)) atTop atTop := by
    refine Tendsto.const_mul_atTop (inv_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)) ?_
    exact (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := zero_lt_one.trans_le hk1
  have hlog_ub : (1 + Real.log k) ^ r ≤ (1 + 1 / δ) ^ r * (k : ℝ) ^ (δ * r) := by
    calc (1 + Real.log k) ^ r
        ≤ ((1 + 1 / δ) * (k : ℝ) ^ δ) ^ r :=
          Real.rpow_le_rpow (zero_le_one.trans (one_le_one_add_log_of_one_le hk1))
            (one_add_log_le_mul_rpow hk1 hδ) hr
      _ = (1 + 1 / δ) ^ r * ((k : ℝ) ^ δ) ^ r :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hk_pos.le _)
      _ = (1 + 1 / δ) ^ r * (k : ℝ) ^ (δ * r) := by
          rw [← Real.rpow_mul hk_pos.le]
  have hden_pos : 0 < (1 + 1 / δ) ^ r * (k : ℝ) ^ (δ * r) := by
    have := Real.rpow_pos_of_pos (by positivity : 0 < 1 + 1 / δ) r
    have := Real.rpow_pos_of_pos hk_pos (δ * r)
    positivity
  have hden1_pos : 0 < (1 + Real.log k) ^ r :=
    Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_one_add_log_of_one_le hk1)) r
  calc ((1 + 1 / δ) ^ r)⁻¹ * (k : ℝ) ^ (β - δ * r)
      = (k : ℝ) ^ β / ((1 + 1 / δ) ^ r * (k : ℝ) ^ (δ * r)) := by
        rw [Real.rpow_sub hk_pos]
        field_simp [hden_pos.ne']
    _ ≤ (k : ℝ) ^ β / (1 + Real.log k) ^ r :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hk_pos.le _) hden1_pos hlog_ub

private lemma summable_geom_div_linear_rpow {b c r : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hc : 0 < c) (hr : 0 ≤ r) :
    Summable (fun m : ℕ ↦ b ^ m / (1 + m * c) ^ r) := by
  refine Summable.of_nonneg_of_le (fun m ↦ div_nonneg (pow_nonneg hb0 m)
    (Real.rpow_nonneg (by positivity) _)) (fun m ↦ ?_) (summable_geometric_of_lt_one hb0 hb1)
  have hden : 1 ≤ (1 + (m : ℝ) * c) ^ r := Real.one_le_rpow
    (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hc.le]) hr
  exact div_le_self (pow_nonneg hb0 m) hden

private lemma summable_one_add_mul_rpow_inv_iff {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    Summable (fun m : ℕ ↦ ((1 + (m : ℝ) * c) ^ (2 * r))⁻¹) ↔ 1 / 2 < r := by
  have hp_iff : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-(2 * r))) ↔ 1 / 2 < r := by
    rw [Real.summable_nat_rpow]
    constructor <;> intro h <;> linarith
  rw [← hp_iff, ← summable_nat_add_iff 1]
  have hpos1 : 0 < c ^ (2 * r) := Real.rpow_pos_of_pos hc _
  have hpos2 : 0 < (1 + c) ^ (2 * r) := Real.rpow_pos_of_pos (by linarith) _
  constructor
  · intro hsum
    refine (summable_nat_add_iff 1).mp ?_
    refine Summable.of_nonneg_of_le (fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun m ↦ ?_)
      (hsum.mul_left ((1 + c) ^ (2 * r)))
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := zero_lt_one.trans_le hm1
    have hle : 1 + ((m + 1 : ℕ) : ℝ) * c ≤ (1 + c) * ((m + 1 : ℕ) : ℝ) := by nlinarith
    have hrpow : (1 + ((m + 1 : ℕ) : ℝ) * c) ^ (2 * r) ≤
        (1 + c) ^ (2 * r) * ((m + 1 : ℕ) : ℝ) ^ (2 * r) := by
      calc (1 + ((m + 1 : ℕ) : ℝ) * c) ^ (2 * r)
          ≤ ((1 + c) * ((m + 1 : ℕ) : ℝ)) ^ (2 * r) :=
            Real.rpow_le_rpow (by positivity) hle (by positivity)
        _ = (1 + c) ^ (2 * r) * ((m + 1 : ℕ) : ℝ) ^ (2 * r) :=
            Real.mul_rpow (by positivity) hm_pos.le
    rw [Real.rpow_neg hm_pos.le]
    have hinv : ((1 + c) ^ (2 * r) * ((m + 1 : ℕ) : ℝ) ^ (2 * r))⁻¹ ≤
        ((1 + ((m + 1 : ℕ) : ℝ) * c) ^ (2 * r))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hrpow
    calc (((m + 1 : ℕ) : ℝ) ^ (2 * r))⁻¹
        = (1 + c) ^ (2 * r) * ((1 + c) ^ (2 * r) * ((m + 1 : ℕ) : ℝ) ^ (2 * r))⁻¹ := by
          rw [mul_inv]; field_simp [hpos2.ne']
      _ ≤ (1 + c) ^ (2 * r) * ((1 + ((m + 1 : ℕ) : ℝ) * c) ^ (2 * r))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv hpos2.le
  · intro hsum
    have hsum1 : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (-(2 * r))) :=
      (summable_nat_add_iff 1).mpr hsum
    refine Summable.of_nonneg_of_le (fun m ↦ inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _))
      (fun m ↦ ?_) (hsum1.mul_left (c ^ (2 * r))⁻¹)
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hle : ((m + 1 : ℕ) : ℝ) * c ≤ 1 + ((m + 1 : ℕ) : ℝ) * c := by linarith
    have hrpow : ((m + 1 : ℕ) : ℝ) ^ (2 * r) * c ^ (2 * r) ≤
        (1 + ((m + 1 : ℕ) : ℝ) * c) ^ (2 * r) := by
      rw [← Real.mul_rpow hm_pos.le hc.le]
      exact Real.rpow_le_rpow (by positivity) hle (by positivity)
    rw [Real.rpow_neg hm_pos.le]
    have hinv := inv_anti₀ (by positivity) hrpow
    rw [mul_inv] at hinv
    linarith

end PolyLogHelpers

/-! ### Remark 3.16: Polynomial-logarithmic stepsizes and optimal rates -/

section Remark316

/-- Cauchy condensation characterization of the stochastic FISTA convergence conditions: for
`t_k ≍ k^α`, `γ_k = γ / (k^q (1 + log k)^r)` (`k ≥ 1`, `q > 0`, `r ≥ 0`), and `δ_k = O(k^{-p})`,
the stepsize conditions `(γ_k t_k^2 → +∞ ∧ ∑ γ_k^2 t_k^2 < +∞)` hold if and only if
`(α + 1/2 < q ∧ q < 2 α) ∨ (α + 1/2 = q ∧ 1/2 < α ∧ 1/2 < r)`, and `α + 1 < p` implies
`∑ t_k δ_k < +∞`. -/
theorem stochFISTA_polylog_cond_iff {α q r p γ c_t C_t C_δ : ℝ}
    (hq0 : 0 < q) (hr0 : 0 ≤ r) (hγ0 : 0 < γ) (hct : 0 < c_t) (hCt : 0 < C_t)
    {γSeq t δ : ℕ → ℝ}
    (hγ_eq : ∀ k : ℕ, 1 ≤ k → γSeq k = γ / ((k : ℝ) ^ q * (1 + Real.log k) ^ r))
    (ht_lb : ∀ k : ℕ, 1 ≤ k → c_t * (k : ℝ) ^ α ≤ t k)
    (ht_ub : ∀ k : ℕ, 1 ≤ k → t k ≤ C_t * (k : ℝ) ^ α)
    (hδ_nonneg : ∀ k, 0 ≤ δ k)
    (hδ_ub : ∀ k : ℕ, 1 ≤ k → δ k ≤ C_δ / (k : ℝ) ^ p) :
    ((Tendsto (fun k ↦ γSeq k * t k ^ 2) atTop atTop ∧
        Summable (fun k ↦ γSeq k ^ 2 * t k ^ 2)) ↔
      ((α + 1 / 2 < q ∧ q < 2 * α) ∨ (α + 1 / 2 = q ∧ 1 / 2 < α ∧ 1 / 2 < r))) ∧
    (α + 1 < p → Summable (fun k ↦ t k * δ k)) := by
  -- Part 1a: γSeq k * t k ^ 2 → +∞ ↔ q < 2 * α
  have hgt_iff : Tendsto (fun k ↦ γSeq k * t k ^ 2) atTop atTop ↔ q < 2 * α := by
    constructor
    · intro htop
      by_contra hnot
      push Not at hnot
      obtain ⟨N, hN⟩ := eventually_atTop.mp (htop.eventually (eventually_gt_atTop (γ * C_t ^ 2)))
      let k : ℕ := max N 1
      have hk1 : 1 ≤ k := le_max_right N 1
      have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hk_pos : (0 : ℝ) < k := zero_lt_one.trans_le hk_r
      have hlog1 : 1 ≤ (1 + Real.log k) ^ r :=
        Real.one_le_rpow (one_le_one_add_log_of_one_le hk_r) hr0
      have htk_nonneg : 0 ≤ t k :=
        (mul_nonneg hct.le (Real.rpow_nonneg hk_pos.le _)).trans (ht_lb k hk1)
      have htk_sq : t k ^ 2 ≤ C_t ^ 2 * (k : ℝ) ^ (2 * α) := by
        calc t k ^ 2 ≤ (C_t * (k : ℝ) ^ α) ^ 2 := pow_le_pow_left₀ htk_nonneg (ht_ub k hk1) 2
          _ = C_t ^ 2 * ((k : ℝ) ^ α) ^ 2 := by ring
          _ = C_t ^ 2 * (k : ℝ) ^ (2 * α) := by
              rw [← Real.rpow_natCast ((k : ℝ) ^ α) 2, ← Real.rpow_mul hk_pos.le]; ring_nf
      have hγk_le : γSeq k ≤ γ / (k : ℝ) ^ q := by
        rw [hγ_eq k hk1]
        have hden1 : 0 < (k : ℝ) ^ q := Real.rpow_pos_of_pos hk_pos q
        have hden2 : (k : ℝ) ^ q ≤ (k : ℝ) ^ q * (1 + Real.log k) ^ r :=
          le_mul_of_one_le_right hden1.le hlog1
        exact div_le_div_of_nonneg_left hγ0.le hden1 hden2
      have hprod : γSeq k * t k ^ 2 ≤ γ * C_t ^ 2 := by
        have hrpow_le : (k : ℝ) ^ (2 * α - q) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hk_r (by linarith)
        calc γSeq k * t k ^ 2
            ≤ (γ / (k : ℝ) ^ q) * (C_t ^ 2 * (k : ℝ) ^ (2 * α)) :=
              mul_le_mul hγk_le htk_sq (sq_nonneg _) (by positivity)
          _ = (γ * C_t ^ 2) * (k : ℝ) ^ (2 * α - q) := by
              rw [Real.rpow_sub hk_pos]; field_simp [(Real.rpow_pos_of_pos hk_pos q).ne']
          _ ≤ (γ * C_t ^ 2) * 1 := mul_le_mul_of_nonneg_left hrpow_le (by positivity)
          _ = γ * C_t ^ 2 := mul_one _
      linarith [hN k (le_max_left N 1)]
    · intro hq_lt
      have hbase := (polylog_tendsto_atTop (sub_pos.mpr hq_lt) hr0).const_mul_atTop
        (by positivity : 0 < γ * c_t ^ 2)
      refine tendsto_atTop_mono' atTop ?_ hbase
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hk_pos : (0 : ℝ) < k := zero_lt_one.trans_le hk_r
      have htk_sq : c_t ^ 2 * (k : ℝ) ^ (2 * α) ≤ t k ^ 2 := by
        calc c_t ^ 2 * (k : ℝ) ^ (2 * α)
            = (c_t * (k : ℝ) ^ α) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ α) 2, ← Real.rpow_mul hk_pos.le]; ring_nf
          _ ≤ t k ^ 2 := pow_le_pow_left₀ (by positivity) (ht_lb k hk) 2
      rw [hγ_eq k hk]
      have hden1 : 0 < (k : ℝ) ^ q * (1 + Real.log k) ^ r := by
        have := Real.rpow_pos_of_pos hk_pos q
        have := Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_one_add_log_of_one_le hk_r)) r
        positivity
      calc (γ * c_t ^ 2) * ((k : ℝ) ^ (2 * α - q) / (1 + Real.log k) ^ r)
          = (γ / ((k : ℝ) ^ q * (1 + Real.log k) ^ r)) * (c_t ^ 2 * (k : ℝ) ^ (2 * α)) := by
            have h1 := (Real.rpow_pos_of_pos hk_pos q).ne'
            have h2 := (Real.rpow_pos_of_pos
              (zero_lt_one.trans_le (one_le_one_add_log_of_one_le hk_r)) r).ne'
            rw [Real.rpow_sub hk_pos]; field_simp [h1, h2]
        _ ≤ (γ / ((k : ℝ) ^ q * (1 + Real.log k) ^ r)) * t k ^ 2 :=
            mul_le_mul_of_nonneg_left htk_sq (by positivity)
  -- Part 1b: Summable (γSeq k ^ 2 * t k ^ 2) ↔ α + 1/2 < q ∨ (α + 1/2 = q ∧ 1/2 < r)
  let a : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else ((k : ℝ) ^ (2 * (q - α)) * (1 + Real.log k) ^ (2 * r))⁻¹
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ by
    dsimp [a]
    split_ifs with hk0
    · exact le_rfl
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      have := Real.rpow_pos_of_pos (zero_lt_one.trans_le hk1) (2 * (q - α))
      have := Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_one_add_log_of_one_le hk1)) (2 * r)
      positivity
  have hsum_eq_a : Summable (fun k ↦ γSeq k ^ 2 * t k ^ 2) ↔ Summable a := by
    rw [← summable_nat_add_iff 1, ← summable_nat_add_iff (f := a) 1]
    have hcomp : ∀ k : ℕ, γ ^ 2 * c_t ^ 2 * a (k + 1) ≤ γSeq (k + 1) ^ 2 * t (k + 1) ^ 2 ∧
        γSeq (k + 1) ^ 2 * t (k + 1) ^ 2 ≤ γ ^ 2 * C_t ^ 2 * a (k + 1) := by
      intro k
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hk_r : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hk1
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := zero_lt_one.trans_le hk_r
      have ha_val : a (k + 1) =
          (((k + 1 : ℕ) : ℝ) ^ (2 * (q - α)) * (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ (2 * r))⁻¹ := by
        simp [a]
      have hγ_sq : γSeq (k + 1) ^ 2 =
          γ ^ 2 / (((k + 1 : ℕ) : ℝ) ^ (2 * q) * (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ (2 * r)) := by
        rw [hγ_eq (k + 1) hk1, div_pow, mul_pow,
          ← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) ^ q) 2,
          ← Real.rpow_natCast ((1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ r) 2,
          ← Real.rpow_mul hk_pos.le,
          ← Real.rpow_mul (zero_le_one.trans (one_le_one_add_log_of_one_le hk_r))]
        ring_nf
      have htk_nonneg : 0 ≤ t (k + 1) :=
        (mul_nonneg hct.le (Real.rpow_nonneg hk_pos.le _)).trans (ht_lb (k + 1) hk1)
      have htk_lb2 : c_t ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (2 * α) ≤ t (k + 1) ^ 2 := by
        calc c_t ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (2 * α)
            = (c_t * ((k + 1 : ℕ) : ℝ) ^ α) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) ^ α) 2,
                ← Real.rpow_mul hk_pos.le]; ring_nf
          _ ≤ t (k + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (ht_lb (k + 1) hk1) 2
      have htk_ub2 : t (k + 1) ^ 2 ≤ C_t ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (2 * α) := by
        calc t (k + 1) ^ 2 ≤ (C_t * ((k + 1 : ℕ) : ℝ) ^ α) ^ 2 :=
              pow_le_pow_left₀ htk_nonneg (ht_ub (k + 1) hk1) 2
          _ = C_t ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (2 * α) := by
              rw [mul_pow, ← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) ^ α) 2,
                ← Real.rpow_mul hk_pos.le]; ring_nf
      have hpow_rel : ((k + 1 : ℕ) : ℝ) ^ (2 * α) / ((k + 1 : ℕ) : ℝ) ^ (2 * q) =
          (((k + 1 : ℕ) : ℝ) ^ (2 * (q - α)))⁻¹ := by
        have hsub : 2 * (q - α) = 2 * q - 2 * α := by ring
        rw [hsub, Real.rpow_sub hk_pos, inv_div]
      rw [ha_val, hγ_sq]
      have hden_pos : 0 < (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ (2 * r) :=
        Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_one_add_log_of_one_le hk_r)) (2 * r)
      have hq_pos : 0 < ((k + 1 : ℕ) : ℝ) ^ (2 * q) := Real.rpow_pos_of_pos hk_pos (2 * q)
      have hqa_pos : 0 < ((k + 1 : ℕ) : ℝ) ^ (2 * (q - α)) :=
        Real.rpow_pos_of_pos hk_pos (2 * (q - α))
      constructor
      · calc γ ^ 2 * c_t ^ 2 *
              (((k + 1 : ℕ) : ℝ) ^ (2 * (q - α)) * (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ (2 * r))⁻¹
            = (γ ^ 2 / (((k + 1 : ℕ) : ℝ) ^ (2 * q) *
                (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ (2 * r))) *
                (c_t ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (2 * α)) := by
              rw [mul_inv, ← mul_assoc, ← hpow_rel]; field_simp [hq_pos.ne', hden_pos.ne']
          _ ≤ (γ ^ 2 / (((k + 1 : ℕ) : ℝ) ^ (2 * q) *
                (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ (2 * r))) *
                t (k + 1) ^ 2 := mul_le_mul_of_nonneg_left htk_lb2 (by positivity)
      · calc (γ ^ 2 / (((k + 1 : ℕ) : ℝ) ^ (2 * q) *
                (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ (2 * r))) *
              t (k + 1) ^ 2
            ≤ (γ ^ 2 / (((k + 1 : ℕ) : ℝ) ^ (2 * q) *
                (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ (2 * r))) *
                (C_t ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (2 * α)) :=
              mul_le_mul_of_nonneg_left htk_ub2 (by positivity)
          _ = γ ^ 2 * C_t ^ 2 *
                (((k + 1 : ℕ) : ℝ) ^ (2 * (q - α)) *
                  (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ (2 * r))⁻¹ := by
              rw [mul_inv, ← mul_assoc, ← hpow_rel]; field_simp [hq_pos.ne', hden_pos.ne']
    constructor
    · intro hs
      have hs' : Summable (fun k ↦ γ ^ 2 * c_t ^ 2 * a (k + 1)) :=
        Summable.of_nonneg_of_le (fun k ↦ by have := ha_nonneg (k + 1); positivity)
          (fun k ↦ (hcomp k).1) hs
      refine (hs'.mul_left (γ ^ 2 * c_t ^ 2)⁻¹).congr fun k ↦ ?_
      field_simp [hγ0.ne', hct.ne']
    · intro ha
      exact Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ (hcomp k).2)
        (ha.mul_left (γ ^ 2 * C_t ^ 2))
  have ha_iff : Summable a ↔ (α + 1 / 2 < q) ∨ (α + 1 / 2 = q ∧ 1 / 2 < r) := by
    by_cases hqa : α ≤ q
    · have hant : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → a n ≤ a m := by
        intro m n hm hmn
        have hm0 : m ≠ 0 := hm.ne'
        have hn0 : n ≠ 0 := (hm.trans_le hmn).ne'
        simp only [a, hm0, hn0, ↓reduceIte]
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have hmn_r : (m : ℝ) ≤ n := by exact_mod_cast hmn
        have hp1 : (m : ℝ) ^ (2 * (q - α)) ≤ (n : ℝ) ^ (2 * (q - α)) :=
          Real.rpow_le_rpow (zero_le_one.trans hm1) hmn_r (by linarith)
        have hp2 : (1 + Real.log m) ^ (2 * r) ≤ (1 + Real.log n) ^ (2 * r) :=
          Real.rpow_le_rpow (zero_le_one.trans (one_le_one_add_log_of_one_le hm1))
            (by linarith [Real.log_le_log (zero_lt_one.trans_le hm1) hmn_r]) (by positivity)
        have hden_pos : 0 < (m : ℝ) ^ (2 * (q - α)) * (1 + Real.log m) ^ (2 * r) := by
          have := Real.rpow_pos_of_pos (zero_lt_one.trans_le hm1) (2 * (q - α))
          have := Real.rpow_pos_of_pos
            (zero_lt_one.trans_le (one_le_one_add_log_of_one_le hm1)) (2 * r)
          positivity
        exact inv_anti₀ hden_pos (mul_le_mul hp1 hp2 (by positivity) (by positivity))
      rw [← summable_condensed_iff_of_nonneg ha_nonneg hant]
      have hcond_eq : (fun m : ℕ ↦ (2 : ℝ) ^ m * a (2 ^ m)) =
          fun m : ℕ ↦ ((2 : ℝ) ^ (1 - 2 * (q - α))) ^ m / (1 + m * Real.log 2) ^ (2 * r) := by
        ext m
        have h2m_ne : (2 : ℕ) ^ m ≠ 0 := pow_ne_zero m (by decide)
        simp only [a, h2m_ne, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        have hpow : ((2 : ℝ) ^ m) ^ (2 * (q - α)) = ((2 : ℝ) ^ (2 * (q - α))) ^ m := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 * (q - α))) m,
            ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (2 : ℝ) m,
            ← Real.rpow_mul (by positivity), mul_comm]
        have hbase_eq : (2 : ℝ) * ((2 : ℝ) ^ (2 * (q - α)))⁻¹ = (2 : ℝ) ^ (1 - 2 * (q - α)) := by
          rw [Real.rpow_sub (by positivity), Real.rpow_one, div_eq_mul_inv]
        calc (2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ (2 * (q - α)) * (1 + m * Real.log 2) ^ (2 * r))⁻¹
            = ((2 : ℝ) * ((2 : ℝ) ^ (2 * (q - α)))⁻¹) ^ m * ((1 + m * Real.log 2) ^ (2 * r))⁻¹ := by
              rw [hpow, mul_inv, ← inv_pow, mul_pow, mul_assoc]
          _ = ((2 : ℝ) ^ (1 - 2 * (q - α))) ^ m / (1 + m * Real.log 2) ^ (2 * r) := by
              rw [hbase_eq, div_eq_mul_inv]
      rw [hcond_eq]
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      rcases lt_trichotomy (α + 1 / 2) q with hgt | heq | hlt
      · refine ⟨fun _ ↦ Or.inl hgt, fun _ ↦ ?_⟩
        have hb1 : (2 : ℝ) ^ (1 - 2 * (q - α)) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
        exact summable_geom_div_linear_rpow (by positivity) hb1 hlog2 (by positivity)
      · subst heq
        have h0exp : 1 - 2 * (α + 2⁻¹ - α) = 0 := by ring
        simp only [h0exp, Real.rpow_zero, one_pow, one_div]
        rw [summable_one_add_mul_rpow_inv_iff hlog2 hr0]
        constructor
        · intro hr_gt; exact Or.inr ⟨trivial, by simpa only [one_div] using hr_gt⟩
        · rintro (habs | ⟨_, hr_gt⟩)
          · linarith
          · simpa only [one_div] using hr_gt
      · refine ⟨fun hsum ↦ ?_, ?_⟩
        · exfalso
          have hb_gt : 1 < (2 : ℝ) ^ (1 - 2 * (q - α)) :=
            Real.one_lt_rpow one_lt_two (by linarith)
          have htop : Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ (1 - 2 * (q - α))) ^ m /
              (1 + m * Real.log 2) ^ (2 * r)) atTop atTop := by
            let β : ℝ := (1 - 2 * (q - α)) * Real.log 2
            have hβ : 0 < β := mul_pos (by linarith) hlog2
            let δ : ℝ := β / (2 * (2 * r + 1))
            have hδ : 0 < δ := by positivity
            have hδr : δ * (2 * r) ≤ β / 2 := by
              dsimp [δ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            have hbase : Tendsto (fun m : ℕ ↦
                ((1 + 1 / δ) ^ (2 * r))⁻¹ * Real.exp ((β - δ * (2 * r)) * m)) atTop atTop := by
              refine Tendsto.const_mul_atTop
                (inv_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)) ?_
              exact Real.tendsto_exp_atTop.comp
                (Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop)
            refine tendsto_atTop_mono' atTop ?_ hbase
            filter_upwards [eventually_ge_atTop 1] with m hm
            have hm_r : (1 : ℝ) ≤ m := by exact_mod_cast hm
            have hlin1 : 1 ≤ 1 + (m : ℝ) * Real.log 2 := by nlinarith
            have hlin_ub : 1 + (m : ℝ) * Real.log 2 ≤ (1 + 1 / δ) * Real.exp (δ * m) := by
              have hexp1 : 1 ≤ Real.exp (δ * m) := Real.one_le_exp (by positivity)
              have hexp_lin : (m : ℝ) * Real.log 2 ≤ Real.exp (δ * m) / δ := by
                have h1 := Real.add_one_le_exp (δ * m)
                have h2 : Real.log 2 ≤ 1 := by
                  linarith [Real.log_le_sub_one_of_pos zero_lt_two]
                dsimp [δ]
                rw [le_div_iff₀ (by positivity)]
                have hpos_m : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
                nlinarith [mul_nonneg hpos_m (sub_nonneg.mpr h2)]
              have hdiv : Real.exp (δ * m) / δ = (1 / δ) * Real.exp (δ * m) := by ring
              linarith
            have hpow2 : ((2 : ℝ) ^ (1 - 2 * (q - α))) ^ m = Real.exp (β * m) := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - 2 * (q - α))) m,
                ← Real.rpow_mul (by positivity), Real.rpow_def_of_pos zero_lt_two]
              congr 1; dsimp [β]; ring
            rw [hpow2]
            have hrpow_ub : (1 + (m : ℝ) * Real.log 2) ^ (2 * r) ≤
                (1 + 1 / δ) ^ (2 * r) * Real.exp (δ * (2 * r) * m) := by
              calc (1 + (m : ℝ) * Real.log 2) ^ (2 * r)
                  ≤ ((1 + 1 / δ) * Real.exp (δ * m)) ^ (2 * r) :=
                    Real.rpow_le_rpow (zero_le_one.trans hlin1) hlin_ub (by positivity)
                _ = (1 + 1 / δ) ^ (2 * r) * (Real.exp (δ * m)) ^ (2 * r) :=
                    Real.mul_rpow (by positivity) (Real.exp_nonneg _)
                _ = (1 + 1 / δ) ^ (2 * r) * Real.exp (δ * (2 * r) * m) := by
                    rw [← Real.exp_mul]; ring_nf
            have hden_pos : 0 < (1 + 1 / δ) ^ (2 * r) * Real.exp (δ * (2 * r) * m) := by
              have := Real.rpow_pos_of_pos (by positivity : 0 < 1 + 1 / δ) (2 * r)
              positivity
            have hden1_pos : 0 < (1 + (m : ℝ) * Real.log 2) ^ (2 * r) :=
              Real.rpow_pos_of_pos (zero_lt_one.trans_le hlin1) (2 * r)
            calc ((1 + 1 / δ) ^ (2 * r))⁻¹ * Real.exp ((β - δ * (2 * r)) * m)
                = Real.exp (β * m) / ((1 + 1 / δ) ^ (2 * r) * Real.exp (δ * (2 * r) * m)) := by
                  have hsub : (β - δ * (2 * r)) * m = β * m - δ * (2 * r) * m := by ring
                  rw [hsub, Real.exp_sub]
                  field_simp [hden_pos.ne']
              _ ≤ Real.exp (β * m) / (1 + (m : ℝ) * Real.log 2) ^ (2 * r) :=
                  div_le_div_of_nonneg_left (Real.exp_nonneg _) hden1_pos hrpow_ub
          have h0 := hsum.tendsto_atTop_zero
          obtain ⟨M, hM⟩ := eventually_atTop.mp
            ((htop.eventually (eventually_gt_atTop 1)).and
              (h0.eventually (Iic_mem_nhds zero_lt_one)))
          linarith [(hM M le_rfl).1, (hM M le_rfl).2]
        · rintro (h1 | ⟨h2, _⟩) <;> linarith
    · push Not at hqa
      refine ⟨fun ha ↦ ?_, ?_⟩
      · exfalso
        have htop : Tendsto a atTop atTop := by
          have hbase := polylog_tendsto_atTop (show 0 < 2 * (α - q) by linarith)
            (by positivity : 0 ≤ 2 * r)
          refine tendsto_atTop_mono' atTop ?_ hbase
          filter_upwards [eventually_ge_atTop 1] with k hk
          have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
          have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
          simp only [a, hk0, ↓reduceIte]
          have hsub : 2 * (q - α) = -(2 * (α - q)) := by ring
          rw [hsub, Real.rpow_neg hk_pos.le, mul_inv, inv_inv, div_eq_mul_inv]
        have h0 := ha.tendsto_atTop_zero
        obtain ⟨M, hM⟩ := eventually_atTop.mp
          ((htop.eventually (eventually_gt_atTop 1)).and
            (h0.eventually (Iic_mem_nhds zero_lt_one)))
        linarith [(hM M le_rfl).1, (hM M le_rfl).2]
      · rintro (h1 | ⟨h2, _⟩) <;> linarith
  -- Combine Part 1a and Part 1b
  refine ⟨?_, ?_⟩
  · rw [hgt_iff, hsum_eq_a, ha_iff]
    constructor
    · rintro ⟨hq2, hq1 | ⟨heq, hr1⟩⟩
      · exact Or.inl ⟨hq1, hq2⟩
      · refine Or.inr ⟨heq, ?_, hr1⟩
        linarith
    · rintro (⟨hq1, hq2⟩ | ⟨heq, _, hr1⟩)
      · exact ⟨hq2, Or.inl hq1⟩
      · exact ⟨by linarith, Or.inr ⟨heq, hr1⟩⟩
  -- Part 2: α + 1 < p → Summable (t k * δ k)
  · intro hp_gt
    rw [← summable_nat_add_iff 1]
    have hsum_p : Summable (fun k : ℕ ↦ (C_t * C_δ) * ((k + 1 : ℕ) : ℝ) ^ (-(p - α))) := by
      have hs : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(p - α))) := by
        rw [Real.summable_nat_rpow]; linarith
      exact ((summable_nat_add_iff 1).mpr hs).mul_left (C_t * C_δ)
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg ((mul_nonneg hct.le
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
        (ht_lb (k + 1) (Nat.succ_le_succ (Nat.zero_le k))))
      (hδ_nonneg (k + 1))) (fun k ↦ ?_) hsum_p
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    calc t (k + 1) * δ (k + 1)
        ≤ (C_t * ((k + 1 : ℕ) : ℝ) ^ α) * (C_δ / ((k + 1 : ℕ) : ℝ) ^ p) :=
          mul_le_mul (ht_ub (k + 1) hk1) (hδ_ub (k + 1) hk1) (hδ_nonneg (k + 1)) (by positivity)
      _ = (C_t * C_δ) * ((k + 1 : ℕ) : ℝ) ^ (-(p - α)) := by
          have hsub : -(p - α) = α - p := by ring
          rw [hsub, Real.rpow_sub hk_pos]
          field_simp [(Real.rpow_pos_of_pos hk_pos p).ne']

/-- Expectation convergence rate `O((1 + log k)^r / k^{2 α - q})` under polynomial-logarithmic
stepsizes: for `t_k ≍ k^α`, `γ_k = γ / (k^q (1 + log k)^r)` (`k ≥ 1`), and `δ_k = O(k^{-p})` with
`((α + 1/2 < q ∧ q < 2 α) ∨ (α + 1/2 = q ∧ 1/2 < α ∧ 1/2 < r))` and `α + 1 < p`, the expected
objective gap satisfies `E[F(x_k) - F_*] = O((1 + log k)^r / k^{2 α - q})`. -/
theorem stochFISTA_polylog_rate {H Ω Z : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H] [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {ζ : Ω → Z} {uHat : H → Z → H}
    {proxOp : ℝ → ℝ → H → H} {Δ Γ : Set ℝ} {ρ σ τ χ : ℝ}
    (hass : IsStochOracleAssump P f g ζ uHat Δ Γ ρ σ τ χ) (hσ : 0 < σ)
    {γSeq t δ : ℕ → ℝ} {ζSeq : ℕ → Ω → Z} {x y : ℕ → Ω → H}
    (halg : IsInexactStochFISTA g uHat proxOp Δ Γ γSeq t δ ρ ζSeq x y)
    (hγ_ub : ∀ k, γSeq k ≤ 1 / (ρ * L))
    (hζ : ∀ k, Measurable (ζSeq k)) (hind : iIndepFun ζSeq P)
    (hident : ∀ k, IdentDistrib (ζSeq k) ζ P P)
    {α q r p γ c_t C_t C_δ : ℝ}
    (hq0 : 0 < q) (hr0 : 0 ≤ r) (hγ0 : 0 < γ) (hct : 0 < c_t) (hCt : 0 < C_t)
    (hγ_eq : ∀ k : ℕ, 1 ≤ k → γSeq k = γ / ((k : ℝ) ^ q * (1 + Real.log k) ^ r))
    (ht_lb : ∀ k : ℕ, 1 ≤ k → c_t * (k : ℝ) ^ α ≤ t k)
    (ht_ub : ∀ k : ℕ, 1 ≤ k → t k ≤ C_t * (k : ℝ) ^ α)
    (hδ_ub : ∀ k : ℕ, 1 ≤ k → δ k ≤ C_δ / (k : ℝ) ^ p)
    (hexp_cond : ((α + 1 / 2 < q ∧ q < 2 * α) ∨ (α + 1 / 2 = q ∧ 1 / 2 < α ∧ 1 / 2 < r)) ∧
      α + 1 < p) :
    (fun k ↦ ∫ ω, (TauCeti.compositeObj f g (x k ω) - optVal f g) ∂P) =O[atTop]
      (fun k : ℕ ↦ (1 + Real.log k) ^ r / (k : ℝ) ^ (2 * α - q)) := by
  have hcond := stochFISTA_polylog_cond_iff hq0 hr0 hγ0 hct hCt
    hγ_eq ht_lb ht_ub (fun k ↦ hass.base.nonneg_of_mem_delta (halg.delta_mem k)) hδ_ub
  obtain ⟨hgt_top, hγt_sum⟩ := hcond.1.mpr hexp_cond.1
  have htδ_sum := hcond.2 hexp_cond.2
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hass.one_le_rho
  let c1 : ℕ → ℝ := fun k ↦ 2 * (6 - 5 / ρ + 2 * τ) * t k * δ k
  let c2 : ℕ → ℝ := fun k ↦ (1 / ρ) * (t k ^ 2 * δ k ^ 2 * (3 - 2 / ρ + 2 * τ) +
    2 * γSeq k ^ 2 * t k ^ 2 * σ ^ 2 + 2 * γSeq k * t k ^ 2 * δ k * χ)
  have hc1_nonneg : ∀ k, 0 ≤ c1 k := fun k ↦ by
    have h6 : 0 ≤ 6 - 5 / ρ + 2 * τ := by
      have : 5 / ρ ≤ 5 := (div_le_iff₀ hρ_pos).mpr (by linarith [hass.one_le_rho])
      linarith [hass.nonneg_tau]
    have := halg.weights.nonneg k
    have := hass.base.nonneg_of_mem_delta (halg.delta_mem k)
    have := hass.nonneg_tau
    positivity
  have hc2_nonneg : ∀ k, 0 ≤ c2 k := fun k ↦ by
    dsimp [c2]
    have h3 : 0 ≤ 3 - 2 / ρ + 2 * τ := by
      have : 2 / ρ ≤ 2 := (div_le_iff₀ hρ_pos).mpr (by linarith [hass.one_le_rho])
      linarith [hass.nonneg_tau]
    have hρ_inv : 0 ≤ 1 / ρ := one_div_nonneg.mpr hρ_pos.le
    have htk := halg.weights.nonneg k
    have hγk := (halg.pos_gamma k).le
    have hδk := hass.base.nonneg_of_mem_delta (halg.delta_mem k)
    have hσ0 := hass.nonneg_sigma
    have hχ0 := hass.nonneg_chi
    positivity
  have hc1_sum : Summable c1 := by
    have heq : c1 = fun k ↦ (2 * (6 - 5 / ρ + 2 * τ)) * (t k * δ k) := by ext k; dsimp [c1]; ring
    rw [heq]; exact htδ_sum.mul_left _
  have htδ_sq_sum : Summable (fun k ↦ t k ^ 2 * δ k ^ 2) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (htδ_sum.tendsto_atTop_zero.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < 1)))
    have hsq : Summable (fun k ↦ (t k * δ k) ^ 2) := by
      refine (summable_nat_add_iff N).mp ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        ((summable_nat_add_iff N).mpr htδ_sum)
      have h0 : 0 ≤ t (k + N) * δ (k + N) :=
        mul_nonneg (halg.weights.nonneg _) (hass.base.nonneg_of_mem_delta (halg.delta_mem _))
      have h1 : t (k + N) * δ (k + N) ≤ 1 := hN (k + N) (Nat.le_add_left _ _)
      nlinarith
    exact hsq.congr fun k ↦ by ring
  have hc2_sum : Summable c2 := by
    have h1 : Summable (fun k ↦ (1 / ρ) * (t k ^ 2 * δ k ^ 2 * (3 - 2 / ρ + 2 * τ))) :=
      (htδ_sq_sum.mul_right _).mul_left _
    have h2 : Summable (fun k ↦ (1 / ρ) * (2 * γSeq k ^ 2 * t k ^ 2 * σ ^ 2)) := by
      have heq : (fun k ↦ (1 / ρ) * (2 * γSeq k ^ 2 * t k ^ 2 * σ ^ 2)) =
          fun k ↦ ((1 / ρ) * (2 * σ ^ 2)) * (γSeq k ^ 2 * t k ^ 2) := by ext k; ring
      rw [heq]; exact hγt_sum.mul_left _
    have h3 : Summable (fun k ↦ (1 / ρ) * (2 * γSeq k * t k ^ 2 * δ k * χ)) := by
      have hcross : Summable (fun k ↦ γSeq k * t k ^ 2 * δ k) := by
        refine Summable.of_nonneg_of_le (fun k ↦ by
          have := halg.pos_gamma k; have := halg.weights.nonneg k
          have := hass.base.nonneg_of_mem_delta (halg.delta_mem k); positivity)
          (fun k ↦ ?_) ((hγt_sum.add htδ_sq_sum).div_const 2)
        have hsq := sq_nonneg (γSeq k * t k - t k * δ k)
        have hid : γSeq k * t k ^ 2 * δ k = (γSeq k * t k) * (t k * δ k) := by ring
        linarith
      have heq : (fun k ↦ (1 / ρ) * (2 * γSeq k * t k ^ 2 * δ k * χ)) =
          fun k ↦ ((1 / ρ) * (2 * χ)) * (γSeq k * t k ^ 2 * δ k) := by ext k; ring
      rw [heq]; exact hcross.mul_left _
    have heq : c2 = fun k ↦ (1 / ρ) * (t k ^ 2 * δ k ^ 2 * (3 - 2 / ρ + 2 * τ)) +
        (1 / ρ) * (2 * γSeq k ^ 2 * t k ^ 2 * σ ^ 2) +
        (1 / ρ) * (2 * γSeq k * t k ^ 2 * δ k * χ) := by ext k; dsimp [c2]; ring
    rw [heq]; exact (h1.add h2).add h3
  obtain ⟨xStar, hxStar⟩ := hF.nonempty_optSet
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  let Btot : ℝ := ‖x 0 ω₀ - xStar‖ + ∑' i, c1 i + Real.sqrt (∑' i, c2 i)
  have h2αq : 0 ≤ 2 * α - q := by
    rcases hexp_cond.1 with ⟨hq1, hq2⟩ | ⟨heq, _, _⟩ <;> linarith
  let Cbig : ℝ := (ρ * Btot ^ 2 / (2 * γ * c_t ^ 2)) * (2 : ℝ) ^ (2 * α - q)
  refine isBigO_iff.mpr ⟨Cbig, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk1 : 1 ≤ k := by omega
  have hkm1 : 1 ≤ k - 1 := by omega
  obtain ⟨_, hrate⟩ := stochFISTA_rate hF hass halg hγ_ub hζ hind hident xStar hxStar k hk1
  have hval_nonneg : 0 ≤ ∫ ω, (TauCeti.compositeObj f g (x k ω) - optVal f g) ∂P := by
    cases k with
    | zero => exact absurd hk1 (by decide)
    | succ m =>
      exact integral_nonneg fun ω ↦
        sub_nonneg.mpr (hF.optVal_le_compositeObj (halg.g_x_succ_ne_top hF.proper_g m ω))
  have hs1 : ∑ i ∈ range k, c1 i ≤ ∑' i, c1 i :=
    hc1_sum.sum_le_tsum (range k) fun i _ ↦ hc1_nonneg i
  have hs2 : ∑ i ∈ range k, c2 i ≤ ∑' i, c2 i :=
    hc2_sum.sum_le_tsum (range k) fun i _ ↦ hc2_nonneg i
  have hinner_le : ‖x 0 ω₀ - xStar‖ + ∑ i ∈ range k, c1 i +
      Real.sqrt (∑ i ∈ range k, c2 i) ≤ Btot := by
    dsimp [Btot]; gcongr
  have hinner_nonneg : 0 ≤ ‖x 0 ω₀ - xStar‖ + ∑ i ∈ range k, c1 i +
      Real.sqrt (∑ i ∈ range k, c2 i) := by
    have : 0 ≤ ∑ i ∈ range k, c1 i := sum_nonneg fun i _ ↦ hc1_nonneg i
    positivity
  have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkm1_r : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hkm1
  have hk_pos : (0 : ℝ) < k := zero_lt_one.trans_le hk_r
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := zero_lt_one.trans_le hkm1_r
  have hkm1_le_k : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  have hlog_le : (1 + Real.log ((k - 1 : ℕ) : ℝ)) ^ r ≤ (1 + Real.log k) ^ r :=
    Real.rpow_le_rpow (zero_le_one.trans (one_le_one_add_log_of_one_le hkm1_r))
      (by linarith [Real.log_le_log hkm1_pos hkm1_le_k]) hr0
  have hk_le_2km1 : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
    have hnat : k ≤ 2 * (k - 1) := by omega
    exact_mod_cast hnat
  have hpow_le : (k : ℝ) ^ (2 * α - q) ≤
      (2 : ℝ) ^ (2 * α - q) * ((k - 1 : ℕ) : ℝ) ^ (2 * α - q) := by
    calc (k : ℝ) ^ (2 * α - q)
        ≤ (2 * ((k - 1 : ℕ) : ℝ)) ^ (2 * α - q) := Real.rpow_le_rpow hk_pos.le hk_le_2km1 h2αq
      _ = (2 : ℝ) ^ (2 * α - q) * ((k - 1 : ℕ) : ℝ) ^ (2 * α - q) :=
          Real.mul_rpow (by positivity) hkm1_pos.le
  have ht_km1_sq : c_t ^ 2 * ((k - 1 : ℕ) : ℝ) ^ (2 * α) ≤ t (k - 1) ^ 2 := by
    calc c_t ^ 2 * ((k - 1 : ℕ) : ℝ) ^ (2 * α)
        = (c_t * ((k - 1 : ℕ) : ℝ) ^ α) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (((k - 1 : ℕ) : ℝ) ^ α) 2,
            ← Real.rpow_mul hkm1_pos.le]; ring_nf
      _ ≤ t (k - 1) ^ 2 := pow_le_pow_left₀ (by positivity) (ht_lb (k - 1) hkm1) 2
  have hγt_lb : (γ * c_t ^ 2) *
      (((k - 1 : ℕ) : ℝ) ^ (2 * α - q) / (1 + Real.log ((k - 1 : ℕ) : ℝ)) ^ r) ≤
      γSeq (k - 1) * t (k - 1) ^ 2 := by
    rw [hγ_eq (k - 1) hkm1]
    have hden_pos : 0 < (1 + Real.log ((k - 1 : ℕ) : ℝ)) ^ r :=
      Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_one_add_log_of_one_le hkm1_r)) r
    have hq_pos : 0 < ((k - 1 : ℕ) : ℝ) ^ q := Real.rpow_pos_of_pos hkm1_pos q
    calc (γ * c_t ^ 2) *
          (((k - 1 : ℕ) : ℝ) ^ (2 * α - q) / (1 + Real.log ((k - 1 : ℕ) : ℝ)) ^ r)
        = (γ / (((k - 1 : ℕ) : ℝ) ^ q * (1 + Real.log ((k - 1 : ℕ) : ℝ)) ^ r)) *
            (c_t ^ 2 * ((k - 1 : ℕ) : ℝ) ^ (2 * α)) := by
          rw [Real.rpow_sub hkm1_pos]; field_simp [hq_pos.ne', hden_pos.ne']
      _ ≤ (γ / (((k - 1 : ℕ) : ℝ) ^ q * (1 + Real.log ((k - 1 : ℕ) : ℝ)) ^ r)) * t (k - 1) ^ 2 :=
          mul_le_mul_of_nonneg_left ht_km1_sq (by positivity)
  have hden_lb_pos : 0 < 2 * ((γ * c_t ^ 2) *
      (((k - 1 : ℕ) : ℝ) ^ (2 * α - q) / (1 + Real.log ((k - 1 : ℕ) : ℝ)) ^ r)) := by
    have := Real.rpow_pos_of_pos hkm1_pos (2 * α - q)
    have := Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_one_add_log_of_one_le hkm1_r)) r
    positivity
  have hpref_ub : ρ / (2 * γSeq (k - 1) * t (k - 1) ^ 2) ≤
      (ρ * (2 : ℝ) ^ (2 * α - q) / (2 * γ * c_t ^ 2)) *
        ((1 + Real.log k) ^ r / (k : ℝ) ^ (2 * α - q)) := by
    calc ρ / (2 * γSeq (k - 1) * t (k - 1) ^ 2)
        ≤ ρ / (2 * ((γ * c_t ^ 2) *
            (((k - 1 : ℕ) : ℝ) ^ (2 * α - q) / (1 + Real.log ((k - 1 : ℕ) : ℝ)) ^ r))) := by
          refine div_le_div_of_nonneg_left hρ_pos.le hden_lb_pos ?_
          linarith
      _ = (ρ / (2 * γ * c_t ^ 2)) *
            ((1 + Real.log ((k - 1 : ℕ) : ℝ)) ^ r / ((k - 1 : ℕ) : ℝ) ^ (2 * α - q)) := by
          have h1 := (Real.rpow_pos_of_pos hkm1_pos (2 * α - q)).ne'
          have h2 := (Real.rpow_pos_of_pos
            (zero_lt_one.trans_le (one_le_one_add_log_of_one_le hkm1_r)) r).ne'
          field_simp [hγ0.ne', hct.ne', h1, h2]
      _ ≤ (ρ / (2 * γ * c_t ^ 2)) *
            ((1 + Real.log k) ^ r / ((k : ℝ) ^ (2 * α - q) / (2 : ℝ) ^ (2 * α - q))) := by
          have hden2 : 0 < (k : ℝ) ^ (2 * α - q) / (2 : ℝ) ^ (2 * α - q) := by
            have := Real.rpow_pos_of_pos hk_pos (2 * α - q)
            have := Real.rpow_pos_of_pos zero_lt_two (2 * α - q)
            positivity
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine div_le_div₀
            (Real.rpow_nonneg (zero_le_one.trans (one_le_one_add_log_of_one_le hk_r)) _)
            hlog_le hden2 ?_
          rw [div_le_iff₀ (by positivity)]
          linarith
      _ = (ρ * (2 : ℝ) ^ (2 * α - q) / (2 * γ * c_t ^ 2)) *
            ((1 + Real.log k) ^ r / (k : ℝ) ^ (2 * α - q)) := by
          rw [div_eq_mul_inv ((1 + Real.log k) ^ r), inv_div]; ring
  have hrhs_nonneg : 0 ≤ (1 + Real.log k) ^ r / (k : ℝ) ^ (2 * α - q) := by
    have := Real.rpow_nonneg (zero_le_one.trans (one_le_one_add_log_of_one_le hk_r)) r
    have := Real.rpow_nonneg hk_pos.le (2 * α - q)
    positivity
  rw [Real.norm_of_nonneg hval_nonneg, Real.norm_of_nonneg hrhs_nonneg]
  calc ∫ ω, (TauCeti.compositeObj f g (x k ω) - optVal f g) ∂P
      ≤ (ρ / (2 * γSeq (k - 1) * t (k - 1) ^ 2)) *
          (‖x 0 ω₀ - xStar‖ + ∑ i ∈ range k, c1 i + Real.sqrt (∑ i ∈ range k, c2 i)) ^ 2 :=
        hrate ω₀
    _ ≤ ((ρ * (2 : ℝ) ^ (2 * α - q) / (2 * γ * c_t ^ 2)) *
          ((1 + Real.log k) ^ r / (k : ℝ) ^ (2 * α - q))) * Btot ^ 2 :=
        mul_le_mul hpref_ub (pow_le_pow_left₀ hinner_nonneg hinner_le 2) (sq_nonneg _)
          (by positivity)
    _ = Cbig * ((1 + Real.log k) ^ r / (k : ℝ) ^ (2 * α - q)) := by
        dsimp [Cbig]; ring

/-- Specializing `stochFISTA_polylog_rate` to `α = 1`, `q = 3/2`, `r > 1/2`, and `p > 2` yields
the expectation convergence rate `E[F(x_k) - F_*] = O((1 + log k)^r / k^{1/2})`. -/
theorem stochFISTA_polylog_optimal_rate {H Ω Z : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H] [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {ζ : Ω → Z} {uHat : H → Z → H}
    {proxOp : ℝ → ℝ → H → H} {Δ Γ : Set ℝ} {ρ σ τ χ : ℝ}
    (hass : IsStochOracleAssump P f g ζ uHat Δ Γ ρ σ τ χ) (hσ : 0 < σ)
    {γSeq t δ : ℕ → ℝ} {ζSeq : ℕ → Ω → Z} {x y : ℕ → Ω → H}
    (halg : IsInexactStochFISTA g uHat proxOp Δ Γ γSeq t δ ρ ζSeq x y)
    (hγ_ub : ∀ k, γSeq k ≤ 1 / (ρ * L))
    (hζ : ∀ k, Measurable (ζSeq k)) (hind : iIndepFun ζSeq P)
    (hident : ∀ k, IdentDistrib (ζSeq k) ζ P P)
    {r p γ c_t C_t C_δ : ℝ}
    (hr : 1 / 2 < r) (hp : 2 < p) (hγ0 : 0 < γ) (hct : 0 < c_t) (hCt : 0 < C_t)
    (hγ_eq : ∀ k : ℕ, 1 ≤ k → γSeq k = γ / ((k : ℝ) ^ ((3 : ℝ) / 2) * (1 + Real.log k) ^ r))
    (ht_lb : ∀ k : ℕ, 1 ≤ k → c_t * (k : ℝ) ≤ t k)
    (ht_ub : ∀ k : ℕ, 1 ≤ k → t k ≤ C_t * (k : ℝ))
    (hδ_ub : ∀ k : ℕ, 1 ≤ k → δ k ≤ C_δ / (k : ℝ) ^ p) :
    (fun k ↦ ∫ ω, (TauCeti.compositeObj f g (x k ω) - optVal f g) ∂P) =O[atTop]
      (fun k : ℕ ↦ (1 + Real.log k) ^ r / (k : ℝ) ^ ((1 : ℝ) / 2)) := by
  have hrate := stochFISTA_polylog_rate hF hass hσ halg hγ_ub hζ hind hident (α := (1 : ℝ))
    (by norm_num : (0 : ℝ) < 3 / 2) (by linarith) hγ0 hct hCt hγ_eq
    (fun k hk ↦ by simpa only [Real.rpow_one] using ht_lb k hk)
    (fun k hk ↦ by simpa only [Real.rpow_one] using ht_ub k hk)
    hδ_ub ⟨Or.inr ⟨by norm_num, by norm_num, hr⟩, by linarith⟩
  have hexp : 2 * (1 : ℝ) - 3 / 2 = 1 / 2 := by norm_num
  simpa only [hexp] using hrate

end Remark316

/-! ### Four-case harmonic-logarithmic partial sum bound and `r = 1/2` rate -/

section HarmonicLogSum

private lemma mvt_step_antitone {F g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn F (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt F (g x) x)
    (hant : AntitoneOn g (Icc a b)) :
    g b * (b - a) ≤ F b - F a := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F g hab hcont hderiv
  have hξ_mem : ξ ∈ Icc a b := Ioo_subset_Icc_self hξ
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hg_le : g b ≤ g ξ := hant hξ_mem hb_mem hξ.2.le
  rw [hslope] at hg_le
  exact (le_div_iff₀ (sub_pos.mpr hab)).mp hg_le

/-- Four-case upper bound on harmonic-logarithmic partial sums: for every integer `k ≥ 1` and
`r ≥ 0`, `∑_{i=1}^k 1 / (i (1 + log i)^{2r})` is bounded above by `1 + log k` (if `r = 0`),
`1 + ((1 + log k)^{1 - 2r} - 1) / (1 - 2r)` (if `0 < r < 1/2`),
`1 + log (1 + log k)` (if `r = 1/2`), and `1 + 1 / (2r - 1)` (if `r > 1/2`). -/
theorem sum_inv_mul_one_add_log_rpow_le {r : ℝ} (hr : 0 ≤ r) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, ((i : ℝ) * (1 + Real.log i) ^ (2 * r))⁻¹ ≤
      if r = 0 then 1 + Real.log k
      else if r < 1 / 2 then 1 + ((1 + Real.log k) ^ (1 - 2 * r) - 1) / (1 - 2 * r)
      else if r = 1 / 2 then 1 + Real.log (1 + Real.log k)
      else 1 + 1 / (2 * r - 1) := by
  let g : ℝ → ℝ := fun x ↦ (x * (1 + Real.log x) ^ (2 * r))⁻¹
  have hg_ant : AntitoneOn g (Ici 1) := by
    intro x hx y hy hxy
    have hx1 : 1 ≤ x := hx
    have hlog1 : 1 ≤ 1 + Real.log x := one_le_one_add_log_of_one_le hx1
    have hden_pos : 0 < x * (1 + Real.log x) ^ (2 * r) := by
      have := Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog1) (2 * r)
      positivity
    have hp : (1 + Real.log x) ^ (2 * r) ≤ (1 + Real.log y) ^ (2 * r) :=
      Real.rpow_le_rpow (zero_le_one.trans hlog1)
        (by linarith [Real.log_le_log (zero_lt_one.trans_le hx1) hxy]) (by positivity)
    exact inv_anti₀ hden_pos (mul_le_mul hxy hp (by positivity) (zero_le_one.trans (hx1.trans hxy)))
  have hsplit : ∑ i ∈ Finset.Icc 1 k, g i = 1 + ∑ i ∈ Finset.Icc 2 k, g i := by
    have hunion : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hunion, sum_insert (by simp)]
    have hg1 : g ((1 : ℕ) : ℝ) = 1 := by simp [g]
    rw [hg1]
  have htelescope : ∀ F : ℝ → ℝ, F 1 = 0 →
      (∀ i ∈ Finset.Icc 2 k, g i ≤ F i - F (i - 1)) →
      ∑ i ∈ Finset.Icc 2 k, g i ≤ F k := by
    intro F hF1 hstep
    have hsum_le : ∑ i ∈ Finset.Icc 2 k, g i ≤ ∑ i ∈ Finset.Icc 2 k, (F i - F (i - 1)) :=
      sum_le_sum hstep
    have htel : ∑ i ∈ Finset.Icc 2 k, (F i - F (i - 1)) = F k := by
      have hidx : Finset.Icc 2 k = (range (k - 1)).image (fun j ↦ j + 2) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨hi2, hik⟩; exact ⟨i - 2, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hidx, sum_image (fun a _ b _ h ↦ by omega)]
      have hshift : (fun j : ℕ ↦ F ((j + 2 : ℕ) : ℝ) - F (((j + 2 : ℕ) : ℝ) - 1)) =
          fun j : ℕ ↦ F (((j + 1 + 1 : ℕ) : ℝ)) - F (((j + 1 : ℕ) : ℝ)) := by
        ext j
        have h1 : ((j + 2 : ℕ) : ℝ) = ((j + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
        have h2 : ((j + 2 : ℕ) : ℝ) - 1 = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [h1, h2]
      rw [hshift, sum_range_sub (fun j ↦ F (((j + 1 : ℕ) : ℝ)))]
      have hk_eq : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by
        have : k - 1 + 1 = k := Nat.sub_add_cancel hk
        rw [this]
      rw [hk_eq]
      simp [hF1]
    exact hsum_le.trans htel.le
  have hstep_of_deriv : ∀ F : ℝ → ℝ,
      (∀ x ≥ (1 : ℝ), HasDerivAt F (g x) x) →
      ∀ i ∈ Finset.Icc 2 k, g i ≤ F i - F (i - 1) := by
    intro F hderiv i hi
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have ha1 : (1 : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i - 1 by omega)
    have hab : ((i - 1 : ℕ) : ℝ) < (i : ℝ) := by exact_mod_cast (show i - 1 < i by omega)
    have hsub1 : (i : ℝ) - ((i - 1 : ℕ) : ℝ) = 1 := by
      have : (i : ℝ) = ((i - 1 + 1 : ℕ) : ℝ) := by rw [Nat.sub_add_cancel (by omega)]
      rw [this]; push_cast; ring
    have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by linarith
    have hmvt := mvt_step_antitone hab
      (fun x hx ↦ (hderiv x (ha1.trans hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x (ha1.trans hx.1.le))
      (hg_ant.mono fun x hx ↦ ha1.trans hx.1)
    rw [hsub1, mul_one, hcast] at hmvt
    exact hmvt
  change ∑ i ∈ Finset.Icc 1 k, g i ≤ _
  rw [hsplit]
  split_ifs with hr0 hrl half
  · -- Case 1: r = 0
    have hderiv : ∀ x ≥ (1 : ℝ), HasDerivAt Real.log (g x) x := by
      intro x hx
      have hx0 : x ≠ 0 := (zero_lt_one.trans_le hx).ne'
      have hg_eq : g x = x⁻¹ := by simp [g, hr0]
      rw [hg_eq]
      exact Real.hasDerivAt_log hx0
    linarith [htelescope Real.log Real.log_one (hstep_of_deriv Real.log hderiv)]
  · -- Case 2: 0 < r < 1/2
    let F : ℝ → ℝ := fun x ↦ ((1 + Real.log x) ^ (1 - 2 * r) - 1) / (1 - 2 * r)
    have hF1 : F 1 = 0 := by simp [F]
    have hderiv : ∀ x ≥ (1 : ℝ), HasDerivAt F (g x) x := by
      intro x hx
      have hx0 : x ≠ 0 := (zero_lt_one.trans_le hx).ne'
      have hlog_pos : 0 < 1 + Real.log x := zero_lt_one.trans_le (one_le_one_add_log_of_one_le hx)
      have h1 : HasDerivAt (fun t ↦ 1 + Real.log t) x⁻¹ x :=
        (Real.hasDerivAt_log hx0).const_add 1
      have h2 : HasDerivAt (fun t ↦ (1 + Real.log t) ^ (1 - 2 * r))
          (x⁻¹ * (1 - 2 * r) * (1 + Real.log x) ^ ((1 - 2 * r) - 1)) x :=
        h1.rpow_const (Or.inl hlog_pos.ne')
      have h3 : HasDerivAt F
          ((x⁻¹ * (1 - 2 * r) * (1 + Real.log x) ^ ((1 - 2 * r) - 1)) / (1 - 2 * r)) x :=
        (h2.sub_const 1).div_const (1 - 2 * r)
      have hval : (x⁻¹ * (1 - 2 * r) * (1 + Real.log x) ^ ((1 - 2 * r) - 1)) / (1 - 2 * r) =
          g x := by
        have hexp : (1 - 2 * r) - 1 = -(2 * r) := by ring
        rw [hexp, Real.rpow_neg hlog_pos.le]
        dsimp [g]
        rw [mul_inv]
        field_simp [(by linarith : 1 - 2 * r ≠ 0),
          (Real.rpow_pos_of_pos hlog_pos (2 * r)).ne', hx0]
      rwa [hval] at h3
    linarith [htelescope F hF1 (hstep_of_deriv F hderiv)]
  · -- Case 3: r = 1/2
    let F : ℝ → ℝ := fun x ↦ Real.log (1 + Real.log x)
    have hF1 : F 1 = 0 := by simp [F]
    have hderiv : ∀ x ≥ (1 : ℝ), HasDerivAt F (g x) x := by
      intro x hx
      have hx0 : x ≠ 0 := (zero_lt_one.trans_le hx).ne'
      have hlog_pos : 0 < 1 + Real.log x := zero_lt_one.trans_le (one_le_one_add_log_of_one_le hx)
      have h1 : HasDerivAt (fun t ↦ 1 + Real.log t) x⁻¹ x :=
        (Real.hasDerivAt_log hx0).const_add 1
      have h2 : HasDerivAt (fun t ↦ Real.log (1 + Real.log t)) ((1 + Real.log x)⁻¹ * x⁻¹) x :=
        HasDerivAt.comp x (Real.hasDerivAt_log hlog_pos.ne') h1
      have hval : (1 + Real.log x)⁻¹ * x⁻¹ = g x := by
        dsimp [g]
        rw [half, show 2 * ((1 : ℝ) / 2) = 1 by ring, Real.rpow_one, mul_inv, mul_comm]
      exact hval ▸ h2
    linarith [htelescope F hF1 (hstep_of_deriv F hderiv)]
  · -- Case 4: r > 1/2
    have hr_gt : 1 / 2 < r := lt_of_le_of_ne (le_of_not_gt hrl) (Ne.symm half)
    let F : ℝ → ℝ := fun x ↦ (1 - (1 + Real.log x) ^ (1 - 2 * r)) / (2 * r - 1)
    have hF1 : F 1 = 0 := by simp [F]
    have hderiv : ∀ x ≥ (1 : ℝ), HasDerivAt F (g x) x := by
      intro x hx
      have hx0 : x ≠ 0 := (zero_lt_one.trans_le hx).ne'
      have hlog_pos : 0 < 1 + Real.log x := zero_lt_one.trans_le (one_le_one_add_log_of_one_le hx)
      have h1 : HasDerivAt (fun t ↦ 1 + Real.log t) x⁻¹ x :=
        (Real.hasDerivAt_log hx0).const_add 1
      have h2 : HasDerivAt (fun t ↦ (1 + Real.log t) ^ (1 - 2 * r))
          (x⁻¹ * (1 - 2 * r) * (1 + Real.log x) ^ ((1 - 2 * r) - 1)) x :=
        h1.rpow_const (Or.inl hlog_pos.ne')
      have h3 : HasDerivAt F
          (-(x⁻¹ * (1 - 2 * r) * (1 + Real.log x) ^ ((1 - 2 * r) - 1)) / (2 * r - 1)) x :=
        (h2.const_sub 1).div_const (2 * r - 1)
      have hval : -(x⁻¹ * (1 - 2 * r) * (1 + Real.log x) ^ ((1 - 2 * r) - 1)) / (2 * r - 1) =
          g x := by
        have hexp : (1 - 2 * r) - 1 = -(2 * r) := by ring
        rw [hexp, Real.rpow_neg hlog_pos.le]
        dsimp [g]
        rw [mul_inv]
        field_simp [(by linarith : 2 * r - 1 ≠ 0),
          (Real.rpow_pos_of_pos hlog_pos (2 * r)).ne', hx0]
        ring
      rwa [hval] at h3
    have hFk_le : F k ≤ 1 / (2 * r - 1) := by
      dsimp [F]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hpow_nonneg : 0 ≤ (1 + Real.log k) ^ (1 - 2 * r) :=
        Real.rpow_nonneg (zero_le_one.trans (one_le_one_add_log_of_one_le hk1)) _
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith [htelescope F hF1 (hstep_of_deriv F hderiv)]

/-- Critical polynomial-logarithmic stepsize rate at `α = 1`, `q = 3/2`, and `r = 1/2` (with
`p > 2`): `∑_{i=1}^{k-1} γ_i^2 t_i^2 ≤ C (1 + log(1 + log k))` and the expected objective gap
satisfies `E[F(x_k) - F_*] = O((1 + log k)^{1/2} (1 + log(1 + log k)) / k^{1/2})`. -/
theorem stochFISTA_polylog_critical_half_rate {H Ω Z : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H] [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {ζ : Ω → Z} {uHat : H → Z → H}
    {proxOp : ℝ → ℝ → H → H} {Δ Γ : Set ℝ} {ρ σ τ χ : ℝ}
    (hass : IsStochOracleAssump P f g ζ uHat Δ Γ ρ σ τ χ)
    {γSeq t δ : ℕ → ℝ} {ζSeq : ℕ → Ω → Z} {x y : ℕ → Ω → H}
    (halg : IsInexactStochFISTA g uHat proxOp Δ Γ γSeq t δ ρ ζSeq x y)
    (hγ_ub : ∀ k, γSeq k ≤ 1 / (ρ * L))
    (hζ : ∀ k, Measurable (ζSeq k)) (hind : iIndepFun ζSeq P)
    (hident : ∀ k, IdentDistrib (ζSeq k) ζ P P)
    {p γ c_t C_t C_δ : ℝ}
    (hp : 2 < p) (hγ0 : 0 < γ) (hct : 0 < c_t) (hCt : 0 < C_t)
    (hγ_eq : ∀ k : ℕ, 1 ≤ k → γSeq k = γ / ((k : ℝ) ^ ((3 : ℝ) / 2) *
      (1 + Real.log k) ^ ((1 : ℝ) / 2)))
    (ht_lb : ∀ k : ℕ, 1 ≤ k → c_t * (k : ℝ) ≤ t k)
    (ht_ub : ∀ k : ℕ, 1 ≤ k → t k ≤ C_t * (k : ℝ))
    (hδ_ub : ∀ k : ℕ, 1 ≤ k → δ k ≤ C_δ / (k : ℝ) ^ p) :
    (fun k ↦ ∫ ω, (TauCeti.compositeObj f g (x k ω) - optVal f g) ∂P) =O[atTop]
      (fun k : ℕ ↦ (1 + Real.log k) ^ ((1 : ℝ) / 2) *
        (1 + Real.log (1 + Real.log k)) / (k : ℝ) ^ ((1 : ℝ) / 2)) := by
  have hcond := stochFISTA_polylog_cond_iff (α := (1 : ℝ)) (by norm_num : (0 : ℝ) < 3 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hγ0 hct hCt
    hγ_eq
    (fun k hk ↦ by simpa only [Real.rpow_one] using ht_lb k hk)
    (fun k hk ↦ by simpa only [Real.rpow_one] using ht_ub k hk)
    (fun k ↦ hass.base.nonneg_of_mem_delta (halg.delta_mem k)) hδ_ub
  have htδ_sum := hcond.2 (by linarith)
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hass.one_le_rho
  let c1 : ℕ → ℝ := fun k ↦ 2 * (6 - 5 / ρ + 2 * τ) * t k * δ k
  let c2 : ℕ → ℝ := fun k ↦ (1 / ρ) * (t k ^ 2 * δ k ^ 2 * (3 - 2 / ρ + 2 * τ) +
    2 * γSeq k ^ 2 * t k ^ 2 * σ ^ 2 + 2 * γSeq k * t k ^ 2 * δ k * χ)
  have hc1_nonneg : ∀ k, 0 ≤ c1 k := fun k ↦ by
    have h6 : 0 ≤ 6 - 5 / ρ + 2 * τ := by
      have : 5 / ρ ≤ 5 := (div_le_iff₀ hρ_pos).mpr (by linarith [hass.one_le_rho])
      linarith [hass.nonneg_tau]
    have := halg.weights.nonneg k
    have := hass.base.nonneg_of_mem_delta (halg.delta_mem k)
    have := hass.nonneg_tau
    positivity
  have hc2_nonneg : ∀ k, 0 ≤ c2 k := fun k ↦ by
    dsimp [c2]
    have h3 : 0 ≤ 3 - 2 / ρ + 2 * τ := by
      have : 2 / ρ ≤ 2 := (div_le_iff₀ hρ_pos).mpr (by linarith [hass.one_le_rho])
      linarith [hass.nonneg_tau]
    have hρ_inv : 0 ≤ 1 / ρ := one_div_nonneg.mpr hρ_pos.le
    have htk := halg.weights.nonneg k
    have hγk := (halg.pos_gamma k).le
    have hδk := hass.base.nonneg_of_mem_delta (halg.delta_mem k)
    have hσ0 := hass.nonneg_sigma
    have hχ0 := hass.nonneg_chi
    positivity
  have hc1_sum : Summable c1 := by
    have heq : c1 = fun k ↦ (2 * (6 - 5 / ρ + 2 * τ)) * (t k * δ k) := by ext k; dsimp [c1]; ring
    rw [heq]; exact htδ_sum.mul_left _
  have htδ_sq_sum : Summable (fun k ↦ t k ^ 2 * δ k ^ 2) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (htδ_sum.tendsto_atTop_zero.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < 1)))
    have hsq : Summable (fun k ↦ (t k * δ k) ^ 2) := by
      refine (summable_nat_add_iff N).mp ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        ((summable_nat_add_iff N).mpr htδ_sum)
      have h0 : 0 ≤ t (k + N) * δ (k + N) :=
        mul_nonneg (halg.weights.nonneg _) (hass.base.nonneg_of_mem_delta (halg.delta_mem _))
      have h1 : t (k + N) * δ (k + N) ≤ 1 := hN (k + N) (Nat.le_add_left _ _)
      nlinarith
    exact hsq.congr fun k ↦ by ring
  have hγt_ub_i : ∀ i : ℕ, 1 ≤ i → γSeq i ^ 2 * t i ^ 2 ≤
      (γ ^ 2 * C_t ^ 2) * ((i : ℝ) * (1 + Real.log i) ^ (2 * ((1 : ℝ) / 2)))⁻¹ := by
    intro i hi
    have hi_r : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hi_pos : (0 : ℝ) < i := zero_lt_one.trans_le hi_r
    have hti_nonneg : 0 ≤ t i := (mul_nonneg hct.le hi_pos.le).trans (ht_lb i hi)
    have hti_sq : t i ^ 2 ≤ C_t ^ 2 * (i : ℝ) ^ 2 := by
      calc t i ^ 2 ≤ (C_t * (i : ℝ)) ^ 2 := pow_le_pow_left₀ hti_nonneg (ht_ub i hi) 2
        _ = C_t ^ 2 * (i : ℝ) ^ 2 := by ring
    have hγi_sq : γSeq i ^ 2 = γ ^ 2 / ((i : ℝ) ^ 3 * (1 + Real.log i) ^ (2 * ((1 : ℝ) / 2))) := by
      rw [hγ_eq i hi, div_pow, mul_pow,
        ← Real.rpow_natCast ((i : ℝ) ^ ((3 : ℝ) / 2)) 2,
        ← Real.rpow_natCast ((1 + Real.log i) ^ ((1 : ℝ) / 2)) 2,
        ← Real.rpow_mul hi_pos.le,
        ← Real.rpow_mul (zero_le_one.trans (one_le_one_add_log_of_one_le hi_r))]
      have h3 : (3 : ℝ) / 2 * (2 : ℕ) = 3 := by norm_num
      have h1 : (1 : ℝ) / 2 * (2 : ℕ) = 2 * ((1 : ℝ) / 2) := by norm_num
      rw [h3, h1]
      norm_num
    rw [hγi_sq]
    have hden_pos : 0 < (1 + Real.log i) ^ (2 * ((1 : ℝ) / 2)) :=
      Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_one_add_log_of_one_le hi_r)) _
    calc (γ ^ 2 / ((i : ℝ) ^ 3 * (1 + Real.log i) ^ (2 * ((1 : ℝ) / 2)))) * t i ^ 2
        ≤ (γ ^ 2 / ((i : ℝ) ^ 3 * (1 + Real.log i) ^ (2 * ((1 : ℝ) / 2)))) *
            (C_t ^ 2 * (i : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hti_sq (by positivity)
      _ = (γ ^ 2 * C_t ^ 2) * ((i : ℝ) * (1 + Real.log i) ^ (2 * ((1 : ℝ) / 2)))⁻¹ := by
          rw [mul_inv]; field_simp [hi_pos.ne', hden_pos.ne']
  have hγt2δ_sum : Summable (fun k ↦ γSeq k * t k ^ 2 * δ k) := by
    rw [← summable_nat_add_iff 1]
    have hsum_p : Summable (fun k : ℕ ↦
        (γ * C_t ^ 2 * C_δ) * ((k + 1 : ℕ) : ℝ) ^ (-(p - 1 / 2))) := by
      have hs : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(p - 1 / 2))) := by
        rw [Real.summable_nat_rpow]; linarith
      exact ((summable_nat_add_iff 1).mpr hs).mul_left (γ * C_t ^ 2 * C_δ)
    refine Summable.of_nonneg_of_le (fun k ↦ by
      have := halg.pos_gamma (k + 1); have := hass.base.nonneg_of_mem_delta (halg.delta_mem (k + 1))
      positivity) (fun k ↦ ?_) hsum_p
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hk_r : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hk1
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := zero_lt_one.trans_le hk_r
    have htk0 : 0 ≤ t (k + 1) := (mul_nonneg hct.le hk_pos.le).trans (ht_lb (k + 1) hk1)
    have hlog1 : 1 ≤ (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow (one_le_one_add_log_of_one_le hk_r) (by norm_num)
    have hden_pos : 0 < ((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hk_pos _
    have hγ_ub_k : γSeq (k + 1) ≤ γ / ((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [hγ_eq (k + 1) hk1]
      exact div_le_div_of_nonneg_left hγ0.le hden_pos (le_mul_of_one_le_right hden_pos.le hlog1)
    calc γSeq (k + 1) * t (k + 1) ^ 2 * δ (k + 1)
        ≤ (γ / ((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) *
            (C_t * ((k + 1 : ℕ) : ℝ)) ^ 2 * (C_δ / ((k + 1 : ℕ) : ℝ) ^ p) := by
          refine mul_le_mul (mul_le_mul hγ_ub_k (pow_le_pow_left₀ htk0 (ht_ub (k + 1) hk1) 2)
            (sq_nonneg _) (by positivity)) (hδ_ub (k + 1) hk1)
            (hass.base.nonneg_of_mem_delta (halg.delta_mem (k + 1))) (by positivity)
      _ = (γ * C_t ^ 2 * C_δ) * ((k + 1 : ℕ) : ℝ) ^ (-(p - 1 / 2)) := by
          have hsub : -(p - 1 / 2) = 2 - 3 / 2 - p := by ring
          rw [hsub, Real.rpow_sub hk_pos, Real.rpow_sub hk_pos, Real.rpow_two]
          field_simp [hden_pos.ne', (Real.rpow_pos_of_pos hk_pos p).ne']
  obtain ⟨xStar, hxStar⟩ := hF.nonempty_optSet
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  let A₀ : ℝ := ‖x 0 ω₀ - xStar‖ + ∑' i, c1 i +
    Real.sqrt ((1 / ρ) * ((3 - 2 / ρ + 2 * τ) * ∑' i, t i ^ 2 * δ i ^ 2 +
      (2 * χ) * ∑' i, γSeq i * t i ^ 2 * δ i + 2 * σ ^ 2 * (γSeq 0 ^ 2 * t 0 ^ 2)))
  let B₀ : ℝ := Real.sqrt ((1 / ρ) * (2 * σ ^ 2 * (γ ^ 2 * C_t ^ 2)))
  let Cbig : ℝ := (ρ * Real.sqrt 2 / (2 * γ * c_t ^ 2)) * (A₀ + B₀) ^ 2
  refine isBigO_iff.mpr ⟨Cbig, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk1 : 1 ≤ k := by omega
  have hkm1 : 1 ≤ k - 1 := by omega
  obtain ⟨_, hrate⟩ := stochFISTA_rate hF hass halg hγ_ub hζ hind hident xStar hxStar k hk1
  have hval_nonneg : 0 ≤ ∫ ω, (TauCeti.compositeObj f g (x k ω) - optVal f g) ∂P := by
    cases k with
    | zero => exact absurd hk1 (by decide)
    | succ m =>
      exact integral_nonneg fun ω ↦
        sub_nonneg.mpr (hF.optVal_le_compositeObj (halg.g_x_succ_ne_top hF.proper_g m ω))
  -- Bound ∑_{i < k} c2 i ≤ C1 + C2 * (1 + log(1 + log k))
  have hrange_split : range k = insert 0 (Finset.Icc 1 (k - 1)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hγt_part_sum : ∑ i ∈ range k, γSeq i ^ 2 * t i ^ 2 ≤
      γSeq 0 ^ 2 * t 0 ^ 2 + (γ ^ 2 * C_t ^ 2) * (1 + Real.log (1 + Real.log k)) := by
    rw [hrange_split, sum_insert (by simp)]
    have hsum_icc : ∑ i ∈ Finset.Icc 1 (k - 1), γSeq i ^ 2 * t i ^ 2 ≤
        (γ ^ 2 * C_t ^ 2) * (1 + Real.log (1 + Real.log ((k - 1 : ℕ) : ℝ))) := by
      calc ∑ i ∈ Finset.Icc 1 (k - 1), γSeq i ^ 2 * t i ^ 2
          ≤ ∑ i ∈ Finset.Icc 1 (k - 1),
              (γ ^ 2 * C_t ^ 2) * ((i : ℝ) * (1 + Real.log i) ^ (2 * ((1 : ℝ) / 2)))⁻¹ :=
            sum_le_sum fun i hi ↦ hγt_ub_i i (Finset.mem_Icc.mp hi).1
        _ = (γ ^ 2 * C_t ^ 2) * ∑ i ∈ Finset.Icc 1 (k - 1),
              ((i : ℝ) * (1 + Real.log i) ^ (2 * ((1 : ℝ) / 2)))⁻¹ := by rw [← mul_sum]
        _ ≤ (γ ^ 2 * C_t ^ 2) * (1 + Real.log (1 + Real.log ((k - 1 : ℕ) : ℝ))) := by
            have h4 := sum_inv_mul_one_add_log_rpow_le (r := (1 : ℝ) / 2) (by norm_num) hkm1
            simp only [show ((1 : ℝ) / 2 = 0) ↔ False by norm_num, ↓reduceIte,
              lt_self_iff_false] at h4
            exact mul_le_mul_of_nonneg_left h4 (by positivity)
    have hkm1_r : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hkm1
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := zero_lt_one.trans_le hkm1_r
    have hkm1_le_k : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hloglog : Real.log (1 + Real.log ((k - 1 : ℕ) : ℝ)) ≤ Real.log (1 + Real.log k) :=
      Real.log_le_log (zero_lt_one.trans_le (one_le_one_add_log_of_one_le hkm1_r))
        (by linarith [Real.log_le_log hkm1_pos hkm1_le_k])
    have : (γ ^ 2 * C_t ^ 2) * (1 + Real.log (1 + Real.log ((k - 1 : ℕ) : ℝ))) ≤
        (γ ^ 2 * C_t ^ 2) * (1 + Real.log (1 + Real.log k)) := by gcongr
    linarith
  have hc2_sum_le : ∑ i ∈ range k, c2 i ≤
      (1 / ρ) * ((3 - 2 / ρ + 2 * τ) * ∑' i, t i ^ 2 * δ i ^ 2 +
        (2 * χ) * ∑' i, γSeq i * t i ^ 2 * δ i + 2 * σ ^ 2 * (γSeq 0 ^ 2 * t 0 ^ 2)) +
      (1 / ρ) * (2 * σ ^ 2 * (γ ^ 2 * C_t ^ 2)) * (1 + Real.log (1 + Real.log k)) := by
    have hsplit_c2 : ∑ i ∈ range k, c2 i =
        (1 / ρ) * ((3 - 2 / ρ + 2 * τ) * ∑ i ∈ range k, t i ^ 2 * δ i ^ 2 +
          (2 * χ) * ∑ i ∈ range k, γSeq i * t i ^ 2 * δ i +
          (2 * σ ^ 2) * ∑ i ∈ range k, γSeq i ^ 2 * t i ^ 2) := by
      have hterm : ∑ i ∈ range k, c2 i =
          (1 / ρ) * ∑ i ∈ range k, ((3 - 2 / ρ + 2 * τ) * (t i ^ 2 * δ i ^ 2) +
            (2 * χ) * (γSeq i * t i ^ 2 * δ i) + (2 * σ ^ 2) * (γSeq i ^ 2 * t i ^ 2)) := by
        dsimp [c2]; rw [mul_sum]; refine sum_congr rfl fun i _ ↦ by ring
      rw [hterm, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    rw [hsplit_c2]
    have h3 : 0 ≤ 3 - 2 / ρ + 2 * τ := by
      have : 2 / ρ ≤ 2 := (div_le_iff₀ hρ_pos).mpr (by linarith [hass.one_le_rho])
      linarith [hass.nonneg_tau]
    have hρ_inv : 0 ≤ 1 / ρ := one_div_nonneg.mpr hρ_pos.le
    have := hass.nonneg_chi
    have hs_td : ∑ i ∈ range k, t i ^ 2 * δ i ^ 2 ≤ ∑' i, t i ^ 2 * δ i ^ 2 :=
      htδ_sq_sum.sum_le_tsum (range k) fun i _ ↦ by positivity
    have hs_gtd : ∑ i ∈ range k, γSeq i * t i ^ 2 * δ i ≤ ∑' i, γSeq i * t i ^ 2 * δ i :=
      hγt2δ_sum.sum_le_tsum (range k) fun i _ ↦ by
        have := halg.pos_gamma i; have := hass.base.nonneg_of_mem_delta (halg.delta_mem i)
        positivity
    have hcomb : (3 - 2 / ρ + 2 * τ) * ∑ i ∈ range k, t i ^ 2 * δ i ^ 2 +
        (2 * χ) * ∑ i ∈ range k, γSeq i * t i ^ 2 * δ i +
        (2 * σ ^ 2) * ∑ i ∈ range k, γSeq i ^ 2 * t i ^ 2 ≤
        (3 - 2 / ρ + 2 * τ) * ∑' i, t i ^ 2 * δ i ^ 2 +
        (2 * χ) * ∑' i, γSeq i * t i ^ 2 * δ i +
        2 * σ ^ 2 * (γSeq 0 ^ 2 * t 0 ^ 2) +
        2 * σ ^ 2 * (γ ^ 2 * C_t ^ 2) * (1 + Real.log (1 + Real.log k)) := by
      have h1 := mul_le_mul_of_nonneg_left hs_td h3
      have h2 := mul_le_mul_of_nonneg_left hs_gtd (by positivity : 0 ≤ 2 * χ)
      have h4 := mul_le_mul_of_nonneg_left hγt_part_sum (by positivity : 0 ≤ 2 * σ ^ 2)
      linarith
    calc (1 / ρ) * ((3 - 2 / ρ + 2 * τ) * ∑ i ∈ range k, t i ^ 2 * δ i ^ 2 +
          (2 * χ) * ∑ i ∈ range k, γSeq i * t i ^ 2 * δ i +
          (2 * σ ^ 2) * ∑ i ∈ range k, γSeq i ^ 2 * t i ^ 2)
        ≤ (1 / ρ) * ((3 - 2 / ρ + 2 * τ) * ∑' i, t i ^ 2 * δ i ^ 2 +
          (2 * χ) * ∑' i, γSeq i * t i ^ 2 * δ i +
          2 * σ ^ 2 * (γSeq 0 ^ 2 * t 0 ^ 2) +
          2 * σ ^ 2 * (γ ^ 2 * C_t ^ 2) * (1 + Real.log (1 + Real.log k))) :=
          mul_le_mul_of_nonneg_left hcomb hρ_inv
      _ = _ := by ring
  have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkm1_r : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hkm1
  have hk_pos : (0 : ℝ) < k := zero_lt_one.trans_le hk_r
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := zero_lt_one.trans_le hkm1_r
  have hll_ge1 : 1 ≤ 1 + Real.log (1 + Real.log k) :=
    one_le_one_add_log_of_one_le (one_le_one_add_log_of_one_le hk_r)
  have hsqrt_c2_le : Real.sqrt (∑ i ∈ range k, c2 i) ≤
      (A₀ - ‖x 0 ω₀ - xStar‖ - ∑' i, c1 i) + B₀ * Real.sqrt (1 + Real.log (1 + Real.log k)) := by
    have h1 : Real.sqrt (∑ i ∈ range k, c2 i) ≤
        Real.sqrt ((A₀ - ‖x 0 ω₀ - xStar‖ - ∑' i, c1 i) ^ 2 +
          B₀ ^ 2 * (1 + Real.log (1 + Real.log k))) := by
      refine Real.sqrt_le_sqrt ?_
      have hsqA : (A₀ - ‖x 0 ω₀ - xStar‖ - ∑' i, c1 i) ^ 2 =
          (1 / ρ) * ((3 - 2 / ρ + 2 * τ) * ∑' i, t i ^ 2 * δ i ^ 2 +
            (2 * χ) * ∑' i, γSeq i * t i ^ 2 * δ i + 2 * σ ^ 2 * (γSeq 0 ^ 2 * t 0 ^ 2)) := by
        have h3 : 0 ≤ 3 - 2 / ρ + 2 * τ := by
          have : 2 / ρ ≤ 2 := (div_le_iff₀ hρ_pos).mpr (by linarith [hass.one_le_rho])
          linarith [hass.nonneg_tau]
        have hρ_inv : 0 ≤ 1 / ρ := one_div_nonneg.mpr hρ_pos.le
        have hσ0 := hass.nonneg_sigma
        have hχ0 := hass.nonneg_chi
        have hts1 : 0 ≤ ∑' i, t i ^ 2 * δ i ^ 2 := tsum_nonneg fun i ↦ by positivity
        have hts2 : 0 ≤ ∑' i, γSeq i * t i ^ 2 * δ i := tsum_nonneg fun i ↦ by
          have := halg.pos_gamma i; have := hass.base.nonneg_of_mem_delta (halg.delta_mem i)
          positivity
        have hsum_pos : 0 ≤ (3 - 2 / ρ + 2 * τ) * ∑' i, t i ^ 2 * δ i ^ 2 +
            (2 * χ) * ∑' i, γSeq i * t i ^ 2 * δ i + 2 * σ ^ 2 * (γSeq 0 ^ 2 * t 0 ^ 2) := by
          have ha := mul_nonneg h3 hts1
          have hb := mul_nonneg (by positivity : 0 ≤ 2 * χ) hts2
          have hc : 0 ≤ 2 * σ ^ 2 * (γSeq 0 ^ 2 * t 0 ^ 2) := by positivity
          linarith
        have hsub_eq : A₀ - ‖x 0 ω₀ - xStar‖ - ∑' i, c1 i =
            Real.sqrt ((1 / ρ) * ((3 - 2 / ρ + 2 * τ) * ∑' i, t i ^ 2 * δ i ^ 2 +
              (2 * χ) * ∑' i, γSeq i * t i ^ 2 * δ i + 2 * σ ^ 2 * (γSeq 0 ^ 2 * t 0 ^ 2))) := by
          dsimp [A₀]; ring
        rw [hsub_eq, Real.sq_sqrt (mul_nonneg hρ_inv hsum_pos)]
      have hsqB : B₀ ^ 2 = (1 / ρ) * (2 * σ ^ 2 * (γ ^ 2 * C_t ^ 2)) := by
        dsimp [B₀]
        refine Real.sq_sqrt ?_
        have hρ_inv : 0 ≤ 1 / ρ := one_div_nonneg.mpr hρ_pos.le
        positivity
      rw [hsqA, hsqB]
      exact hc2_sum_le
    have hA_diff_nonneg : 0 ≤ A₀ - ‖x 0 ω₀ - xStar‖ - ∑' i, c1 i := by
      dsimp [A₀]; linarith [Real.sqrt_nonneg ((1 / ρ) * ((3 - 2 / ρ + 2 * τ) *
        ∑' i, t i ^ 2 * δ i ^ 2 + (2 * χ) * ∑' i, γSeq i * t i ^ 2 * δ i +
        2 * σ ^ 2 * (γSeq 0 ^ 2 * t 0 ^ 2)))]
    have hB0_nonneg : 0 ≤ B₀ := Real.sqrt_nonneg _
    have h2 : Real.sqrt ((A₀ - ‖x 0 ω₀ - xStar‖ - ∑' i, c1 i) ^ 2 +
        B₀ ^ 2 * (1 + Real.log (1 + Real.log k))) ≤
        (A₀ - ‖x 0 ω₀ - xStar‖ - ∑' i, c1 i) + B₀ * Real.sqrt (1 + Real.log (1 + Real.log k)) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hll_sq : Real.sqrt (1 + Real.log (1 + Real.log k)) ^ 2 =
          1 + Real.log (1 + Real.log k) := Real.sq_sqrt (zero_le_one.trans hll_ge1)
      have hcross : 0 ≤ 2 * (A₀ - ‖x 0 ω₀ - xStar‖ - ∑' i, c1 i) *
          (B₀ * Real.sqrt (1 + Real.log (1 + Real.log k))) := by positivity
      have hb_eq : (B₀ * Real.sqrt (1 + Real.log (1 + Real.log k))) ^ 2 =
          B₀ ^ 2 * (1 + Real.log (1 + Real.log k)) := by
        rw [mul_pow, hll_sq]
      linarith
    exact h1.trans h2
  have hs1 : ∑ i ∈ range k, c1 i ≤ ∑' i, c1 i :=
    hc1_sum.sum_le_tsum (range k) fun i _ ↦ hc1_nonneg i
  have hsqrt_ll_ge1 : 1 ≤ Real.sqrt (1 + Real.log (1 + Real.log k)) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + Real.log (1 + Real.log k)) := Real.sqrt_le_sqrt hll_ge1
  have hinner_ub : ‖x 0 ω₀ - xStar‖ + ∑ i ∈ range k, c1 i + Real.sqrt (∑ i ∈ range k, c2 i) ≤
      (A₀ + B₀) * Real.sqrt (1 + Real.log (1 + Real.log k)) := by
    have hA0_nonneg : 0 ≤ A₀ := by
      dsimp [A₀]
      have : 0 ≤ ∑' i, c1 i := tsum_nonneg hc1_nonneg
      positivity
    calc ‖x 0 ω₀ - xStar‖ + ∑ i ∈ range k, c1 i + Real.sqrt (∑ i ∈ range k, c2 i)
        ≤ ‖x 0 ω₀ - xStar‖ + ∑' i, c1 i +
            ((A₀ - ‖x 0 ω₀ - xStar‖ - ∑' i, c1 i) +
              B₀ * Real.sqrt (1 + Real.log (1 + Real.log k))) := by
          linarith
      _ = A₀ + B₀ * Real.sqrt (1 + Real.log (1 + Real.log k)) := by ring
      _ ≤ A₀ * Real.sqrt (1 + Real.log (1 + Real.log k)) +
            B₀ * Real.sqrt (1 + Real.log (1 + Real.log k)) := by
          nlinarith
      _ = (A₀ + B₀) * Real.sqrt (1 + Real.log (1 + Real.log k)) := by ring
  have hinner_nonneg : 0 ≤ ‖x 0 ω₀ - xStar‖ + ∑ i ∈ range k, c1 i +
      Real.sqrt (∑ i ∈ range k, c2 i) := by
    have : 0 ≤ ∑ i ∈ range k, c1 i := sum_nonneg fun i _ ↦ hc1_nonneg i
    positivity
  -- Bound prefactor ρ / (2 * γ_{k-1} * t_{k-1}^2)
  have hkm1_le_k : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  have hlog_le : (1 + Real.log ((k - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) ≤
      (1 + Real.log k) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow (zero_le_one.trans (one_le_one_add_log_of_one_le hkm1_r))
      (by linarith [Real.log_le_log hkm1_pos hkm1_le_k]) (by norm_num)
  have hk_le_2km1 : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
    have hnat : k ≤ 2 * (k - 1) := by omega
    exact_mod_cast hnat
  have hsqrt_k : (k : ℝ) ^ ((1 : ℝ) / 2) ≤
      Real.sqrt 2 * ((k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt hk_le_2km1
  have ht_km1_sq : c_t ^ 2 * ((k - 1 : ℕ) : ℝ) ^ 2 ≤ t (k - 1) ^ 2 := by
    calc c_t ^ 2 * ((k - 1 : ℕ) : ℝ) ^ 2 = (c_t * ((k - 1 : ℕ) : ℝ)) ^ 2 := by ring
      _ ≤ t (k - 1) ^ 2 := pow_le_pow_left₀ (by positivity) (ht_lb (k - 1) hkm1) 2
  have hγt_lb : (γ * c_t ^ 2) *
      (((k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) /
        (1 + Real.log ((k - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2)) ≤
      γSeq (k - 1) * t (k - 1) ^ 2 := by
    rw [hγ_eq (k - 1) hkm1]
    have hden_pos : 0 < (1 + Real.log ((k - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_one_add_log_of_one_le hkm1_r)) _
    have hq_pos : 0 < ((k - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.rpow_pos_of_pos hkm1_pos _
    have hsub : ((k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) =
        ((k - 1 : ℕ) : ℝ) ^ 2 / ((k - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast ((k - 1 : ℕ) : ℝ) 2, ← Real.rpow_sub hkm1_pos]
      norm_num
    calc (γ * c_t ^ 2) *
          (((k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) / (1 + Real.log ((k - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2))
        = (γ / (((k - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) *
            (1 + Real.log ((k - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2))) *
            (c_t ^ 2 * ((k - 1 : ℕ) : ℝ) ^ 2) := by
          rw [hsub]; field_simp [hq_pos.ne', hden_pos.ne']
      _ ≤ (γ / (((k - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) *
            (1 + Real.log ((k - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2))) * t (k - 1) ^ 2 :=
          mul_le_mul_of_nonneg_left ht_km1_sq (by positivity)
  have hden_lb_pos : 0 < 2 * ((γ * c_t ^ 2) *
      (((k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) / (1 + Real.log ((k - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2))) := by
    have := Real.rpow_pos_of_pos hkm1_pos ((1 : ℝ) / 2)
    have := Real.rpow_pos_of_pos
      (zero_lt_one.trans_le (one_le_one_add_log_of_one_le hkm1_r)) ((1 : ℝ) / 2)
    positivity
  have hpref_ub : ρ / (2 * γSeq (k - 1) * t (k - 1) ^ 2) ≤
      (ρ * Real.sqrt 2 / (2 * γ * c_t ^ 2)) *
        ((1 + Real.log k) ^ ((1 : ℝ) / 2) / (k : ℝ) ^ ((1 : ℝ) / 2)) := by
    calc ρ / (2 * γSeq (k - 1) * t (k - 1) ^ 2)
        ≤ ρ / (2 * ((γ * c_t ^ 2) *
            (((k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) /
              (1 + Real.log ((k - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2)))) := by
          refine div_le_div_of_nonneg_left hρ_pos.le hden_lb_pos ?_
          linarith
      _ = (ρ / (2 * γ * c_t ^ 2)) *
            ((1 + Real.log ((k - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) /
              ((k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) := by
          have h1 := (Real.rpow_pos_of_pos hkm1_pos ((1 : ℝ) / 2)).ne'
          have h2 := (Real.rpow_pos_of_pos
            (zero_lt_one.trans_le (one_le_one_add_log_of_one_le hkm1_r)) ((1 : ℝ) / 2)).ne'
          field_simp [hγ0.ne', hct.ne', h1, h2]
      _ ≤ (ρ / (2 * γ * c_t ^ 2)) *
            ((1 + Real.log k) ^ ((1 : ℝ) / 2) / ((k : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt 2)) := by
          have hden2 : 0 < (k : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt 2 := by
            have := Real.rpow_pos_of_pos hk_pos ((1 : ℝ) / 2)
            positivity
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine div_le_div₀
            (Real.rpow_nonneg (zero_le_one.trans (one_le_one_add_log_of_one_le hk_r)) _)
            hlog_le hden2 ?_
          rw [div_le_iff₀ (by positivity)]
          linarith
      _ = (ρ * Real.sqrt 2 / (2 * γ * c_t ^ 2)) *
            ((1 + Real.log k) ^ ((1 : ℝ) / 2) / (k : ℝ) ^ ((1 : ℝ) / 2)) := by
          rw [div_eq_mul_inv ((1 + Real.log k) ^ ((1 : ℝ) / 2)), inv_div]; ring
  have hrhs_nonneg : 0 ≤ (1 + Real.log k) ^ ((1 : ℝ) / 2) *
      (1 + Real.log (1 + Real.log k)) / (k : ℝ) ^ ((1 : ℝ) / 2) := by
    have := Real.rpow_nonneg (zero_le_one.trans (one_le_one_add_log_of_one_le hk_r)) ((1 : ℝ) / 2)
    have := Real.rpow_nonneg hk_pos.le ((1 : ℝ) / 2)
    positivity
  rw [Real.norm_of_nonneg hval_nonneg, Real.norm_of_nonneg hrhs_nonneg]
  calc ∫ ω, (TauCeti.compositeObj f g (x k ω) - optVal f g) ∂P
      ≤ (ρ / (2 * γSeq (k - 1) * t (k - 1) ^ 2)) *
          (‖x 0 ω₀ - xStar‖ + ∑ i ∈ range k, c1 i + Real.sqrt (∑ i ∈ range k, c2 i)) ^ 2 :=
        hrate ω₀
    _ ≤ ((ρ * Real.sqrt 2 / (2 * γ * c_t ^ 2)) *
          ((1 + Real.log k) ^ ((1 : ℝ) / 2) / (k : ℝ) ^ ((1 : ℝ) / 2))) *
          ((A₀ + B₀) * Real.sqrt (1 + Real.log (1 + Real.log k))) ^ 2 :=
        mul_le_mul hpref_ub (pow_le_pow_left₀ hinner_nonneg hinner_ub 2) (sq_nonneg _)
          (by positivity)
    _ = Cbig * ((1 + Real.log k) ^ ((1 : ℝ) / 2) *
          (1 + Real.log (1 + Real.log k)) / (k : ℝ) ^ ((1 : ℝ) / 2)) := by
        rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hll_ge1)]
        dsimp [Cbig]; ring

end HarmonicLogSum

end Papers.arxiv_2511_12665

end
