module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haiyan Wang, Ying Wang, "Detecting transitions from steady states to chaos with gamma distribution",
arXiv:2506.10724, https://arxiv.org/abs/2506.10724. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2506_10724.LogisticEquilibrium
public import Papers.arxiv_2506_10724.RickerEquilibrium

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Stochastic Ricker Transition to Chaos, Parameter Regimes, and Model Contrast

This module formalizes the positive-variance branch structure, variance thresholds, small-$k$
chaos transition, large-$k$ growth-rate confinement, lower-branch stability vs. small-$k$
instability, and the stochastic logistic vs. Ricker model contrast.

## Main declarations

* `Papers.arxiv_2506_10724.rickerMaxVar_lt_three`,
  `Papers.arxiv_2506_10724.strictAntiOn_rickerMaxVar`,
  `Papers.arxiv_2506_10724.tendsto_rickerMaxVar_nhdsGT_zero`,
  `Papers.arxiv_2506_10724.tendsto_rickerMaxVar_atTop`,
  `Papers.arxiv_2506_10724.eventually_lt_rickerMaxVar_nhdsGT_zero`,
  `Papers.arxiv_2506_10724.not_exists_stochasticRicker_equilibrium_of_three_le_var`:
  monotonicity and asymptotic limits of `rickerMaxVar k` (`0 < rickerMaxVar k < 3`, decreasing
  from `3` at `k → 0⁺` to `0` at `k → ∞`) and nonexistence of stochastic Ricker equilibria for
  `Var[ε] ≥ 3`.
* `Papers.arxiv_2506_10724.rickerGrowthBranchMinus`,
  `Papers.arxiv_2506_10724.rickerGrowthBranchPlus`,
  and their full API (`rickerGrowthBranchMinus_eq_zero`, `rickerGrowthBranchPlus_eq_zeroVar`,
  `rickerGrowthBranchMinus_pos`, `rickerEquilibriumResidual_rickerGrowthBranchMinus`,
  `rickerEquilibriumResidual_rickerGrowthBranchPlus`,
  `rickerGrowthBranchMinus_lt_peak_lt_branchPlus`, `rickerGrowthBranchMinus_le_branchPlus`,
  `rickerGrowthBranchPlus_lt_rickerZeroVarRoot`, `rickerEquilibriumResidual_eq_zero_iff`,
  `strictMonoOn_rickerGrowthBranchMinus_var`, `strictAntiOn_rickerGrowthBranchPlus_var`,
  `stochasticRicker_equilibrium_branches`,
  `exists_stochasticRicker_equilibrium_branches`): canonical
  lower and upper Ricker branches for `0 ≤ v ≤ rickerMaxVar k` and full equilibrium realizability.
* `Papers.arxiv_2506_10724.tendsto_rickerGrowthBranchPlus_nhdsGT_zero`,
  `Papers.arxiv_2506_10724.stochasticRicker_chaos_transition_of_var_lt_three`,
  `Papers.arxiv_2506_10724.stochasticRicker_bistable_chaos_of_var_le_one`: divergence
  `rickerGrowthBranchPlus k v → ∞` as `k → 0⁺` for every `0 ≤ v < 3`, small-`k` transition to
  Li--Yorke chaos and positive topological entropy, and coexistence of a stable lower equilibrium
  with a chaotic upper equilibrium for `0 < v ≤ 1`.
* `Papers.arxiv_2506_10724.rickerZeroVarRoot_four_lt_five_halves`,
  `Papers.arxiv_2506_10724.rickerZeroVarRoot_lt_five_halves_of_four_le`,
  `Papers.arxiv_2506_10724.ricker_equilibrium_lt_five_halves_of_four_le`,
  `Papers.arxiv_2506_10724.ricker_equilibrium_branches_mem_Ioo_five_halves_of_four_le`:
  confinement of all positive equilibrium growth rates to `(0, 5 / 2)` for `k ≥ 4` (including
  `k = 100`).
* `Papers.arxiv_2506_10724.rickerPeakGrowthRate_at_maxVar_eq`,
  `Papers.arxiv_2506_10724.rickerGrowthBranchMinus_lt_two_of_one_le`,
  `Papers.arxiv_2506_10724.isDiscreteLocallyAsymptoticallyStable_rickerMap_branchMinus_of_one_le`,
  `Papers.arxiv_2506_10724.two_lt_rickerGrowthBranchMinus_at_one_hundredth`,
  `Papers.arxiv_2506_10724.exists_stochasticRicker_lowerBranch_gt_two`: proof that `r_- < 2`
  (with local asymptotic stability of `x* = 1`) holds for all `k ≥ 1`, contrasted with a
  compiling product-space counterexample at `k = 1 / 100`, `Var[ε] = 5 / 2` where `2 < r_-` and
  `x* = 1` is unstable.
* `Papers.arxiv_2506_10724.logistic_vs_ricker_transition_contrast`: structural contrast between
  absence of chaos transitions in the stochastic logistic model and small-`k` chaos transitions in
  the stochastic Ricker model.

## Source correspondence

`chaos4-15.tex` (`arXiv:2506.10724v1`):

* Section 1 (line 73) and Section 3.2.2 (Figure 3, lines 321--370):
  `rickerMaxVar_lt_three`, `strictAntiOn_rickerMaxVar`, `tendsto_rickerMaxVar_nhdsGT_zero`,
  `tendsto_rickerMaxVar_atTop`, `not_exists_stochasticRicker_equilibrium_of_three_le_var`,
  `rickerGrowthBranchMinus`, `rickerGrowthBranchPlus`, `stochasticRicker_equilibrium_branches`,
  `exists_stochasticRicker_equilibrium_branches`, `tendsto_rickerGrowthBranchPlus_nhdsGT_zero`,
  `stochasticRicker_chaos_transition_of_var_lt_three`,
  `stochasticRicker_bistable_chaos_of_var_le_one`,
  `ricker_equilibrium_lt_five_halves_of_four_le`,
  `isDiscreteLocallyAsymptoticallyStable_rickerMap_branchMinus_of_one_le`,
  `exists_stochasticRicker_lowerBranch_gt_two`.
* Section 4 (lines 373--383) and Abstract (lines 27--31):
  `logistic_vs_ricker_transition_contrast`.
-/

public section

namespace Papers.arxiv_2506_10724

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

/-! ### Section 1: Maximum Feasible Variance Bounds, Monotonicity, and Limits -/

section MaxVarBounds

/-- For every `k > 0`, `rickerMaxVar k < 3`. -/
theorem rickerMaxVar_lt_three {k : ℝ} (hk : 0 < k) : rickerMaxVar k < 3 := by
  have hk1 : 0 < k + 1 := by linarith
  have hk2 : 0 < k + 2 := by linarith
  have h1 : 0 < k / (k + 1) := div_pos hk hk1
  have h2 : 0 < (k + 2) / (k + 1) := div_pos hk2 hk1
  have hsplit : ((k + 2) / (k + 1)) ^ (k + 2) =
      ((k + 2) / (k + 1)) ^ k * ((k + 2) / (k + 1)) ^ (2 : ℝ) :=
    Real.rpow_add h2 k 2
  have hprod : (k / (k + 1)) ^ k * ((k + 2) / (k + 1)) ^ k =
      (k * (k + 2) / (k + 1) ^ 2) ^ k := by
    rw [← Real.mul_rpow h1.le h2.le]
    congr 1
    field_simp
  have hbase1 : k * (k + 2) / (k + 1) ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos hk1)]
    nlinarith
  have hpow1 : (k * (k + 2) / (k + 1) ^ 2) ^ k < 1 :=
    Real.rpow_lt_one (by positivity) hbase1 hk
  have hbase2 : (k + 2) / (k + 1) < 2 := by
    rw [div_lt_iff₀ hk1]
    linarith
  have hpow2 : ((k + 2) / (k + 1)) ^ (2 : ℝ) < 4 := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    nlinarith
  have hmul : (k / (k + 1)) ^ k * ((k + 2) / (k + 1)) ^ (k + 2) < 4 := by
    rw [hsplit, ← mul_assoc, hprod]
    calc
      (k * (k + 2) / (k + 1) ^ 2) ^ k * ((k + 2) / (k + 1)) ^ (2 : ℝ)
          < 1 * ((k + 2) / (k + 1)) ^ (2 : ℝ) :=
        mul_lt_mul_of_pos_right hpow1 (Real.rpow_pos_of_pos h2 _)
      _ = ((k + 2) / (k + 1)) ^ (2 : ℝ) := one_mul _
      _ < 4 := hpow2
  rw [rickerMaxVar_def]
  linarith

private lemma one_add_rickerMaxVar_eq_exp {k : ℝ} (hk : 0 < k) :
    1 + rickerMaxVar k =
      Real.exp (k * Real.log (k / (k + 1)) + (k + 2) * Real.log ((k + 2) / (k + 1))) := by
  have hk1 : 0 < k + 1 := by linarith
  have hk2 : 0 < k + 2 := by linarith
  rw [rickerMaxVar_def, add_sub_cancel, Real.rpow_def_of_pos (div_pos hk hk1) k,
    Real.rpow_def_of_pos (div_pos hk2 hk1) (k + 2), ← Real.exp_add, mul_comm k, mul_comm (k + 2)]

/-- **Strict decrease of the maximum variance bound with shape parameter `k`**: for
`0 < k₁ < k₂`, `rickerMaxVar k₂ < rickerMaxVar k₁`. -/
theorem strictAntiOn_rickerMaxVar : StrictAntiOn rickerMaxVar (Set.Ioi 0) := by
  let h : ℝ → ℝ := fun t ↦ ((1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t)) / t
  have hcont : ContinuousOn h (Ioo 0 1) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
    have h1pt : 1 + t ≠ 0 := by linarith [ht.1]
    have hc1 : ContinuousAt (fun x ↦ (1 - x) * Real.log (1 - x)) t :=
      (continuousAt_const.sub continuousAt_id).mul
        ((continuousAt_const.sub continuousAt_id).log h1mt)
    have hc2 : ContinuousAt (fun x ↦ (1 + x) * Real.log (1 + x)) t :=
      (continuousAt_const.add continuousAt_id).mul
        ((continuousAt_const.add continuousAt_id).log h1pt)
    exact ((hc1.add hc2).div continuousAt_id ht0.ne').continuousWithinAt
  have hderiv : ∀ t ∈ interior (Ioo (0 : ℝ) 1),
      HasDerivWithinAt h (-Real.log (1 - t ^ 2) / t ^ 2) (interior (Ioo (0 : ℝ) 1)) t := by
    intro t ht
    rw [interior_Ioo] at ht
    have ht0 : 0 < t := ht.1
    have h1mt_pos : 0 < 1 - t := by linarith [ht.2]
    have h1pt_pos : 0 < 1 + t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun x ↦ (1 - x) * Real.log (1 - x)) (-Real.log (1 - t) - 1) t := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hp := hlin.mul (hlin.log h1mt_pos.ne')
      refine hp.congr_deriv ?_
      field_simp [h1mt_pos.ne']
      ring
    have hd2 : HasDerivAt (fun x ↦ (1 + x) * Real.log (1 + x)) (Real.log (1 + t) + 1) t := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv (by ring)
      have hp := hlin.mul (hlin.log h1pt_pos.ne')
      refine hp.congr_deriv ?_
      field_simp [h1pt_pos.ne']
    have hnum := hd1.add hd2
    have hdiv := hnum.div (hasDerivAt_id t) ht0.ne'
    have hlog_prod : Real.log (1 - t) + Real.log (1 + t) = Real.log (1 - t ^ 2) := by
      rw [← Real.log_mul h1mt_pos.ne' h1pt_pos.ne']
      congr 1
      ring
    refine (hdiv.congr_deriv ?_).hasDerivWithinAt
    dsimp only [Pi.add_apply, Pi.div_apply, id_eq]
    rw [← hlog_prod]
    field_simp [ht0.ne']
    ring
  have hmono : StrictMonoOn h (Ioo 0 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 1) hcont hderiv fun t ht ↦ ?_
    rw [interior_Ioo] at ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hsq_pos : 0 < 1 - t ^ 2 := by nlinarith
    have hsq_lt : 1 - t ^ 2 < 1 := by nlinarith
    have hlog_neg : Real.log (1 - t ^ 2) < 0 := Real.log_neg hsq_pos hsq_lt
    exact div_pos (neg_pos.mpr hlog_neg) (sq_pos_of_pos ht0)
  intro k₁ hk₁ k₂ hk₂ hk₁₂
  have hk₁_pos : 0 < k₁ := mem_Ioi.mp hk₁
  have hk₂_pos : 0 < k₂ := mem_Ioi.mp hk₂
  let t₁ : ℝ := 1 / (k₁ + 1)
  let t₂ : ℝ := 1 / (k₂ + 1)
  have ht₁_mem : t₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
  have ht₂_mem : t₂ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
  have ht_lt : t₂ < t₁ := div_lt_div_of_pos_left zero_lt_one (by linarith) (by linarith)
  have h_eq : ∀ {k : ℝ}, 0 < k →
      h (1 / (k + 1)) = k * Real.log (k / (k + 1)) + (k + 2) * Real.log ((k + 2) / (k + 1)) := by
    intro k hk
    have hk1 : k + 1 ≠ 0 := by linarith
    dsimp only [h]
    have h1m : 1 - 1 / (k + 1) = k / (k + 1) := by field_simp [hk1]; ring
    have h1p : 1 + 1 / (k + 1) = (k + 2) / (k + 1) := by field_simp [hk1]; ring
    rw [h1m, h1p]
    field_simp [hk1]
  have hexp_lt : 1 + rickerMaxVar k₂ < 1 + rickerMaxVar k₁ := by
    rw [one_add_rickerMaxVar_eq_exp hk₂_pos, one_add_rickerMaxVar_eq_exp hk₁_pos,
      ← h_eq hk₂_pos, ← h_eq hk₁_pos, Real.exp_lt_exp]
    exact hmono ht₂_mem ht₁_mem ht_lt
  linarith

private lemma tendsto_mul_log_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
  have hle : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 ≤ -(x * Real.log x) ∧ -(x * Real.log x) ≤ 2 * Real.sqrt x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have hlog_neg : Real.log x < 0 := Real.log_neg hx0 hx1
    have h1 : -(x * Real.log x) = 2 * x * Real.log (x ^ (-(1 / 2 : ℝ))) := by
      rw [Real.log_rpow hx0]
      ring
    have h2 : Real.log (x ^ (-(1 / 2 : ℝ))) ≤ x ^ (-(1 / 2 : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)
    have h3 : x * x ^ (-(1 / 2 : ℝ)) = Real.sqrt x := by
      calc
        x * x ^ (-(1 / 2 : ℝ)) = x ^ (1 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = x ^ (1 + -(1 / 2 : ℝ)) := (Real.rpow_add hx0 _ _).symm
        _ = x ^ (1 / 2 : ℝ) := by norm_num
        _ = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
    refine ⟨by nlinarith, ?_⟩
    rw [h1]
    calc
      2 * x * Real.log (x ^ (-(1 / 2 : ℝ))) ≤ 2 * x * (x ^ (-(1 / 2 : ℝ)) - 1) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * (x * x ^ (-(1 / 2 : ℝ))) - 2 * x := by ring
      _ = 2 * Real.sqrt x - 2 * x := by rw [h3]
      _ ≤ 2 * Real.sqrt x := by linarith
  have hzero : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
  have hsqrt : Tendsto (fun x : ℝ ↦ 2 * Real.sqrt x) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun x : ℝ ↦ 2 * Real.sqrt x := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hneg : Tendsto (fun x : ℝ ↦ -(x * Real.log x)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hsqrt (hle.mono fun _ h ↦ h.1)
      (hle.mono fun _ h ↦ h.2)
  simpa using hneg.neg

/-- **Limit of the maximum feasible variance as `k → 0⁺`**: `rickerMaxVar k → 3` as `k → 0⁺`. -/
theorem tendsto_rickerMaxVar_nhdsGT_zero :
    Tendsto rickerMaxVar (𝓝[>] 0) (𝓝 3) := by
  have heq : rickerMaxVar =ᶠ[𝓝[>] 0] fun k ↦
      Real.exp (k * Real.log k - k * Real.log (k + 1) +
        (k + 2) * Real.log ((k + 2) / (k + 1))) - 1 := by
    filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    have hlog : Real.log (k / (k + 1)) = Real.log k - Real.log (k + 1) :=
      Real.log_div hk.ne' (by linarith)
    have hexp := one_add_rickerMaxVar_eq_exp hk
    rw [hlog, show k * (Real.log k - Real.log (k + 1)) =
      k * Real.log k - k * Real.log (k + 1) by ring] at hexp
    linarith
  have h1 : Tendsto (fun k : ℝ ↦ k * Real.log k) (𝓝[>] 0) (𝓝 0) := tendsto_mul_log_nhdsGT_zero
  have h2 : Tendsto (fun k : ℝ ↦ k * Real.log (k + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun k : ℝ ↦ k * Real.log (k + 1)) 0 :=
      continuousAt_id.mul ((continuousAt_id.add continuousAt_const).log (by norm_num))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun k : ℝ ↦ (k + 2) * Real.log ((k + 2) / (k + 1))) (𝓝[>] 0)
      (𝓝 (2 * Real.log 2)) := by
    have hdiv : ContinuousAt (fun k : ℝ ↦ (k + 2) / (k + 1)) 0 :=
      (continuousAt_id.add continuousAt_const).div (continuousAt_id.add continuousAt_const)
        (by norm_num)
    have hc : ContinuousAt (fun k : ℝ ↦ (k + 2) * Real.log ((k + 2) / (k + 1))) 0 :=
      (continuousAt_id.add continuousAt_const).mul (hdiv.log (by norm_num))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have harg : Tendsto (fun k : ℝ ↦ k * Real.log k - k * Real.log (k + 1) +
      (k + 2) * Real.log ((k + 2) / (k + 1))) (𝓝[>] 0) (𝓝 (2 * Real.log 2)) := by
    simpa using (h1.sub h2).add h3
  have hexp_lim : Tendsto (fun k : ℝ ↦ Real.exp (k * Real.log k - k * Real.log (k + 1) +
      (k + 2) * Real.log ((k + 2) / (k + 1))) - 1) (𝓝[>] 0) (𝓝 3) := by
    have h4 : Real.exp (2 * Real.log 2) - 1 = 3 := by
      rw [show (2 : ℝ) * Real.log 2 = Real.log (2 ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
      norm_num
    rw [← h4]
    exact (Real.continuous_exp.continuousAt.tendsto.comp harg).sub_const 1
  exact hexp_lim.congr' heq.symm

/-- **Limit of the maximum feasible variance as `k → ∞`**: `rickerMaxVar k → 0` as `k → ∞`. -/
theorem tendsto_rickerMaxVar_atTop :
    Tendsto rickerMaxVar atTop (𝓝 0) := by
  have hbound : ∀ᶠ k : ℝ in atTop,
      |k * Real.log (k / (k + 1)) + (k + 2) * Real.log ((k + 2) / (k + 1))| ≤ 8 / (k + 1) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with k hk
    have hk1 : 0 < k + 1 := by linarith
    let u : ℝ := 1 / (k + 1)
    have hu_pos : 0 < u := one_div_pos.mpr hk1
    have hu_half : u ≤ 1 / 2 := (div_le_div_iff₀ hk1 zero_lt_two).mpr (by linarith)
    have hu1 : |u| < 1 := by rw [abs_of_pos hu_pos]; linarith
    have hneg_u1 : |(-u)| < 1 := by rw [abs_neg, abs_of_pos hu_pos]; linarith
    have h1mu : 1 - u = k / (k + 1) := by dsimp only [u]; field_simp [hk1.ne']; ring
    have h1pu : 1 + u = (k + 2) / (k + 1) := by dsimp only [u]; field_simp [hk1.ne']; ring
    have hlog_plus : |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
      have hraw := Real.abs_log_sub_add_sum_range_le hneg_u1 1
      simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, sub_neg_eq_add,
        Nat.reduceAdd, abs_neg, sq_abs] at hraw
      rw [show |Real.log (1 + u) - u| = |-u + Real.log (1 + u)| by
        congr 1; ring]
      calc
        |-u + Real.log (1 + u)| ≤ u ^ 2 / (1 - |u|) := hraw
        _ ≤ u ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num)
            (by rw [abs_of_pos hu_pos]; linarith)
        _ = 2 * u ^ 2 := by ring
    have hlog_minus : |Real.log (1 - u) + u| ≤ 2 * u ^ 2 := by
      have hraw := Real.abs_log_sub_add_sum_range_le hu1 1
      simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, Nat.reduceAdd,
        sq_abs] at hraw
      rw [show |Real.log (1 - u) + u| = |u + Real.log (1 - u)| by ring_nf]
      calc
        |u + Real.log (1 - u)| ≤ u ^ 2 / (1 - |u|) := hraw
        _ ≤ u ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num)
            (by rw [abs_of_pos hu_pos]; linarith)
        _ = 2 * u ^ 2 := by ring
    have hid : k * Real.log (k / (k + 1)) + (k + 2) * Real.log ((k + 2) / (k + 1)) =
        k * (Real.log (1 - u) + u) + (k + 2) * (Real.log (1 + u) - u) + 2 * u := by
      rw [← h1mu, ← h1pu]
      ring
    rw [hid]
    have htri : |k * (Real.log (1 - u) + u) + (k + 2) * (Real.log (1 + u) - u) + 2 * u| ≤
        k * (2 * u ^ 2) + (k + 2) * (2 * u ^ 2) + 2 * u := by
      calc
        |k * (Real.log (1 - u) + u) + (k + 2) * (Real.log (1 + u) - u) + 2 * u|
            ≤ |k * (Real.log (1 - u) + u) + (k + 2) * (Real.log (1 + u) - u)| + |2 * u| :=
              abs_add_le _ _
        _ ≤ (|k * (Real.log (1 - u) + u)| + |(k + 2) * (Real.log (1 + u) - u)|) + |2 * u| :=
              add_le_add (abs_add_le _ _) le_rfl
        _ = k * |Real.log (1 - u) + u| + (k + 2) * |Real.log (1 + u) - u| + 2 * u := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < k),
                abs_of_pos (by linarith : 0 < k + 2), abs_of_pos (zero_lt_two' ℝ),
                abs_of_pos hu_pos]
        _ ≤ k * (2 * u ^ 2) + (k + 2) * (2 * u ^ 2) + 2 * u := by gcongr
    refine htri.trans ?_
    have halg : k * (2 * u ^ 2) + (k + 2) * (2 * u ^ 2) + 2 * u =
        (6 * k + 6) / (k + 1) ^ 2 := by
      dsimp only [u]; field_simp [hk1.ne']; ring
    rw [halg, div_le_div_iff₀ (sq_pos_of_pos hk1) hk1]
    nlinarith
  have h8 : Tendsto (fun k : ℝ ↦ 8 / (k + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have harg : Tendsto (fun k : ℝ ↦ k * Real.log (k / (k + 1)) +
      (k + 2) * Real.log ((k + 2) / (k + 1))) atTop (𝓝 0) :=
    squeeze_zero_norm' hbound h8
  have heq : rickerMaxVar =ᶠ[atTop] fun k ↦
      Real.exp (k * Real.log (k / (k + 1)) + (k + 2) * Real.log ((k + 2) / (k + 1))) - 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    linarith [one_add_rickerMaxVar_eq_exp hk]
  have hexp0 : Tendsto (fun k : ℝ ↦ Real.exp (k * Real.log (k / (k + 1)) +
      (k + 2) * Real.log ((k + 2) / (k + 1))) - 1) atTop (𝓝 0) := by
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp harg).sub_const 1
  exact hexp0.congr' heq.symm

/-- For every `v < 3`, eventually in `𝓝[>] 0` we have `v < rickerMaxVar k`. -/
theorem eventually_lt_rickerMaxVar_nhdsGT_zero {v : ℝ} (hv : v < 3) :
    ∀ᶠ k in 𝓝[>] 0, v < rickerMaxVar k :=
  tendsto_rickerMaxVar_nhdsGT_zero.eventually (Ioi_mem_nhds hv)

/-- **Nonexistence of stochastic Ricker equilibria when `Var[ε; μ] ≥ 3`**: if `3 ≤ Var[ε; μ]`, no
`k > 0`, `θ > 0`, `r : ℝ`, and `X, X₁` can satisfy the Gamma equilibrium conditions. -/
theorem not_exists_stochasticRicker_equilibrium_of_three_le_var {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → ℝ}
    (hvar_ge : 3 ≤ Var[ε; μ]) :
    ¬ ∃ (X X₁ : Ω → ℝ) (k θ r : ℝ),
        0 < k ∧ 0 < θ ∧
        Measure.map X μ = gammaScaleMeasure k θ ∧
        IndepFun X ε μ ∧
        ∫ ω, ε ω ∂μ = 1 ∧
        X₁ =ᵐ[μ] (fun ω ↦ rickerMap r (X ω) * ε ω) ∧
        ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ ∧
        Var[X₁; μ] = Var[X; μ] := by
  rintro ⟨X, X₁, k, θ, r, hk, hθ, hX, hindep, hε_mean, hstep, hmean, hvar⟩
  obtain ⟨-, -, hv_le, -⟩ := ricker_equilibrium_bounds hk hθ hX hindep hε_mean hstep hmean hvar
  linarith [rickerMaxVar_lt_three hk]

end MaxVarBounds

/-! ### Section 2: Positive-Variance Ricker Growth-Rate Branches -/

section RickerBranches

/-- Lower equilibrium growth-rate branch `r_-(k, v)` for the stochastic Ricker model. -/
noncomputable def rickerGrowthBranchMinus (k v : ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ 0 ≤ rickerEquilibriumResidual k v r}

/-- Upper equilibrium growth-rate branch `r_+(k, v)` for the stochastic Ricker model. -/
noncomputable def rickerGrowthBranchPlus (k v : ℝ) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ 0 ≤ rickerEquilibriumResidual k v r}

/-- Definitional unfolding of `Papers.arxiv_2506_10724.rickerGrowthBranchMinus`. -/
theorem rickerGrowthBranchMinus_def (k v : ℝ) :
    rickerGrowthBranchMinus k v =
      sInf {r : ℝ | 0 ≤ r ∧ 0 ≤ rickerEquilibriumResidual k v r} := by rfl

/-- Definitional unfolding of `Papers.arxiv_2506_10724.rickerGrowthBranchPlus`. -/
theorem rickerGrowthBranchPlus_def (k v : ℝ) :
    rickerGrowthBranchPlus k v =
      sSup {r : ℝ | 0 ≤ r ∧ 0 ≤ rickerEquilibriumResidual k v r} := by rfl

private lemma rickerEquilibriumResidual_le_zeroVar {k v r : ℝ} (hk : 0 < k) (hv : 0 ≤ v) :
    rickerEquilibriumResidual k v r ≤ rickerEquilibriumResidual k 0 r := by
  rw [rickerEquilibriumResidual_eq_sub_rpow hv, rickerEquilibriumResidual_eq_sub_rpow le_rfl]
  simp only [add_zero, Real.one_rpow, one_mul]
  have hpow : 1 ≤ (1 + v) ^ (1 / (k + 2)) :=
    Real.one_le_rpow (by linarith) (one_div_nonneg.mpr (by linarith))
  linarith [le_mul_of_one_le_left (Real.exp_pos (2 * r / (k + 2))).le hpow]

private lemma ricker_branches_spec {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v)
    (hv_le : v ≤ rickerMaxVar k) :
    ∃ r₁ r₂ : ℝ,
      0 ≤ r₁ ∧ r₁ ≤ rickerPeakGrowthRate k v ∧ rickerPeakGrowthRate k v ≤ r₂ ∧
      r₂ ≤ rickerZeroVarRoot k ∧
      rickerEquilibriumResidual k v r₁ = 0 ∧ rickerEquilibriumResidual k v r₂ = 0 ∧
      (0 < v → 0 < r₁) ∧
      (v < rickerMaxVar k → r₁ < rickerPeakGrowthRate k v ∧ rickerPeakGrowthRate k v < r₂) ∧
      (v = rickerMaxVar k → r₁ = rickerPeakGrowthRate k v ∧ r₂ = rickerPeakGrowthRate k v) ∧
      {r : ℝ | 0 ≤ r ∧ 0 ≤ rickerEquilibriumResidual k v r} = Icc r₁ r₂ := by
  let p := rickerPeakGrowthRate k v
  have hp_nonneg : 0 ≤ p := by
    by_contra hp_neg
    push Not at hp_neg
    have hpeak_neg := rickerEquilibriumResidual_neg_of_neg hk hv0 hp_neg
    have hpeak_nn := (zero_le_rickerEquilibriumResidual_peak_iff hk hv0).mpr hv_le
    linarith
  have hp_le_zeroRoot : p ≤ rickerZeroVarRoot k := by
    rw [le_rickerZeroVarRoot_iff hk hp_nonneg]
    exact ((zero_le_rickerEquilibriumResidual_peak_iff hk hv0).mpr hv_le).trans
      (rickerEquilibriumResidual_le_zeroVar hk hv0)
  have hres_at_zero : rickerEquilibriumResidual k v 0 ≤ 0 := by
    rw [rickerEquilibriumResidual_def]
    simp only [zero_div, Real.exp_zero, mul_zero, mul_one]
    have h1v : 1 ≤ (1 + v) ^ (1 / (k + 2)) := Real.one_le_rpow (by linarith) (by positivity)
    linarith
  have hpeak_nn : 0 ≤ rickerEquilibriumResidual k v p :=
    (zero_le_rickerEquilibriumResidual_peak_iff hk hv0).mpr hv_le
  let R := rickerZeroVarRoot k + 1
  have hp_lt_R : p < R := by linarith
  have hR_pos : 0 < R := by linarith [rickerZeroVarRoot_pos hk]
  have hR_neg : rickerEquilibriumResidual k v R < 0 :=
    (rickerEquilibriumResidual_le_zeroVar hk hv0).trans_lt
      ((rickerZeroVarRoot_lt_iff hk hR_pos).mp (by linarith))
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc hp_nonneg
    (continuous_rickerEquilibriumResidual hk hv0).continuousOn ⟨hres_at_zero, hpeak_nn⟩
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Icc' hp_lt_R.le
    (continuous_rickerEquilibriumResidual hk hv0).continuousOn ⟨hR_neg.le, hpeak_nn⟩
  have hr₂_le_zeroRoot : r₂ ≤ rickerZeroVarRoot k := by
    by_contra hgt
    push Not at hgt
    have hr₂_pos : 0 < r₂ := (rickerZeroVarRoot_pos hk).trans hgt
    have hlt0 : rickerEquilibriumResidual k v r₂ < 0 :=
      (rickerEquilibriumResidual_le_zeroVar hk hv0).trans_lt
        ((rickerZeroVarRoot_lt_iff hk hr₂_pos).mp hgt)
    linarith
  have hr₁_pos : 0 < v → 0 < r₁ := fun hv_pos ↦ hr₁_mem.1.lt_of_ne' fun hr0 ↦ by
    rw [hr0, rickerEquilibriumResidual_def] at hr₁_eq
    have h1v : 1 < (1 + v) ^ (1 / (k + 2)) :=
      Real.one_lt_rpow (by linarith) (one_div_pos.mpr (by linarith))
    simp only [zero_div, Real.exp_zero, mul_zero, mul_one] at hr₁_eq
    linarith
  have hstrict : v < rickerMaxVar k → r₁ < p ∧ p < r₂ := fun hv_lt ↦ by
    have hpeak_pos : 0 < rickerEquilibriumResidual k v p :=
      (zero_lt_rickerEquilibriumResidual_peak_iff hk hv0).mpr hv_lt
    exact ⟨hr₁_mem.2.lt_of_ne fun h ↦ hpeak_pos.ne' (h ▸ hr₁_eq),
      hr₂_mem.1.lt_of_ne fun h ↦ hpeak_pos.ne' (h.symm ▸ hr₂_eq)⟩
  have heq_max : v = rickerMaxVar k → r₁ = p ∧ r₂ = p := fun hv_eq ↦ by
    have hpeak_zero : rickerEquilibriumResidual k v p = 0 := by
      have hle : rickerEquilibriumResidual k v p ≤ 0 := by
        by_contra hgt; push Not at hgt
        exact ((zero_lt_rickerEquilibriumResidual_peak_iff hk hv0).mp hgt).ne hv_eq
      exact le_antisymm hle hpeak_nn
    refine ⟨?_, ?_⟩
    · by_contra hne
      have hlt := strictMonoOn_rickerEquilibriumResidual_Iic hk hv0 hr₁_mem.2 le_rfl
        (hr₁_mem.2.lt_of_ne hne)
      linarith
    · by_contra hne
      have hlt := strictAntiOn_rickerEquilibriumResidual_Ici hk hv0 le_rfl hr₂_mem.1
        (hr₂_mem.1.lt_of_ne (Ne.symm hne))
      linarith
  have hset : {r : ℝ | 0 ≤ r ∧ 0 ≤ rickerEquilibriumResidual k v r} = Icc r₁ r₂ := by
    ext r
    simp only [mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨hr0, hr_res⟩
      refine ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt
        have hlt_res := strictMonoOn_rickerEquilibriumResidual_Iic hk hv0
          (hlt.le.trans hr₁_mem.2) hr₁_mem.2 hlt
        linarith
      · by_contra hgt; push Not at hgt
        have hlt_res := strictAntiOn_rickerEquilibriumResidual_Ici hk hv0
          hr₂_mem.1 (hr₂_mem.1.trans hgt.le) hgt
        linarith
    · rintro ⟨h1r, hr2⟩
      refine ⟨hr₁_mem.1.trans h1r, ?_⟩
      rcases le_or_gt r p with hrp | hpr
      · have hle := (strictMonoOn_rickerEquilibriumResidual_Iic hk hv0).monotoneOn
          hr₁_mem.2 hrp h1r
        linarith
      · have hle := (strictAntiOn_rickerEquilibriumResidual_Ici hk hv0).antitoneOn
          hpr.le hr₂_mem.1 hr2
        linarith
  exact ⟨r₁, r₂, hr₁_mem.1, hr₁_mem.2, hr₂_mem.1, hr₂_le_zeroRoot, hr₁_eq, hr₂_eq,
    hr₁_pos, hstrict, heq_max, hset⟩

private lemma branch_eq_endpoints {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v)
    (hv_le : v ≤ rickerMaxVar k) :
    ∃ r₁ r₂ : ℝ, rickerGrowthBranchMinus k v = r₁ ∧ rickerGrowthBranchPlus k v = r₂ ∧
      0 ≤ r₁ ∧ r₁ ≤ rickerPeakGrowthRate k v ∧ rickerPeakGrowthRate k v ≤ r₂ ∧
      r₂ ≤ rickerZeroVarRoot k ∧
      rickerEquilibriumResidual k v r₁ = 0 ∧ rickerEquilibriumResidual k v r₂ = 0 ∧
      (0 < v → 0 < r₁) ∧
      (v < rickerMaxVar k → r₁ < rickerPeakGrowthRate k v ∧ rickerPeakGrowthRate k v < r₂) ∧
      (v = rickerMaxVar k → r₁ = rickerPeakGrowthRate k v ∧ r₂ = rickerPeakGrowthRate k v) ∧
      {r : ℝ | 0 ≤ r ∧ 0 ≤ rickerEquilibriumResidual k v r} = Icc r₁ r₂ := by
  obtain ⟨r₁, r₂, h0, h1p, hp2, h2z, heq1, heq2, hpos, hstr, hmax, hset⟩ :=
    ricker_branches_spec hk hv0 hv_le
  have hle : r₁ ≤ r₂ := h1p.trans hp2
  refine ⟨r₁, r₂, ?_, ?_, h0, h1p, hp2, h2z, heq1, heq2, hpos, hstr, hmax, hset⟩
  · rw [rickerGrowthBranchMinus_def, hset, csInf_Icc hle]
  · rw [rickerGrowthBranchPlus_def, hset, csSup_Icc hle]

/-- At zero variance `v = 0`, `rickerGrowthBranchMinus k 0 = 0` for `0 < k`. -/
theorem rickerGrowthBranchMinus_eq_zero {k : ℝ} (hk : 0 < k) :
    rickerGrowthBranchMinus k 0 = 0 := by
  obtain ⟨r₁, r₂, hm, -, h0, h1p, -, -, heq1, -, -, -, -, _⟩ :=
    branch_eq_endpoints hk le_rfl (rickerMaxVar_pos hk).le
  rw [hm]
  rcases eq_zero_or_eq_rickerZeroVarRoot hk |>.mp heq1 with rfl | hroot
  · rfl
  · exfalso
    have hlt := rickerPeakGrowthRate_lt_rickerZeroVarRoot hk
    linarith

/-- At zero variance `v = 0`, `rickerGrowthBranchPlus k 0 = rickerZeroVarRoot k` for `0 < k`. -/
theorem rickerGrowthBranchPlus_eq_zeroVar {k : ℝ} (hk : 0 < k) :
    rickerGrowthBranchPlus k 0 = rickerZeroVarRoot k := by
  obtain ⟨r₁, r₂, -, hp, -, -, hp2, -, -, heq2, -, hstr, -, _⟩ :=
    branch_eq_endpoints hk le_rfl (rickerMaxVar_pos hk).le
  rw [hp]
  have hp_pos : 0 < rickerPeakGrowthRate k 0 := by
    rw [rickerPeakGrowthRate_def]
    simp only [add_zero, Real.one_rpow, one_mul]
    exact mul_pos (by positivity) (Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith)))
  have hr₂_pos : 0 < r₂ := hp_pos.trans_le hp2
  rcases (eq_zero_or_eq_rickerZeroVarRoot hk).mp heq2 with hr0 | hroot
  · linarith
  · exact hroot

/-- For `0 < k` and `0 < v ≤ rickerMaxVar k`, `0 < rickerGrowthBranchMinus k v`. -/
theorem rickerGrowthBranchMinus_pos {k v : ℝ} (hk : 0 < k) (hv0 : 0 < v)
    (hv_le : v ≤ rickerMaxVar k) :
    0 < rickerGrowthBranchMinus k v := by
  obtain ⟨r₁, _, hm, -, -, -, -, -, -, -, hpos, -, -, _⟩ := branch_eq_endpoints hk hv0.le hv_le
  rw [hm]; exact hpos hv0

/-- `rickerGrowthBranchMinus k v` is a root of `rickerEquilibriumResidual k v` for `0 < k` and
`0 ≤ v ≤ rickerMaxVar k`. -/
theorem rickerEquilibriumResidual_rickerGrowthBranchMinus {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v)
    (hv_le : v ≤ rickerMaxVar k) :
    rickerEquilibriumResidual k v (rickerGrowthBranchMinus k v) = 0 := by
  obtain ⟨r₁, _, hm, -, -, -, -, -, heq1, -, -, -, -, _⟩ := branch_eq_endpoints hk hv0 hv_le
  rwa [hm]

/-- `rickerGrowthBranchPlus k v` is a root of `rickerEquilibriumResidual k v` for `0 < k` and
`0 ≤ v ≤ rickerMaxVar k`. -/
theorem rickerEquilibriumResidual_rickerGrowthBranchPlus {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v)
    (hv_le : v ≤ rickerMaxVar k) :
    rickerEquilibriumResidual k v (rickerGrowthBranchPlus k v) = 0 := by
  obtain ⟨_, r₂, -, hp, -, -, -, -, -, heq2, -, -, -, _⟩ := branch_eq_endpoints hk hv0 hv_le
  rwa [hp]

/-- For `0 < k` and `0 ≤ v < rickerMaxVar k`,
`rickerGrowthBranchMinus k v < rickerPeakGrowthRate k v < rickerGrowthBranchPlus k v`. -/
theorem rickerGrowthBranchMinus_lt_peak_lt_branchPlus {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v)
    (hv_lt : v < rickerMaxVar k) :
    rickerGrowthBranchMinus k v < rickerPeakGrowthRate k v ∧
      rickerPeakGrowthRate k v < rickerGrowthBranchPlus k v := by
  obtain ⟨r₁, r₂, hm, hp, -, -, -, -, -, -, -, hstr, -, _⟩ :=
    branch_eq_endpoints hk hv0 hv_lt.le
  rw [hm, hp]; exact hstr hv_lt

/-- For `0 < k` and `0 ≤ v ≤ rickerMaxVar k`,
`rickerGrowthBranchMinus k v ≤ rickerPeakGrowthRate k v ≤ rickerGrowthBranchPlus k v`. -/
theorem rickerGrowthBranchMinus_le_peak_le_branchPlus {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v)
    (hv_le : v ≤ rickerMaxVar k) :
    rickerGrowthBranchMinus k v ≤ rickerPeakGrowthRate k v ∧
      rickerPeakGrowthRate k v ≤ rickerGrowthBranchPlus k v := by
  obtain ⟨r₁, r₂, hm, hp, -, h1p, hp2, -, -, -, -, -, -, _⟩ := branch_eq_endpoints hk hv0 hv_le
  rw [hm, hp]; exact ⟨h1p, hp2⟩

/-- For `0 < k` and `0 ≤ v < rickerMaxVar k`,
`rickerGrowthBranchMinus k v < rickerGrowthBranchPlus k v`. -/
theorem rickerGrowthBranchMinus_lt_branchPlus {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v)
    (hv_lt : v < rickerMaxVar k) :
    rickerGrowthBranchMinus k v < rickerGrowthBranchPlus k v :=
  let h := rickerGrowthBranchMinus_lt_peak_lt_branchPlus hk hv0 hv_lt
  h.1.trans h.2

/-- For `0 < k` and `0 ≤ v ≤ rickerMaxVar k`,
`rickerGrowthBranchMinus k v ≤ rickerGrowthBranchPlus k v`. -/
theorem rickerGrowthBranchMinus_le_branchPlus {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v)
    (hv_le : v ≤ rickerMaxVar k) :
    rickerGrowthBranchMinus k v ≤ rickerGrowthBranchPlus k v :=
  let h := rickerGrowthBranchMinus_le_peak_le_branchPlus hk hv0 hv_le
  h.1.trans h.2

/-- For `0 < k` and `0 ≤ v ≤ rickerMaxVar k`,
`rickerGrowthBranchPlus k v ≤ rickerZeroVarRoot k`. -/
theorem rickerGrowthBranchPlus_le_rickerZeroVarRoot {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v)
    (hv_le : v ≤ rickerMaxVar k) :
    rickerGrowthBranchPlus k v ≤ rickerZeroVarRoot k := by
  obtain ⟨_, r₂, -, hp, -, -, -, h2z, -, -, -, -, _, _⟩ := branch_eq_endpoints hk hv0 hv_le
  rwa [hp]

/-- For `0 < k` and `0 < v ≤ rickerMaxVar k`,
`rickerGrowthBranchPlus k v < rickerZeroVarRoot k`. -/
theorem rickerGrowthBranchPlus_lt_rickerZeroVarRoot {k v : ℝ} (hk : 0 < k) (hv0 : 0 < v)
    (hv_le : v ≤ rickerMaxVar k) :
    rickerGrowthBranchPlus k v < rickerZeroVarRoot k := by
  refine (rickerGrowthBranchPlus_le_rickerZeroVarRoot hk hv0.le hv_le).lt_of_ne fun h ↦ ?_
  have hres := rickerEquilibriumResidual_rickerGrowthBranchPlus hk hv0.le hv_le
  rw [h, rickerEquilibriumResidual_eq_sub_rpow hv0.le] at hres
  have hres0 := rickerEquilibriumResidual_rickerZeroVarRoot hk
  rw [rickerEquilibriumResidual_zero_var_eq] at hres0
  have h1v : 1 < (1 + v) ^ (1 / (k + 2)) :=
    Real.one_lt_rpow (by linarith) (one_div_pos.mpr (by linarith))
  have hexp_pos : 0 < Real.exp (2 * rickerZeroVarRoot k / (k + 2)) := Real.exp_pos _
  nlinarith

/-- Complete characterization of zeros of `rickerEquilibriumResidual k v` for `0 < k` and
`0 ≤ v ≤ rickerMaxVar k`:
`rickerEquilibriumResidual k v r = 0 ↔`
`r = rickerGrowthBranchMinus k v ∨ r = rickerGrowthBranchPlus k v`. -/
theorem rickerEquilibriumResidual_eq_zero_iff {k v r : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v)
    (hv_le : v ≤ rickerMaxVar k) :
    rickerEquilibriumResidual k v r = 0 ↔
      r = rickerGrowthBranchMinus k v ∨ r = rickerGrowthBranchPlus k v := by
  obtain ⟨r₁, r₂, hm, hp, -, -, -, -, heq1, heq2, -, -, -, hset⟩ :=
    branch_eq_endpoints hk hv0 hv_le
  rw [hm, hp]
  constructor
  · intro hres
    have hr0 : 0 ≤ r := nonneg_of_rickerEquilibriumResidual_eq_zero hk hv0 hres
    have hmem : r ∈ Icc r₁ r₂ := by
      rw [← hset]
      exact ⟨hr0, hres.ge⟩
    by_contra hne
    push Not at hne
    have h1lt : r₁ < r := hmem.1.lt_of_ne (Ne.symm hne.1)
    have hr2lt : r < r₂ := hmem.2.lt_of_ne hne.2
    rcases le_or_gt r (rickerPeakGrowthRate k v) with hrp | hpr
    · have h1p : r₁ < rickerPeakGrowthRate k v := h1lt.trans_le hrp
      have hlt := strictMonoOn_rickerEquilibriumResidual_Iic hk hv0 h1p.le hrp h1lt
      linarith
    · have hp2 : rickerPeakGrowthRate k v < r₂ := hpr.trans hr2lt
      have hlt := strictAntiOn_rickerEquilibriumResidual_Ici hk hv0 hpr.le hp2.le hr2lt
      linarith
  · rintro (rfl | rfl)
    · exact heq1
    · exact heq2

/-- Any nonnegative `r` at which `0 < rickerEquilibriumResidual k v r` satisfies
`rickerGrowthBranchMinus k v < r ∧ r < rickerGrowthBranchPlus k v`. -/
theorem rickerGrowthBranchMinus_lt_and_lt_branchPlus_of_pos_residual {k v r : ℝ}
    (hk : 0 < k) (hv0 : 0 ≤ v) (hv_le : v ≤ rickerMaxVar k) (hr0 : 0 ≤ r)
    (hres : 0 < rickerEquilibriumResidual k v r) :
    rickerGrowthBranchMinus k v < r ∧ r < rickerGrowthBranchPlus k v := by
  obtain ⟨r₁, r₂, hm, hp, -, -, -, -, heq1, heq2, -, -, -, hset⟩ :=
    branch_eq_endpoints hk hv0 hv_le
  have hmem : r ∈ Icc r₁ r₂ := by
    rw [← hset]
    exact ⟨hr0, hres.le⟩
  rw [hm, hp]
  exact ⟨hmem.1.lt_of_ne' (fun h ↦ by subst h; linarith),
    hmem.2.lt_of_ne (fun h ↦ by subst h; linarith)⟩

/-- Strict increase of the lower Ricker branch `v ↦ rickerGrowthBranchMinus k v` on
`Icc 0 (rickerMaxVar k)` for `k > 0`. -/
theorem strictMonoOn_rickerGrowthBranchMinus_var {k : ℝ} (hk : 0 < k) :
    StrictMonoOn (rickerGrowthBranchMinus k) (Icc 0 (rickerMaxVar k)) := by
  intro v₁ hv₁ v₂ hv₂ hv₁₂
  have hres₂ := rickerEquilibriumResidual_rickerGrowthBranchMinus hk hv₂.1 hv₂.2
  have hr₂_nn : 0 ≤ rickerGrowthBranchMinus k v₂ := by
    rcases eq_or_lt_of_le hv₂.1 with h0 | hpos
    · rw [← h0, rickerGrowthBranchMinus_eq_zero hk]
    · exact (rickerGrowthBranchMinus_pos hk hpos hv₂.2).le
  have hres₁_pos : 0 < rickerEquilibriumResidual k v₁ (rickerGrowthBranchMinus k v₂) := by
    rw [← hres₂, rickerEquilibriumResidual_eq_sub_rpow hv₁.1,
      rickerEquilibriumResidual_eq_sub_rpow hv₂.1]
    have hlt_pow : (1 + v₁) ^ (1 / (k + 2)) < (1 + v₂) ^ (1 / (k + 2)) :=
      Real.rpow_lt_rpow (by linarith [hv₁.1]) (by linarith) (one_div_pos.mpr (by linarith))
    have hexp_pos : 0 < Real.exp (2 * rickerGrowthBranchMinus k v₂ / (k + 2)) := Real.exp_pos _
    nlinarith
  obtain ⟨r₁, r₂, hm, -, -, h1p, -, -, -, -, -, -, -, hset⟩ :=
    branch_eq_endpoints hk hv₁.1 hv₁.2
  have hmem : rickerGrowthBranchMinus k v₂ ∈ Icc r₁ r₂ := by
    rw [← hset]
    exact ⟨hr₂_nn, hres₁_pos.le⟩
  have hne : r₁ ≠ rickerGrowthBranchMinus k v₂ := fun h ↦ by
    have := rickerEquilibriumResidual_rickerGrowthBranchMinus hk hv₁.1 hv₁.2
    rw [hm, h] at this
    linarith
  rw [hm]
  exact hmem.1.lt_of_ne hne

/-- Strict decrease of the upper Ricker branch `v ↦ rickerGrowthBranchPlus k v` on
`Icc 0 (rickerMaxVar k)` for `k > 0`. -/
theorem strictAntiOn_rickerGrowthBranchPlus_var {k : ℝ} (hk : 0 < k) :
    StrictAntiOn (rickerGrowthBranchPlus k) (Icc 0 (rickerMaxVar k)) := by
  intro v₁ hv₁ v₂ hv₂ hv₁₂
  have hres₂ := rickerEquilibriumResidual_rickerGrowthBranchPlus hk hv₂.1 hv₂.2
  have hr₂_nn : 0 ≤ rickerGrowthBranchPlus k v₂ :=
    (rickerGrowthBranchMinus_le_branchPlus hk hv₂.1 hv₂.2).trans' (by
      rcases eq_or_lt_of_le hv₂.1 with h0 | hpos
      · rw [← h0, rickerGrowthBranchMinus_eq_zero hk]
      · exact (rickerGrowthBranchMinus_pos hk hpos hv₂.2).le)
  have hres₁_pos : 0 < rickerEquilibriumResidual k v₁ (rickerGrowthBranchPlus k v₂) := by
    rw [← hres₂, rickerEquilibriumResidual_eq_sub_rpow hv₁.1,
      rickerEquilibriumResidual_eq_sub_rpow hv₂.1]
    have hlt_pow : (1 + v₁) ^ (1 / (k + 2)) < (1 + v₂) ^ (1 / (k + 2)) :=
      Real.rpow_lt_rpow (by linarith [hv₁.1]) (by linarith) (one_div_pos.mpr (by linarith))
    have hexp_pos : 0 < Real.exp (2 * rickerGrowthBranchPlus k v₂ / (k + 2)) := Real.exp_pos _
    nlinarith
  exact (rickerGrowthBranchMinus_lt_and_lt_branchPlus_of_pos_residual hk hv₁.1 hv₁.2
    hr₂_nn hres₁_pos).2

/-- **Two-branch characterization of stochastic Ricker equilibria**: under `X ~ Gamma(k, θ)`,
independent unit-mean perturbation `ε`, `X₁ =ᵐ R_r(X) * ε`, and stationary mean and variance,
1. `0 ≤ Var[ε; μ] ≤ rickerMaxVar k < 3`;
2. `r = rickerGrowthBranchMinus k Var[ε; μ]` or `r = rickerGrowthBranchPlus k Var[ε; μ]`;
3. `0 < Var[ε; μ] → 0 < r`;
4. `1 + r * θ = Real.exp (r / (k + 1))`. -/
theorem stochasticRicker_equilibrium_branches {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X X₁ ε : Ω → ℝ} {k θ r : ℝ} (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ rickerMap r (X ω) * ε ω)
    (hmean : ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) (hvar : Var[X₁; μ] = Var[X; μ]) :
    (0 ≤ Var[ε; μ] ∧ Var[ε; μ] ≤ rickerMaxVar k ∧ Var[ε; μ] < 3) ∧
    (r = rickerGrowthBranchMinus k Var[ε; μ] ∨
      r = rickerGrowthBranchPlus k Var[ε; μ]) ∧
    (0 < Var[ε; μ] → 0 < r) ∧
    1 + r * θ = Real.exp (r / (k + 1)) := by
  have hres := ricker_equilibrium_residual_eq_zero hk hθ hX hindep hε_mean hstep hmean hvar
  obtain ⟨-, hv0, hv_le, hr_pos⟩ :=
    ricker_equilibrium_bounds hk hθ hX hindep hε_mean hstep hmean hvar
  have hbranch := (rickerEquilibriumResidual_eq_zero_iff hk hv0 hv_le).mp hres
  have h1r := one_add_mul_eq_exp_of_ricker_equilibrium hk hθ hX hindep hε_mean hstep hmean
  exact ⟨⟨hv0, hv_le, hv_le.trans_lt (rickerMaxVar_lt_three hk)⟩, hbranch, hr_pos, h1r⟩

/-- **Full intended-domain realizability of the positive-variance Ricker branches**: for every
`k > 0`, `0 ≤ v ≤ rickerMaxVar k`, and any positive root `r > 0` among
`{rickerGrowthBranchMinus k v, rickerGrowthBranchPlus k v}` (in particular both branches for
`0 < v ≤ rickerMaxVar k`, and `rickerGrowthBranchPlus k 0` for `v = 0`), there exist `θ > 0` and
a probability measure on `ℝ × ℝ` realizing the stochastic Ricker equilibrium with `0 ≤ᵐ[μ] ε` and
`Var[ε; μ] = v`. -/
theorem exists_stochasticRicker_equilibrium_branches {k v r : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v)
    (hv_le : v ≤ rickerMaxVar k) (hr_pos : 0 < r)
    (hr : r = rickerGrowthBranchMinus k v ∨ r = rickerGrowthBranchPlus k v) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
      ∃ X X₁ ε : ℝ × ℝ → ℝ,
        Measure.map X μ = gammaScaleMeasure k θ ∧
        IndepFun X ε μ ∧
        (0 ≤ᵐ[μ] ε) ∧
        (∫ ω, ε ω ∂μ = 1) ∧
        Var[ε; μ] = v ∧
        X₁ = (fun ω ↦ rickerMap r (X ω) * ε ω) ∧
        (∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) ∧
        Var[X₁; μ] = Var[X; μ] := by
  have hres : rickerEquilibriumResidual k v r = 0 :=
    (rickerEquilibriumResidual_eq_zero_iff hk hv0 hv_le).mpr hr
  exact exists_stochasticRicker_equilibrium hk hv0 hr_pos hres

end RickerBranches

/-! ### Section 3: Small-`k` Transition to Chaos (`0 ≤ Var[ε] < 3`) -/

section SmallKChaosTransition

/-- **Divergence of the upper Ricker equilibrium branch as `k → 0⁺`**: for every `0 ≤ v < 3`,
`rickerGrowthBranchPlus k v → +∞` as `k → 0⁺`. -/
theorem tendsto_rickerGrowthBranchPlus_nhdsGT_zero {v : ℝ} (hv0 : 0 ≤ v) (hv3 : v < 3) :
    Tendsto (fun k ↦ rickerGrowthBranchPlus k v) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  have hv_sqrt : Real.sqrt (1 + v) < 2 := by
    rw [Real.sqrt_lt' zero_lt_two]
    linarith
  have hc_pos : 0 < 2 - Real.sqrt (1 + v) := sub_pos.mpr hv_sqrt
  let M' : ℝ := max M (max 0 (Real.log (2 / (2 - Real.sqrt (1 + v))) + 1))
  have hM'_ge : M ≤ M' := le_max_left _ _
  have hM'_nn : 0 ≤ M' := (le_max_left _ _).trans (le_max_right _ _)
  have hexp_M' : 1 < (2 - Real.sqrt (1 + v)) * Real.exp M' := by
    have hlog_lt : Real.log (2 / (2 - Real.sqrt (1 + v))) < M' :=
      lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_max_right _ _))
    have hexp_gt : 2 / (2 - Real.sqrt (1 + v)) < Real.exp M' := by
      calc
        2 / (2 - Real.sqrt (1 + v)) =
            Real.exp (Real.log (2 / (2 - Real.sqrt (1 + v)))) :=
          (Real.exp_log (div_pos zero_lt_two hc_pos)).symm
        _ < Real.exp M' := Real.exp_lt_exp.mpr hlog_lt
    have hmul := mul_lt_mul_of_pos_left hexp_gt hc_pos
    rw [mul_div_cancel₀ _ hc_pos.ne'] at hmul
    linarith
  have hcont : ContinuousAt (fun k ↦ rickerEquilibriumResidual k v M') 0 := by
    have hfun : (fun k ↦ rickerEquilibriumResidual k v M') = fun k ↦
        2 * Real.exp (M' / (k + 1)) - (1 + v) ^ (1 / (k + 2)) * Real.exp (2 * M' / (k + 2)) - 1 :=
      funext fun k ↦ rickerEquilibriumResidual_eq_sub_rpow hv0
    rw [hfun]
    have h1 : (0 : ℝ) + 1 ≠ 0 := by norm_num
    have h2 : (0 : ℝ) + 2 ≠ 0 := by norm_num
    have hv1 : 1 + v ≠ 0 := by linarith
    have hrpow : ContinuousAt (fun k : ℝ ↦ (1 + v) ^ (1 / (k + 2))) 0 :=
      continuousAt_const.rpow (continuousAt_const.div (continuousAt_id.add continuousAt_const) h2)
        (Or.inl hv1)
    have hexp1 : ContinuousAt (fun k : ℝ ↦ Real.exp (M' / (k + 1))) 0 :=
      Real.continuous_exp.continuousAt.comp
        (continuousAt_const.div (continuousAt_id.add continuousAt_const) h1)
    have hexp2 : ContinuousAt (fun k : ℝ ↦ Real.exp (2 * M' / (k + 2))) 0 :=
      Real.continuous_exp.continuousAt.comp
        (continuousAt_const.div (continuousAt_id.add continuousAt_const) h2)
    exact ((continuousAt_const.mul hexp1).sub (hrpow.mul hexp2)).sub continuousAt_const
  have hval0 : rickerEquilibriumResidual 0 v M' =
      (2 - Real.sqrt (1 + v)) * Real.exp M' - 1 := by
    rw [rickerEquilibriumResidual_eq_sub_rpow hv0]
    have hpow : (1 + v) ^ (1 / ((0 : ℝ) + 2)) = Real.sqrt (1 + v) := by
      rw [zero_add, Real.sqrt_eq_rpow]
    rw [zero_add, zero_add, div_one, show 2 * M' / 2 = M' by ring]
    rw [show (1 + v) ^ (1 / (2 : ℝ)) = Real.sqrt (1 + v) by rw [Real.sqrt_eq_rpow]]
    ring
  have hlim : Tendsto (fun k ↦ rickerEquilibriumResidual k v M') (𝓝[>] 0)
      (𝓝 ((2 - Real.sqrt (1 + v)) * Real.exp M' - 1)) := by
    rw [← hval0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hpos_lim : 0 < (2 - Real.sqrt (1 + v)) * Real.exp M' - 1 := sub_pos.mpr hexp_M'
  filter_upwards [self_mem_nhdsWithin, eventually_lt_rickerMaxVar_nhdsGT_zero hv3,
    hlim.eventually (Ioi_mem_nhds hpos_lim)] with k hk hv_lt hres_pos
  have hlt := (rickerGrowthBranchMinus_lt_and_lt_branchPlus_of_pos_residual hk hv0 hv_lt.le
    hM'_nn hres_pos).2
  exact hM'_ge.trans hlt.le

/-- **Small-`k` transition to Li--Yorke chaos and positive topological entropy for any
perturbation variance `0 ≤ v < 3`**: for every `0 ≤ v < 3`, there exists `k₀ > 0` such that for
all `0 < k < k₀`, the upper branch `r = rickerGrowthBranchPlus k v` is realized as a genuine
stochastic Ricker equilibrium on `ℝ × ℝ` with `Var[ε; μ] = v`, `0 ≤ᵐ[μ] ε`, `7 / 2 ≤ r`,
Lyapunov instability of `x* = 1`, cover entropy `≥ (log 2) / 3`, and Li--Yorke chaos on
`[0, R_r(1 / r)]`. -/
theorem stochasticRicker_chaos_transition_of_var_lt_three {v : ℝ} (hv0 : 0 ≤ v) (hv3 : v < 3) :
    ∃ k₀ > 0, ∀ k ∈ Ioo (0 : ℝ) k₀,
      v < rickerMaxVar k ∧
      7 / 2 ≤ rickerGrowthBranchPlus k v ∧
      ¬ Dynamics.IsDiscreteLyapunovStable (rickerMap (rickerGrowthBranchPlus k v)) 1 ∧
      ((Real.log 2 / 3 : ℝ) : EReal) ≤
        Dynamics.coverEntropy (rickerMap (rickerGrowthBranchPlus k v))
          (Icc 0 (rickerMap (rickerGrowthBranchPlus k v)
            (1 / rickerGrowthBranchPlus k v))) ∧
      Dynamics.IsLiYorkeChaoticOn (rickerMap (rickerGrowthBranchPlus k v))
        (Icc 0 (rickerMap (rickerGrowthBranchPlus k v)
          (1 / rickerGrowthBranchPlus k v))) ∧
      (∃ θ : ℝ, 0 < θ ∧ ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
        ∃ X X₁ ε : ℝ × ℝ → ℝ,
          Measure.map X μ = gammaScaleMeasure k θ ∧
          IndepFun X ε μ ∧ (0 ≤ᵐ[μ] ε) ∧ (∫ ω, ε ω ∂μ = 1) ∧ Var[ε; μ] = v ∧
          X₁ = (fun ω ↦ rickerMap (rickerGrowthBranchPlus k v) (X ω) * ε ω) ∧
          (∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) ∧ Var[X₁; μ] = Var[X; μ]) := by
  have hev : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      v < rickerMaxVar k ∧ 7 / 2 ≤ rickerGrowthBranchPlus k v :=
    (eventually_lt_rickerMaxVar_nhdsGT_zero hv3).and
      ((tendsto_rickerGrowthBranchPlus_nhdsGT_zero hv0 hv3).eventually
        (eventually_ge_atTop (7 / 2)))
  have hev_nhds := eventually_nhdsWithin_iff.mp hev
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hev_nhds
  refine ⟨δ, hδ_pos, fun k hk ↦ ?_⟩
  obtain ⟨hv_lt, hr_ge⟩ :=
    hδ_prop (by rw [Real.dist_eq, sub_zero, abs_of_pos hk.1]; exact hk.2) hk.1
  have hinst := not_isDiscreteLyapunovStable_rickerMap
    (by linarith : 2 < rickerGrowthBranchPlus k v)
  obtain ⟨hent, hchaos⟩ := isLiYorkeChaoticOn_rickerMap hr_ge
  have hex := exists_stochasticRicker_equilibrium_branches hk.1 hv0 hv_lt.le
    (by linarith : 0 < rickerGrowthBranchPlus k v) (Or.inr rfl)
  exact ⟨hv_lt, hr_ge, hinst, hent, hchaos, hex⟩

/-- **Coexistence of a stable lower equilibrium branch and a chaotic upper equilibrium branch for
small `k` when `0 < v ≤ 1`**: there exists `k₀ > 0` such that for all `0 < k < k₀`,
1. the lower branch satisfies `0 < rickerGrowthBranchMinus k v < 2`, so `x* = 1` is locally
   asymptotically stable under `rickerMap (rickerGrowthBranchMinus k v)`;
2. the upper branch satisfies `7 / 2 ≤ rickerGrowthBranchPlus k v`, so
   `rickerMap (rickerGrowthBranchPlus k v)` is Li--Yorke chaotic on `[0, R_r(1 / r)]`;
3. both branches are realized as genuine stochastic Ricker equilibria on `ℝ × ℝ` with `Var[ε] = v`.
-/
theorem stochasticRicker_bistable_chaos_of_var_le_one {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    ∃ k₀ > 0, ∀ k ∈ Ioo (0 : ℝ) k₀,
      v < rickerMaxVar k ∧
      0 < rickerGrowthBranchMinus k v ∧ rickerGrowthBranchMinus k v < 2 ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (rickerMap (rickerGrowthBranchMinus k v)) 1 ∧
      7 / 2 ≤ rickerGrowthBranchPlus k v ∧
      Dynamics.IsLiYorkeChaoticOn (rickerMap (rickerGrowthBranchPlus k v))
        (Icc 0 (rickerMap (rickerGrowthBranchPlus k v)
          (1 / rickerGrowthBranchPlus k v))) ∧
      (∃ θ : ℝ, 0 < θ ∧ ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
        ∃ X X₁ ε : ℝ × ℝ → ℝ,
          Measure.map X μ = gammaScaleMeasure k θ ∧
          IndepFun X ε μ ∧ (0 ≤ᵐ[μ] ε) ∧ (∫ ω, ε ω ∂μ = 1) ∧ Var[ε; μ] = v ∧
          X₁ = (fun ω ↦ rickerMap (rickerGrowthBranchMinus k v) (X ω) * ε ω) ∧
          (∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) ∧ Var[X₁; μ] = Var[X; μ]) ∧
      (∃ θ : ℝ, 0 < θ ∧ ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
        ∃ X X₁ ε : ℝ × ℝ → ℝ,
          Measure.map X μ = gammaScaleMeasure k θ ∧
          IndepFun X ε μ ∧ (0 ≤ᵐ[μ] ε) ∧ (∫ ω, ε ω ∂μ = 1) ∧ Var[ε; μ] = v ∧
          X₁ = (fun ω ↦ rickerMap (rickerGrowthBranchPlus k v) (X ω) * ε ω) ∧
          (∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) ∧ Var[X₁; μ] = Var[X; μ]) := by
  have hv3 : v < 3 := by linarith
  have hcont : ContinuousAt (fun k ↦ rickerEquilibriumResidual k v 2) 0 := by
    have hfun : (fun k ↦ rickerEquilibriumResidual k v 2) = fun k ↦
        2 * Real.exp (2 / (k + 1)) - (1 + v) ^ (1 / (k + 2)) * Real.exp (4 / (k + 2)) - 1 :=
      funext fun k ↦ by rw [rickerEquilibriumResidual_eq_sub_rpow hv0.le]; ring_nf
    rw [hfun]
    have h1 : (0 : ℝ) + 1 ≠ 0 := by norm_num
    have h2 : (0 : ℝ) + 2 ≠ 0 := by norm_num
    have hv_ne : 1 + v ≠ 0 := by linarith
    have hrpow : ContinuousAt (fun k : ℝ ↦ (1 + v) ^ (1 / (k + 2))) 0 :=
      continuousAt_const.rpow (continuousAt_const.div (continuousAt_id.add continuousAt_const) h2)
        (Or.inl hv_ne)
    have hexp1 : ContinuousAt (fun k : ℝ ↦ Real.exp (2 / (k + 1))) 0 :=
      Real.continuous_exp.continuousAt.comp
        (continuousAt_const.div (continuousAt_id.add continuousAt_const) h1)
    have hexp2 : ContinuousAt (fun k : ℝ ↦ Real.exp (4 / (k + 2))) 0 :=
      Real.continuous_exp.continuousAt.comp
        (continuousAt_const.div (continuousAt_id.add continuousAt_const) h2)
    exact ((continuousAt_const.mul hexp1).sub (hrpow.mul hexp2)).sub continuousAt_const
  have hval0 : rickerEquilibriumResidual 0 v 2 = (2 - Real.sqrt (1 + v)) * Real.exp 2 - 1 := by
    rw [rickerEquilibriumResidual_eq_sub_rpow hv0.le]
    rw [zero_add, zero_add, div_one, show (2 : ℝ) * 2 / 2 = 2 by norm_num]
    rw [show (1 + v) ^ (1 / (2 : ℝ)) = Real.sqrt (1 + v) by rw [Real.sqrt_eq_rpow]]
    ring
  have hval_pos : 0 < (2 - Real.sqrt (1 + v)) * Real.exp 2 - 1 := by
    have hsqrt_le : Real.sqrt (1 + v) < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    have hexp2 : 4 < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    nlinarith
  have hlim : Tendsto (fun k ↦ rickerEquilibriumResidual k v 2) (𝓝[>] 0)
      (𝓝 ((2 - Real.sqrt (1 + v)) * Real.exp 2 - 1)) := by
    rw [← hval0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      (v < rickerMaxVar k ∧ 7 / 2 ≤ rickerGrowthBranchPlus k v) ∧
        0 < rickerEquilibriumResidual k v 2 :=
    ((eventually_lt_rickerMaxVar_nhdsGT_zero hv3).and
      ((tendsto_rickerGrowthBranchPlus_nhdsGT_zero hv0.le hv3).eventually
        (eventually_ge_atTop (7 / 2)))).and (hlim.eventually (Ioi_mem_nhds hval_pos))
  obtain ⟨k₀, hk₀, hk₀_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  refine ⟨k₀, hk₀, fun k hk ↦ ?_⟩
  obtain ⟨⟨hv_lt, hrp_ge⟩, hres2_pos⟩ :=
    hk₀_prop (by rw [Real.dist_eq, sub_zero, abs_of_pos hk.1]; exact hk.2) hk.1
  have hrm_pos := rickerGrowthBranchMinus_pos hk.1 hv0 hv_lt.le
  have hrm_lt := (rickerGrowthBranchMinus_lt_and_lt_branchPlus_of_pos_residual hk.1 hv0.le
    hv_lt.le zero_le_two hres2_pos).1
  have hstab := isDiscreteLocallyAsymptoticallyStable_rickerMap hrm_pos hrm_lt
  have hchaos := (isLiYorkeChaoticOn_rickerMap hrp_ge).2
  have hex_minus := exists_stochasticRicker_equilibrium_branches hk.1 hv0.le hv_lt.le hrm_pos
    (Or.inl rfl)
  have hex_plus := exists_stochasticRicker_equilibrium_branches hk.1 hv0.le hv_lt.le
    (by linarith : 0 < rickerGrowthBranchPlus k v) (Or.inr rfl)
  exact ⟨hv_lt, hrm_pos, hrm_lt, hstab, hrp_ge, hchaos, hex_minus, hex_plus⟩

end SmallKChaosTransition

/-! ### Section 4: Large-`k` Confinement `(0, 5 / 2)` and Lower-Branch Analysis -/

section LargeKAndLowerBranch

/-- At `k = 4`, the positive zero-variance Ricker root lies strictly below `5 / 2`. -/
theorem rickerZeroVarRoot_four_lt_five_halves :
    rickerZeroVarRoot 4 < 5 / 2 := by
  rw [rickerZeroVarRoot_lt_iff (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 5 / 2),
    rickerEquilibriumResidual_zero_var_eq]
  let z : ℝ := Real.exp (1 / 6)
  have hz_gt : 59 / 50 < z := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
    norm_num [Nat.factorial] at hsum
    dsimp only [z]
    linarith
  have hz1 : 1 < z := by linarith
  have hexp3 : Real.exp ((5 / 2 : ℝ) / (4 + 1)) = z ^ 3 := by
    dsimp only [z]
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have hexp5 : Real.exp (2 * (5 / 2 : ℝ) / (4 + 2)) = z ^ 5 := by
    dsimp only [z]
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [hexp3, hexp5]
  have hfac : 2 * z ^ 3 - z ^ 5 - 1 = -((z - 1) * ((z ^ 2 + z) * (z ^ 2 - 1) - 1)) := by ring
  have hsq_gt : (59 / 50 : ℝ) ^ 2 < z ^ 2 := by nlinarith
  have hpoly_pos : 0 < (z ^ 2 + z) * (z ^ 2 - 1) - 1 := by
    have h1 : (59 / 50 : ℝ) ^ 2 + 59 / 50 < z ^ 2 + z := by linarith
    have h2 : (59 / 50 : ℝ) ^ 2 - 1 < z ^ 2 - 1 := by linarith
    have hmul : ((59 / 50 : ℝ) ^ 2 + 59 / 50) * ((59 / 50 : ℝ) ^ 2 - 1) <
        (z ^ 2 + z) * (z ^ 2 - 1) :=
      mul_lt_mul'' h1 h2 (by norm_num) (by norm_num)
    norm_num at hmul
    linarith
  rw [hfac]
  exact neg_lt_zero.mpr (mul_pos (sub_pos.mpr hz1) hpoly_pos)

/-- For every `k ≥ 4` (including `k = 100`), `rickerZeroVarRoot k < 5 / 2`. -/
theorem rickerZeroVarRoot_lt_five_halves_of_four_le {k : ℝ} (hk : 4 ≤ k) :
    rickerZeroVarRoot k < 5 / 2 :=
  (strictAntiOn_rickerZeroVarRoot.antitoneOn (by norm_num : (4 : ℝ) ∈ Ioi 0)
    (show (0 : ℝ) < k by linarith) hk).trans_lt rickerZeroVarRoot_four_lt_five_halves

/-- **Large-`k` confinement to `(0, 5 / 2)`**: for every `k ≥ 4` (including `k = 100`), any
stochastic Ricker equilibrium growth rate satisfies `0 ≤ r < 5 / 2` (and `0 < r < 5 / 2` whenever
`0 < Var[ε; μ]`). -/
theorem ricker_equilibrium_lt_five_halves_of_four_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X X₁ ε : Ω → ℝ} {k θ r : ℝ} (hk : 4 ≤ k)
    (hθ : 0 < θ) (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ rickerMap r (X ω) * ε ω)
    (hmean : ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) (hvar : Var[X₁; μ] = Var[X; μ]) :
    0 ≤ r ∧ r < 5 / 2 ∧ (0 < Var[ε; μ] → 0 < r) := by
  have hk0 : 0 < k := by linarith
  obtain ⟨⟨hv0, hv_le, -⟩, hbranch, hr_pos, -⟩ :=
    stochasticRicker_equilibrium_branches hk0 hθ hX hindep hε_mean hstep hmean hvar
  have hle_root : r ≤ rickerZeroVarRoot k := by
    rcases hbranch with rfl | rfl
    · exact (rickerGrowthBranchMinus_le_branchPlus hk0 hv0 hv_le).trans
        (rickerGrowthBranchPlus_le_rickerZeroVarRoot hk0 hv0 hv_le)
    · exact rickerGrowthBranchPlus_le_rickerZeroVarRoot hk0 hv0 hv_le
  have hr_nn : 0 ≤ r := by
    rcases hbranch with rfl | rfl
    · rcases eq_or_lt_of_le hv0 with h0 | hpos
      · rw [← h0, rickerGrowthBranchMinus_eq_zero hk0]
      · exact (rickerGrowthBranchMinus_pos hk0 hpos hv_le).le
    · exact (rickerGrowthBranchMinus_le_branchPlus hk0 hv0 hv_le).trans' (by
        rcases eq_or_lt_of_le hv0 with h0 | hpos
        · rw [← h0, rickerGrowthBranchMinus_eq_zero hk0]
        · exact (rickerGrowthBranchMinus_pos hk0 hpos hv_le).le)
  exact ⟨hr_nn, hle_root.trans_lt (rickerZeroVarRoot_lt_five_halves_of_four_le hk), hr_pos⟩

/-- For `k ≥ 4` (including `k = 100`) and `0 < v ≤ rickerMaxVar k`, both positive-variance Ricker
equilibrium branches belong to `(0, 5 / 2)`. -/
theorem ricker_equilibrium_branches_mem_Ioo_five_halves_of_four_le {k v : ℝ} (hk : 4 ≤ k)
    (hv0 : 0 < v) (hv_le : v ≤ rickerMaxVar k) :
    rickerGrowthBranchMinus k v ∈ Ioo (0 : ℝ) (5 / 2) ∧
      rickerGrowthBranchPlus k v ∈ Ioo (0 : ℝ) (5 / 2) := by
  have hk0 : 0 < k := by linarith
  have hm_pos := rickerGrowthBranchMinus_pos hk0 hv0 hv_le
  have hm_le_p := rickerGrowthBranchMinus_le_branchPlus hk0 hv0.le hv_le
  have hp_lt_root := rickerGrowthBranchPlus_lt_rickerZeroVarRoot hk0 hv0 hv_le
  have hroot_lt := rickerZeroVarRoot_lt_five_halves_of_four_le hk
  exact ⟨⟨hm_pos, hm_le_p.trans_lt (hp_lt_root.trans hroot_lt)⟩,
    ⟨hm_pos.trans_le hm_le_p, hp_lt_root.trans hroot_lt⟩⟩

/-- Closed form for the peak growth rate at maximum feasible perturbation variance:
`rickerPeakGrowthRate k (rickerMaxVar k) = (k + 1) * Real.log (1 + 1 / k)` for `k > 0`. -/
theorem rickerPeakGrowthRate_at_maxVar_eq {k : ℝ} (hk : 0 < k) :
    rickerPeakGrowthRate k (rickerMaxVar k) = (k + 1) * Real.log (1 + 1 / k) := by
  have hk1 : 0 < k + 1 := by linarith
  have hk2 : 0 < k + 2 := by linarith
  have hm_pos : 0 < 1 + rickerMaxVar k := by linarith [rickerMaxVar_pos hk]
  have hrpow : (1 + rickerMaxVar k) ^ (1 / (k + 2)) =
      (k / (k + 1)) ^ (k / (k + 2)) * ((k + 2) / (k + 1)) := by
    rw [rickerMaxVar_def, add_sub_cancel, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hk2.ne', Real.rpow_one, mul_one_div]
  have harg : (k + 2) / ((1 + rickerMaxVar k) ^ (1 / (k + 2)) * (k + 1)) =
      ((k + 1) / k) ^ (k / (k + 2)) := by
    rw [hrpow]
    have hpow_ne : (k / (k + 1)) ^ (k / (k + 2)) ≠ 0 :=
      (Real.rpow_pos_of_pos (div_pos hk hk1) _).ne'
    have hinv : ((k / (k + 1)) ^ (k / (k + 2)))⁻¹ = ((k + 1) / k) ^ (k / (k + 2)) := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    calc
      (k + 2) / ((k / (k + 1)) ^ (k / (k + 2)) * ((k + 2) / (k + 1)) * (k + 1))
          = ((k / (k + 1)) ^ (k / (k + 2)))⁻¹ := by field_simp [hk1.ne', hk2.ne', hpow_ne]
      _ = ((k + 1) / k) ^ (k / (k + 2)) := hinv
  rw [rickerPeakGrowthRate_def, harg, Real.log_rpow (div_pos hk1 hk),
    show 1 + 1 / k = (k + 1) / k by field_simp [hk.ne']]
  field_simp [hk.ne', hk2.ne']

/-- Sharp global upper bound on the lower Ricker branch for `k > 0` and `0 ≤ v ≤ rickerMaxVar k`:
`rickerGrowthBranchMinus k v ≤ (k + 1) * Real.log (1 + 1 / k)`. -/
theorem rickerGrowthBranchMinus_le_peak_maxVar {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v)
    (hv_le : v ≤ rickerMaxVar k) :
    rickerGrowthBranchMinus k v ≤ (k + 1) * Real.log (1 + 1 / k) := by
  have hm_mono :=
    (strictMonoOn_rickerGrowthBranchMinus_var hk).monotoneOn
      ⟨hv0, hv_le⟩ ⟨(rickerMaxVar_pos hk).le, le_rfl⟩ hv_le
  have hpeak := (rickerGrowthBranchMinus_le_peak_le_branchPlus hk (rickerMaxVar_pos hk).le le_rfl).1
  rw [rickerPeakGrowthRate_at_maxVar_eq hk] at hpeak
  exact hm_mono.trans hpeak

/-- **Upper bound `r_- < 2` for all `k ≥ 1`**: whenever `1 ≤ k` and `0 ≤ v ≤ rickerMaxVar k`,
the lower equilibrium branch satisfies `rickerGrowthBranchMinus k v < 2`. -/
theorem rickerGrowthBranchMinus_lt_two_of_one_le {k v : ℝ} (hk : 1 ≤ k) (hv0 : 0 ≤ v)
    (hv_le : v ≤ rickerMaxVar k) :
    rickerGrowthBranchMinus k v < 2 := by
  have hk0 : 0 < k := by linarith
  have hlog : Real.log (1 + 1 / k) < 1 / k := by
    have hne : (1 + 1 / k : ℝ) ≠ 1 := by
      have : 0 < 1 / k := one_div_pos.mpr hk0
      linarith
    have hlt := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + 1 / k) hne
    linarith
  have hmul : (k + 1) * Real.log (1 + 1 / k) < (k + 1) * (1 / k) :=
    mul_lt_mul_of_pos_left hlog (by linarith)
  have hle2 : (k + 1) * (1 / k) ≤ 2 := by
    rw [show (k + 1) * (1 / k) = 1 + 1 / k by field_simp [hk0.ne']]
    have hdiv : 1 / k ≤ 1 := (div_le_one hk0).mpr hk
    linarith
  exact (rickerGrowthBranchMinus_le_peak_maxVar hk0 hv0 hv_le).trans_lt (hmul.trans_le hle2)

/-- **Local asymptotic stability on the lower Ricker branch for `k ≥ 1`**: whenever `1 ≤ k` and
`0 < v ≤ rickerMaxVar k`, the carrying-capacity fixed point `x* = 1` of
`rickerMap (rickerGrowthBranchMinus k v)` is locally asymptotically stable. -/
theorem isDiscreteLocallyAsymptoticallyStable_rickerMap_branchMinus_of_one_le {k v : ℝ}
    (hk : 1 ≤ k) (hv0 : 0 < v) (hv_le : v ≤ rickerMaxVar k) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (rickerMap (rickerGrowthBranchMinus k v)) 1 :=
  isDiscreteLocallyAsymptoticallyStable_rickerMap
    (rickerGrowthBranchMinus_pos (by linarith) hv0 hv_le)
    (rickerGrowthBranchMinus_lt_two_of_one_le hk hv0.le hv_le)

private lemma rpow_seven_halves_lt_at_one_hundredth :
    (7 / 2 : ℝ) ^ ((1 / 100 : ℝ) + 2)⁻¹ < 19 / 10 := by
  have hinv_le : (1 / 100 + 2 : ℝ)⁻¹ < 1 / 2 := by norm_num
  have h1 : (7 / 2 : ℝ) ^ ((1 / 100 : ℝ) + 2)⁻¹ < (7 / 2 : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hinv_le
  have h2 : (7 / 2 : ℝ) ^ (1 / 2 : ℝ) < 19 / 10 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]
    norm_num
  exact h1.trans h2

private lemma rpow_seven_halves_gt_at_one_hundredth :
    561 / 302 < (7 / 2 : ℝ) ^ ((1 / 100 : ℝ) + 2)⁻¹ := by
  have hsqrt : (187 / 100 : ℝ) < Real.sqrt (7 / 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hbern : (7 / 2 : ℝ) < (151 / 150 : ℝ) ^ 402 := by
    have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 150) 402
    have h1 : (7 / 2 : ℝ) < 1 + (402 : ℕ) * (1 / 150 : ℝ) := by norm_num
    have h2 : (1 : ℝ) + 1 / 150 = 151 / 150 := by norm_num
    rw [h2] at hb
    exact h1.trans_le hb
  have h402 : (7 / 2 : ℝ) ^ (1 / 402 : ℝ) < 151 / 150 := by
    have hrpow := Real.rpow_lt_rpow (by positivity) hbern (by norm_num : (0 : ℝ) < 1 / 402)
    rw [← Real.rpow_natCast (151 / 150 : ℝ) 402, ← Real.rpow_mul (by norm_num)] at hrpow
    simpa [show ((402 : ℕ) : ℝ) * (1 / 402 : ℝ) = 1 by norm_num] using hrpow
  have hsplit : (7 / 2 : ℝ) ^ ((1 / 100 : ℝ) + 2)⁻¹ =
      Real.sqrt (7 / 2) / (7 / 2 : ℝ) ^ (1 / 402 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub (by norm_num)]
    congr 1
    norm_num
  rw [hsplit]
  have h1 : (561 / 302 : ℝ) = (187 / 100) / (151 / 150) := by norm_num
  rw [h1, div_lt_div_iff₀ (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)]
  calc
    (187 / 100 : ℝ) * (7 / 2 : ℝ) ^ (1 / 402 : ℝ)
        < Real.sqrt (7 / 2) * (7 / 2 : ℝ) ^ (1 / 402 : ℝ) :=
      mul_lt_mul_of_pos_right hsqrt (Real.rpow_pos_of_pos (by norm_num) _)
    _ < Real.sqrt (7 / 2) * (151 / 150 : ℝ) :=
      mul_lt_mul_of_pos_left h402 (Real.sqrt_pos.mpr (by norm_num))

/-- At `k = 1 / 100`, the maximum feasible variance satisfies `5 / 2 < rickerMaxVar (1 / 100)`. -/
theorem five_halves_lt_rickerMaxVar_one_hundredth :
    5 / 2 < rickerMaxVar (1 / 100) := by
  rw [← zero_lt_rickerEquilibriumResidual_peak_iff (by norm_num) (by norm_num)]
  refine lt_of_lt_of_le ?_
    (rickerEquilibriumResidual_le_peak (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num) 5)
  rw [rickerEquilibriumResidual_eq_sub_rpow (by norm_num : (0 : ℝ) ≤ 5 / 2)]
  have hpow : ((1 : ℝ) + 5 / 2) ^ (1 / (1 / 100 + 2 : ℝ)) < 19 / 10 := by
    simpa only [show (1 : ℝ) + 5 / 2 = 7 / 2 by norm_num, one_div] using
      rpow_seven_halves_lt_at_one_hundredth
  have hexp_diff : Real.exp (-(500 / 20301 : ℝ)) ≥ 19801 / 20301 := by
    linarith [Real.add_one_le_exp (-(500 / 20301 : ℝ))]
  have hexp_eq : Real.exp ((5 : ℝ) / (1 / 100 + 1)) =
      Real.exp (2 * (5 : ℝ) / (1 / 100 + 2)) * Real.exp (-(500 / 20301 : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  have hexp_big : 53 < Real.exp (2 * (5 : ℝ) / (1 / 100 + 2)) := by
    have h4 : (53 : ℝ) < Real.exp 4 := by
      have he1 : (271 / 100 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hexp4 : Real.exp 4 = Real.exp 1 ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hexp4]
      have hsq : (73441 / 10000 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
      nlinarith
    have hlt : (4 : ℝ) < 2 * 5 / (1 / 100 + 2) := by norm_num
    exact h4.trans (Real.exp_lt_exp.mpr hlt)
  rw [hexp_eq]
  have hmain : 19 / 10 * Real.exp (2 * 5 / (1 / 100 + 2)) + 1 <
      2 * (Real.exp (2 * 5 / (1 / 100 + 2)) * Real.exp (-(500 / 20301 : ℝ))) := by
    nlinarith [Real.exp_pos (2 * (5 : ℝ) / (1 / 100 + 2))]
  have hmul : (1 + (5 / 2 : ℝ)) ^ (1 / (1 / 100 + 2 : ℝ)) * Real.exp (2 * 5 / (1 / 100 + 2)) <
      19 / 10 * Real.exp (2 * 5 / (1 / 100 + 2)) :=
    mul_lt_mul_of_pos_right hpow (Real.exp_pos _)
  linarith

/-- At `k = 1 / 100` and `v = 5 / 2`, `2 < rickerPeakGrowthRate (1 / 100) (5 / 2)`. -/
theorem two_lt_rickerPeakGrowthRate_one_hundredth :
    2 < rickerPeakGrowthRate (1 / 100) (5 / 2) := by
  rw [rickerPeakGrowthRate_def]
  have hpow := rpow_seven_halves_lt_at_one_hundredth
  have hden_pos : 0 < (1 + (5 / 2 : ℝ)) ^ (1 / (1 / 100 + 2 : ℝ)) * (1 / 100 + 1) := by positivity
  have harg_gt : 26 / 25 < (1 / 100 + 2) / ((1 + (5 / 2 : ℝ)) ^ (1 / (1 / 100 + 2 : ℝ)) *
      (1 / 100 + 1)) := by
    have hden_lt : (1 + (5 / 2 : ℝ)) ^ (1 / (1 / 100 + 2 : ℝ)) * (1 / 100 + 1) <
        19 / 10 * (101 / 100) := by
      have : (1 : ℝ) + 5 / 2 = 7 / 2 := by norm_num
      rw [this, one_div]
      nlinarith
    have hcmp : (26 / 25 : ℝ) < (1 / 100 + 2) / (19 / 10 * (101 / 100)) := by norm_num
    exact hcmp.trans (div_lt_div_of_pos_left (by norm_num) hden_pos hden_lt)
  have hlog : 1 / 26 < Real.log ((1 / 100 + 2) / ((1 + (5 / 2 : ℝ)) ^ (1 / (1 / 100 + 2 : ℝ)) *
      (1 / 100 + 1))) := by
    have hlog1 : (1 / 26 : ℝ) ≤ Real.log (26 / 25) := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 26 / 25)
      linarith
    exact hlog1.trans_lt (Real.log_lt_log (by norm_num) harg_gt)
  nlinarith

/-- At `k = 1 / 100`, `v = 5 / 2`, and `r = 2`, the Ricker equilibrium residual is negative:
`rickerEquilibriumResidual (1 / 100) (5 / 2) 2 < 0`. -/
theorem rickerEquilibriumResidual_one_hundredth_neg_at_two :
    rickerEquilibriumResidual (1 / 100) (5 / 2) 2 < 0 := by
  rw [rickerEquilibriumResidual_eq_sub_rpow (by norm_num : (0 : ℝ) ≤ 5 / 2)]
  have hpow : 561 / 302 < (1 + (5 / 2 : ℝ)) ^ (1 / (1 / 100 + 2 : ℝ)) := by
    simpa only [show (1 : ℝ) + 5 / 2 = 7 / 2 by norm_num, one_div] using
      rpow_seven_halves_gt_at_one_hundredth
  have he_lo : (2718281 / 1000000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2718282 / 1000000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; congr 1; norm_num
  have he2_lo : (7389051 / 1000000 : ℝ) < Real.exp 2 := by
    rw [he2_eq]; nlinarith [Real.exp_pos (1 : ℝ)]
  have he2_hi : Real.exp 2 < (7389058 / 1000000 : ℝ) := by
    rw [he2_eq]; nlinarith [Real.exp_pos (1 : ℝ)]
  have hexp_lo : 199 / 201 * Real.exp 2 ≤ Real.exp (2 * 2 / (1 / 100 + 2)) := by
    have hsplit : Real.exp (2 * (2 : ℝ) / (1 / 100 + 2)) =
        Real.exp 2 * Real.exp (-(2 / 201 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [hsplit]
    have h1 := Real.add_one_le_exp (-(2 / 201 : ℝ))
    nlinarith [Real.exp_pos (2 : ℝ)]
  have hexp_hi : Real.exp ((2 : ℝ) / (1 / 100 + 1)) ≤ 101 / 103 * Real.exp 2 := by
    have hsplit : Real.exp ((2 : ℝ) / (1 / 100 + 1)) = Real.exp 2 / Real.exp (2 / 101 : ℝ) := by
      rw [← Real.exp_sub]; congr 1; norm_num
    have hden : (103 / 101 : ℝ) ≤ Real.exp (2 / 101 : ℝ) := by
      linarith [Real.add_one_le_exp (2 / 101 : ℝ)]
    rw [hsplit, div_le_iff₀ (Real.exp_pos _)]
    have hmul : (101 / 103 : ℝ) * Real.exp 2 * (103 / 101) ≤
        101 / 103 * Real.exp 2 * Real.exp (2 / 101 : ℝ) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    linarith
  have h1 : 2 * Real.exp ((2 : ℝ) / (1 / 100 + 1)) < 145 / 10 := by nlinarith
  have h2 : 1351 / 100 < (1 + (5 / 2 : ℝ)) ^ (1 / (1 / 100 + 2 : ℝ)) *
      Real.exp (2 * 2 / (1 / 100 + 2)) := by
    have ha : (561 / 302 : ℝ) * (199 / 201 * (7389051 / 1000000)) <
        (1 + (5 / 2 : ℝ)) ^ (1 / (1 / 100 + 2 : ℝ)) * Real.exp (2 * 2 / (1 / 100 + 2)) :=
      mul_lt_mul'' hpow (by linarith) (by positivity) (by positivity)
    linarith
  linarith

/-- **Counterexample showing the lower branch can exceed `2` for small `k`**: at `k = 1 / 100` and
`v = 5 / 2 < rickerMaxVar (1 / 100)`, `2 < rickerGrowthBranchMinus (1 / 100) (5 / 2)`. -/
theorem two_lt_rickerGrowthBranchMinus_at_one_hundredth :
    2 < rickerGrowthBranchMinus (1 / 100) (5 / 2) := by
  have hk : (0 : ℝ) < 1 / 100 := by norm_num
  have hv0 : (0 : ℝ) ≤ 5 / 2 := by norm_num
  have hv_le := five_halves_lt_rickerMaxVar_one_hundredth.le
  have hm_le := (rickerGrowthBranchMinus_le_peak_le_branchPlus hk hv0 hv_le).1
  have hres_m := rickerEquilibriumResidual_rickerGrowthBranchMinus hk hv0 hv_le
  have hres_2 := rickerEquilibriumResidual_one_hundredth_neg_at_two
  have hpeak := two_lt_rickerPeakGrowthRate_one_hundredth
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hres_m; linarith
  · have := strictMonoOn_rickerEquilibriumResidual_Iic hk hv0 hm_le hpeak.le hlt
    linarith

/-- **Full stochastic Ricker equilibrium counterexample to `r_- < 2`**: at `k = 1 / 100` and
`v = 5 / 2`, there exist `θ > 0`, a probability measure `μ` on `ℝ × ℝ`, `X ~ Gamma(1 / 100, θ)`,
and an independent nonnegative perturbation `ε` with `∫ ε = 1`, `Var[ε; μ] = 5 / 2`, and
stationary mean and variance under `X₁ = R_{r_-}(X) * ε` on the lower branch
`r = rickerGrowthBranchMinus (1 / 100) (5 / 2)`, where `2 < r` and `x* = 1` is not discrete-time
Lyapunov stable. -/
theorem exists_stochasticRicker_lowerBranch_gt_two :
    ∃ (k θ r : ℝ) (μ : Measure (ℝ × ℝ)), IsProbabilityMeasure μ ∧
      0 < k ∧ 0 < θ ∧
      ∃ X X₁ ε : ℝ × ℝ → ℝ,
        Measure.map X μ = gammaScaleMeasure k θ ∧
        IndepFun X ε μ ∧
        (0 ≤ᵐ[μ] ε) ∧
        (∫ ω, ε ω ∂μ = 1) ∧
        0 < Var[ε; μ] ∧
        X₁ = (fun ω ↦ rickerMap r (X ω) * ε ω) ∧
        (∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) ∧
        Var[X₁; μ] = Var[X; μ] ∧
        r = rickerGrowthBranchMinus k Var[ε; μ] ∧
        2 < r ∧
        ¬ Dynamics.IsDiscreteLyapunovStable (rickerMap r) 1 := by
  let r := rickerGrowthBranchMinus (1 / 100) (5 / 2)
  have hr2 : 2 < r := two_lt_rickerGrowthBranchMinus_at_one_hundredth
  have hr_pos : 0 < r := zero_lt_two.trans hr2
  obtain ⟨θ, hθ, μ, hprob, X, X₁, ε, hmapX, hindep, hε_nn, hε_mean, hε_var, hstep, hmean, hvar⟩ :=
    exists_stochasticRicker_equilibrium_branches (k := 1 / 100) (v := 5 / 2) (r := r)
      (by norm_num) (by norm_num) five_halves_lt_rickerMaxVar_one_hundredth.le hr_pos
      (Or.inl rfl)
  refine ⟨1 / 100, θ, r, μ, hprob, by norm_num, hθ, X, X₁, ε, hmapX, hindep, hε_nn, hε_mean, ?_,
    hstep, hmean, hvar, ?_, hr2, not_isDiscreteLyapunovStable_rickerMap hr2⟩
  · rw [hε_var]; norm_num
  · rw [hε_var]

end LargeKAndLowerBranch

/-! ### Section 5: Stochastic Logistic vs. Ricker Transition Contrast -/

section ModelContrast

/-- **Structural contrast between the stochastic logistic and stochastic Ricker models**:
1. In the stochastic logistic model, every Gamma equilibrium `(k > 0, θ > 0)` satisfies
   `1 < r < 3` and local asymptotic stability of `x* = 1 - 1 / r` under `Dynamics.logisticMap r`.
2. In the stochastic Ricker model, for every perturbation variance `0 ≤ v < 3`, sufficiently
   small shape parameters `k > 0` realize a genuine Gamma equilibrium on `ℝ × ℝ` with `Var[ε] = v`
   and `7 / 2 ≤ r` where `x* = 1` is Lyapunov unstable, cover entropy is at least `(log 2) / 3`,
   and `rickerMap r` is Li--Yorke chaotic on `[0, R_r(1 / r)]`; conversely, no stochastic
   Ricker Gamma equilibrium exists when `3 ≤ Var[ε]`. -/
theorem logistic_vs_ricker_transition_contrast :
    (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {X X₁ ε : Ω → ℝ} {k θ r : ℝ},
        0 < k → 0 < θ → Measure.map X μ = gammaScaleMeasure k θ →
        IndepFun X ε μ → (∫ ω, ε ω ∂μ = 1) →
        (X₁ =ᵐ[μ] fun ω ↦ Dynamics.logisticMap r (X ω) * ε ω) →
        (∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) → Var[X₁; μ] = Var[X; μ] →
        1 < r ∧ r < 3 ∧
          Dynamics.IsDiscreteLocallyAsymptoticallyStable (Dynamics.logisticMap r) (1 - 1 / r)) ∧
    (∀ {v : ℝ}, 0 ≤ v → v < 3 →
      ∃ k₀ > 0, ∀ k ∈ Ioo (0 : ℝ) k₀,
        ∃ θ : ℝ, 0 < θ ∧ ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
          ∃ X X₁ ε : ℝ × ℝ → ℝ,
            Measure.map X μ = gammaScaleMeasure k θ ∧
            IndepFun X ε μ ∧ (0 ≤ᵐ[μ] ε) ∧ (∫ ω, ε ω ∂μ = 1) ∧ Var[ε; μ] = v ∧
            X₁ = (fun ω ↦ rickerMap (rickerGrowthBranchPlus k v) (X ω) * ε ω) ∧
            (∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) ∧ Var[X₁; μ] = Var[X; μ] ∧
            7 / 2 ≤ rickerGrowthBranchPlus k v ∧
            ¬ Dynamics.IsDiscreteLyapunovStable
              (rickerMap (rickerGrowthBranchPlus k v)) 1 ∧
            ((Real.log 2 / 3 : ℝ) : EReal) ≤
              Dynamics.coverEntropy (rickerMap (rickerGrowthBranchPlus k v))
                (Icc 0 (rickerMap (rickerGrowthBranchPlus k v)
                  (1 / rickerGrowthBranchPlus k v))) ∧
            Dynamics.IsLiYorkeChaoticOn (rickerMap (rickerGrowthBranchPlus k v))
              (Icc 0 (rickerMap (rickerGrowthBranchPlus k v)
                (1 / rickerGrowthBranchPlus k v)))) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {ε : Ω → ℝ}, 3 ≤ Var[ε; μ] →
        ¬ ∃ (X X₁ : Ω → ℝ) (k θ r : ℝ),
            0 < k ∧ 0 < θ ∧ Measure.map X μ = gammaScaleMeasure k θ ∧
            IndepFun X ε μ ∧ (∫ ω, ε ω ∂μ = 1) ∧
            (X₁ =ᵐ[μ] fun ω ↦ rickerMap r (X ω) * ε ω) ∧
            (∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) ∧ Var[X₁; μ] = Var[X; μ]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ μ _ X X₁ ε k θ r hk hθ hX hindep hε_mean hstep hmean hvar
    obtain ⟨-, hr, -, -⟩ :=
      stochasticLogistic_equilibrium_branches hk hθ hX hindep hε_mean hstep hmean hvar
    exact ⟨hr.1, hr.2,
      stochasticLogistic_isDiscreteLocallyAsymptoticallyStable hk hθ hX hindep hε_mean hstep
        hmean hvar⟩
  · intro v hv0 hv3
    obtain ⟨k₀, hk₀, hk₀_prop⟩ := stochasticRicker_chaos_transition_of_var_lt_three hv0 hv3
    refine ⟨k₀, hk₀, fun k hk ↦ ?_⟩
    obtain ⟨-, hr_ge, hinst, hent, hchaos, θ, hθ, μ, hprob, X, X₁, ε, hmapX, hindep, hε_nn,
      hε_mean, hε_var, hstep, hmean, hvar⟩ := hk₀_prop k hk
    exact ⟨θ, hθ, μ, hprob, X, X₁, ε, hmapX, hindep, hε_nn, hε_mean, hε_var, hstep, hmean,
      hvar, hr_ge, hinst, hent, hchaos⟩
  · intro Ω _ μ _ ε hvar_ge
    exact not_exists_stochasticRicker_equilibrium_of_three_le_var hvar_ge

end ModelContrast

end Papers.arxiv_2506_10724
