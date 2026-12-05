/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ioannis Markou, "Opinion dynamics for an increasing population of agents. A symmetric continuous
agent model.", arXiv:2505.19791 (2025-05-26), https://arxiv.org/abs/2505.19791. Original paper
copyright (c) 2025 Ioannis Markou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2505_19791/README.md. -/

public import Papers.arxiv_2505_19791.Defs

import PaperLib.Analysis.ODE.DecayConvolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Population Growth Dynamics, Generalized Inverse, and Condition `(C1')`

This module develops the properties of the population growth equation `\dot{N}_t = b(t, N_t) N_t`,
the generalized inverse `N⁻¹(s)` and domain decomposition `D_T = D_{T₁} ∪ D_{T₂}`, the Cesàro-type
incoming-opinion asymptotic criterion (Lemma `\ref{lemma: C1'_condition}`), and the explicit
examples of Section 4 in `arXiv:2505.19791`.

## Main declarations

* `Papers.arxiv_2505_19791.HasPopulationGrowth.continuousOn`,
  `Papers.arxiv_2505_19791.HasPopulationGrowth.eq_exp_integral`,
  `Papers.arxiv_2505_19791.HasPopulationGrowth.pos`,
  `Papers.arxiv_2505_19791.HasPopulationGrowth.monotoneOn`,
  `Papers.arxiv_2505_19791.HasPopulationGrowth.strictMonoOn_of_pos`,
  `Papers.arxiv_2505_19791.HasPopulationGrowth.bddAbove_iff_integrableOn`,
  `Papers.arxiv_2505_19791.HasPopulationGrowth.tendsto_atTop_iff_not_integrableOn`,
  `Papers.arxiv_2505_19791.HasPopulationGrowth.tendsto_limit_of_bddAbove`: semi-explicit solution
  and finite vs. infinite asymptotic growth characterization (`\eqref{eq: growth}`).
* `Papers.arxiv_2505_19791.tendsto_atTop_rpow_asymptotic_iff`: power-law rate dichotomy
  `α ≤ 1` vs. `α > 1` (Remark 1).
* `Papers.arxiv_2505_19791.populationGrowthInv_nonneg`,
  `Papers.arxiv_2505_19791.populationGrowthInv_apply_self`,
  `Papers.arxiv_2505_19791.apply_populationGrowthInv`,
  `Papers.arxiv_2505_19791.consensusDomain_eq_union`,
  `Papers.arxiv_2505_19791.monotoneOn_populationGrowthInv`,
  `Papers.arxiv_2505_19791.measurableOn_populationGrowthInv`,
  `Papers.arxiv_2505_19791.measurable_populationGrowthInv`,
  `Papers.arxiv_2505_19791.populationGrowthInv_apply_of_pos_rate`,
  `Papers.arxiv_2505_19791.HasPopulationGrowth.populationGrowthInv_lt_of_lt`,
  `Papers.arxiv_2505_19791.not_consensusDomain_eq_union_of_plateau`: generalized inverse, `D_T`
  decomposition (Remark 2), and plateau counterexample.
* `Papers.arxiv_2505_19791.tendsto_inv_smul_integral_deriv_smul_zero`,
  `Papers.arxiv_2505_19791.hasC1PrimeAsymptotic_of_tendsto_inv_smul_deriv`,
  `Papers.arxiv_2505_19791.tendsto_integral_exp_neg_mul_zero`,
  `Papers.arxiv_2505_19791.isBigO_integral_exp_neg_mul_rpow`: the `(C1')` averaging lemma and
  its two consequences.
* `Papers.arxiv_2505_19791.hasC1Asymptotic_const`,
  `Papers.arxiv_2505_19791.hasC1Asymptotic_eventuallyConst`,
  `Papers.arxiv_2505_19791.integral_exp_sin_formula`,
  `Papers.arxiv_2505_19791.tendsto_generalizedDawson_zero`,
  `Papers.arxiv_2505_19791.not_tendsto_generalizedDawson_one_zero`,
  `Papers.arxiv_2505_19791.hasC1PrimeAsymptotic_of_hyperExponential`,
  `Papers.arxiv_2505_19791.hasC1PrimeAsymptotic_of_comp_population`,
  `Papers.arxiv_2505_19791.not_hasC1PrimeAsymptotic_of_comp_population_bdd`: Section 4
  Examples 1–4 and errata counterexamples.

## Source correspondence

* Section 1 (`\eqref{eq: growth}`, Remark 1): `HasPopulationGrowth.*`,
  `tendsto_atTop_rpow_asymptotic_iff`.
* Section 2 (Remark 2, `D_T = D_{T₁} ∪ D_{T₂}`): `populationGrowthInv_*`,
  `apply_populationGrowthInv`, `consensusDomain_eq_union`, `measurableOn_populationGrowthInv`,
  `measurable_populationGrowthInv`, `populationGrowthInv_apply_of_pos_rate`,
  `HasPopulationGrowth.populationGrowthInv_lt_of_lt`, `not_consensusDomain_eq_union_of_plateau`.
* Section 4 (`\label{lemma: C1'_condition}`, Examples 1–4):
  `tendsto_inv_smul_integral_deriv_smul_zero`, `hasC1PrimeAsymptotic_of_tendsto_inv_smul_deriv`,
  `tendsto_integral_exp_neg_mul_zero`, `isBigO_integral_exp_neg_mul_rpow`,
  `hasC1Asymptotic_const`, `hasC1Asymptotic_eventuallyConst`, `integral_exp_sin_formula`,
  `tendsto_generalizedDawson_zero`, `hasC1PrimeAsymptotic_of_hyperExponential`,
  `hasC1PrimeAsymptotic_of_comp_population`, `not_hasC1PrimeAsymptotic_of_comp_population_bdd`.

## Formalization Notes

* Section 2, Remark 2: when `N` has a plateau (`b = 0` on an interval), `D_T = D_{T₁} ∪ D_{T₂}`
  fails under `N⁻¹(s) = inf {t ≥ 0 : N t > s}` (`not_consensusDomain_eq_union_of_plateau`), so
  `StrictMonoOn N (Ici 0)` is required for the domain decomposition.
* Section 4, Example 3: the generalized Dawson integral
  `F(p, x) = exp (-x^p) ∫_0^x exp (t^p) dt` satisfies `F(p, x) → 0` for `p > 1`
  (`tendsto_generalizedDawson_zero`), whereas at `p = 1` it evaluates to `1 - exp (-x) → 1 ≠ 0`
  (`not_tendsto_generalizedDawson_one_zero`). For Example 3 itself, `α > 0` gives `p = 1 + α > 1`.
* Section 4, Example 4: the claim that no growth hypothesis on `N` is needed fails when `N_∞ < ∞`
  (`not_hasC1PrimeAsymptotic_of_comp_population_bdd`), and `(C / (1 - ε)) N_t^(-ε)` omits the
  `ε = 1` logarithm and `- N₀^(1 - ε)` term for `ε > 1` (`hasC1PrimeAsymptotic_of_comp_population`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2505_19791

section GrowthODE

variable {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}

/-- A population growth profile `N` is continuous on `[0, ∞)`. -/
theorem HasPopulationGrowth.continuousOn (hN : HasPopulationGrowth b N) :
    ContinuousOn N (Ici 0) :=
  fun t ht ↦ (hN.hasDerivWithinAt t ht).continuousWithinAt

/-- The instantaneous rate `t ↦ b t (N t)` is continuous on `[0, ∞)`. -/
theorem HasPopulationGrowth.continuousOn_rate (hN : HasPopulationGrowth b N) :
    ContinuousOn (fun t ↦ b t (N t)) (Ici 0) :=
  hN.continuousOn_b.comp (continuousOn_id.prodMk hN.continuousOn) fun _ ht ↦ ⟨ht, mem_univ _⟩

private lemma HasPopulationGrowth.eq_exp_integral_of_le (hN : HasPopulationGrowth b N)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    N t = Real.exp (∫ r in s..t, b r (N r)) * N s := by
  let g : ℝ → ℝ := fun r ↦ b (max r 0) (N (max r 0))
  have hg_cont : Continuous g :=
    hN.continuousOn_rate.comp_continuous (continuous_id.max continuous_const)
      fun r ↦ le_max_right r 0
  let G : ℝ → ℝ := fun u ↦ ∫ r in s..u, g r
  have hG_eq (u : ℝ) (hu : s ≤ u) : G u = ∫ r in s..u, b r (N r) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le hu] at hr
      simp [g, max_eq_left (hs.trans hr.1)]
  let F : ℝ → ℝ := fun u ↦ Real.exp (-G u) * N u
  have hF_cont : ContinuousOn F (Icc s t) :=
    (Real.continuous_exp.comp
      (intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b)
        s).neg).continuousOn.mul
      (hN.continuousOn.mono fun u hu ↦ hs.trans hu.1)
  have hF_deriv (u : ℝ) (hu : u ∈ Icc s t) : HasDerivWithinAt F 0 (Icc s t) u := by
    have hG_d : HasDerivWithinAt G (g u) (Icc s t) u :=
      (hg_cont.integral_hasStrictDerivAt s u).hasDerivAt.hasDerivWithinAt
    have hgu : g u = b u (N u) := by simp [g, max_eq_left (hs.trans hu.1)]
    rw [hgu] at hG_d
    have hN_d : HasDerivWithinAt N (b u (N u) * N u) (Icc s t) u :=
      (hN.hasDerivWithinAt u (hs.trans hu.1)).mono fun v hv ↦ hs.trans hv.1
    have hd := hG_d.neg.exp.mul hN_d
    refine hd.congr_deriv ?_
    ring
  have hF_eq : F t = F s := by
    have h0 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF_deriv (fun _ _ ↦ norm_zero.le)
      (convex_Icc s t) (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h0
  have hGs : G s = 0 := intervalIntegral.integral_same
  simp only [F, hGs, neg_zero, Real.exp_zero, one_mul] at hF_eq
  calc N t = Real.exp (G t) * (Real.exp (-G t) * N t) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (∫ r in s..t, b r (N r)) * N s := by rw [hF_eq, hG_eq t hst]

/-- Semi-explicit solution of `\eqref{eq: growth}`:
`N t = N 0 * Real.exp (∫ s in 0..t, b s (N s))` for all `t ≥ 0`. -/
theorem HasPopulationGrowth.eq_exp_integral (hN : HasPopulationGrowth b N) {t : ℝ} (ht : 0 ≤ t) :
    N t = N 0 * Real.exp (∫ s in (0 : ℝ)..t, b s (N s)) := by
  rw [hN.eq_exp_integral_of_le le_rfl ht, mul_comm]

/-- Positivity of `N t` for all `t ≥ 0`. -/
theorem HasPopulationGrowth.pos (hN : HasPopulationGrowth b N) {t : ℝ} (ht : 0 ≤ t) :
    0 < N t := by
  rw [hN.eq_exp_integral ht]
  exact mul_pos hN.zero_pos (Real.exp_pos _)

/-- `N t ≥ N 0` for all `t ≥ 0`. -/
theorem HasPopulationGrowth.le_self (hN : HasPopulationGrowth b N) {t : ℝ} (ht : 0 ≤ t) :
    N 0 ≤ N t := by
  rw [hN.eq_exp_integral ht]
  have hint : 0 ≤ ∫ s in (0 : ℝ)..t, b s (N s) :=
    intervalIntegral.integral_nonneg ht fun s hs ↦
      hN.b_nonneg s hs.1 (N s) (hN.pos hs.1).le
  exact le_mul_of_one_le_right hN.zero_pos.le (Real.one_le_exp hint)

/-- Monotonicity of `N` on `[0, ∞)`. -/
theorem HasPopulationGrowth.monotoneOn (hN : HasPopulationGrowth b N) :
    MonotoneOn N (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hN.continuousOn
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      exact ((hN.hasDerivWithinAt t ht.le).differentiableWithinAt.differentiableAt
        (Ici_mem_nhds ht)).differentiableWithinAt)
    fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have hda : HasDerivAt N (b t (N t) * N t) t :=
    (hN.hasDerivWithinAt t ht.le).hasDerivAt (Ici_mem_nhds ht)
  rw [hda.deriv]
  exact mul_nonneg (hN.b_nonneg t ht.le (N t) (hN.pos ht.le).le) (hN.pos ht.le).le

/-- Nonnegativity of `t ↦ b t (N t)` for `t ≥ 0`. -/
theorem HasPopulationGrowth.rate_nonneg (hN : HasPopulationGrowth b N) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ b t (N t) :=
  hN.b_nonneg t ht (N t) (hN.pos ht).le

/-- Strict monotonicity of `N` on `[0, ∞)` whenever `b t (N t) > 0` for all `t ≥ 0`. -/
theorem HasPopulationGrowth.strictMonoOn_of_pos (hN : HasPopulationGrowth b N)
    (hb : ∀ t ≥ (0 : ℝ), 0 < b t (N t)) : StrictMonoOn N (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hN.continuousOn fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have hda : HasDerivAt N (b t (N t) * N t) t :=
    (hN.hasDerivWithinAt t ht.le).hasDerivAt (Ici_mem_nhds ht)
  rw [hda.deriv]
  exact mul_pos (hb t ht.le) (hN.pos ht.le)

/-- `HasDerivAt` for `N` on `(0, ∞)`. -/
theorem HasPopulationGrowth.hasDerivAt (hN : HasPopulationGrowth b N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt N (b t (N t) * N t) t :=
  (hN.hasDerivWithinAt t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Exponential ratio identity `N t / N s = exp (∫ r in s..t, b r (N r))` for `0 ≤ s` and
`0 ≤ t`. -/
theorem HasPopulationGrowth.div_eq_exp_integral (hN : HasPopulationGrowth b N) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    N t / N s = Real.exp (∫ r in s..t, b r (N r)) := by
  rcases le_total s t with hst | hts
  · rw [hN.eq_exp_integral_of_le hs hst, mul_div_cancel_right₀ _ (hN.pos hs).ne']
  · have heq := hN.eq_exp_integral_of_le ht hts
    rw [intervalIntegral.integral_symm t s, Real.exp_neg]
    calc N t / N s = (N s / N t)⁻¹ := (inv_div (N s) (N t)).symm
      _ = (Real.exp (∫ r in t..s, b r (N r)))⁻¹ := by
          rw [heq, mul_div_cancel_right₀ _ (hN.pos ht).ne']

/-- Finite asymptotic population (`N_∞ < ∞`, i.e., `BddAbove (N '' Ici 0)`) holds if and only
if `t ↦ b t (N t)` is integrable on `[0, ∞)`. -/
theorem HasPopulationGrowth.bddAbove_iff_integrableOn (hN : HasPopulationGrowth b N) :
    BddAbove (N '' Ici 0) ↔ IntegrableOn (fun s ↦ b s (N s)) (Ici 0) := by
  have hcont : ContinuousOn (fun s ↦ b s (N s)) (Ici 0) := hN.continuousOn_rate
  have hnonneg : ∀ s ≥ (0 : ℝ), 0 ≤ b s (N s) := fun _ hs ↦ hN.rate_nonneg hs
  constructor
  · rintro ⟨M, hM⟩
    have hMpos : 0 < M := (hN.pos le_rfl).trans_le (hM ⟨0, mem_Ici.2 le_rfl, rfl⟩)
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (Real.log (M / N 0)) 0
      (fun n : ℕ ↦
        (hcont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      tendsto_natCast_atTop_atTop ?_
    filter_upwards with n
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hle : N (n : ℝ) ≤ M := hM ⟨(n : ℝ), hn, rfl⟩
    rw [hN.eq_exp_integral hn] at hle
    have hexp : Real.exp (∫ s in (0 : ℝ)..(n : ℝ), b s (N s)) ≤ M / N 0 :=
      (le_div_iff₀' hN.zero_pos).2 hle
    calc ∫ s in (0 : ℝ)..(n : ℝ), ‖b s (N s)‖
        = ∫ s in (0 : ℝ)..(n : ℝ), b s (N s) := intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le hn] at hs
            exact Real.norm_of_nonneg (hnonneg s hs.1)
      _ ≤ Real.log (M / N 0) := (Real.le_log_iff_exp_le (div_pos hMpos hN.zero_pos)).2 hexp
  · intro hint
    have hint_Ioi : IntegrableOn (fun s ↦ b s (N s)) (Ioi 0) := by
      rwa [← integrableOn_Ici_iff_integrableOn_Ioi]
    refine ⟨N 0 * Real.exp (∫ s in Ioi (0 : ℝ), b s (N s)), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [hN.eq_exp_integral ht]
    gcongr
    · exact hN.zero_pos.le
    · rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_set hint_Ioi ?_ Ioo_subset_Ioi_self.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact hnonneg s hs.le

/-- Infinite asymptotic population (`N_∞ = ∞`, i.e., `Tendsto N atTop atTop`) holds if and only
if `t ↦ b t (N t)` is not integrable on `[0, ∞)`. -/
theorem HasPopulationGrowth.tendsto_atTop_iff_not_integrableOn (hN : HasPopulationGrowth b N) :
    Tendsto N atTop atTop ↔ ¬ IntegrableOn (fun s ↦ b s (N s)) (Ici 0) := by
  rw [← hN.bddAbove_iff_integrableOn]
  constructor
  · rintro hlim ⟨M, hM⟩
    obtain ⟨t, ht⟩ := (hlim.eventually_gt_atTop M).and (eventually_ge_atTop (0 : ℝ)) |>.exists
    exact ht.1.not_ge (hM ⟨t, ht.2, rfl⟩)
  · intro hnb
    rw [tendsto_atTop_atTop]
    intro M
    have hnot : ∃ t ≥ (0 : ℝ), M < N t := by
      by_contra hcon
      push Not at hcon
      exact hnb ⟨M, by rintro _ ⟨t, ht, rfl⟩; exact hcon t ht⟩
    obtain ⟨t₀, ht₀, hMt₀⟩ := hnot
    exact ⟨t₀, fun t ht ↦ hMt₀.le.trans (hN.monotoneOn ht₀ (ht₀.trans ht) ht)⟩

/-- When `N_∞ < ∞` (`BddAbove (N '' Ici 0)`), `N t` converges to `sSup (N '' Ici 0)` as
`t → ∞`. -/
theorem HasPopulationGrowth.tendsto_limit_of_bddAbove (hN : HasPopulationGrowth b N)
    (hbdd : BddAbove (N '' Ici 0)) :
    Tendsto N atTop (𝓝 (sSup (N '' Ici 0))) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ := (lt_csSup_iff hbdd ⟨N 0, 0, mem_Ici.2 le_rfl, rfl⟩).1 ha
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact hlt.trans_le (hN.monotoneOn ht₀ (ht₀.trans ht) ht)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans_lt ha

/-- When the growth rate `b t n = b₀ t` is independent of `n`, `N t = N 0 * exp (∫_0^t b₀)`. -/
theorem HasPopulationGrowth.eq_exp_of_indep (hN : HasPopulationGrowth b N) {b₀ : ℝ → ℝ}
    (hb : ∀ t ≥ (0 : ℝ), ∀ n ≥ (0 : ℝ), b t n = b₀ t) {t : ℝ} (ht : 0 ≤ t) :
    N t = N 0 * Real.exp (∫ s in (0 : ℝ)..t, b₀ s) := by
  rw [hN.eq_exp_integral ht]
  congr 2
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le ht] at hs
    exact hb s hs.1 (N s) (hN.pos hs.1).le

/-- Remark 1 power-law dichotomy: if `b₀` is continuous and nonnegative on `[0, ∞)` with
`c₁ t^{-α} ≤ b₀ t ≤ c₂ t^{-α}` for large `t` (`c₁ > 0`), then `N₀ exp(∫_0^t b₀) → ∞` iff
`α ≤ 1`. -/
theorem tendsto_atTop_rpow_asymptotic_iff {b₀ : ℝ → ℝ} {N₀ α c₁ c₂ T₀ : ℝ} (hN₀ : 0 < N₀)
    (hc₁ : 0 < c₁) (hT₀ : 1 ≤ T₀) (hb₀_cont : ContinuousOn b₀ (Ici 0))
    (hb₀_nn : ∀ t ≥ (0 : ℝ), 0 ≤ b₀ t)
    (hbounds : ∀ t ≥ T₀, c₁ * t ^ (-α) ≤ b₀ t ∧ b₀ t ≤ c₂ * t ^ (-α)) :
    Tendsto (fun t ↦ N₀ * Real.exp (∫ s in (0 : ℝ)..t, b₀ s)) atTop atTop ↔ α ≤ 1 := by
  let b₀ext : ℝ → ℝ := fun t ↦ b₀ (max t 0)
  have hb₀ext_cont : Continuous b₀ext :=
    hb₀_cont.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  let N : ℝ → ℝ := fun t ↦ N₀ * Real.exp (∫ s in (0 : ℝ)..t, b₀ext s)
  have hN_eq (t : ℝ) (ht : 0 ≤ t) : N t = N₀ * Real.exp (∫ s in (0 : ℝ)..t, b₀ s) := by
    simp only [N]
    congr 2
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    simp [b₀ext, max_eq_left hs.1]
  have hN : HasPopulationGrowth (fun t _ ↦ b₀ t) N := by
    rw [hasPopulationGrowth_iff]
    refine ⟨by simpa [N] using hN₀, hb₀_cont.comp continuousOn_fst (fun _ hp ↦ hp.1),
      fun t ht _ _ ↦ hb₀_nn t ht, fun t ht ↦ ?_⟩
    have hderiv_int : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, b₀ext s) (b₀ext t) t :=
      (hb₀ext_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
    have hd : HasDerivAt N ((b₀ext t) * N t) t := by
      have hexp := hderiv_int.exp.const_mul N₀
      refine hexp.congr_deriv ?_
      change N₀ * (Real.exp (∫ s in (0 : ℝ)..t, b₀ext s) * b₀ext t) = b₀ext t * N t
      dsimp only [N]
      ring
    rw [show b₀ext t = b₀ t from by simp [b₀ext, max_eq_left ht]] at hd
    exact hd.hasDerivWithinAt
  have hlim_iff : Tendsto (fun t ↦ N₀ * Real.exp (∫ s in (0 : ℝ)..t, b₀ s)) atTop atTop ↔
      Tendsto N atTop atTop :=
    tendsto_congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hN_eq t ht).symm)
  rw [hlim_iff, hN.tendsto_atTop_iff_not_integrableOn]
  have hint_eq : IntegrableOn b₀ (Ici 0) ↔ IntegrableOn b₀ (Ioi T₀) := by
    have hT₀0 : 0 ≤ T₀ := by linarith
    have hcc : IntegrableOn b₀ (Icc 0 T₀) := (hb₀_cont.mono Icc_subset_Ici_self).integrableOn_Icc
    rw [integrableOn_Ici_iff_integrableOn_Ioi, ← Ioc_union_Ioi_eq_Ioi hT₀0,
      integrableOn_union, and_iff_right (hcc.mono_set Ioc_subset_Icc_self)]
  rw [hint_eq]
  have hcont_pow : ContinuousOn (fun s : ℝ ↦ s ^ (-α)) (Ioi T₀) :=
    continuousOn_id.rpow_const fun s (hs : T₀ < s) ↦ Or.inl (by dsimp; linarith)
  have hsub_T₀ : Ioi T₀ ⊆ Ici 0 := Ioi_subset_Ici (by linarith)
  constructor
  · intro hnot
    by_contra hlt
    push Not at hlt
    have hmaj : IntegrableOn (fun s : ℝ ↦ c₂ * s ^ (-α)) (Ioi T₀) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith)).const_mul c₂
    refine hnot (hmaj.mono' ((hb₀_cont.mono hsub_T₀).aestronglyMeasurable measurableSet_Ioi) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : T₀ < s)
    rw [Real.norm_of_nonneg (hb₀_nn s (by linarith))]
    exact (hbounds s hs.le).2
  · intro hle hint
    have hmin : IntegrableOn (fun s : ℝ ↦ c₁ * s ^ (-α)) (Ioi T₀) :=
      hint.mono' ((hcont_pow.const_smul c₁).aestronglyMeasurable measurableSet_Ioi) <| by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : T₀ < s)
        have hsnn : 0 ≤ c₁ * s ^ (-α) := mul_nonneg hc₁.le (rpow_nonneg (by linarith) _)
        rw [Real.norm_of_nonneg hsnn]
        exact (hbounds s hs.le).1
    have hpow_int : IntegrableOn (fun s : ℝ ↦ s ^ (-α)) (Ioi T₀) :=
      Integrable.congr (hmin.const_mul c₁⁻¹)
        (ae_of_all _ fun s ↦ inv_mul_cancel_left₀ hc₁.ne' (s ^ (-α)))
    have hnot_int : ¬ IntegrableOn (fun s : ℝ ↦ s ^ (-α)) (Ioi T₀) := by
      rw [integrableOn_Ioi_rpow_iff (by linarith)]
      linarith
    exact hnot_int hpow_int

end GrowthODE

section InverseAndDomain

variable {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}

/-- The generalized inverse `populationGrowthInv N s` is always nonnegative. -/
theorem populationGrowthInv_nonneg (N : ℝ → ℝ) (s : ℝ) : 0 ≤ populationGrowthInv N s := by
  rw [populationGrowthInv_def]
  exact Real.sInf_nonneg fun t ht ↦ ht.1

/-- For `s < N 0` with `N` nondecreasing on `[0, ∞)`, `populationGrowthInv N s = 0`. -/
theorem populationGrowthInv_eq_zero_of_lt (hN : HasPopulationGrowth b N) {s : ℝ} (hs : s < N 0) :
    populationGrowthInv N s = 0 := by
  rw [populationGrowthInv_def]
  have hset : {t : ℝ | 0 ≤ t ∧ s < N t} = Ici 0 := by
    ext t
    exact ⟨fun ht ↦ ht.1, fun ht ↦ ⟨ht, hs.trans_le (hN.le_self ht)⟩⟩
  rw [hset]
  exact csInf_Ici

/-- Upper bound `populationGrowthInv N s ≤ t` whenever `0 ≤ t` and `s < N t`. -/
theorem populationGrowthInv_le_of_lt (N : ℝ → ℝ) {s t : ℝ} (ht : 0 ≤ t) (hst : s < N t) :
    populationGrowthInv N s ≤ t := by
  rw [populationGrowthInv_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨ht, hst⟩

/-- On a strictly increasing population profile, `populationGrowthInv N (N t) = t` for `t ≥ 0`. -/
theorem populationGrowthInv_apply_self
    (hstrict : StrictMonoOn N (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    populationGrowthInv N (N t) = t := by
  rw [populationGrowthInv_def]
  have h01 : 0 ≤ t + 1 := by linarith
  have ht1 : t < t + 1 := lt_add_one t
  have hne : {τ : ℝ | 0 ≤ τ ∧ N t < N τ}.Nonempty :=
    ⟨t + 1, ⟨h01, hstrict ht h01 ht1⟩⟩
  have hmem : ∀ τ ∈ {τ : ℝ | 0 ≤ τ ∧ N t < N τ}, t ≤ τ := by
    intro τ hτ
    by_contra hlt
    push Not at hlt
    exact (hstrict hτ.1 ht hlt).not_gt hτ.2
  refine le_antisymm ?_ (le_csInf hne hmem)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have h02 : 0 ≤ t + ε / 2 := by linarith
  have ht2 : t < t + ε / 2 := by linarith
  have hlt : N t < N (t + ε / 2) := hstrict ht h02 ht2
  have hle : sInf {τ : ℝ | 0 ≤ τ ∧ N t < N τ} ≤ t + ε / 2 :=
    csInf_le ⟨0, fun _ h ↦ h.1⟩ (show t + ε / 2 ∈ {τ : ℝ | 0 ≤ τ ∧ N t < N τ} from ⟨h02, hlt⟩)
  linarith

/-- Right inverse property `N (populationGrowthInv N s) = s` for `s ∈ Icc (N 0) (N T)` when
`N` is strictly increasing on `[0, ∞)` and `0 ≤ T`. -/
theorem apply_populationGrowthInv (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) {T s : ℝ} (hT : 0 ≤ T) (hs : s ∈ Icc (N 0) (N T)) :
    N (populationGrowthInv N s) = s := by
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hT (hN.continuousOn.mono Icc_subset_Ici_self) hs
  rw [populationGrowthInv_apply_self hstrict ht.1]

/-- For `N` strictly increasing on `[0, ∞)`, `s ∈ [N 0, N T]` and `t ≥ 0`:
`s ≤ N t ↔ populationGrowthInv N s ≤ t`. -/
theorem le_apply_iff_populationGrowthInv_le (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) {T s t : ℝ} (hT : 0 ≤ T) (hs : s ∈ Icc (N 0) (N T))
    (ht : 0 ≤ t) :
    s ≤ N t ↔ populationGrowthInv N s ≤ t := by
  obtain ⟨τ, hτ, rfl⟩ := intermediate_value_Icc hT (hN.continuousOn.mono Icc_subset_Ici_self) hs
  rw [populationGrowthInv_apply_self hstrict hτ.1]
  exact hstrict.le_iff_le hτ.1 ht

/-- Decomposition `D_T = D_{T₁} ∪ D_{T₂}` for a strictly increasing population profile. -/
theorem consensusDomain_eq_union (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) {T : ℝ} (hT : 0 ≤ T) :
    consensusDomain N T = consensusDomain₁ N T ∪ consensusDomain₂ N T := by
  ext ⟨s, t⟩
  simp only [mem_consensusDomain_iff, mem_union, mem_consensusDomain₁_iff,
    mem_consensusDomain₂_iff]
  constructor
  · rintro ⟨ht0, htT, hs0, hsNt⟩
    rcases le_or_gt s (N 0) with hsN0 | hsN0
    · exact Or.inl ⟨hs0, hsN0, ht0, htT⟩
    · have hsNT : s ≤ N T := hsNt.trans (hN.monotoneOn ht0 hT htT)
      have hinv : populationGrowthInv N s ≤ t :=
        (le_apply_iff_populationGrowthInv_le hN hstrict hT ⟨hsN0.le, hsNT⟩ ht0).1 hsNt
      exact Or.inr ⟨hsN0, hsNT, hinv, htT⟩
  · rintro (⟨hs0, hsN0, ht0, htT⟩ | ⟨hsN0, hsNT, hinv, htT⟩)
    · exact ⟨ht0, htT, hs0, hsN0.trans (hN.le_self ht0)⟩
    · have h0inv : 0 ≤ populationGrowthInv N s := populationGrowthInv_nonneg N s
      have ht0 : 0 ≤ t := h0inv.trans hinv
      have hs0 : 0 ≤ s := hN.zero_pos.le.trans hsN0.le
      have hsNt : s ≤ N t :=
        (le_apply_iff_populationGrowthInv_le hN hstrict hT ⟨hsN0.le, hsNT⟩ ht0).2 hinv
      exact ⟨ht0, htT, hs0, hsNt⟩

/-- Monotonicity of `populationGrowthInv N` on `Icc (N 0) (N T)` when `N` is strictly
increasing. -/
theorem monotoneOn_populationGrowthInv (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) {T : ℝ} (hT : 0 ≤ T) :
    MonotoneOn (populationGrowthInv N) (Icc (N 0) (N T)) := by
  intro s₁ hs₁ s₂ hs₂ h12
  rw [← apply_populationGrowthInv hN hstrict hT hs₁,
    ← apply_populationGrowthInv hN hstrict hT hs₂] at h12
  exact (hstrict.le_iff_le (populationGrowthInv_nonneg N s₁)
    (populationGrowthInv_nonneg N s₂)).1 h12

/-- Continuity of `populationGrowthInv N` on `Icc (N 0) (N T)` when `N` is strictly
increasing. -/
theorem continuousOn_populationGrowthInv (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (populationGrowthInv N) (Icc (N 0) (N T)) := by
  let S₁ := Icc (0 : ℝ) T
  let S₂ := Icc (N 0) (N T)
  have : CompactSpace S₁ := isCompact_iff_compactSpace.1 isCompact_Icc
  let e : S₁ ≃ S₂ :=
    { toFun := fun t ↦ ⟨N t.1, hN.le_self t.2.1, hN.monotoneOn t.2.1 hT t.2.2⟩
      invFun := fun s ↦ ⟨populationGrowthInv N s.1, populationGrowthInv_nonneg N s.1,
        (le_apply_iff_populationGrowthInv_le hN hstrict hT s.2 hT).1 s.2.2⟩
      left_inv := fun t ↦ Subtype.ext (populationGrowthInv_apply_self hstrict t.2.1)
      right_inv := fun s ↦ Subtype.ext (apply_populationGrowthInv hN hstrict hT s.2) }
  have he_cont : Continuous e :=
    Continuous.subtype_mk
      (continuousOn_iff_continuous_domRestrict.1 (hN.continuousOn.mono Icc_subset_Ici_self)) _
  have hinv_cont : Continuous (fun s : S₂ ↦ (e.symm s).1) :=
    continuous_subtype_val.comp (he_cont.homeoOfEquivCompactToT2 (f := e)).symm.continuous
  exact continuousOn_iff_continuous_domRestrict.2 hinv_cont

/-- Measurability of `populationGrowthInv N` restricted to `Icc (N 0) (N T)` when `N` is
strictly increasing. -/
theorem measurableOn_populationGrowthInv (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) {T : ℝ} (hT : 0 ≤ T) :
    Measurable ((Icc (N 0) (N T)).indicator (populationGrowthInv N)) := by
  have hpiece : Measurable ((Icc (N 0) (N T)).piecewise (populationGrowthInv N) 0) :=
    (continuousOn_populationGrowthInv hN hstrict hT).measurable_piecewise continuousOn_const
      measurableSet_Icc
  have hind : (Icc (N 0) (N T)).indicator (populationGrowthInv N) =
      (Icc (N 0) (N T)).piecewise (populationGrowthInv N) 0 := by
    ext x
    simp [Set.indicator, Set.piecewise]
  rw [hind]
  exact hpiece

/-- Global measurability of `populationGrowthInv N` on `ℝ` without monotonicity assumptions. -/
theorem measurable_populationGrowthInv (N : ℝ → ℝ) :
    Measurable (populationGrowthInv N) := by
  refine measurable_of_Iio fun a ↦ ?_
  by_cases ha : a ≤ 0
  · rw [show populationGrowthInv N ⁻¹' Iio a = ∅ by
      ext s; simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact ha.trans (populationGrowthInv_nonneg N s)]
    exact MeasurableSet.empty
  · push Not at ha
    let U : Set ℝ := ⋃ t ∈ Ici (0 : ℝ), Iio (N t)
    let V : Set ℝ := ⋃ t ∈ Ico (0 : ℝ) a, Iio (N t)
    have hU : IsOpen U := isOpen_biUnion fun _ _ ↦ isOpen_Iio
    have hV : IsOpen V := isOpen_biUnion fun _ _ ↦ isOpen_Iio
    have heq : populationGrowthInv N ⁻¹' Iio a = Uᶜ ∪ V := by
      ext s; simp only [mem_preimage, mem_Iio, mem_union, mem_compl_iff, mem_iUnion, mem_Ici,
        mem_Ico, not_exists, not_lt, U, V]
      constructor
      · intro hlt; by_cases hsU : ∃ t : ℝ, 0 ≤ t ∧ s < N t
        · right; rw [populationGrowthInv_def] at hlt
          let ⟨t', ht'⟩ := hsU
          obtain ⟨t, ht, hta⟩ := exists_lt_of_csInf_lt ⟨t', ht'⟩ hlt
          exact ⟨t, ⟨ht.1, hta⟩, ht.2⟩
        · left; intro t ht; push Not at hsU; exact hsU t ht
      · rintro (hno | ⟨t, ⟨ht0, hta⟩, hst⟩)
        · have hempty : {t : ℝ | 0 ≤ t ∧ s < N t} = ∅ := by
            ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
            exact hno t
          rw [populationGrowthInv_def, hempty, Real.sInf_empty]; exact ha
        · exact (populationGrowthInv_le_of_lt N ht0 hst).trans_lt hta
    rw [heq]; exact hU.isClosed_compl.measurableSet.union hV.measurableSet

/-- At any time `τ ≥ 0` where `b τ (N τ) > 0`, `populationGrowthInv N (N τ) = τ` even when `N` has
plateaus elsewhere. -/
theorem populationGrowthInv_apply_of_pos_rate (hN : HasPopulationGrowth b N)
    {τ : ℝ} (hτ : 0 ≤ τ) (hbτ : 0 < b τ (N τ)) :
    populationGrowthInv N (N τ) = τ := by
  have hlt : ∀ u : ℝ, τ < u → N τ < N u := fun u hu ↦ by
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.1
      (hN.continuousOn_rate τ hτ) (b τ (N τ) / 2) (half_pos hbτ)
    set v : ℝ := min u (τ + δ / 2); have hτv : τ < v := lt_min hu (by linarith)
    have hc : ContinuousOn (fun r ↦ b r (N r)) (uIcc τ v) := by
      rw [uIcc_of_le hτv.le]; exact hN.continuousOn_rate.mono fun r hr ↦ hτ.trans hr.1
    have hmin : (v - τ) * (b τ (N τ) / 2) ≤ ∫ r in τ..v, b r (N r) := by
      have hm : ∫ _ in τ..v, b τ (N τ) / 2 ≤ ∫ r in τ..v, b r (N r) :=
        intervalIntegral.integral_mono_on hτv.le intervalIntegrable_const
          hc.intervalIntegrable fun r hr ↦ by
            have hd := hδ (hτ.trans hr.1) (by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr.1)]
              linarith [hr.2, min_le_right u (τ + δ / 2)])
            rw [Real.dist_eq, abs_lt] at hd; linarith [hd.1]
      rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hint_pos : 0 < ∫ r in τ..v, b r (N r) :=
      lt_of_lt_of_le (mul_pos (sub_pos.2 hτv) (half_pos hbτ)) hmin
    have hdiv := hN.div_eq_exp_integral hτ (hτ.trans hτv.le)
    rw [div_eq_iff (hN.pos hτ).ne'] at hdiv
    have hNv : N τ < N v := by
      have h1lt : 1 < Real.exp (∫ r in τ..v, b r (N r)) := Real.one_lt_exp_iff.2 hint_pos
      nlinarith [hN.pos hτ]
    exact hNv.trans_le (hN.monotoneOn (hτ.trans hτv.le) (hτ.trans hu.le) (min_le_left _ _))
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦
    (populationGrowthInv_le_of_lt N (by linarith) (hlt (τ + ε / 2) (by linarith))).trans_lt
      (by linarith)) ?_
  rw [populationGrowthInv_def]
  refine le_csInf ⟨τ + 1, by linarith, hlt (τ + 1) (by linarith)⟩ fun t ht ↦ ?_
  by_contra hcon; push Not at hcon; exact ht.2.not_ge (hN.monotoneOn ht.1 hτ hcon.le)

/-- For `s < N t` on a `HasPopulationGrowth` profile, either `populationGrowthInv N s < t` or
`t = 0`. -/
theorem HasPopulationGrowth.populationGrowthInv_lt_of_lt (hN : HasPopulationGrowth b N) {t s : ℝ}
    (ht : 0 ≤ t) (hs : s < N t) : populationGrowthInv N s < t ∨ t = 0 := by
  by_cases ht0 : t = 0
  · exact Or.inr ht0
  · left
    have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hN.continuousOn t ht) (N t - s)
      (sub_pos.2 hs)
    set t' : ℝ := max (t / 2) (t - δ / 2)
    have ht'0 : 0 ≤ t' := le_trans (by linarith) (le_max_left _ _)
    have ht'lt : t' < t := max_lt (by linarith) (by linarith)
    have hdist := hδ ht'0 (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 ht'lt), neg_sub]
      linarith [le_max_right (t / 2) (t - δ / 2)])
    rw [Real.dist_eq, abs_lt] at hdist
    exact (populationGrowthInv_le_of_lt N ht'0 (by linarith [hdist.1])).trans_lt ht'lt

/-- **Erratum counterexample for Section 2, Remark 2 (`D_T = D_{T₁} ∪ D_{T₂}` under plateaus)**:
when `N` has a plateau on `[1, 2]`, `N⁻¹(N 1) = inf {t ≥ 0 : N t > N 1} = 2`, so
`(N 1, 1) ∈ consensusDomain N 2` while `(N 1, 1) ∉ consensusDomain₁ N 2 ∪ consensusDomain₂ N 2`. -/
theorem not_consensusDomain_eq_union_of_plateau :
    ∃ (b : ℝ → ℝ → ℝ) (N : ℝ → ℝ) (T : ℝ),
      HasPopulationGrowth b N ∧ 0 < T ∧
      consensusDomain N T ≠ consensusDomain₁ N T ∪ consensusDomain₂ N T := by
  let rate : ℝ → ℝ := fun t ↦ max (1 - t) 0 + max (t - 2) 0
  let N : ℝ → ℝ := fun t ↦ Real.exp (∫ u in (0 : ℝ)..t, rate u)
  have hrc : Continuous rate :=
    ((continuous_const.sub continuous_id).max continuous_const).add
      ((continuous_id.sub continuous_const).max continuous_const)
  have hN : HasPopulationGrowth (fun t _ ↦ rate t) N := (hasPopulationGrowth_iff _ _).2
    ⟨by simp [N], (hrc.comp continuous_fst).continuousOn,
      fun _ _ _ _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _), fun t _ ↦
        (hrc.integral_hasStrictDerivAt 0 t).hasDerivAt.exp.hasDerivWithinAt.congr_deriv
          (by dsimp [N]; ring)⟩
  have h01 : ∫ u in (0 : ℝ)..1, rate u = 1 / 2 := by
    have hcongr : ∫ u in (0 : ℝ)..1, rate u = ∫ u in (0 : ℝ)..1, (1 - u) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le zero_le_one] at hu
        simp [rate, max_eq_left (by linarith [hu.2] : 0 ≤ 1 - u),
          max_eq_right (by linarith [hu.2] : u - 2 ≤ 0)]
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun v ↦ v - v ^ 2 / 2) (1 - u) u := fun u _ ↦
      ((hasDerivAt_id u).fun_sub ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by dsimp; ring)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
    norm_num
  have h12 : ∫ u in (1 : ℝ)..2, rate u = 0 := by
    have hcongr : ∫ u in (1 : ℝ)..2, rate u = ∫ _ in (1 : ℝ)..2, (0 : ℝ) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu
        simp [rate, max_eq_right (by linarith [hu.1] : 1 - u ≤ 0),
          max_eq_right (by linarith [hu.2] : u - 2 ≤ 0)]
    rw [hcongr, intervalIntegral.integral_zero]
  have h02 : ∫ u in (0 : ℝ)..2, rate u = 1 / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hrc.intervalIntegrable 0 1)
      (hrc.intervalIntegrable 1 2), h01, h12, add_zero]
  have hN2 : N 2 = Real.exp (1 / 2) := by simp [N, h02]
  have hinv : populationGrowthInv N (Real.exp (1 / 2)) = 2 := by
    have hset : {t : ℝ | 0 ≤ t ∧ Real.exp (1 / 2) < N t} = Ioi 2 := by
      ext t; simp only [mem_ofPred_eq, mem_Ioi]; constructor
      · rintro ⟨ht0, hlt⟩; by_contra hle
        exact hlt.not_ge ((hN.monotoneOn ht0 zero_le_two (not_lt.1 hle)).trans_eq hN2)
      · intro ht; refine ⟨by linarith, ?_⟩
        have hcongr : ∫ u in (2 : ℝ)..t, rate u = ∫ u in (2 : ℝ)..t, (u - 2) :=
          intervalIntegral.integral_congr fun u hu ↦ by
            rw [uIcc_of_le ht.le] at hu
            simp [rate, max_eq_right (by linarith [hu.1] : 1 - u ≤ 0),
              max_eq_left (by linarith [hu.1] : 0 ≤ u - 2)]
        have hd : ∀ u ∈ uIcc 2 t, HasDerivAt (fun v ↦ (v - 2) ^ 2 / 2) (u - 2) u := fun u _ ↦
          ((((hasDerivAt_id u).fun_sub (hasDerivAt_const u 2)).pow 2).div_const 2).congr_deriv
            (by dsimp; ring)
        have h2t : ∫ u in (2 : ℝ)..t, rate u = (t - 2) ^ 2 / 2 := by
          rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((continuous_id.sub continuous_const).intervalIntegrable 2 t)]; ring
        dsimp only [N]
        rw [← intervalIntegral.integral_add_adjacent_intervals (hrc.intervalIntegrable 0 2)
          (hrc.intervalIntegrable 2 t), h02, h2t]
        exact Real.exp_lt_exp.2 (by linarith [sq_pos_of_pos (sub_pos.2 ht)])
    rw [populationGrowthInv_def, hset, csInf_Ioi]
  refine ⟨fun t _ ↦ rate t, N, 2, hN, zero_lt_two, fun heq ↦ ?_⟩
  have hm : (Real.exp (1 / 2), (1 : ℝ)) ∈ consensusDomain N 2 :=
    mem_consensusDomain_iff.2 ⟨zero_le_one, by norm_num, (Real.exp_pos _).le, by simp [N, h01]⟩
  rw [heq, mem_union, mem_consensusDomain₁_iff, mem_consensusDomain₂_iff] at hm
  rcases hm with h1 | h2
  · have : Real.exp (1 / 2) ≤ 1 := by simpa [N] using h1.2.1
    linarith [Real.one_lt_exp_iff.2 (by norm_num : (0 : ℝ) < 1 / 2)]
  · rw [hinv] at h2; linarith [h2.2.2.1]

end InverseAndDomain

section C1PrimeCondition

variable {d : ℕ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}

/-- **Lemma.** For a growing population `N` with `N_∞ = ∞` and
a bounded measurable function `g : ℝ → ℝ^d` on `[0, ∞)` satisfying `g t → 0` as `t → ∞`,
`(N t)⁻¹ • ∫ s in 0..t, deriv N s • g s → 0` as `t → ∞`. -/
theorem tendsto_inv_smul_integral_deriv_smul_zero (hN : HasPopulationGrowth b N)
    (hN_inf : Tendsto N atTop atTop) {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg_loc : LocallyIntegrableOn g (Ici 0)) {M : ℝ} (hM : ∀ t ≥ (0 : ℝ), ‖g t‖ ≤ M)
    (hg_lim : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t ↦ (N t)⁻¹ • ∫ s in (0 : ℝ)..t, deriv N s • g s) atTop (𝓝 0) := by
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 le_rfl)
  let rN : ℝ → ℝ := fun s ↦ b s (N s) * N s
  have hrN_cont : ContinuousOn rN (Ici 0) := hN.continuousOn_rate.mul hN.continuousOn
  have hrN_nn : ∀ s ≥ (0 : ℝ), 0 ≤ rN s := fun s hs ↦
    mul_nonneg (hN.rate_nonneg hs) (hN.pos hs).le
  have hderiv_ae (a b' : ℝ) (ha : 0 ≤ a) (hab : a ≤ b') :
      ∀ᵐ s ∂volume, s ∈ uIoc a b' → deriv N s = rN s := by
    rw [uIoc_of_le hab]
    filter_upwards [volume.ae_ne 0] with s hsne hs
    exact (hN.hasDerivAt (lt_of_le_of_ne (ha.trans hs.1.le) hsne.symm)).deriv
  have hrN_int (a b' : ℝ) (ha : 0 ≤ a) (hab : a ≤ b') :
      ∫ s in a..b', rN s = N b' - N a := by
    have hrN_c : ContinuousOn rN (uIcc a b') := by
      rw [uIcc_of_le hab]
      exact hrN_cont.mono fun s hs ↦ ha.trans hs.1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hN.continuousOn.mono fun s hs ↦ ha.trans hs.1)
      (fun s hs ↦ hN.hasDerivAt (lt_of_le_of_lt ha hs.1)) hrN_c.intervalIntegrable
  have hint_prod (a b' : ℝ) (ha : 0 ≤ a) (hab : a ≤ b') :
      IntervalIntegrable (fun s ↦ rN s • g s) volume a b' := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hsub : Icc a b' ⊆ Ici 0 := fun s hs ↦ ha.trans hs.1
    have hg_on : IntegrableOn g (Ioc a b') :=
      (hg_loc.integrableOn_compact_subset hsub isCompact_Icc).mono_set Ioc_subset_Icc_self
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hrN_cont.mono hsub)
    refine (hg_on.norm.const_mul C).mono' ?_ ?_
    · exact ((hrN_cont.mono (Ioc_subset_Icc_self.trans hsub)).aestronglyMeasurable
        measurableSet_Ioc).smul hg_on.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC s (Ioc_subset_Icc_self hs)) (norm_nonneg (g s))
  have hlim_rN : Tendsto (fun t ↦ (N t)⁻¹ • ∫ s in (0 : ℝ)..t, rN s • g s) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨Tδ, hTδ_pos, hTδ⟩ : ∃ Tδ > (0 : ℝ), ∀ t ≥ Tδ, ‖g t‖ < ε / 2 := by
      obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.1 hg_lim (ε / 2) (half_pos hε)
      refine ⟨max T₀ 1, by positivity, fun t ht ↦ ?_⟩
      simpa only [dist_zero_right] using hT₀ t ((le_max_left T₀ 1).trans ht)
    obtain ⟨T', hT'gt, hT'⟩ : ∃ T' > Tδ, ∀ t ≥ T', M * N Tδ / N t < ε / 2 := by
      have hlim0 : Tendsto (fun t ↦ M * N Tδ / N t) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop hN_inf
      obtain ⟨T₁, hT₁⟩ := (tendsto_order.1 hlim0).2 (ε / 2) (half_pos hε) |>.exists_forall_of_atTop
      exact ⟨max T₁ (Tδ + 1), by linarith [le_max_right T₁ (Tδ + 1)],
        fun t ht ↦ hT₁ t ((le_max_left T₁ (Tδ + 1)).trans ht)⟩
    refine ⟨T', fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := by linarith
    have hTδt : Tδ ≤ t := hT'gt.le.trans ht
    have hsplit : ∫ s in (0 : ℝ)..t, rN s • g s =
        (∫ s in (0 : ℝ)..Tδ, rN s • g s) + ∫ s in Tδ..t, rN s • g s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_prod 0 Tδ le_rfl hTδ_pos.le) (hint_prod Tδ t hTδ_pos.le hTδt)).symm
    have h1 : ‖∫ s in (0 : ℝ)..Tδ, rN s • g s‖ ≤ M * (N Tδ - N 0) := by
      have hrN_c : ContinuousOn rN (uIcc 0 Tδ) := by
        rw [uIcc_of_le hTδ_pos.le]
        exact hrN_cont.mono Icc_subset_Ici_self
      calc ‖∫ s in (0 : ℝ)..Tδ, rN s • g s‖
          ≤ ∫ s in (0 : ℝ)..Tδ, ‖rN s • g s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hTδ_pos.le
        _ ≤ ∫ s in (0 : ℝ)..Tδ, M * rN s := by
            refine intervalIntegral.integral_mono_on hTδ_pos.le
              (hint_prod 0 Tδ le_rfl hTδ_pos.le).norm
              (hrN_c.intervalIntegrable.const_mul M) fun s hs ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hrN_nn s hs.1), mul_comm]
            exact mul_le_mul_of_nonneg_right (hM s hs.1) (hrN_nn s hs.1)
        _ = M * (N Tδ - N 0) := by
            rw [intervalIntegral.integral_const_mul, hrN_int 0 Tδ le_rfl hTδ_pos.le]
    have h2 : ‖∫ s in Tδ..t, rN s • g s‖ ≤ (ε / 2) * (N t - N Tδ) := by
      have hrN_c : ContinuousOn rN (uIcc Tδ t) := by
        rw [uIcc_of_le hTδt]
        exact hrN_cont.mono fun s hs ↦ hTδ_pos.le.trans hs.1
      calc ‖∫ s in Tδ..t, rN s • g s‖
          ≤ ∫ s in Tδ..t, ‖rN s • g s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hTδt
        _ ≤ ∫ s in Tδ..t, (ε / 2) * rN s := by
            refine intervalIntegral.integral_mono_on hTδt
              (hint_prod Tδ t hTδ_pos.le hTδt).norm
              (hrN_c.intervalIntegrable.const_mul (ε / 2)) fun s hs ↦ ?_
            have hs0 : 0 ≤ s := hTδ_pos.le.trans hs.1
            rw [norm_smul, Real.norm_of_nonneg (hrN_nn s hs0), mul_comm]
            exact mul_le_mul_of_nonneg_right (hTδ s hs.1).le (hrN_nn s hs0)
        _ = (ε / 2) * (N t - N Tδ) := by
            rw [intervalIntegral.integral_const_mul, hrN_int Tδ t hTδ_pos.le hTδt]
    have hNt : 0 < N t := hN.pos ht0
    have h1' : M * (N Tδ - N 0) / N t < ε / 2 := by
      refine lt_of_le_of_lt ?_ (hT' t ht)
      gcongr
      linarith [hN.zero_pos]
    have h2' : (ε / 2) * (N t - N Tδ) / N t < ε / 2 := by
      rw [div_lt_iff₀ hNt]
      nlinarith [hN.pos hTδ_pos.le]
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hNt.le), hsplit,
      inv_mul_eq_div]
    calc ‖(∫ s in (0 : ℝ)..Tδ, rN s • g s) + ∫ s in Tδ..t, rN s • g s‖ / N t
        ≤ (‖∫ s in (0 : ℝ)..Tδ, rN s • g s‖ + ‖∫ s in Tδ..t, rN s • g s‖) / N t :=
          div_le_div_of_nonneg_right (norm_add_le _ _) hNt.le
      _ ≤ (M * (N Tδ - N 0) + (ε / 2) * (N t - N Tδ)) / N t :=
          div_le_div_of_nonneg_right (add_le_add h1 h2) hNt.le
      _ = M * (N Tδ - N 0) / N t + (ε / 2) * (N t - N Tδ) / N t := add_div _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1' h2'
      _ = ε := add_halves ε
  refine hlim_rN.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  congr 1
  exact intervalIntegral.integral_congr_ae
    ((hderiv_ae 0 t le_rfl ht).mono fun s hs hsm ↦ by rw [hs hsm])

/-- Consequence (i) of Lemma `\ref{lemma: C1'_condition}`: if `N_∞ = ∞`, `b > 0`, and
`(b(t, N_t))⁻¹ • (d/dt X(t, N_t)) → 0` as `t → ∞` (bounded on `[0, ∞)`), then `(C1')` holds. -/
theorem hasC1PrimeAsymptotic_of_tendsto_inv_smul_deriv (hN : HasPopulationGrowth b N)
    (hN_inf : Tendsto N atTop atTop) {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    (hX_loc : LocallyIntegrableOn (fun t ↦ (b t (N t))⁻¹ • deriv (fun τ ↦ X τ (N τ)) t) (Ici 0))
    {M : ℝ} (hM : ∀ t ≥ (0 : ℝ), ‖(b t (N t))⁻¹ • deriv (fun τ ↦ X τ (N τ)) t‖ ≤ M)
    (hb_pos : ∀ t ≥ (0 : ℝ), 0 < b t (N t))
    (hlim : Tendsto (fun t ↦ (b t (N t))⁻¹ • deriv (fun τ ↦ X τ (N τ)) t) atTop (𝓝 0)) :
    HasC1PrimeAsymptotic N X := by
  rw [hasC1PrimeAsymptotic_iff]
  have hbase := tendsto_inv_smul_integral_deriv_smul_zero hN hN_inf hX_loc hM hlim
  refine hbase.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le ht]
  filter_upwards [volume.ae_ne 0] with s hsne hs
  have hspos : 0 < s := lt_of_le_of_ne hs.1.le hsne.symm
  rw [(hN.hasDerivAt hspos).deriv, smul_smul, mul_right_comm,
    mul_inv_cancel₀ (hb_pos s hspos.le).ne', one_mul]

/-- Consequence (ii), part 1: for `lam > 0` and a bounded locally integrable `g : ℝ → ℝ^d` with
`g t → 0`, `∫_0^t exp(-lam * (t - s)) • g s ds → 0` as `t → ∞`. -/
theorem tendsto_integral_exp_neg_mul_zero {lam : ℝ} (hlam : 0 < lam)
    {g : ℝ → EuclideanSpace ℝ (Fin d)} (hg_loc : LocallyIntegrableOn g (Ici 0))
    {M : ℝ} (hM : ∀ t ≥ (0 : ℝ), ‖g t‖ ≤ M) (hg_lim : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) • g s) atTop (𝓝 0) := by
  let b₀ : ℝ → ℝ → ℝ := fun _ _ ↦ lam
  let N : ℝ → ℝ := fun t ↦ Real.exp (lam * t)
  have hN : HasPopulationGrowth b₀ N := by
    rw [hasPopulationGrowth_iff]
    refine ⟨by simp [N], continuousOn_const, fun _ _ _ _ ↦ hlam.le, fun t _ ↦ ?_⟩
    have hd : HasDerivAt N (lam * N t) t :=
      ((hasDerivAt_id t).const_mul lam).exp.congr_deriv (by
        change Real.exp (lam * t) * (lam * 1) = lam * Real.exp (lam * t)
        ring)
    exact hd.hasDerivWithinAt
  have hN_inf : Tendsto N atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlam)
  have hbase := tendsto_inv_smul_integral_deriv_smul_zero hN hN_inf hg_loc hM hg_lim
  have hbase' := hbase.const_smul lam⁻¹
  rw [smul_zero] at hbase'
  refine hbase'.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
  have heq : (N t)⁻¹ • ∫ s in (0 : ℝ)..t, deriv N s • g s =
      lam • ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) • g s := by
    have hderiv (s : ℝ) : deriv N s = lam * Real.exp (lam * s) :=
      (((hasDerivAt_id s).const_mul lam).exp.congr_deriv (by
        change Real.exp (lam * s) * (lam * 1) = lam * Real.exp (lam * s); ring)).deriv
    calc (N t)⁻¹ • ∫ s in (0 : ℝ)..t, deriv N s • g s
        = (N t)⁻¹ • ∫ s in (0 : ℝ)..t, lam • (Real.exp (lam * s) • g s) := by
            congr 1
            refine intervalIntegral.integral_congr fun s _ ↦ ?_
            rw [hderiv s, ← smul_smul]
      _ = (N t)⁻¹ • (lam • ∫ s in (0 : ℝ)..t, Real.exp (lam * s) • g s) := by
            rw [intervalIntegral.integral_smul]
      _ = lam • ((N t)⁻¹ • ∫ s in (0 : ℝ)..t, Real.exp (lam * s) • g s) := smul_comm _ _ _
      _ = lam • ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) • g s := by
            congr 1
            rw [← intervalIntegral.integral_smul]
            refine intervalIntegral.integral_congr fun s _ ↦ ?_
            rw [smul_smul]
            congr 1
            simp only [N]
            rw [← Real.exp_neg, ← Real.exp_add]
            congr 1
            ring
  rw [heq, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]

/-- Consequence (ii), part 2: for `lam > 0`, `α > 0`, and `‖g s‖ ≤ C₀ * (1 + s) ^ (-α)` for
`s ≥ 0`, the exponential convolution satisfies `‖∫_0^t exp(-lam * (t - s)) • g s ds‖ = O(t^{-α})`
as `t → ∞`. -/
theorem isBigO_integral_exp_neg_mul_rpow {lam α C₀ : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    {g : ℝ → EuclideanSpace ℝ (Fin d)} (hg_loc : LocallyIntegrableOn g (Ici 0))
    (hg_bound : ∀ s ≥ (0 : ℝ), ‖g s‖ ≤ C₀ * (1 + s) ^ (-α)) :
    (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) • g s) =O[atTop]
      fun t ↦ t ^ (-α) := by
  obtain ⟨C, hC, hconv⟩ := ODE.exists_integral_exp_neg_mul_one_add_rpow_neg_le hlam hα.le
  rw [Asymptotics.isBigO_iff]
  refine ⟨max C₀ 0 * C, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 ≤ t := by linarith
  have hg_int : IntervalIntegrable (fun s ↦ Real.exp (-lam * (t - s)) • g s) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
    have hgon : IntegrableOn g (Ioc 0 t) :=
      (hg_loc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hexp_cont : Continuous (fun s ↦ Real.exp (-lam * (t - s))) := by fun_prop
    refine (hgon.norm.const_mul 1).mono'
      ((hexp_cont.aestronglyMeasurable).smul hgon.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hexp_le : Real.exp (-lam * (t - s)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [hs.2])
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hexp_le
  have hmaj_cont : ContinuousOn (fun s ↦ max C₀ 0 * (Real.exp (-lam * (t - s)) * (1 + s) ^ (-α)))
      (uIcc 0 t) := by
    rw [uIcc_of_le ht0]
    refine continuousOn_const.mul ((Continuous.continuousOn (by fun_prop)).mul ?_)
    exact (continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
      Or.inl (by dsimp; linarith [hs.1])
  have h1 : ‖∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) • g s‖ ≤
      ∫ s in (0 : ℝ)..t, max C₀ 0 * (Real.exp (-lam * (t - s)) * (1 + s) ^ (-α)) := by
    refine (intervalIntegral.norm_integral_le_integral_norm ht0).trans ?_
    refine intervalIntegral.integral_mono_on ht0 hg_int.norm hmaj_cont.intervalIntegrable
      fun s hs ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((hg_bound s hs.1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (by linarith [hs.1]) _)))
      (Real.exp_pos _).le
  have hsymm : ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * (1 + s) ^ (-α) =
      ∫ τ in (0 : ℝ)..t, Real.exp (-lam * τ) * (1 + t - τ) ^ (-α) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun τ ↦ Real.exp (-lam * τ) * (1 + t - τ) ^ (-α)) t (a := (0 : ℝ)) (b := t)
    simp only [sub_zero, sub_self] at hcomp
    calc ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * (1 + s) ^ (-α)
        = ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * (1 + t - (t - s)) ^ (-α) :=
          intervalIntegral.integral_congr fun s _ ↦ by congr 2; ring
      _ = ∫ τ in (0 : ℝ)..t, Real.exp (-lam * τ) * (1 + t - τ) ^ (-α) := hcomp
  have h2 : (1 + t) ^ (-α) ≤ t ^ (-α) :=
    rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.2 hα.le)
  rw [intervalIntegral.integral_const_mul, hsymm] at h1
  rw [Real.norm_of_nonneg (rpow_nonneg ht0 _)]
  calc ‖∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) • g s‖
      ≤ max C₀ 0 * ∫ τ in (0 : ℝ)..t, Real.exp (-lam * τ) * (1 + t - τ) ^ (-α) := h1
    _ ≤ max C₀ 0 * (C * (1 + t) ^ (-α)) :=
        mul_le_mul_of_nonneg_left (hconv t ht0) (le_max_right _ _)
    _ = max C₀ 0 * C * (1 + t) ^ (-α) := by ring
    _ ≤ max C₀ 0 * C * t ^ (-α) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (le_max_right _ _) hC.le)

end C1PrimeCondition

section Examples

variable {d : ℕ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}

/-- **Example 1a (constant `X`)**: if `X(t, n) = X_c` and `N_∞ = ∞`, then `(C1)` holds. -/
theorem hasC1Asymptotic_const (hN : HasPopulationGrowth b N) (hN_inf : Tendsto N atTop atTop)
    (X_c : EuclideanSpace ℝ (Fin d)) :
    HasC1Asymptotic N (fun _ _ ↦ X_c) := by
  rw [hasC1Asymptotic_iff]
  have hint_fn : ContinuousOn (fun s ↦ b s (N s) * N s) (Ici 0) :=
    hN.continuousOn_rate.mul hN.continuousOn
  have hderiv_ae (t : ℝ) (ht : 0 ≤ t) :
      ∀ᵐ s ∂volume, s ∈ uIoc 0 t → deriv N s = b s (N s) * N s := by
    rw [uIoc_of_le ht]
    filter_upwards [volume.ae_ne 0] with s hsne hs
    exact (hN.hasDerivAt (lt_of_le_of_ne hs.1.le hsne.symm)).deriv
  have hIntN (t : ℝ) (ht : 0 ≤ t) : ∫ s in (0 : ℝ)..t, deriv N s = N t - N 0 := by
    rw [intervalIntegral.integral_congr_ae (hderiv_ae t ht)]
    have hc : ContinuousOn (fun s ↦ b s (N s) * N s) (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      exact hint_fn.mono Icc_subset_Ici_self
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (hN.continuousOn.mono fun s hs ↦ hs.1)
      (fun s hs ↦ hN.hasDerivAt hs.1) hc.intervalIntegrable
  have hlim0 : Tendsto (fun t ↦ -(N 0 / N t) • X_c) atTop (𝓝 0) := by
    have hr : Tendsto (fun t ↦ -(N 0 / N t)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hN_inf).neg
    simpa using hr.smul_const X_c
  refine hlim0.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [intervalIntegral.integral_smul_const, hIntN t ht, smul_smul, mul_sub,
    inv_mul_cancel₀ (hN.pos ht).ne', sub_smul, one_smul, sub_sub_cancel_left, ← neg_smul,
    inv_mul_eq_div]

/-- **Example 1b (eventually constant `X`)**: if `X(t, N_t) = X_c` for `t ≥ T₀` (with `X(·, N_·)`
continuous on `[0, T₀]`) and `N_∞ = ∞`, then `(C1)` holds. -/
theorem hasC1Asymptotic_eventuallyConst (hN : HasPopulationGrowth b N)
    (hN_inf : Tendsto N atTop atTop) {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (X_c : EuclideanSpace ℝ (Fin d))
    (hX_cont : ContinuousOn (fun t ↦ X t (N t)) (Icc 0 T₀))
    (hX_const : ∀ t ≥ T₀, X t (N t) = X_c) :
    HasC1Asymptotic N X := by
  rw [hasC1Asymptotic_iff]
  have hint_fn : ContinuousOn (fun s ↦ b s (N s) * N s) (Ici 0) :=
    hN.continuousOn_rate.mul hN.continuousOn
  have hderiv_ae (a b' : ℝ) (ha : 0 ≤ a) (hab : a ≤ b') :
      ∀ᵐ s ∂volume, s ∈ uIoc a b' → deriv N s = b s (N s) * N s := by
    rw [uIoc_of_le hab]
    filter_upwards [volume.ae_ne 0] with s hsne hs
    exact (hN.hasDerivAt (lt_of_le_of_ne (ha.trans hs.1.le) hsne.symm)).deriv
  have hint_X0 : IntervalIntegrable (fun s ↦ deriv N s • X s (N s)) volume 0 T₀ := by
    have hc' : ContinuousOn (fun s ↦ (b s (N s) * N s) • X s (N s)) (uIcc 0 T₀) := by
      rw [uIcc_of_le hT₀]
      exact (hint_fn.mono Icc_subset_Ici_self).fun_smul hX_cont
    refine hc'.intervalIntegrable.congr_ae ?_
    exact (ae_restrict_iff' measurableSet_uIoc).2
      ((hderiv_ae 0 T₀ le_rfl hT₀).mono fun s hs hsm ↦ by simp only [(hs hsm).symm])
  have hint_N (a b' : ℝ) (ha : 0 ≤ a) (hab : a ≤ b') :
      ∫ s in a..b', deriv N s = N b' - N a := by
    rw [intervalIntegral.integral_congr_ae (hderiv_ae a b' ha hab)]
    have hc' : ContinuousOn (fun s ↦ b s (N s) * N s) (uIcc a b') := by
      rw [uIcc_of_le hab]
      exact hint_fn.mono fun s hs ↦ ha.trans hs.1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hN.continuousOn.mono fun s hs ↦ ha.trans hs.1)
      (fun s hs ↦ hN.hasDerivAt (lt_of_le_of_lt ha hs.1)) hc'.intervalIntegrable
  set I₀ : EuclideanSpace ℝ (Fin d) := ∫ s in (0 : ℝ)..T₀, deriv N s • X s (N s)
  have hlim : Tendsto (fun t ↦ (N t)⁻¹ • (I₀ - N T₀ • X_c)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hN_inf).smul_const (I₀ - N T₀ • X_c)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop T₀] with t ht
  have hint_tail : IntervalIntegrable (fun s ↦ deriv N s • X s (N s)) volume T₀ t := by
    have h1 : ContinuousOn (fun s ↦ b s (N s) * N s) (Icc T₀ t) :=
      hint_fn.mono fun s hs ↦ hT₀.trans hs.1
    have hc' : ContinuousOn (fun s ↦ (b s (N s) * N s) • X_c) (uIcc T₀ t) := by
      rw [uIcc_of_le ht]
      exact h1.fun_smul continuousOn_const
    refine hc'.intervalIntegrable.congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
    refine (hderiv_ae T₀ t hT₀ ht).mono fun s hs hsm ↦ ?_
    have hsT₀ : T₀ ≤ s := by
      rw [uIoc_of_le ht] at hsm; exact hsm.1.le
    simp only [hs hsm, hX_const s hsT₀]
  have hsplit : ∫ s in (0 : ℝ)..t, deriv N s • X s (N s) =
      I₀ + ∫ s in T₀..t, deriv N s • X s (N s) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_X0 hint_tail).symm
  have htail_val : ∫ s in T₀..t, deriv N s • X s (N s) = (N t - N T₀) • X_c := by
    have hcongr : ∫ s in T₀..t, deriv N s • X s (N s) = ∫ s in T₀..t, deriv N s • X_c := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      rw [hX_const s hs.1]
    rw [hcongr, intervalIntegral.integral_smul_const, hint_N T₀ t hT₀ ht]
  rw [hX_const t ht, hsplit, htail_val]
  refine (calc (N t)⁻¹ • (I₀ + (N t - N T₀) • X_c) - X_c
      = (N t)⁻¹ • I₀ + (((N t)⁻¹ * N t) • X_c - X_c) - ((N t)⁻¹ * N T₀) • X_c := by module
    _ = (N t)⁻¹ • I₀ + (X_c - X_c) - ((N t)⁻¹ * N T₀) • X_c := by
        rw [inv_mul_cancel₀ (hN.pos (hT₀.trans ht)).ne', one_smul]
    _ = (N t)⁻¹ • (I₀ - N T₀ • X_c) := by module).symm

/-- **Example 2 (oscillatory mean under exponential growth)**:
`∫_0^t sin s * exp (-(t - s)) ds = (sin t - cos t + exp (-t)) / 2`. -/
theorem integral_exp_sin_formula (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.sin s * Real.exp (-(t - s)) =
      (Real.sin t - Real.cos t + Real.exp (-t)) / 2 := by
  let F : ℝ → ℝ := fun s ↦ (Real.sin s - Real.cos s) * Real.exp (-(t - s)) / 2
  have hderiv (s : ℝ) : HasDerivAt F (Real.sin s * Real.exp (-(t - s))) s := by
    have hd1 : HasDerivAt (fun s ↦ Real.sin s - Real.cos s) (Real.cos s + Real.sin s) s := by
      simpa [sub_neg_eq_add] using (Real.hasDerivAt_sin s).fun_sub (Real.hasDerivAt_cos s)
    have hd2 : HasDerivAt (fun s ↦ Real.exp (-(t - s))) (Real.exp (-(t - s))) s := by
      have harg : HasDerivAt (fun s ↦ -(t - s)) 1 s := by
        simpa using ((hasDerivAt_id s).const_sub t).fun_neg
      simpa using harg.exp
    have hd := (hd1.mul hd2).div_const 2
    refine hd.congr_deriv ?_
    ring
  have hcont : Continuous (fun s ↦ Real.sin s * Real.exp (-(t - s))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    (hcont.intervalIntegrable 0 t)]
  simp only [F, sub_self, neg_zero, Real.exp_zero, mul_one, Real.sin_zero, Real.cos_zero,
    sub_zero, zero_sub]
  ring

/-- **Example 3 (generalized Dawson integral decay for `p > 1`)**: for every `p > 1` and `c > 0`,
`exp (-c * x ^ p) * ∫_0^x exp (c * t ^ p) dt → 0` as `x → ∞`. -/
theorem tendsto_generalizedDawson_zero {p c : ℝ} (hp : 1 < p) (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ Real.exp (-c * x ^ p) * ∫ t in (0 : ℝ)..x, Real.exp (c * t ^ p))
      atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  let δ : ℝ := 1 - (2 : ℝ) ^ (-p)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have h2p : (2 : ℝ) ^ (-p) < 1 := by
      rw [Real.rpow_neg zero_le_two]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hp0)
    linarith
  have hlim1 : Tendsto (fun x : ℝ ↦ (x / 2) * Real.exp (-c * δ * x ^ p)) atTop (𝓝 0) := by
    have hpoly : Tendsto (fun x : ℝ ↦ (x / 2) * (c * δ * x ^ p)⁻¹) atTop (𝓝 0) := by
      have heq : ∀ᶠ x : ℝ in atTop,
          (x / 2) * (c * δ * x ^ p)⁻¹ = (2 * c * δ)⁻¹ * x ^ (-(p - 1)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hrw : x * (x ^ p)⁻¹ = x ^ (-(p - 1)) := by
          rw [← Real.rpow_neg hx.le]
          calc x * x ^ (-p) = x ^ (1 : ℝ) * x ^ (-p) := by rw [Real.rpow_one]
            _ = x ^ (1 + -p) := (Real.rpow_add hx 1 (-p)).symm
            _ = x ^ (-(p - 1)) := by congr 1; ring
        calc (x / 2) * (c * δ * x ^ p)⁻¹
            = (2 * c * δ)⁻¹ * (x * (x ^ p)⁻¹) := by simp only [mul_inv]; ring
          _ = (2 * c * δ)⁻¹ * x ^ (-(p - 1)) := by rw [hrw]
      rw [tendsto_congr' heq]
      simpa using (tendsto_rpow_neg_atTop hp1).const_mul (2 * c * δ)⁻¹
    refine squeeze_zero_norm' ?_ hpoly
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
    have hexp : Real.exp (-c * δ * x ^ p) ≤ (c * δ * x ^ p)⁻¹ := by
      rw [show -c * δ * x ^ p = -(c * δ * x ^ p) by ring, Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (c * δ * x ^ p)])
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hlim2 : Tendsto (fun x : ℝ ↦ (c * p * (x / 2) ^ (p - 1))⁻¹) atTop (𝓝 0) := by
    have hinf : Tendsto (fun x : ℝ ↦ c * p * (x / 2) ^ (p - 1)) atTop atTop :=
      ((tendsto_rpow_atTop hp1).comp (tendsto_id.atTop_div_const two_pos)).const_mul_atTop
        (mul_pos hc hp0)
    exact tendsto_inv_atTop_zero.comp hinf
  refine squeeze_zero' ?_ ?_ (by simpa only [add_zero] using hlim1.add hlim2)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    refine mul_nonneg (Real.exp_pos _).le ?_
    exact intervalIntegral.integral_nonneg hx fun _ _ ↦ (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : 0 ≤ x := by linarith
    have hx2 : 0 ≤ x / 2 := by linarith
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (c * t ^ p)) (Icc 0 x) :=
      Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦ Or.inr (by linarith [ht.1])))
    have hc1 : ContinuousOn (fun t : ℝ ↦ Real.exp (c * t ^ p)) (uIcc 0 (x / 2)) := by
      rw [uIcc_of_le hx2]
      exact hcont.mono (Icc_subset_Icc_right (by linarith))
    have hc2 : ContinuousOn (fun t : ℝ ↦ Real.exp (c * t ^ p)) (uIcc (x / 2) x) := by
      rw [uIcc_of_le (by linarith : x / 2 ≤ x)]
      exact hcont.mono (Icc_subset_Icc_left (by linarith))
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (c * t ^ p)) volume 0 (x / 2) :=
      hc1.intervalIntegrable
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (c * t ^ p)) volume (x / 2) x :=
      hc2.intervalIntegrable
    have hsplit : ∫ t in (0 : ℝ)..x, Real.exp (c * t ^ p) =
        (∫ t in (0 : ℝ)..(x / 2), Real.exp (c * t ^ p)) +
          ∫ t in (x / 2)..x, Real.exp (c * t ^ p) :=
      (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    have hleft : Real.exp (-c * x ^ p) * ∫ t in (0 : ℝ)..(x / 2), Real.exp (c * t ^ p) ≤
        (x / 2) * Real.exp (-c * δ * x ^ p) := by
      have hmono : ∫ t in (0 : ℝ)..(x / 2), Real.exp (c * t ^ p) ≤
          ∫ _ in (0 : ℝ)..(x / 2), Real.exp (c * (x / 2) ^ p) :=
        intervalIntegral.integral_mono_on hx2 hi1 intervalIntegrable_const fun t ht ↦
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow ht.1 ht.2 hp0.le) hc.le)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      have hpow : (x / 2) ^ p = (2 : ℝ) ^ (-p) * x ^ p := by
        rw [Real.div_rpow hx0 zero_le_two, Real.rpow_neg zero_le_two, div_eq_mul_inv, mul_comm]
      have hexp_eq : Real.exp (-c * x ^ p) * Real.exp (c * (x / 2) ^ p) =
          Real.exp (-c * δ * x ^ p) := by
        rw [← Real.exp_add, hpow]
        congr 1; dsimp only [δ]; ring
      calc Real.exp (-c * x ^ p) * ∫ t in (0 : ℝ)..(x / 2), Real.exp (c * t ^ p)
          ≤ Real.exp (-c * x ^ p) * ((x / 2) * Real.exp (c * (x / 2) ^ p)) :=
            mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
        _ = (x / 2) * (Real.exp (-c * x ^ p) * Real.exp (c * (x / 2) ^ p)) := by ring
        _ = (x / 2) * Real.exp (-c * δ * x ^ p) := by rw [hexp_eq]
    have hright : Real.exp (-c * x ^ p) * ∫ t in (x / 2)..x, Real.exp (c * t ^ p) ≤
        (c * p * (x / 2) ^ (p - 1))⁻¹ := by
      have hK : 0 < c * p * (x / 2) ^ (p - 1) := by positivity
      have hd (t : ℝ) (ht : t ∈ uIcc (x / 2) x) :
          HasDerivAt (fun s ↦ Real.exp (c * s ^ p))
            (c * p * t ^ (p - 1) * Real.exp (c * t ^ p)) t := by
        rw [uIcc_of_le (by linarith)] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have h1 : HasDerivAt (fun s ↦ c * s ^ p) (c * (p * t ^ (p - 1))) t :=
          (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht0)).const_mul c
        simpa [mul_assoc, mul_comm, mul_left_comm] using h1.exp
      have hderiv_cont : ContinuousOn
          (fun t : ℝ ↦ c * p * t ^ (p - 1) * Real.exp (c * t ^ p)) (uIcc (x / 2) x) := by
        rw [uIcc_of_le (by linarith)]
        refine (continuousOn_const.mul ?_).mul (Real.continuous_exp.comp_continuousOn ?_)
        · exact continuousOn_id.rpow_const fun t ht ↦
            Or.inl (show id t ≠ 0 by dsimp; linarith [ht.1])
        · exact continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦
            Or.inl (show id t ≠ 0 by dsimp; linarith [ht.1]))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hderiv_cont.intervalIntegrable
      have hmono : ∫ t in (x / 2)..x, Real.exp (c * t ^ p) ≤
          ∫ t in (x / 2)..x,
            (c * p * (x / 2) ^ (p - 1))⁻¹ * (c * p * t ^ (p - 1) * Real.exp (c * t ^ p)) := by
        refine intervalIntegral.integral_mono_on (by linarith) hi2
          (hderiv_cont.intervalIntegrable.const_mul _) fun t ht ↦ ?_
        have hpow_le : (x / 2) ^ (p - 1) ≤ t ^ (p - 1) :=
          Real.rpow_le_rpow hx2 ht.1 hp1.le
        have hcoeff_le : c * p * (x / 2) ^ (p - 1) ≤ c * p * t ^ (p - 1) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
        have hone_le : 1 ≤ (c * p * (x / 2) ^ (p - 1))⁻¹ * (c * p * t ^ (p - 1)) := by
          rw [← div_eq_inv_mul, one_le_div hK]
          exact hcoeff_le
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hone_le (Real.exp_pos _).le
      rw [intervalIntegral.integral_const_mul, hftc] at hmono
      calc Real.exp (-c * x ^ p) * ∫ t in (x / 2)..x, Real.exp (c * t ^ p)
          ≤ Real.exp (-c * x ^ p) * ((c * p * (x / 2) ^ (p - 1))⁻¹ *
              (Real.exp (c * x ^ p) - Real.exp (c * (x / 2) ^ p))) :=
            mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
        _ ≤ Real.exp (-c * x ^ p) * ((c * p * (x / 2) ^ (p - 1))⁻¹ * Real.exp (c * x ^ p)) := by
            gcongr; linarith [Real.exp_pos (c * (x / 2) ^ p)]
        _ = (c * p * (x / 2) ^ (p - 1))⁻¹ * (Real.exp (-c * x ^ p) * Real.exp (c * x ^ p)) := by
            ring
        _ = (c * p * (x / 2) ^ (p - 1))⁻¹ := by
            rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hsplit, mul_add]
    exact add_le_add (by simpa only [neg_mul, mul_assoc] using hleft) hright

/-- Endpoint counterexample for the generalized Dawson remark at `p = 1`:
`F(1, x) = exp (-x) * ∫_0^x exp t dt = 1 - exp (-x)` converges to `1`, not `0`. -/
theorem not_tendsto_generalizedDawson_one_zero :
    ¬ Tendsto (fun x : ℝ ↦ Real.exp (-x ^ (1 : ℝ)) * ∫ t in (0 : ℝ)..x, Real.exp (t ^ (1 : ℝ)))
      atTop (𝓝 0) := by
  intro hlim
  have heq : ∀ x : ℝ,
      Real.exp (-x ^ (1 : ℝ)) * ∫ t in (0 : ℝ)..x, Real.exp (t ^ (1 : ℝ)) = 1 - Real.exp (-x) := by
    intro x
    simp only [Real.rpow_one, integral_exp, Real.exp_zero, mul_sub, ← Real.exp_add,
      neg_add_cancel, mul_one]
  have h1 : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-x)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have h01 := tendsto_nhds_unique (hlim.congr fun x ↦ heq x) h1
  norm_num at h01

/-- **Example 3 (hyper-exponential population growth)**: if `b t (N t) ≥ t ^ α` (`α > 0`) and
`‖d/ds X(s, N_s)‖ ≤ C` on `[0, ∞)`, then `(C1')` holds. -/
theorem hasC1PrimeAsymptotic_of_hyperExponential (hN : HasPopulationGrowth b N)
    {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (hb_ge : ∀ t ≥ (0 : ℝ), t ^ α ≤ b t (N t))
    {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    (hX_loc : LocallyIntegrableOn (fun s ↦ deriv (fun τ ↦ X τ (N τ)) s) (Ici 0))
    (hX_lip : ∀ t ≥ (0 : ℝ), ‖deriv (fun τ ↦ X τ (N τ)) t‖ ≤ C) :
    HasC1PrimeAsymptotic N X := by
  rw [hasC1PrimeAsymptotic_iff]
  have h1α : 1 < 1 + α := by linarith
  have hinv_pos : 0 < (1 + α)⁻¹ := by positivity
  have hdawson := tendsto_generalizedDawson_zero h1α hinv_pos
  have hlim : Tendsto (fun t : ℝ ↦ C * (Real.exp (-(1 + α)⁻¹ * t ^ (1 + α)) *
      ∫ s in (0 : ℝ)..t, Real.exp ((1 + α)⁻¹ * s ^ (1 + α)))) atTop (𝓝 0) := by
    simpa using hdawson.const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hint_X : IntervalIntegrable (fun s ↦ N s • deriv (fun τ ↦ X τ (N τ)) s) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    have hXon : IntegrableOn (fun s ↦ deriv (fun τ ↦ X τ (N τ)) s) (Ioc 0 t) :=
      (hX_loc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    refine (hXon.norm.const_mul (N t)).mono'
      ((hN.continuousOn.mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable
        measurableSet_Ioc |>.smul hXon.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_smul, Real.norm_of_nonneg (hN.pos hs.1.le).le]
    exact mul_le_mul_of_nonneg_right (hN.monotoneOn hs.1.le ht hs.2) (norm_nonneg _)
  have hint_maj : IntervalIntegrable (fun s ↦ C * N s) volume 0 t := by
    have hc : ContinuousOn (fun s ↦ C * N s) (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      exact (hN.continuousOn.mono Icc_subset_Ici_self).const_mul C
    exact hc.intervalIntegrable
  have hNs_le (s : ℝ) (hs : s ∈ Icc 0 t) :
      N s / N t ≤ Real.exp ((1 + α)⁻¹ * (s ^ (1 + α) - t ^ (1 + α))) := by
    have hdiv : N s / N t = Real.exp (-(∫ r in s..t, b r (N r))) := by
      rw [← inv_div, hN.div_eq_exp_integral hs.1 ht, ← Real.exp_neg]
    rw [hdiv]
    apply Real.exp_le_exp.2
    have hpow_int : ∫ r in s..t, r ^ α = (t ^ (1 + α) - s ^ (1 + α)) / (1 + α) := by
      have hst : s ≤ t := hs.2
      have hd (r : ℝ) (hr : r ∈ uIcc s t) :
          HasDerivAt (fun u ↦ (1 + α)⁻¹ * u ^ (1 + α)) (r ^ α) r := by
        rw [uIcc_of_le hst] at hr
        have hdu := (Real.hasDerivAt_rpow_const (x := r) (p := 1 + α)
          (Or.inr (by linarith))).const_mul (1 + α)⁻¹
        refine hdu.congr_deriv ?_
        rw [show 1 + α - 1 = α by ring, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
      have hc : ContinuousOn (fun r : ℝ ↦ r ^ α) (uIcc s t) := by
        rw [uIcc_of_le hst]
        exact continuousOn_id.rpow_const fun r hr ↦ Or.inr (by linarith [hr.1])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
      ring
    have hmono : ∫ r in s..t, r ^ α ≤ ∫ r in s..t, b r (N r) := by
      have hc1 : ContinuousOn (fun r : ℝ ↦ r ^ α) (uIcc s t) := by
        rw [uIcc_of_le hs.2]
        exact continuousOn_id.rpow_const fun r hr ↦ Or.inr (by linarith [hr.1])
      have hc2 : ContinuousOn (fun r ↦ b r (N r)) (uIcc s t) := by
        rw [uIcc_of_le hs.2]
        exact hN.continuousOn_rate.mono fun r hr ↦ hs.1.trans hr.1
      refine intervalIntegral.integral_mono_on hs.2 hc1.intervalIntegrable hc2.intervalIntegrable
        fun r hr ↦ hb_ge r (hs.1.trans hr.1)
    rw [hpow_int, div_eq_inv_mul] at hmono
    linarith
  have hNt : 0 < N t := hN.pos ht
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hNt.le), inv_mul_eq_div]
  have hc_div : ContinuousOn (fun s ↦ N s / N t) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    exact (hN.continuousOn.mono Icc_subset_Ici_self).div_const _
  have hc_exp : ContinuousOn (fun s ↦ Real.exp ((1 + α)⁻¹ * (s ^ (1 + α) - t ^ (1 + α))))
      (uIcc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))).sub
        continuous_const))).continuousOn
  calc ‖∫ s in (0 : ℝ)..t, N s • deriv (fun τ ↦ X τ (N τ)) s‖ / N t
      ≤ (∫ s in (0 : ℝ)..t, ‖N s • deriv (fun τ ↦ X τ (N τ)) s‖) / N t :=
        div_le_div_of_nonneg_right (intervalIntegral.norm_integral_le_integral_norm ht) hNt.le
    _ ≤ (∫ s in (0 : ℝ)..t, C * N s) / N t := by
        refine div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on ht hint_X.norm hint_maj
          fun s hs ↦ ?_) hNt.le
        rw [norm_smul, Real.norm_of_nonneg (hN.pos hs.1).le, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hX_lip s hs.1) (hN.pos hs.1).le
    _ = C * ∫ s in (0 : ℝ)..t, N s / N t := by
        rw [intervalIntegral.integral_const_mul, mul_div_assoc, ← intervalIntegral.integral_div]
    _ ≤ C * ∫ s in (0 : ℝ)..t, Real.exp ((1 + α)⁻¹ * (s ^ (1 + α) - t ^ (1 + α))) :=
        mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on ht hc_div.intervalIntegrable hc_exp.intervalIntegrable
            hNs_le)
          hC
    _ = C * (Real.exp (-(1 + α)⁻¹ * t ^ (1 + α)) *
          ∫ s in (0 : ℝ)..t, Real.exp ((1 + α)⁻¹ * s ^ (1 + α))) := by
        congr 1
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [← Real.exp_add]
        congr 1; ring

/-- **Example 4 (population-dependent incoming profile `X(N_t)`)**: if `X t n = X₀ n` with
`X₀ : ℝ → ℝ^d` differentiable on `[N 0, ∞)` satisfying `‖deriv X₀ n‖ ≤ C * n ^ (-1 - ε)` (`ε > 0`),
and `N_∞ = ∞`, then `(C1')` holds. -/
theorem hasC1PrimeAsymptotic_of_comp_population (hN : HasPopulationGrowth b N)
    (hN_inf : Tendsto N atTop atTop) {X₀ : ℝ → EuclideanSpace ℝ (Fin d)}
    {C ε : ℝ} (hε : 0 < ε)
    (hX₀_diff : ∀ n ≥ N 0, DifferentiableAt ℝ X₀ n)
    (hX₀_cont : ContinuousOn (deriv X₀) (Ici (N 0)))
    (hX₀_bound : ∀ n ≥ N 0, ‖deriv X₀ n‖ ≤ C * n ^ (-1 - ε)) :
    HasC1PrimeAsymptotic N (fun _ n ↦ X₀ n) := by
  rw [hasC1PrimeAsymptotic_iff]
  have hrN : ContinuousOn (fun s ↦ b s (N s) * N s) (Ici 0) :=
    hN.continuousOn_rate.mul hN.continuousOn
  have hae (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ s ∂volume, s ∈ uIoc 0 t →
      deriv (fun τ ↦ X₀ (N τ)) s = (b s (N s) * N s) • deriv X₀ (N s) := by
    rw [uIoc_of_le ht]; filter_upwards [volume.ae_ne 0] with s hsne hs
    exact ((hX₀_diff (N s) (hN.le_self hs.1.le)).hasDerivAt.scomp s
      (hN.hasDerivAt (lt_of_le_of_ne hs.1.le hsne.symm))).deriv
  have hc_dX : ContinuousOn (fun s ↦ (b s (N s) * N s) • deriv X₀ (N s)) (Ici 0) :=
    hrN.fun_smul (hX₀_cont.comp hN.continuousOn fun s hs ↦ hN.le_self hs)
  have hint_fn (t : ℝ) (ht : 0 ≤ t) : ∫ s in (0 : ℝ)..t, (b s (N s) * N s) * (N s) ^ (-ε) =
      if ε = 1 then Real.log (N t / N 0) else (N t ^ (1 - ε) - N 0 ^ (1 - ε)) / (1 - ε) := by
    have hcr : ContinuousOn (fun s ↦ (b s (N s) * N s) * (N s) ^ (-ε)) (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      exact (hrN.mono Icc_subset_Ici_self).mul
        ((hN.continuousOn.mono Icc_subset_Ici_self).rpow_const fun s hs ↦ Or.inl (hN.pos hs.1).ne')
    split_ifs with hε1
    · subst hε1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
        ((hN.continuousOn.mono Icc_subset_Ici_self).log fun s hs ↦ (hN.pos hs.1).ne')
        (fun s hs ↦ ((hN.hasDerivAt hs.1).log (hN.pos hs.1.le).ne').congr_deriv
          (by rw [Real.rpow_neg_one, div_eq_mul_inv]))
        hcr.intervalIntegrable, Real.log_div (hN.pos ht).ne' hN.zero_pos.ne']
    · have hd : ∀ s ∈ Ioo 0 t, HasDerivAt (fun τ ↦ (1 - ε)⁻¹ * N τ ^ (1 - ε))
          ((b s (N s) * N s) * N s ^ (-ε)) s := fun s hs ↦
        (((hN.hasDerivAt hs.1).rpow_const (p := 1 - ε)
          (Or.inl (hN.pos hs.1.le).ne')).const_mul (1 - ε)⁻¹).congr_deriv (by
            have h1ε : 1 - ε ≠ 0 := sub_ne_zero.2 (Ne.symm hε1)
            rw [show 1 - ε - 1 = -ε by ring]; field_simp [h1ε])
      have hsub : ∫ s in (0 : ℝ)..t, (b s (N s) * N s) * N s ^ (-ε) =
          (1 - ε)⁻¹ * N t ^ (1 - ε) - (1 - ε)⁻¹ * N 0 ^ (1 - ε) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (continuousOn_const.fun_mul
          ((hN.continuousOn.mono Icc_subset_Ici_self).rpow_const fun s hs ↦
            Or.inl (hN.pos hs.1).ne')) hd hcr.intervalIntegrable
      rw [hsub]; ring
  have hlim : Tendsto (fun t ↦ C * (N t)⁻¹ * (if ε = 1 then Real.log (N t / N 0)
      else (N t ^ (1 - ε) - N 0 ^ (1 - ε)) / (1 - ε))) atTop (𝓝 0) := by
    split_ifs with hε1
    · have h1 : Tendsto (fun u : ℝ ↦ Real.log (u / N 0) / u) atTop (𝓝 0) := by
        have hq : ∀ᶠ u : ℝ in atTop,
            Real.log (u / N 0) / u = Real.log u / u - Real.log (N 0) / u := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
          rw [Real.log_div hu.ne' hN.zero_pos.ne', sub_div]
        rw [tendsto_congr' hq]
        simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.sub
          (tendsto_const_nhds.div_atTop tendsto_id)
      simpa [mul_div_assoc', div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        (h1.comp hN_inf).const_mul C
    · have hq : ∀ᶠ t : ℝ in atTop,
          (N t)⁻¹ * ((N t ^ (1 - ε) - N 0 ^ (1 - ε)) / (1 - ε)) =
            (1 - ε)⁻¹ * (N t ^ (-ε) - N 0 ^ (1 - ε) * (N t)⁻¹) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hNt : 0 < N t := hN.pos ht
        have hrw : (N t)⁻¹ * N t ^ (1 - ε) = N t ^ (-ε) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hNt, show -1 + (1 - ε) = -ε by ring]
        calc (N t)⁻¹ * ((N t ^ (1 - ε) - N 0 ^ (1 - ε)) / (1 - ε))
            = (1 - ε)⁻¹ * ((N t)⁻¹ * N t ^ (1 - ε) - N 0 ^ (1 - ε) * (N t)⁻¹) := by ring
          _ = _ := by rw [hrw]
      have hpow : Tendsto (fun t ↦ (N t)⁻¹ * ((N t ^ (1 - ε) - N 0 ^ (1 - ε)) / (1 - ε)))
          atTop (𝓝 0) := by
        rw [tendsto_congr' hq]
        simpa using (((tendsto_rpow_neg_atTop hε).comp hN_inf).sub
          ((tendsto_inv_atTop_zero.comp hN_inf).const_mul (N 0 ^ (1 - ε)))).const_mul (1 - ε)⁻¹
      simpa [mul_assoc] using hpow.const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hc_prod : ContinuousOn (fun s ↦ N s • ((b s (N s) * N s) • deriv X₀ (N s))) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    exact (hN.continuousOn.mono Icc_subset_Ici_self).fun_smul (hc_dX.mono Icc_subset_Ici_self)
  have hmaj : IntervalIntegrable (fun s ↦ C * ((b s (N s) * N s) * N s ^ (-ε))) volume 0 t := by
    have hc : ContinuousOn (fun s ↦ (b s (N s) * N s) * N s ^ (-ε)) (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      exact (hrN.mono Icc_subset_Ici_self).mul
        ((hN.continuousOn.mono Icc_subset_Ici_self).rpow_const fun s hs ↦ Or.inl (hN.pos hs.1).ne')
    exact (hc.const_mul C).intervalIntegrable
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hN.pos ht).le), ← hint_fn t ht]
  have hbd : ‖∫ s in (0 : ℝ)..t, N s • deriv (fun τ ↦ X₀ (N τ)) s‖ ≤
      C * ∫ s in (0 : ℝ)..t, (b s (N s) * N s) * N s ^ (-ε) := by
    rw [← intervalIntegral.integral_const_mul]
    calc ‖∫ s in (0 : ℝ)..t, N s • deriv (fun τ ↦ X₀ (N τ)) s‖
        ≤ ∫ s in (0 : ℝ)..t, ‖N s • deriv (fun τ ↦ X₀ (N τ)) s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
      _ = ∫ s in (0 : ℝ)..t, ‖N s • ((b s (N s) * N s) • deriv X₀ (N s))‖ :=
          intervalIntegral.integral_congr_ae ((hae t ht).mono fun s hs hsm ↦ by rw [hs hsm])
      _ ≤ ∫ s in (0 : ℝ)..t, C * ((b s (N s) * N s) * N s ^ (-ε)) := by
          refine intervalIntegral.integral_mono_on ht hc_prod.intervalIntegrable.norm hmaj
            fun s hs ↦ ?_
          have hNs : 0 < N s := hN.pos hs.1
          have hbn : 0 ≤ b s (N s) * N s := mul_nonneg (hN.rate_nonneg hs.1) hNs.le
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hNs.le, Real.norm_of_nonneg hbn]
          have hrpow : N s * N s ^ (-1 - ε) = N s ^ (-ε) := by
            calc N s * N s ^ (-1 - ε) = N s ^ (1 : ℝ) * N s ^ (-1 - ε) := by rw [Real.rpow_one]
              _ = N s ^ (1 + (-1 - ε)) := (Real.rpow_add hNs 1 (-1 - ε)).symm
              _ = N s ^ (-ε) := by congr 1; ring
          calc N s * ((b s (N s) * N s) * ‖deriv X₀ (N s)‖)
              ≤ N s * ((b s (N s) * N s) * (C * N s ^ (-1 - ε))) := by
                gcongr; exact hX₀_bound (N s) (hN.le_self hs.1)
            _ = C * ((b s (N s) * N s) * N s ^ (-ε)) := by rw [← hrpow]; ring
  calc (N t)⁻¹ * ‖∫ s in (0 : ℝ)..t, N s • deriv (fun τ ↦ X₀ (N τ)) s‖
      ≤ (N t)⁻¹ * (C * ∫ s in (0 : ℝ)..t, (b s (N s) * N s) * N s ^ (-ε)) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.2 (hN.pos ht).le)
    _ = C * (N t)⁻¹ * ∫ s in (0 : ℝ)..t, (b s (N s) * N s) * N s ^ (-ε) := by ring

/-- **Erratum counterexample for Section 4, Example 4**: when `N_∞ < ∞` (`N t = 2 - exp (-t)`),
`X₀ n = !₂[-n⁻¹]` satisfies `‖deriv X₀ n‖ ≤ 1 * n ^ (-1 - 1)` for all `n ≥ N 0`, yet
`(N t)⁻¹ • ∫_0^t N s • deriv (X₀ ∘ N) s ds → (2⁻¹ * Real.log 2) • !₂[1] ≠ 0`, so `(C1')` fails.
(In addition, the paper's bound `(C / (1 - ε)) N_t^(-ε)` is undefined at `ε = 1` and drops
`- N₀^(1 - ε)` for `ε > 1`.) -/
theorem not_hasC1PrimeAsymptotic_of_comp_population_bdd :
    ∃ (b : ℝ → ℝ → ℝ) (N : ℝ → ℝ) (X₀ : ℝ → EuclideanSpace ℝ (Fin 1)) (C ε : ℝ),
      HasPopulationGrowth b N ∧ BddAbove (N '' Ici 0) ∧ 0 < C ∧ 0 < ε ∧
      (∀ n ≥ N 0, DifferentiableAt ℝ X₀ n) ∧
      ContinuousOn (deriv X₀) (Ici (N 0)) ∧
      (∀ n ≥ N 0, ‖deriv X₀ n‖ ≤ C * n ^ (-1 - ε)) ∧
      ¬ HasC1PrimeAsymptotic N (fun _ n ↦ X₀ n) := by
  let b : ℝ → ℝ → ℝ := fun t _ ↦ Real.exp (-t) / (2 - Real.exp (-t))
  let N : ℝ → ℝ := fun t ↦ 2 - Real.exp (-t)
  let e₁ : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]
  let X₀ : ℝ → EuclideanSpace ℝ (Fin 1) := fun n ↦ (-n⁻¹) • e₁
  have he₁ : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [e₁]
    nlinarith [norm_nonneg e₁]
  have hden : ∀ t ≥ (0 : ℝ), 1 ≤ N t := fun t ht ↦ by
    dsimp [N]; linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 ht)]
  have hN : HasPopulationGrowth b N := (hasPopulationGrowth_iff _ _).2 ⟨by dsimp [N]; norm_num,
    (Real.continuous_exp.comp continuous_fst.neg).continuousOn.div
      (continuousOn_const.sub (Real.continuous_exp.comp continuous_fst.neg).continuousOn)
      fun p hp ↦ by dsimp; linarith [hden p.1 hp.1],
    fun t ht _ _ ↦ div_nonneg (Real.exp_pos _).le (by linarith [hden t ht]), fun t ht ↦
      (((hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id t).fun_neg.exp).congr_deriv
        (by dsimp [id]; ring) : HasDerivAt N (Real.exp (-t)) t).hasDerivWithinAt.congr_deriv
        (by dsimp [b, N]; field_simp [(by linarith [hden t ht] : 2 - Real.exp (-t) ≠ 0)])⟩
  have hN0 : N 0 = 1 := by dsimp [N]; norm_num
  have hXd (n : ℝ) (hn : 1 ≤ n) : HasDerivAt X₀ (n⁻¹ ^ 2 • e₁) n :=
    (((hasDerivAt_inv (by linarith)).fun_neg).smul_const e₁).congr_deriv (by simp)
  have hXc : ContinuousOn (deriv X₀) (Ici (N 0)) := by
    rw [hN0]; exact (((continuousOn_id.inv₀ fun n (hn : 1 ≤ n) ↦ by dsimp; linarith).pow 2).smul
      continuousOn_const).congr fun n hn ↦ (hXd n hn).deriv
  have hXb (n : ℝ) (hn : N 0 ≤ n) : ‖deriv X₀ n‖ ≤ 1 * n ^ (-1 - (1 : ℝ)) := by
    rw [hN0] at hn
    rw [(hXd n hn).deriv, norm_smul, he₁, mul_one, Real.norm_of_nonneg (sq_nonneg _), one_mul,
      show (-1 - (1 : ℝ)) = (-2 : ℝ) by ring, Real.rpow_neg (by linarith),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
  have hNlim : Tendsto N atTop (𝓝 2) := by
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  refine ⟨b, N, X₀, 1, 1, hN, ⟨2, by rintro _ ⟨t, _, rfl⟩; linarith [Real.exp_pos (-t)]⟩,
    zero_lt_one, zero_lt_one, fun n hn ↦ (hXd n (hN0 ▸ hn)).differentiableAt, hXc, hXb,
    fun hC1 ↦ ?_⟩
  rw [hasC1PrimeAsymptotic_iff] at hC1
  have heq : ∀ᶠ t : ℝ in atTop,
      (N t)⁻¹ • ∫ s in (0 : ℝ)..t, N s • deriv (fun τ ↦ X₀ (N τ)) s =
        ((N t)⁻¹ * Real.log (N t)) • e₁ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hae : ∀ᵐ s ∂volume, s ∈ uIoc 0 t → N s • deriv (fun τ ↦ X₀ (N τ)) s = b s (N s) • e₁ := by
      rw [uIoc_of_le ht]; filter_upwards [volume.ae_ne 0] with s hsne hs
      have hNs0 : N s ≠ 0 := (hN.pos hs.1.le).ne'
      have hc : HasDerivAt (fun τ ↦ X₀ (N τ)) ((b s (N s) * N s) • (N s)⁻¹ ^ 2 • e₁) s :=
        (hXd (N s) (hN0 ▸ hN.le_self hs.1.le)).scomp s
          (hN.hasDerivAt (lt_of_le_of_ne hs.1.le hsne.symm))
      rw [hc.deriv, smul_smul, smul_smul]; dsimp only [b, N]; congr 1; field_simp [hNs0]
    have hlog : ∫ s in (0 : ℝ)..t, b s (N s) = Real.log (N t) := by
      have hcr : ContinuousOn (fun s ↦ b s (N s)) (uIcc 0 t) := by
        rw [uIcc_of_le ht]; exact hN.continuousOn_rate.mono Icc_subset_Ici_self
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
        ((hN.continuousOn.mono Icc_subset_Ici_self).log fun s hs ↦ (hN.pos hs.1).ne')
        (fun s hs ↦ ((hN.hasDerivAt hs.1).log (hN.pos hs.1.le).ne').congr_deriv
          (by have h := (hN.pos hs.1.le).ne'; field_simp [h]))
        hcr.intervalIntegrable, hN0, Real.log_one, sub_zero]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_smul_const, hlog,
      smul_smul]
  have hnorm0 := congrArg norm (tendsto_nhds_unique (hC1.congr' heq)
    (((hNlim.inv₀ two_ne_zero).mul ((Real.continuousAt_log two_ne_zero).tendsto.comp hNlim)).smul
      tendsto_const_nhds))
  rw [norm_zero, norm_smul, he₁, mul_one, Real.norm_of_nonneg (mul_nonneg (by positivity)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)] at hnorm0
  linarith [mul_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))]

end Examples

end Papers.arxiv_2505_19791
