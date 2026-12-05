module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihan Wang, Vladimir Shikhman, "Ramsey
   model of optimal growth with Allee effect", arXiv:2509.14876v1,
   https://arxiv.org/abs/2509.14876v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14876.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2509_14876.AlleePopulation

/-!
# Ramsey Optimal Growth with Allee Effect: Long-Run Equilibrium Dichotomy

Formalization of the asymptotic population growth-rate limits, Barbălat-style derivative-limit
lemmas, and the long-run equilibrium dichotomy, Case I boundary selection, and Case II
transversality selection from Section 3.3 of Wang and Shikhman (*"Ramsey model of optimal growth
with Allee effect"*, `arXiv:2509.14876v1`), proved in generalized `_of_exists` form (requiring
only existence of the Solow and Ramsey steady states) and specialized to Inada production
functions.

## Main declarations

- `tendsto_alleeGrowthRate_of_isAlleePopulationOn`,
  `bounded_on_Ici_of_continuousOn_of_tendsto`, `eq_zero_of_tendsto_of_hasDerivAt_tendsto`,
  `consumption_eq_mul_exp_integral`
- `steadyState_capital_pos_of_tendsto_of_exists`, `steadyState_capital_pos_of_tendsto`
- `ramsey_tendsto_steadyState_dichotomy_of_exists`, `ramsey_tendsto_steadyState_dichotomy`,
  `caseII_steadyState_consumption_pos_of_exists`,
  `ramsey_tendsto_steadyState_dichotomy'_of_exists`, `ramsey_tendsto_steadyState_dichotomy'`
- `ramsey_tendsto_steadyState_caseI_of_exists`, `ramsey_tendsto_steadyState_caseI`
- `ramsey_tendsto_steadyState_caseII_of_exists`, `ramsey_tendsto_steadyState_caseII`

## Source correspondence

* `AIMS_template.tex`: Section 3.3 (`\label{T-uni}`, Remarks 3.4 &
  3.5).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped intervalIntegral Topology

namespace Papers.arxiv_2509_14876

/-! ## Allee Population Asymptotics and Barbălat Derivative-Limit Helpers -/

/-- Asymptotic convergence of the Allee per-capita growth rate `alleeGrowthRate A (L t)`:
if `L 0 < A.N`, then `alleeGrowthRate A (L t) → -A.r` as `t → ∞`; if `A.N ≤ L 0`, then
`alleeGrowthRate A (L t) → 0` as `t → ∞`. -/
theorem tendsto_alleeGrowthRate_of_isAlleePopulationOn
    {A : AlleeParams} {L : ℝ → ℝ} (hL : IsAlleePopulationOn A L 0) :
    Tendsto (fun t ↦ alleeGrowthRate A (L t)) atTop
      (𝓝 (if L 0 < A.N then -A.r else 0)) := by
  split_ifs with hlt
  · exact (alleeGrowthRate_of_lt_N hL hlt).2.2.2
  · rcases eq_or_lt_of_le (le_of_not_gt hlt) with hEqN | hgtN
    · exact tendsto_const_nhds.congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
          (alleeGrowthRate_of_eq_N_or_eq_M hL (Or.inl hEqN.symm) t ht).symm)
    · rcases lt_trichotomy (L 0) A.M with hltM | hEqM | hgtM
      · rcases le_or_gt (L 0) ((A.N + A.M) / 2) with hm | hm
        · exact (alleeGrowthRate_of_N_lt_le_midpoint hL hgtN hm).2.2
        · exact (alleeGrowthRate_of_midpoint_lt_lt_M hL hm hltM).2.2
      · exact tendsto_const_nhds.congr'
          ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
            (alleeGrowthRate_of_eq_N_or_eq_M hL (Or.inr hEqM) t ht).symm)
      · exact (alleeGrowthRate_of_M_lt hL hgtM).2.2.2

/-- Any function continuous on `[0, ∞)` with a finite limit at `+∞` is bounded on `[0, ∞)`. -/
theorem bounded_on_Ici_of_continuousOn_of_tendsto {φ : ℝ → ℝ} {L : ℝ}
    (hC : ContinuousOn φ (Ici 0)) (hlim : Tendsto φ atTop (𝓝 L)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ici 0, |φ t| ≤ B := by
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let T₀ := max T 0
  obtain ⟨t_max, _, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (le_max_right T 0)) (hC.abs.mono fun _ hx ↦ hx.1)
  refine ⟨max |φ t_max| (|L| + 1), le_trans (abs_nonneg _) (le_max_left _ _), fun t ht ↦ ?_⟩
  rcases le_or_gt t T₀ with hle | hgt
  · exact (ht_max ⟨ht, hle⟩).trans (le_max_left _ _)
  · have hmem := hT t (le_trans (le_max_left T 0) hgt.le)
    rw [Real.dist_eq] at hmem
    have hle := abs_add_le (φ t - L) L
    rw [sub_add_cancel] at hle
    exact (by linarith : |φ t| ≤ |L| + 1).trans (le_max_right _ _)

/-- Barbălat-style derivative-limit lemma for `k'(t) = g(t) - c(t)` and `c'(t) = h(t) * c(t)`:
if `k(t) → k_inf`, `g(t) → g_inf`, `c(t) ≥ 0`, and `h` is bounded on `[0, ∞)`, then
`c(t) → g_inf` as `t → ∞`. -/
private theorem tendsto_of_deriv_eq_sub_of_tendsto
    {k g c h : ℝ → ℝ} {k_inf g_inf H : ℝ}
    (hkC : ContinuousOn k (Ici 0)) (hcC : ContinuousOn c (Ici 0))
    (hk' : ∀ t ∈ Ioi 0, HasDerivAt k (g t - c t) t)
    (hk_lim : Tendsto k atTop (𝓝 k_inf)) (hg_lim : Tendsto g atTop (𝓝 g_inf))
    (hc' : ∀ t ∈ Ioi 0, HasDerivAt c (h t * c t) t)
    (hH_nonneg : 0 ≤ H) (hh_bdd : ∀ t ∈ Ici 0, |h t| ≤ H)
    (hc_nonneg : ∀ t ∈ Ici 0, 0 ≤ c t) :
    Tendsto c atTop (𝓝 g_inf) := by
  have hc_step_lb : ∀ {t s : ℝ}, 0 ≤ t → t ≤ s → s ≤ t + 1 →
      c t * Real.exp (-H) ≤ c s := by
    intro t s ht hts hst1
    let φ : ℝ → ℝ := fun r ↦ c r * Real.exp (H * r)
    have hφC : ContinuousOn φ (Ici 0) :=
      hcC.mul (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hφ_mono : MonotoneOn φ (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hφC
        (f' := fun r ↦ (h r + H) * c r * Real.exp (H * r)) ?_ ?_
      · intro r hr
        rw [interior_Ici] at hr
        have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (H * x)) (H * Real.exp (H * r)) r :=
          ((hasDerivAt_id r).const_mul H).exp.congr_deriv (by simp only [id_eq, mul_one, mul_comm])
        exact (((hc' r hr).mul hexp).congr_deriv (by ring)).hasDerivWithinAt
      · intro r hr
        rw [interior_Ici] at hr
        have h1 : 0 ≤ h r + H := by linarith [neg_le_of_abs_le (hh_bdd r hr.le)]
        exact mul_nonneg (mul_nonneg h1 (hc_nonneg r hr.le)) (Real.exp_pos _).le
    have hle : φ t ≤ φ s := hφ_mono ht (ht.trans hts) hts
    calc c t * Real.exp (-H)
        ≤ c t * Real.exp (H * t - H * s) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (hc_nonneg t ht)
      _ = (c t * Real.exp (H * t)) * Real.exp (-(H * s)) := by
          rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
      _ ≤ (c s * Real.exp (H * s)) * Real.exp (-(H * s)) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = c s := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  obtain ⟨C_max, hC_nonneg, hC_bdd⟩ : ∃ C_max : ℝ, 0 ≤ C_max ∧ ∀ t ∈ Ici 0, c t ≤ C_max := by
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hk_lim 1 zero_lt_one
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hg_lim 1 zero_lt_one
    let T := max (max T₁ T₂) 0
    obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (le_max_right (max T₁ T₂) 0)) (hcC.mono fun _ hx ↦ hx.1)
    let C_max := max (c t₀) ((|g_inf| + 4) * Real.exp H)
    refine ⟨C_max, le_trans (hc_nonneg t₀ ht₀.1) (le_max_left _ _), fun t ht ↦ ?_⟩
    by_contra! hgt
    have ht_gt_T : T < t := by
      by_contra! hle
      exact absurd (hgt.trans_le ((hmax ⟨ht, hle⟩).trans (le_max_left _ _))) (lt_irrefl _)
    have ht1 : T₁ ≤ t := le_trans (le_trans (le_max_left T₁ T₂) (le_max_left _ 0)) ht_gt_T.le
    have ht2 : T₂ ≤ t := le_trans (le_trans (le_max_right T₁ T₂) (le_max_left _ 0)) ht_gt_T.le
    obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope k (lt_add_one t)
      (hkC.mono fun _ hx ↦ ht.trans hx.1)
      (fun s hs ↦ (hk' s (ht.trans_lt hs.1)).differentiableAt.differentiableWithinAt)
    rw [(hk' s (ht.trans_lt hs.1)).deriv, add_sub_cancel_left, div_one] at hslope
    have hmem_g := hT₂ s (ht2.trans hs.1.le)
    rw [Real.dist_eq] at hmem_g
    have hgs : g s < |g_inf| + 1 := by linarith [(abs_lt.mp hmem_g).2, le_abs_self g_inf]
    have hcs : |g_inf| + 4 < c s := by
      have h1 := mul_lt_mul_of_pos_right hgt (Real.exp_pos (-H))
      have h2 : |g_inf| + 4 ≤ C_max * Real.exp (-H) := by
        have h3 := mul_le_mul_of_nonneg_right (le_max_right (c t₀) ((|g_inf| + 4) * Real.exp H))
          (Real.exp_pos (-H)).le
        rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h3
      linarith [hc_step_lb ht hs.1.le hs.2.le]
    have hm1 := hT₁ (t + 1) (by linarith); have hm2 := hT₁ t ht1
    rw [Real.dist_eq] at hm1 hm2
    linarith [(abs_lt.mp hm1).1, (abs_lt.mp hm2).2]
  let L_c := H * C_max
  have hLc_nonneg : 0 ≤ L_c := mul_nonneg hH_nonneg hC_nonneg
  have hc_lip : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → |c b - c a| ≤ L_c * (b - a) := by
    intro a b ha hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope c hlt (hcC.mono fun _ hx ↦ ha.trans hx.1)
        (fun s hs ↦ (hc' s (ha.trans_lt hs.1)).differentiableAt.differentiableWithinAt)
      rw [(hc' ξ (ha.trans_lt hξ.1)).deriv] at hslope
      have habs : |h ξ * c ξ| ≤ L_c := by
        rw [abs_mul, abs_of_nonneg (hc_nonneg ξ (ha.trans hξ.1.le))]
        exact mul_le_mul (hh_bdd ξ (ha.trans hξ.1.le)) (hC_bdd ξ (ha.trans hξ.1.le))
          (hc_nonneg ξ (ha.trans hξ.1.le)) hH_nonneg
      have hsub_pos : 0 < b - a := sub_pos.mpr hlt
      rw [show c b - c a = h ξ * c ξ * (b - a) by rw [hslope, div_mul_cancel₀ _ hsub_pos.ne'],
        abs_mul, abs_of_pos hsub_pos]
      exact mul_le_mul_of_nonneg_right habs hsub_pos.le
  have hdiff_lim : Tendsto (fun t ↦ g t - c t) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := min 1 (ε / (4 * (L_c + 1)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    have hδ_mul : L_c * δ ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hLc_nonneg).trans (by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) zero_lt_four]; nlinarith)
    obtain ⟨T_g, hT_g⟩ := Metric.tendsto_atTop.mp hg_lim (ε / 8) (by positivity)
    obtain ⟨T_k, hT_k⟩ := Metric.tendsto_atTop.mp hk_lim ((ε / 4) * δ / 2) (by positivity)
    refine ⟨max (max T_g T_k) 1, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := by linarith [le_max_right (max T_g T_k) 1]
    have htg : T_g ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
    have htk : T_k ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
    obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope k (lt_add_of_pos_right t hδ_pos)
      (hkC.mono fun _ hx ↦ ht0.trans hx.1)
      (fun s hs ↦ (hk' s (ht0.trans_lt hs.1)).differentiableAt.differentiableWithinAt)
    rw [(hk' s (ht0.trans_lt hs.1)).deriv, add_sub_cancel_left] at hslope
    have hm1 := hT_g t htg; have hm2 := hT_g s (htg.trans hs.1.le)
    have hmk1 := hT_k (t + δ) (by linarith); have hmk2 := hT_k t htk
    rw [Real.dist_eq] at hm1 hm2 hmk1 hmk2
    have hg_err : |g t - g s| < ε / 4 := by
      have h := abs_sub (g t - g_inf) (g s - g_inf)
      rw [show g t - g_inf - (g s - g_inf) = g t - g s by ring] at h; linarith
    have hc_err : |c s - c t| ≤ ε / 4 :=
      (hc_lip ht0 hs.1.le).trans
        ((mul_le_mul_of_nonneg_left (by linarith [hs.2]) hLc_nonneg).trans hδ_mul)
    have hk_err : |(k (t + δ) - k t) / δ| < ε / 4 := by
      rw [abs_div, abs_of_pos hδ_pos, div_lt_iff₀ hδ_pos]
      have h := abs_sub (k (t + δ) - k_inf) (k t - k_inf)
      rw [show k (t + δ) - k_inf - (k t - k_inf) = k (t + δ) - k t by ring] at h; linarith
    rw [Real.dist_eq, sub_zero]
    have habs1 := abs_add_le ((g t - g s) + (c s - c t)) ((k (t + δ) - k t) / δ)
    have habs2 := abs_add_le (g t - g s) (c s - c t)
    rw [show (g t - g s) + (c s - c t) + (k (t + δ) - k t) / δ = g t - c t by
      rw [← hslope]; ring] at habs1
    linarith
  rw [show c = fun t ↦ g t - (g t - c t) by ext t; ring, show g_inf = g_inf - 0 by ring]
  exact hg_lim.sub hdiff_lim

/-- If `c` is continuous on `[0, ∞)`, `c(t) → c_inf`, and `c'(t) → L` as `t → ∞`, then
`L = 0`. -/
theorem eq_zero_of_tendsto_of_hasDerivAt_tendsto
    {c c' : ℝ → ℝ} {c_inf L : ℝ}
    (hcC : ContinuousOn c (Ici 0)) (hc_lim : Tendsto c atTop (𝓝 c_inf))
    (hc' : ∀ t ∈ Ioi 0, HasDerivAt c (c' t) t) (hc'_lim : Tendsto c' atTop (𝓝 L)) :
    L = 0 := by
  by_contra hne
  have hL_pos : 0 < |L| := abs_pos.mpr hne
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hc'_lim (|L| / 2) (by positivity)
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hc_lim (|L| / 6) (by positivity)
  let t := max (max T₁ T₂) 1
  have ht0 : 0 ≤ t := by linarith [le_max_right (max T₁ T₂) 1]
  have hT₁_le : T₁ ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT₂_le : T₂ ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope c (lt_add_one t)
    (hcC.mono fun _ hx ↦ ht0.trans hx.1)
    (fun s hs ↦ (hc' s (ht0.trans_lt hs.1)).differentiableAt.differentiableWithinAt)
  rw [(hc' s (ht0.trans_lt hs.1)).deriv, add_sub_cancel_left, div_one] at hslope
  have hm_deriv := hT₁ s (hT₁_le.trans hs.1.le)
  have hm_c1 := hT₂ (t + 1) (by linarith); have hm_c0 := hT₂ t hT₂_le
  rw [Real.dist_eq] at hm_deriv hm_c1 hm_c0
  have habs1 := abs_add_le (-(c' s - L) + (c (t + 1) - c_inf)) (-(c t - c_inf))
  have habs2 := abs_add_le (-(c' s - L)) (c (t + 1) - c_inf)
  rw [show -(c' s - L) + (c (t + 1) - c_inf) + -(c t - c_inf) = L by rw [hslope]; ring] at habs1
  rw [abs_neg] at habs1 habs2
  linarith

/-! ## Theorem 3.3: Long-Run Equilibrium Dichotomy and Case II Selection -/

/-- Exact exponential solution formula for consumption along a Ramsey–Allee trajectory on
`[0, ∞)`: `c(t) = c(0) * exp(σ * ∫ s in 0..t, (f'(k(s)) - ρ - δ - n(L(s))))`. -/
theorem consumption_eq_mul_exp_integral
    {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    {k c L : ℝ → ℝ} (hsol : IsRamseyAlleeSolOn P R A k c L 0)
    {t : ℝ} (ht : 0 ≤ t) :
    c t = c 0 * Real.exp (R.σ * ∫ s in (0 : ℝ)..t,
      (deriv (perCapitaOutput P) (k s) - R.ρ - R.δ - alleeGrowthRate A (L s))) := by
  rcases (isRamseyAlleeSolOn_iff P R A k c L 0).mp hsol with ⟨hL, hkC, hcC, hk_pos, _, _, hc'⟩
  have hLC : ContinuousOn L (Ici 0) := ((isAlleePopulationOn_iff A L 0).mp hL).1
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  let φ : ℝ → ℝ := fun s ↦
    deriv (perCapitaOutput P) (k s) - R.ρ - R.δ - alleeGrowthRate A (L s)
  have hφC : ContinuousOn φ (Ici 0) :=
    ((ContinuousOn.sub (fun s hs ↦
      (hasDerivAt_deriv_perCapitaOutput P (hk_pos s hs)).continuousAt.comp_continuousWithinAt
        (hkC s hs)) continuousOn_const).sub continuousOn_const).sub
      (fun s hs ↦
        (hasDerivAt_alleeGrowthRate A (L s)).continuousAt.comp_continuousWithinAt (hLC s hs))
  have hφInt : IntervalIntegrable φ volume 0 t :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht]; exact hφC.mono Icc_subset_Ici_self)
  let ψ : ℝ → ℝ := fun r ↦ c r * Real.exp (-R.σ * ∫ s in (0 : ℝ)..r, φ s)
  have hψC : ContinuousOn ψ (Icc 0 t) := by
    have hintC : ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, φ s) (Icc 0 t) := by
      simpa only [uIcc_of_le ht] using
        (intervalIntegral.continuousOn_primitive_interval' hφInt left_mem_uIcc)
    exact (hcC.mono Icc_subset_Ici_self).mul
      (continuous_exp.comp_continuousOn (continuousOn_const.mul hintC))
  have hψ' : ∀ r ∈ Ioo 0 t, HasDerivAt ψ 0 r := fun r hr ↦ by
    have hint_d : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, φ s) (φ r) r :=
      intervalIntegral.integral_hasDerivAt_right
        (hφInt.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le ht]; exact ⟨hr.1.le, hr.2.le⟩)))
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
          (hφC.mono fun _ (hx : _ ∈ Ioo 0 t) ↦ hx.1.le) r hr)
        ((hφC.mono fun _ (hx : _ ∈ Ioi 0) ↦ hx.le).continuousAt (Ioi_mem_nhds hr.1))
    exact ((hc' r hr.1).mul ((hint_d.const_mul (-R.σ)).exp)).congr_deriv (by dsimp [φ]; ring)
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope ψ ht_pos hψC
    (fun r hr ↦ (hψ' r hr).differentiableAt.differentiableWithinAt)
  rw [(hψ' ξ hξ).deriv, eq_comm, div_eq_zero_iff] at hslope
  have hψ_eq : ψ t = ψ 0 := by
    rcases hslope with h | h
    · exact sub_eq_zero.mp h
    · linarith
  rw [show ψ 0 = c 0 by simp [ψ]] at hψ_eq
  calc c t = ψ t * Real.exp (R.σ * ∫ s in (0 : ℝ)..t, φ s) := by
        dsimp [ψ]; rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    _ = c 0 * Real.exp (R.σ * ∫ s in (0 : ℝ)..t, φ s) := by rw [hψ_eq]

/-- **Strict Positivity of Limiting Capital (existence form)**:
Assuming a Solow steady state and modified golden-rule steady state exist at limiting population
growth rate `n_inf`, if `(k, c, L)` solves the Ramsey–Allee ODE system on `[0, ∞)` and
`k t → k_inf` as `t → ∞`, then `0 < k_inf`. -/
theorem steadyState_capital_pos_of_tendsto_of_exists
    {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    {k c L : ℝ → ℝ} (hsol : IsRamseyAlleeSolOn P R A k c L 0)
    (hexS : ∃ k₀ > 0, perCapitaOutput P k₀ / k₀ = R.δ + if L 0 < A.N then -A.r else 0)
    (hexR : ∃ k₀ > 0,
      deriv (perCapitaOutput P) k₀ = R.ρ + R.δ + if L 0 < A.N then -A.r else 0)
    {k_inf : ℝ} (hk_lim : Tendsto k atTop (𝓝 k_inf)) :
    0 < k_inf := by
  rcases (isRamseyAlleeSolOn_iff P R A k c L 0).mp hsol with
    ⟨hL, hkC, hcC, hk_on_pos, hc_on_nonneg, hk', hc'⟩
  have hk_inf_nonneg : 0 ≤ k_inf :=
    ge_of_tendsto hk_lim ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hk_on_pos t ht).le)
  by_contra! hk_inf_le
  rw [le_antisymm hk_inf_le hk_inf_nonneg] at hk_lim
  let n_inf : ℝ := if L 0 < A.N then -A.r else 0
  have hn_lim : Tendsto (fun t ↦ alleeGrowthRate A (L t)) atTop (𝓝 n_inf) :=
    tendsto_alleeGrowthRate_of_isAlleePopulationOn hL
  rcases eq_or_lt_of_le (hc_on_nonneg 0 le_rfl) with hc0_zero | hc0_pos
  · obtain ⟨k_S, hkS_pos, hkS_eq⟩ := hexS
    let k₀ := k_S / 2
    have hk₀_pos : 0 < k₀ := half_pos hkS_pos
    have hm_gt : R.δ + n_inf < perCapitaOutput P k₀ / k₀ :=
      hkS_eq ▸ strictAntiOn_perCapitaOutput_div P hk₀_pos hkS_pos (half_lt_self hkS_pos)
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
      ((tendsto_const_nhds.add hn_lim).eventually (gt_mem_nhds hm_gt))
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hk_lim.eventually (gt_mem_nhds hk₀_pos))
    let T := max (max T₁ T₂) 0
    have hT0 : 0 ≤ T := le_max_right _ _
    have hT₁_le : T₁ ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
    have hT₂_le : T₂ ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
    have hk_mono : MonotoneOn k (Ici T) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
        (hkC.mono fun _ hx ↦ hT0.trans hx)
        (fun t ht ↦ (hk' t (hT0.trans_lt (by simpa [interior_Ici] using ht))).hasDerivWithinAt)
        fun t ht ↦ ?_
      rw [interior_Ici] at ht
      have hkt_pos : 0 < k t := hk_on_pos t (hT0.trans ht.le)
      have h1 : R.δ + alleeGrowthRate A (L t) < perCapitaOutput P (k t) / k t :=
        (hT₁ t (hT₁_le.trans ht.le)).trans
          (strictAntiOn_perCapitaOutput_div P hkt_pos hk₀_pos (hT₂ t (hT₂_le.trans ht.le)))
      rw [consumption_eq_mul_exp_integral hsol (hT0.trans ht.le), ← hc0_zero, zero_mul, sub_zero]
      linarith [(lt_div_iff₀ hkt_pos).mp h1]
    have hkT_le : k T ≤ 0 :=
      ge_of_tendsto hk_lim
        ((eventually_ge_atTop T).mono fun t ht ↦ hk_mono (mem_Ici.mpr le_rfl) ht ht)
    linarith [hk_on_pos T hT0]
  · have hc_on_pos : ∀ t ∈ Ici (0 : ℝ), 0 < c t := fun t ht ↦ by
      rw [consumption_eq_mul_exp_integral hsol ht]
      exact mul_pos hc0_pos (Real.exp_pos _)
    obtain ⟨k_R, hkR_pos, hkR_eq⟩ := hexR
    let k₀ := k_R / 2
    have hk₀_pos : 0 < k₀ := half_pos hkR_pos
    have hm_gt : R.ρ + R.δ + n_inf < deriv (perCapitaOutput P) k₀ :=
      hkR_eq ▸ strictAntiOn_deriv_perCapitaOutput P hk₀_pos hkR_pos (half_lt_self hkR_pos)
    let γ := (deriv (perCapitaOutput P) k₀ - (R.ρ + R.δ + n_inf)) / 2
    have hγ_pos : 0 < γ := by dsimp [γ]; linarith
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      (hn_lim.eventually (gt_mem_nhds (show n_inf < n_inf + γ by linarith)))
    obtain ⟨T₀', hT₀'⟩ := eventually_atTop.mp (hk_lim.eventually (gt_mem_nhds hk₀_pos))
    let T₁ := max (max T₀ T₀') 0
    have hT₁_0 : 0 ≤ T₁ := le_max_right _ _
    have hT₀_le : T₀ ≤ T₁ := le_trans (le_max_left _ _) (le_max_left _ _)
    have hT₀'_le : T₀' ≤ T₁ := le_trans (le_max_right _ _) (le_max_left _ _)
    let α := R.σ * γ
    have hα_pos : 0 < α := mul_pos R.σ_pos hγ_pos
    have hrate_ge : ∀ t ≥ T₁,
        α ≤ R.σ * (deriv (perCapitaOutput P) (k t) - R.ρ - R.δ - alleeGrowthRate A (L t)) :=
      fun t ht ↦ by
        have hd_gt : deriv (perCapitaOutput P) k₀ < deriv (perCapitaOutput P) (k t) :=
          strictAntiOn_deriv_perCapitaOutput P (hk_on_pos t (hT₁_0.trans ht)) hk₀_pos
            (hT₀' t (hT₀'_le.trans ht))
        have hn_lt := hT₀ t (hT₀_le.trans ht)
        exact mul_le_mul_of_nonneg_left (by dsimp [γ] at hn_lt ⊢; linarith) R.σ_pos.le
    let φ : ℝ → ℝ := fun t ↦ c t * Real.exp (-α * t)
    have hφC : ContinuousOn φ (Ici T₁) :=
      (hcC.mono fun _ hx ↦ hT₁_0.trans hx).mul
        (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hφ_mono : MonotoneOn φ (Ici T₁) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T₁) hφC
        (f' := fun t ↦ c t * Real.exp (-α * t) *
          (R.σ * (deriv (perCapitaOutput P) (k t) - R.ρ - R.δ - alleeGrowthRate A (L t)) - α))
        ?_ ?_
      · intro t ht
        rw [interior_Ici] at ht
        have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-α * x)) (-α * Real.exp (-α * t)) t :=
          ((hasDerivAt_id' t).const_mul (-α)).exp.congr_deriv (by ring)
        exact (((hc' t (hT₁_0.trans_lt ht)).mul hexp).congr_deriv (by ring)).hasDerivWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        exact mul_nonneg (mul_nonneg (hc_on_pos t (hT₁_0.trans ht.le)).le (Real.exp_pos _).le)
          (sub_nonneg.mpr (hrate_ge t ht.le))
    have hc_lb : ∀ t ≥ T₁, c T₁ * Real.exp (α * (t - T₁)) ≤ c t := fun t ht ↦ by
      have hle : φ T₁ ≤ φ t := hφ_mono (mem_Ici.mpr le_rfl) ht ht
      calc c T₁ * Real.exp (α * (t - T₁))
          = (c T₁ * Real.exp (-α * T₁)) * Real.exp (α * t) := by
            rw [mul_assoc (c T₁), ← Real.exp_add]; congr 2; ring
        _ ≤ (c t * Real.exp (-α * t)) * Real.exp (α * t) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ = c t := by
            rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    have hc_top : Tendsto c atTop atTop := by
      have hsub : Tendsto (fun t : ℝ ↦ t - T₁) atTop atTop := by
        simpa only [sub_eq_add_neg, id_eq] using
          Filter.tendsto_atTop_add_const_right atTop (-T₁) tendsto_id
      exact tendsto_atTop_mono' atTop ((eventually_ge_atTop T₁).mono hc_lb)
        ((Real.tendsto_exp_atTop.comp (hsub.const_mul_atTop hα_pos)).const_mul_atTop
          (hc_on_pos T₁ hT₁_0))
    have hg_lim : Tendsto (fun t ↦ perCapitaOutput P (k t) -
        (R.δ + alleeGrowthRate A (L t)) * k t) atTop (𝓝 (perCapitaOutput P 0)) := by
      have hf_lim : Tendsto (fun t ↦ perCapitaOutput P (k t)) atTop
          (𝓝 (perCapitaOutput P 0)) :=
        ((continuousOn_perCapitaOutput P).continuousWithinAt
          (mem_Ici.mpr le_rfl)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within k hk_lim
            ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hk_on_pos t ht).le))
      have hmul_lim : Tendsto (fun t ↦ (R.δ + alleeGrowthRate A (L t)) * k t) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds.add hn_lim).mul hk_lim
      simpa only [sub_zero] using hf_lim.sub hmul_lim
    have hk'_bot : Tendsto (fun t ↦ perCapitaOutput P (k t) -
        (R.δ + alleeGrowthRate A (L t)) * k t - c t) atTop atBot := by
      simpa only [sub_eq_add_neg, Function.comp_apply] using
        hg_lim.add_atBot (Filter.tendsto_neg_atTop_atBot.comp hc_top)
    obtain ⟨T_b, hT_b⟩ := eventually_atTop.mp (tendsto_atBot.mp hk'_bot (-1))
    let T₂ := max T_b 1
    let T₃ := T₂ + k T₂ + 1
    have hT₂_0 : (0 : ℝ) ≤ T₂ := zero_le_one.trans (le_max_right T_b 1)
    have hkT₂_pos : 0 < k T₂ := hk_on_pos T₂ hT₂_0
    have hT₂_lt_T₃ : T₂ < T₃ := by linarith
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope k hT₂_lt_T₃
      (hkC.mono fun _ hx ↦ hT₂_0.trans hx.1)
      (fun s hs ↦ (hk' s (hT₂_0.trans_lt hs.1)).differentiableAt.differentiableWithinAt)
    have hderiv_le : deriv k ξ ≤ -1 := by
      rw [(hk' ξ (hT₂_0.trans_lt hξ.1)).deriv]
      exact hT_b ξ ((le_max_left T_b 1).trans hξ.1.le)
    have hsub_pos : 0 < T₃ - T₂ := sub_pos.mpr hT₂_lt_T₃
    have hkT₃_le : k T₃ ≤ -1 := by
      have h1 : k T₃ - k T₂ = deriv k ξ * (T₃ - T₂) := by
        rw [hslope, div_mul_cancel₀ _ hsub_pos.ne']
      have h2 := mul_le_mul_of_nonneg_right hderiv_le hsub_pos.le
      dsimp [T₃] at h1 h2 ⊢; linarith
    have hkT₃_pos : 0 < k T₃ := hk_on_pos T₃ (hT₂_0.trans hT₂_lt_T₃.le)
    linarith

/-- **Strict Positivity of Limiting Capital**:
Under Inada conditions and `A.r < R.δ`, if `(k, c, L)` solves the Ramsey–Allee ODE system on
`[0, ∞)` and `k t → k_inf` as `t → ∞`, then necessarily `0 < k_inf`. -/
theorem steadyState_capital_pos_of_tendsto
    {P : NeoclassicalProduction} (hIn : HasInadaConditions P)
    {R : RamseyParams} {A : AlleeParams} (hrδ : A.r < R.δ)
    {k c L : ℝ → ℝ} (hsol : IsRamseyAlleeSolOn P R A k c L 0)
    {k_inf : ℝ} (hk_lim : Tendsto k atTop (𝓝 k_inf)) :
    0 < k_inf :=
  steadyState_capital_pos_of_tendsto_of_exists hsol
    ⟨_, solowSteadyState_spec P hIn (by
      split_ifs
      · linarith [hrδ]
      · linarith [R.δ_pos])⟩
    ⟨_, ramseySteadyState_spec P hIn (by split_ifs <;> linarith [R.ρ_pos, R.δ_pos])⟩ hk_lim

/-- **Long-Run Equilibrium Dichotomy (existence form)**:
Assuming Solow and modified golden-rule steady states exist at limiting population growth rate
`n_inf`, if `(k, c, L)` solves the Ramsey–Allee ODE system on `[0, ∞)` and `k t → k_inf` as
`t → ∞`, then `0 < k_inf`, `c t → c_inf = f(k_inf) - (δ + n_inf) * k_inf`, and `(k_inf, c_inf)`
satisfies either Case I (Solow boundary steady state) or Case II (Ramsey modified golden-rule
steady state), where `n_inf = if L 0 < A.N then -A.r else 0`. Moreover, the two steady-state
capital levels are distinct. -/
theorem ramsey_tendsto_steadyState_dichotomy_of_exists
    {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    {k c L : ℝ → ℝ} (hsol : IsRamseyAlleeSolOn P R A k c L 0)
    (hexS : ∃ k₀ > 0, perCapitaOutput P k₀ / k₀ = R.δ + if L 0 < A.N then -A.r else 0)
    (hexR : ∃ k₀ > 0,
      deriv (perCapitaOutput P) k₀ = R.ρ + R.δ + if L 0 < A.N then -A.r else 0)
    {k_inf : ℝ} (hk_lim : Tendsto k atTop (𝓝 k_inf)) :
    let n_inf : ℝ := if L 0 < A.N then -A.r else 0
    let c_inf : ℝ := perCapitaOutput P k_inf - (R.δ + n_inf) * k_inf
    Tendsto c atTop (𝓝 c_inf) ∧
      ((k_inf = solowSteadyState P R.δ n_inf ∧ c_inf = 0) ∨
        (k_inf = ramseySteadyState P R.ρ R.δ n_inf ∧
          c_inf = perCapitaOutput P k_inf - (R.δ + n_inf) * k_inf)) ∧
      solowSteadyState P R.δ n_inf ≠ ramseySteadyState P R.ρ R.δ n_inf := by
  intro n_inf c_inf
  have hk_pos : 0 < k_inf :=
    steadyState_capital_pos_of_tendsto_of_exists hsol hexS hexR hk_lim
  rcases (isRamseyAlleeSolOn_iff P R A k c L 0).mp hsol with
    ⟨hL, hkC, hcC, hk_on_pos, hc_on_nonneg, hk', hc'⟩
  have hLC : ContinuousOn L (Ici 0) := ((isAlleePopulationOn_iff A L 0).mp hL).1
  have hn_lim : Tendsto (fun t ↦ alleeGrowthRate A (L t)) atTop (𝓝 n_inf) :=
    tendsto_alleeGrowthRate_of_isAlleePopulationOn hL
  let g : ℝ → ℝ := fun t ↦ perCapitaOutput P (k t) - (R.δ + alleeGrowthRate A (L t)) * k t
  have hg_lim : Tendsto g atTop (𝓝 c_inf) :=
    (((continuousOn_perCapitaOutput P).continuousAt
      (Ici_mem_nhds hk_pos)).tendsto.comp hk_lim).sub ((tendsto_const_nhds.add hn_lim).mul hk_lim)
  let h : ℝ → ℝ := fun t ↦
    R.σ * (deriv (perCapitaOutput P) (k t) - R.ρ - R.δ - alleeGrowthRate A (L t))
  obtain ⟨B_n, _, hBn_bdd⟩ := bounded_on_Ici_of_continuousOn_of_tendsto
    (fun t ht ↦ (hasDerivAt_alleeGrowthRate A (L t)).continuousAt.comp_continuousWithinAt
      (hLC t ht)) hn_lim
  obtain ⟨B_k, _, hBk_bdd⟩ := bounded_on_Ici_of_continuousOn_of_tendsto
    (hkC.inv₀ fun t ht ↦ (hk_on_pos t ht).ne') (hk_lim.inv₀ hk_pos.ne')
  let B_k' := max B_k 1
  have hBk'_pos : 0 < B_k' := lt_of_lt_of_le zero_lt_one (le_max_right B_k 1)
  have hderiv_bdd : ∀ t ∈ Ici 0,
      |deriv (perCapitaOutput P) (k t)| ≤ deriv (perCapitaOutput P) B_k'⁻¹ := fun t ht ↦ by
    have hk_lb : B_k'⁻¹ ≤ k t := by
      have h1 : (k t)⁻¹ ≤ B_k' := (le_abs_self _).trans ((hBk_bdd t ht).trans (le_max_left _ _))
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (hk_on_pos t ht)) h1
    rw [abs_of_pos (deriv_perCapitaOutput_pos P (hk_on_pos t ht))]
    exact (strictAntiOn_deriv_perCapitaOutput P).antitoneOn (inv_pos.mpr hBk'_pos)
      (hk_on_pos t ht) hk_lb
  let H : ℝ := R.σ * (deriv (perCapitaOutput P) B_k'⁻¹ + R.ρ + R.δ + B_n)
  have hH_nonneg : 0 ≤ H := mul_nonneg R.σ_pos.le
    (by linarith [deriv_perCapitaOutput_pos P (inv_pos.mpr hBk'_pos), R.ρ_pos, R.δ_pos])
  have hh_bdd : ∀ t ∈ Ici 0, |h t| ≤ H := fun t ht ↦ by
    change |R.σ * (deriv (perCapitaOutput P) (k t) - R.ρ - R.δ - alleeGrowthRate A (L t))| ≤
      R.σ * (deriv (perCapitaOutput P) B_k'⁻¹ + R.ρ + R.δ + B_n)
    rw [abs_mul, abs_of_pos R.σ_pos]
    refine mul_le_mul_of_nonneg_left ?_ R.σ_pos.le
    have h1 := hderiv_bdd t ht
    have h2 : |alleeGrowthRate A (L t)| ≤ B_n := by
      simpa only [Function.comp_apply] using hBn_bdd t ht
    have habs1 := abs_sub (deriv (perCapitaOutput P) (k t) - R.ρ - R.δ) (alleeGrowthRate A (L t))
    have habs2 := abs_sub (deriv (perCapitaOutput P) (k t) - R.ρ) R.δ
    have habs3 := abs_sub (deriv (perCapitaOutput P) (k t)) R.ρ
    rw [abs_of_pos R.δ_pos] at habs2; rw [abs_of_pos R.ρ_pos] at habs3; linarith
  have hc_lim : Tendsto c atTop (𝓝 c_inf) :=
    tendsto_of_deriv_eq_sub_of_tendsto hkC hcC hk' hk_lim hg_lim
      (fun t ht ↦ (hc' t ht).congr_deriv (by dsimp [h]; ring)) hH_nonneg hh_bdd hc_on_nonneg
  let c' : ℝ → ℝ := fun t ↦
    R.σ * c t * (deriv (perCapitaOutput P) (k t) - R.ρ - R.δ - alleeGrowthRate A (L t))
  have hc'_lim : Tendsto c' atTop
      (𝓝 (R.σ * c_inf * (deriv (perCapitaOutput P) k_inf - R.ρ - R.δ - n_inf))) :=
    (tendsto_const_nhds.mul hc_lim).mul
      (((((hasDerivAt_deriv_perCapitaOutput P hk_pos).continuousAt.tendsto.comp hk_lim).sub
        tendsto_const_nhds).sub tendsto_const_nhds).sub hn_lim)
  have hprod_zero := eq_zero_of_tendsto_of_hasDerivAt_tendsto hcC hc_lim hc' hc'_lim
  refine ⟨hc_lim, ?_, (ramseySteadyState_lt_solowSteadyState P R.ρ_pos hexR hexS).ne'⟩
  rw [mul_eq_zero, mul_eq_zero] at hprod_zero
  rcases hprod_zero with (hσ | hc_zero) | hderiv_zero
  · exact absurd hσ R.σ_pos.ne'
  · left
    refine ⟨eq_solowSteadyState_of_exists P hexS hk_pos ?_, hc_zero⟩
    rw [div_eq_iff hk_pos.ne']; linarith [hc_zero]
  · right
    exact ⟨eq_ramseySteadyState_of_exists P hexR hk_pos (by linarith), rfl⟩

/-- **Long-Run Equilibrium Dichotomy**:
Under Inada conditions and `A.r < R.δ`, if `(k, c, L)` solves the Ramsey–Allee ODE system on
`[0, ∞)` and `k t → k_inf` as `t → ∞`, then `0 < k_inf`,
`c t → c_inf = f(k_inf) - (δ + n_inf) * k_inf`, and `(k_inf, c_inf)` satisfies either Case I
(Solow boundary steady state) or Case II (Ramsey modified golden-rule steady state), with
distinct steady-state capital levels. -/
theorem ramsey_tendsto_steadyState_dichotomy
    {P : NeoclassicalProduction} (hIn : HasInadaConditions P)
    {R : RamseyParams} {A : AlleeParams} (hrδ : A.r < R.δ)
    {k c L : ℝ → ℝ} (hsol : IsRamseyAlleeSolOn P R A k c L 0)
    {k_inf : ℝ} (hk_lim : Tendsto k atTop (𝓝 k_inf)) :
    let n_inf : ℝ := if L 0 < A.N then -A.r else 0
    let c_inf : ℝ := perCapitaOutput P k_inf - (R.δ + n_inf) * k_inf
    Tendsto c atTop (𝓝 c_inf) ∧
      ((k_inf = solowSteadyState P R.δ n_inf ∧ c_inf = 0) ∨
        (k_inf = ramseySteadyState P R.ρ R.δ n_inf ∧
          c_inf = perCapitaOutput P k_inf - (R.δ + n_inf) * k_inf)) ∧
      solowSteadyState P R.δ n_inf ≠ ramseySteadyState P R.ρ R.δ n_inf :=
  ramsey_tendsto_steadyState_dichotomy_of_exists hsol
    ⟨_, solowSteadyState_spec P hIn (by
      split_ifs
      · linarith [hrδ]
      · linarith [R.δ_pos])⟩
    ⟨_, ramseySteadyState_spec P hIn (by split_ifs <;> linarith [R.ρ_pos, R.δ_pos])⟩ hk_lim

/-- Strict positivity of steady-state consumption at the modified golden-rule capital level
`k_inf = ramseySteadyState P R.ρ R.δ n_inf`, assuming `hexR`. -/
theorem caseII_steadyState_consumption_pos_of_exists
    {P : NeoclassicalProduction} {R : RamseyParams} {k_inf n_inf : ℝ}
    (hexR : ∃ k > 0, deriv (perCapitaOutput P) k = R.ρ + R.δ + n_inf)
    (hk_ram : k_inf = ramseySteadyState P R.ρ R.δ n_inf) :
    0 < perCapitaOutput P k_inf - (R.δ + n_inf) * k_inf := by
  have hk_pos : 0 < k_inf := hk_ram ▸ (ramseySteadyState_spec_of_exists P hexR).1
  have hderiv_eq : deriv (perCapitaOutput P) k_inf = R.ρ + R.δ + n_inf :=
    hk_ram ▸ (ramseySteadyState_spec_of_exists P hexR).2
  have hlt_div : deriv (perCapitaOutput P) k_inf < perCapitaOutput P k_inf / k_inf :=
    deriv_perCapitaOutput_lt_div P hk_pos
  have hdiv_pos : 0 < (perCapitaOutput P k_inf - (R.δ + n_inf) * k_inf) / k_inf := by
    rw [sub_div, mul_div_cancel_right₀ _ hk_pos.ne']; linarith [R.ρ_pos]
  exact (div_pos_iff_of_pos_right hk_pos).mp hdiv_pos

/-- **Long-Run Equilibrium Dichotomy (existence form, with strict Case II consumption positivity)**:
Under the hypotheses of `ramsey_tendsto_steadyState_dichotomy_of_exists`, `c t → c_inf`, and
`(k_inf, c_inf)` satisfies either Case I (`k_inf = solowSteadyState P R.δ n_inf` and `c_inf = 0`)
or Case II (`k_inf = ramseySteadyState P R.ρ R.δ n_inf` and `0 < c_inf`). -/
theorem ramsey_tendsto_steadyState_dichotomy'_of_exists
    {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    {k c L : ℝ → ℝ} (hsol : IsRamseyAlleeSolOn P R A k c L 0)
    (hexS : ∃ k₀ > 0, perCapitaOutput P k₀ / k₀ = R.δ + if L 0 < A.N then -A.r else 0)
    (hexR : ∃ k₀ > 0,
      deriv (perCapitaOutput P) k₀ = R.ρ + R.δ + if L 0 < A.N then -A.r else 0)
    {k_inf : ℝ} (hk_lim : Tendsto k atTop (𝓝 k_inf)) :
    let n_inf : ℝ := if L 0 < A.N then -A.r else 0
    let c_inf : ℝ := perCapitaOutput P k_inf - (R.δ + n_inf) * k_inf
    Tendsto c atTop (𝓝 c_inf) ∧
      ((k_inf = solowSteadyState P R.δ n_inf ∧ c_inf = 0) ∨
        (k_inf = ramseySteadyState P R.ρ R.δ n_inf ∧ 0 < c_inf)) ∧
      solowSteadyState P R.δ n_inf ≠ ramseySteadyState P R.ρ R.δ n_inf := by
  intro n_inf c_inf
  obtain ⟨hc_lim, hcases, hne⟩ :=
    ramsey_tendsto_steadyState_dichotomy_of_exists hsol hexS hexR hk_lim
  refine ⟨hc_lim, ?_, hne⟩
  rcases hcases with hI | ⟨hk_ram, _⟩
  · exact Or.inl hI
  · exact Or.inr ⟨hk_ram, caseII_steadyState_consumption_pos_of_exists hexR hk_ram⟩

/-- **Long-Run Equilibrium Dichotomy (with strict Case II consumption positivity)**:
Under Inada conditions and `A.r < R.δ`, if `(k, c, L)` solves the Ramsey–Allee ODE system on
`[0, ∞)` and `k t → k_inf` as `t → ∞`, then `c t → c_inf`, and `(k_inf, c_inf)` satisfies either
Case I (`c_inf = 0`) or Case II (`0 < c_inf`). -/
theorem ramsey_tendsto_steadyState_dichotomy'
    {P : NeoclassicalProduction} (hIn : HasInadaConditions P)
    {R : RamseyParams} {A : AlleeParams} (hrδ : A.r < R.δ)
    {k c L : ℝ → ℝ} (hsol : IsRamseyAlleeSolOn P R A k c L 0)
    {k_inf : ℝ} (hk_lim : Tendsto k atTop (𝓝 k_inf)) :
    let n_inf : ℝ := if L 0 < A.N then -A.r else 0
    let c_inf : ℝ := perCapitaOutput P k_inf - (R.δ + n_inf) * k_inf
    Tendsto c atTop (𝓝 c_inf) ∧
      ((k_inf = solowSteadyState P R.δ n_inf ∧ c_inf = 0) ∨
        (k_inf = ramseySteadyState P R.ρ R.δ n_inf ∧ 0 < c_inf)) ∧
      solowSteadyState P R.δ n_inf ≠ ramseySteadyState P R.ρ R.δ n_inf :=
  ramsey_tendsto_steadyState_dichotomy'_of_exists hsol
    ⟨_, solowSteadyState_spec P hIn (by
      split_ifs
      · linarith [hrδ]
      · linarith [R.δ_pos])⟩
    ⟨_, ramseySteadyState_spec P hIn (by split_ifs <;> linarith [R.ρ_pos, R.δ_pos])⟩ hk_lim

/-- **Case I Selection under Zero Initial Consumption (existence form)**:
Under the hypotheses of `ramsey_tendsto_steadyState_dichotomy'_of_exists`, if initial consumption
vanishes (`c 0 = 0`), then `c t = 0` for all `t ≥ 0`, Case II is ruled out, and `(k, c)`
converges to the Solow boundary steady state `(solowSteadyState P R.δ n_inf, 0)`. -/
theorem ramsey_tendsto_steadyState_caseI_of_exists
    {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    {k c L : ℝ → ℝ} (hsol : IsRamseyAlleeSolOn P R A k c L 0)
    (hexS : ∃ k₀ > 0, perCapitaOutput P k₀ / k₀ = R.δ + if L 0 < A.N then -A.r else 0)
    (hexR : ∃ k₀ > 0,
      deriv (perCapitaOutput P) k₀ = R.ρ + R.δ + if L 0 < A.N then -A.r else 0)
    (hc0 : c 0 = 0)
    {k_inf : ℝ} (hk_lim : Tendsto k atTop (𝓝 k_inf)) :
    let n_inf : ℝ := if L 0 < A.N then -A.r else 0
    k_inf = solowSteadyState P R.δ n_inf ∧ Tendsto c atTop (𝓝 0) := by
  intro n_inf
  have hc_zero_on : ∀ t ≥ (0 : ℝ), c t = 0 := fun t ht ↦ by
    rw [consumption_eq_mul_exp_integral hsol ht, hc0, zero_mul]
  have hc_lim0 : Tendsto c atTop (𝓝 0) :=
    tendsto_const_nhds.congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hc_zero_on t ht).symm)
  obtain ⟨hc_lim, hcases, _⟩ :=
    ramsey_tendsto_steadyState_dichotomy'_of_exists hsol hexS hexR hk_lim
  rcases hcases with ⟨hk_solow, _⟩ | ⟨_, hc_inf_pos⟩
  · exact ⟨hk_solow, hc_lim0⟩
  · have hc_inf_zero : perCapitaOutput P k_inf - (R.δ + n_inf) * k_inf = 0 :=
      tendsto_nhds_unique hc_lim hc_lim0
    linarith

/-- **Case I Selection under Zero Initial Consumption**:
Under Inada conditions and `A.r < R.δ`, if `(k, c, L)` solves the Ramsey–Allee ODE system on
`[0, ∞)`, initial consumption vanishes (`c 0 = 0`), and `k t → k_inf` as `t → ∞`, then Case II is
ruled out and `(k, c)` converges to the Solow boundary steady state
`(solowSteadyState P R.δ n_inf, 0)`. -/
theorem ramsey_tendsto_steadyState_caseI
    {P : NeoclassicalProduction} (hIn : HasInadaConditions P)
    {R : RamseyParams} {A : AlleeParams} (hrδ : A.r < R.δ)
    {k c L : ℝ → ℝ} (hsol : IsRamseyAlleeSolOn P R A k c L 0)
    (hc0 : c 0 = 0)
    {k_inf : ℝ} (hk_lim : Tendsto k atTop (𝓝 k_inf)) :
    let n_inf : ℝ := if L 0 < A.N then -A.r else 0
    k_inf = solowSteadyState P R.δ n_inf ∧ Tendsto c atTop (𝓝 0) :=
  ramsey_tendsto_steadyState_caseI_of_exists hsol
    ⟨_, solowSteadyState_spec P hIn (by
      split_ifs
      · linarith [hrδ]
      · linarith [R.δ_pos])⟩
    ⟨_, ramseySteadyState_spec P hIn (by split_ifs <;> linarith [R.ρ_pos, R.δ_pos])⟩
    hc0 hk_lim

/-- **Case II Selection under Transversality (existence form)**:
Under the hypotheses of `ramsey_tendsto_steadyState_dichotomy_of_exists`, if initial consumption
is strictly positive (`0 < c 0`) and the discounted transversality condition holds, then Case I is
ruled out and `(k, c)` converges to the modified golden-rule steady state (Case II). -/
theorem ramsey_tendsto_steadyState_caseII_of_exists
    {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    {k c L : ℝ → ℝ} (hsol : IsRamseyAlleeSolOn P R A k c L 0)
    (hexS : ∃ k₀ > 0, perCapitaOutput P k₀ / k₀ = R.δ + if L 0 < A.N then -A.r else 0)
    (hexR : ∃ k₀ > 0,
      deriv (perCapitaOutput P) k₀ = R.ρ + R.δ + if L 0 < A.N then -A.r else 0)
    (hc0 : 0 < c 0) (htrans : SatisfiesTransversality R k c)
    {k_inf : ℝ} (hk_lim : Tendsto k atTop (𝓝 k_inf)) :
    let n_inf : ℝ := if L 0 < A.N then -A.r else 0
    k_inf = ramseySteadyState P R.ρ R.δ n_inf ∧
      Tendsto c atTop (𝓝 (perCapitaOutput P k_inf - (R.δ + n_inf) * k_inf)) := by
  intro n_inf
  have hk_pos : 0 < k_inf :=
    steadyState_capital_pos_of_tendsto_of_exists hsol hexS hexR hk_lim
  obtain ⟨hc_lim, hcases, _⟩ :=
    ramsey_tendsto_steadyState_dichotomy_of_exists hsol hexS hexR hk_lim
  rcases hcases with ⟨hk_solow, _⟩ | ⟨hk_ramsey, _⟩
  · exfalso
    rcases (isRamseyAlleeSolOn_iff P R A k c L 0).mp hsol with ⟨hL, hkC, _, hk_on_pos, _, _, _⟩
    have hLC : ContinuousOn L (Ici 0) := ((isAlleePopulationOn_iff A L 0).mp hL).1
    have hn_lim := tendsto_alleeGrowthRate_of_isAlleePopulationOn hL
    let ψ : ℝ → ℝ := fun s ↦ deriv (perCapitaOutput P) (k s) - R.δ - alleeGrowthRate A (L s)
    have hψC : ContinuousOn ψ (Ici 0) :=
      (ContinuousOn.sub (fun s hs ↦
        (hasDerivAt_deriv_perCapitaOutput P (hk_on_pos s hs)).continuousAt.comp_continuousWithinAt
          (hkC s hs)) continuousOn_const).sub
        (fun s hs ↦
          (hasDerivAt_alleeGrowthRate A (L s)).continuousAt.comp_continuousWithinAt (hLC s hs))
    have hψ_lim : Tendsto ψ atTop (𝓝 (deriv (perCapitaOutput P) k_inf - R.δ - n_inf)) :=
      (((hasDerivAt_deriv_perCapitaOutput P hk_pos).continuousAt.tendsto.comp hk_lim).sub
        tendsto_const_nhds).sub hn_lim
    have hdiv_eq : perCapitaOutput P k_inf / k_inf = R.δ + n_inf :=
      hk_solow ▸ (solowSteadyState_spec_of_exists P hexS).2
    have hlt_div := deriv_perCapitaOutput_lt_div P hk_pos
    let η := -(deriv (perCapitaOutput P) k_inf - R.δ - n_inf)
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hψ_lim (η / 2) (half_pos (by dsimp [η]; linarith))
    have hψ_nonpos : ∀ s ≥ T₁, ψ s ≤ 0 := fun s hs ↦ by
      have hm := hT₁ s hs; rw [Real.dist_eq] at hm; linarith [(abs_lt.mp hm).2]
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hk_lim (k_inf / 2) (half_pos hk_pos)
    let T := max (max T₁ T₂) 0
    have hT0 : 0 ≤ T := le_max_right _ _
    have hT₁_le : T₁ ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
    have hT₂_le : T₂ ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
    let I_T := ∫ s in (0 : ℝ)..T, ψ s
    let m : ℝ := (c 0) ^ (-1 / R.σ) * Real.exp (-I_T) * (k_inf / 2)
    have hm_pos : 0 < m :=
      mul_pos (mul_pos (rpow_pos_of_pos hc0 _) (Real.exp_pos _)) (half_pos hk_pos)
    obtain ⟨T₃, hT₃⟩ := Metric.tendsto_atTop.mp
      ((satisfiesTransversality_iff R k c).mp htrans) (m / 2) (half_pos hm_pos)
    let t := max T T₃
    have htT : T ≤ t := le_max_left T T₃
    have ht0 : 0 ≤ t := hT0.trans htT
    have hψInt : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable ψ volume a b :=
      fun ha hab ↦ ContinuousOn.intervalIntegrable
        (by rw [uIcc_of_le hab]; exact hψC.mono fun _ hx ↦ ha.trans hx.1)
    have hexp_ident : Real.exp (-R.ρ * t) * (c t) ^ (-1 / R.σ) =
        (c 0) ^ (-1 / R.σ) * Real.exp (-(∫ s in (0 : ℝ)..t, ψ s)) := by
      have hint_rw : (∫ s in (0 : ℝ)..t,
          (deriv (perCapitaOutput P) (k s) - R.ρ - R.δ - alleeGrowthRate A (L s))) =
          (∫ s in (0 : ℝ)..t, ψ s) - R.ρ * t := by
        simp_rw [show ∀ s, (deriv (perCapitaOutput P) (k s) - R.ρ - R.δ - alleeGrowthRate A (L s)) =
          ψ s - R.ρ from fun s ↦ by dsimp [ψ]; ring]
        rw [intervalIntegral.integral_sub (hψInt le_rfl ht0) intervalIntegrable_const,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t R.ρ]
      rw [consumption_eq_mul_exp_integral hsol ht0, hint_rw,
        mul_rpow hc0.le (Real.exp_pos _).le, ← Real.exp_mul,
        show (R.σ * ((∫ s in (0 : ℝ)..t, ψ s) - R.ρ * t)) * (-1 / R.σ) =
          -(∫ s in (0 : ℝ)..t, ψ s) + R.ρ * t by field_simp [R.σ_pos.ne']; ring,
        mul_left_comm, ← Real.exp_add,
        show -R.ρ * t + (-(∫ s in (0 : ℝ)..t, ψ s) + R.ρ * t) =
          -(∫ s in (0 : ℝ)..t, ψ s) by ring]
    have hint_le : (∫ s in (0 : ℝ)..t, ψ s) ≤ I_T := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hψInt le_rfl hT0) (hψInt hT0 htT)
      have hnonpos : (∫ s in T..t, ψ s) ≤ 0 := by
        simpa only [intervalIntegral.integral_zero] using intervalIntegral.integral_mono_on htT
          (hψInt hT0 htT) intervalIntegrable_const (fun s hs ↦ hψ_nonpos s (hT₁_le.trans hs.1))
      linarith
    have hm_le : m ≤ Real.exp (-R.ρ * t) * (c t) ^ (-1 / R.σ) * k t := by
      have hkt_ge : k_inf / 2 ≤ k t := by
        have hm := hT₂ t (hT₂_le.trans htT); rw [Real.dist_eq] at hm; linarith [(abs_lt.mp hm).1]
      rw [hexp_ident]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hint_le))
        (rpow_nonneg hc0.le _)) hkt_ge (half_pos hk_pos).le
        (mul_nonneg (rpow_nonneg hc0.le _) (Real.exp_pos _).le)
    have hm_lt : Real.exp (-R.ρ * t) * (c t) ^ (-1 / R.σ) * k t < m / 2 := by
      have hm := hT₃ t (le_max_right T T₃); rw [Real.dist_eq,
        sub_zero] at hm; exact (abs_lt.mp hm).2
    linarith
  · exact ⟨hk_ramsey, hc_lim⟩

/-- **Case II Selection under Transversality**:
Under the hypotheses of `ramsey_tendsto_steadyState_dichotomy`, if initial consumption is
strictly positive (`0 < c 0`) and the discounted transversality condition holds, then Case I is
ruled out and `(k, c)` converges to the modified golden-rule steady state (Case II). -/
theorem ramsey_tendsto_steadyState_caseII
    {P : NeoclassicalProduction} (hIn : HasInadaConditions P)
    {R : RamseyParams} {A : AlleeParams} (hrδ : A.r < R.δ)
    {k c L : ℝ → ℝ} (hsol : IsRamseyAlleeSolOn P R A k c L 0)
    (hc0 : 0 < c 0) (htrans : SatisfiesTransversality R k c)
    {k_inf : ℝ} (hk_lim : Tendsto k atTop (𝓝 k_inf)) :
    let n_inf : ℝ := if L 0 < A.N then -A.r else 0
    k_inf = ramseySteadyState P R.ρ R.δ n_inf ∧
      Tendsto c atTop (𝓝 (perCapitaOutput P k_inf - (R.δ + n_inf) * k_inf)) :=
  ramsey_tendsto_steadyState_caseII_of_exists hsol
    ⟨_, solowSteadyState_spec P hIn (by
      split_ifs
      · linarith [hrδ]
      · linarith [R.δ_pos])⟩
    ⟨_, ramseySteadyState_spec P hIn (by split_ifs <;> linarith [R.ρ_pos, R.δ_pos])⟩
    hc0 htrans hk_lim
end Papers.arxiv_2509_14876
end
