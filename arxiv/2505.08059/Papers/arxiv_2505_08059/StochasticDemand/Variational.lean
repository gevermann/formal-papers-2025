module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Ravi Seshadri,
Thomas Kjær Rasmussen, Otto Anker Nielsen, "Improving Travel Time Reliability with Variable
Speed Limits", arXiv:2505.08059 (2025-09-15), https://arxiv.org/abs/2505.08059. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2505_08059.StochasticDemand.Discrete
public import Papers.arxiv_2505_08059.StochasticDemand.Continuous

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Infinite-Dimensional $L^2$ Variational Optimality and Critical Alpha Bridge

Formalization of the $L^2(\nu)$ variational optimality theorem for threshold policies
(`travelReliabilityCost_ge_max_threshold`), the density bridge
`travelReliabilityCost_max_densityProbMeasure`, $L^2$-optimality in the subcritical regime
`0 < α < criticalAlpha`, and lower-bound optimality in the critical/supercritical regime
`criticalAlpha ≤ α < 1` (Corollary 3.3 and Section 3.5 of Hammerl, Seshadri, Rasmussen, and
Nielsen, `arXiv:2505.08059`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2505_08059

/-- Under `densityProbMeasure φ a b`, `travelReliabilityCost α (fun x ↦ max x r)` equals
`scalarReliabilityCost α φ a b r`. -/
theorem travelReliabilityCost_max_densityProbMeasure (α : ℝ) {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ (Set.Icc a b)) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ φ x)
    (hint1 : ∫ x in a..b, φ x = 1) (r : ℝ) :
    travelReliabilityCost α (fun x ↦ max x r) (densityProbMeasure φ a b) =
      scalarReliabilityCost α φ a b r := by
  rw [travelReliabilityCost_def, scalarReliabilityCost_def, clippedStd_def,
    integral_max_densityProbMeasure hab hcont hnn r,
    variance_max_densityProbMeasure hab hcont hnn hint1 r]

/-- **Infinite-dimensional $L^2$ variational optimality**:
on any probability space `(Ω, ν)`, if `Tstar := fun ω ↦ max rStar (Tmin ω)` satisfies
`0 < Real.sqrt (variance Tstar ν)` and the KKT threshold conditions for `α < 1`, then `Tstar`
minimizes `travelReliabilityCost α · ν` over all `T ∈ L²(ν)` with `Tmin ≤ᵐ[ν] T`. -/
theorem travelReliabilityCost_ge_max_threshold {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {α : ℝ} (hα1 : α < 1)
    {Tmin : Ω → ℝ} (hTmin : MemLp Tmin 2 ν) (rStar : ℝ)
    (hstd : 0 < Real.sqrt (variance (fun ω ↦ max rStar (Tmin ω)) ν))
    (hle : (∫ ω, max rStar (Tmin ω) ∂ν) -
      (α / (1 - α)) * Real.sqrt (variance (fun ω ↦ max rStar (Tmin ω)) ν) ≤ rStar)
    (heq : ∀ᵐ ω ∂ν, Tmin ω ≤ rStar →
      rStar = (∫ ω, max rStar (Tmin ω) ∂ν) -
        (α / (1 - α)) * Real.sqrt (variance (fun ω ↦ max rStar (Tmin ω)) ν)) :
    ∀ T : Ω → ℝ, MemLp T 2 ν → (∀ᵐ ω ∂ν, Tmin ω ≤ T ω) →
      travelReliabilityCost α (fun ω ↦ max rStar (Tmin ω)) ν ≤ travelReliabilityCost α T ν := by
  intro T hT hfeas
  let Tstar : Ω → ℝ := fun ω ↦ max rStar (Tmin ω)
  have hTstar : MemLp Tstar 2 ν := (memLp_const rStar).sup hTmin
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let μstar : ℝ := ∫ ω, Tstar ω ∂ν
  let σstar : ℝ := Real.sqrt (variance Tstar ν)
  let lam : Ω → ℝ := fun ω ↦ α + (1 - α) * (Tstar ω - μstar) / σstar
  have hlam_nonneg : ∀ ω, 0 ≤ lam ω := fun ω ↦ by
    have htstar_ge : μstar - (α / (1 - α)) * σstar ≤ Tstar ω := hle.trans (le_max_left _ _)
    have hmul : 0 ≤ α * σstar + (1 - α) * (Tstar ω - μstar) := by
      have h1 := mul_le_mul_of_nonneg_left htstar_ge h1α.le
      have h2 : (1 - α) * (μstar - (α / (1 - α)) * σstar) = (1 - α) * μstar - α * σstar := by
        field_simp [h1α.ne']
      linarith
    have hdiv : lam ω = (α * σstar + (1 - α) * (Tstar ω - μstar)) / σstar := by
      simp only [lam]; rw [add_div, mul_div_cancel_right₀ _ hstd.ne']
    rw [hdiv]; exact div_nonneg hmul hstd.le
  have hslack : ∀ᵐ ω ∂ν, lam ω * (Tstar ω - Tmin ω) = 0 := by
    filter_upwards [heq] with ω hω
    by_cases hle' : Tmin ω ≤ rStar
    · have htstar_val : Tstar ω = rStar := max_eq_left hle'
      have hcrit : rStar = μstar - (α / (1 - α)) * σstar := hω hle'
      have h1 : (1 - α) * (Tstar ω - μstar) = -(α * σstar) := by
        rw [htstar_val, hcrit]; field_simp [h1α.ne']; ring
      have hdiv : lam ω = (α * σstar + (1 - α) * (Tstar ω - μstar)) / σstar := by
        simp only [lam]; rw [add_div, mul_div_cancel_right₀ _ hstd.ne']
      rw [hdiv, h1, add_neg_cancel, zero_div, zero_mul]
    · rw [show Tstar ω = Tmin ω from max_eq_right (not_le.mp hle').le, sub_self, mul_zero]
  have hlam_diff_nonneg : 0 ≤ ∫ ω, lam ω * (T ω - Tstar ω) ∂ν := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hfeas, hslack] with ω hω_feas hω_slack
    rw [show lam ω * (T ω - Tstar ω) =
        lam ω * (T ω - Tmin ω) - lam ω * (Tstar ω - Tmin ω) by ring, hω_slack, sub_zero]
    exact mul_nonneg (hlam_nonneg ω) (sub_nonneg.mpr hω_feas)
  have hT1 : Integrable T ν := hT.integrable one_le_two
  have hTstar1 : Integrable Tstar ν := hTstar.integrable one_le_two
  have hcov_int : Integrable (fun ω ↦ (Tstar ω - μstar) * (T ω - Tstar ω)) ν :=
    (hTstar.sub (memLp_const μstar)).integrable_mul (hT.sub hTstar)
  have hcov_cs : ∫ ω, (Tstar ω - μstar) * (T ω - Tstar ω) ∂ν ≤
      σstar * Real.sqrt (variance T ν) - variance Tstar ν := by
    have hsub : MemLp (fun ω ↦ Tstar ω - μstar) 2 ν := hTstar.sub (memLp_const μstar)
    have hTsub : MemLp (fun ω ↦ T ω - ∫ ω', T ω' ∂ν) 2 ν := hT.sub (memLp_const _)
    have hprod_cov := hsub.integrable_mul hTsub
    have hzero : ∫ ω, (Tstar ω - μstar) * ((∫ ω', T ω' ∂ν) - μstar) ∂ν = 0 := by
      rw [integral_mul_const, integral_sub hTstar1 (integrable_const μstar), integral_const,
        smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
        show μstar = ∫ ω, Tstar ω ∂ν from rfl, sub_self, zero_mul]
    have hsq_int : ∫ ω, (Tstar ω - μstar) ^ 2 ∂ν = variance Tstar ν :=
      (variance_eq_integral hTstar.aemeasurable).symm
    have hcov_val : ∫ ω, (Tstar ω - μstar) * (T ω - Tstar ω) ∂ν =
        covariance Tstar T ν - variance Tstar ν := by
      have heq' : (fun ω ↦ (Tstar ω - μstar) * (T ω - Tstar ω)) = fun ω ↦
          ((Tstar ω - μstar) * (T ω - ∫ ω', T ω' ∂ν) - (Tstar ω - μstar) ^ 2) +
            (Tstar ω - μstar) * ((∫ ω', T ω' ∂ν) - μstar) := by ext ω; ring
      have hadd := integral_add (f := fun ω ↦ (Tstar ω - μstar) * (T ω - ∫ ω', T ω' ∂ν) -
          (Tstar ω - μstar) ^ 2)
        (g := fun ω ↦ (Tstar ω - μstar) * ((∫ ω', T ω' ∂ν) - μstar))
        (hprod_cov.sub hsub.integrable_sq) ((hsub.integrable one_le_two).mul_const _)
      have hsubi := integral_sub (f := fun ω ↦ (Tstar ω - μstar) * (T ω - ∫ ω', T ω' ∂ν))
        (g := fun ω ↦ (Tstar ω - μstar) ^ 2) hprod_cov hsub.integrable_sq
      rw [heq', hadd, hsubi, hsq_int, hzero, add_zero]; rfl
    have hcs_sq : covariance Tstar T ν ^ 2 ≤ variance Tstar ν * variance T ν := by
      have hquad : ∀ t : ℝ,
          0 ≤ variance Tstar ν - 2 * t * covariance Tstar T ν + t ^ 2 * variance T ν := by
        intro t
        have hnn := variance_nonneg (fun ω ↦ Tstar ω - t * T ω) ν
        have hsubv := variance_fun_sub hTstar (hT.const_mul t)
        rw [covariance_const_mul_right, variance_const_mul] at hsubv; linarith
      by_cases hvarT0 : variance T ν = 0
      · have hcov0 : covariance Tstar T ν = 0 := by
          by_contra hne
          have hlt := hquad ((variance Tstar ν + 1) / (2 * covariance Tstar T ν))
          rw [hvarT0, mul_zero, add_zero] at hlt
          have hmul : 2 * ((variance Tstar ν + 1) / (2 * covariance Tstar T ν)) *
              covariance Tstar T ν = variance Tstar ν + 1 := by
            field_simp [mul_ne_zero two_ne_zero hne]
          linarith
        simp [hcov0, hvarT0]
      · have hvarT_pos : 0 < variance T ν := lt_of_le_of_ne (variance_nonneg T ν) (Ne.symm hvarT0)
        have hspec := hquad (covariance Tstar T ν / variance T ν)
        have hcalc : variance Tstar ν - 2 * (covariance Tstar T ν / variance T ν) *
              covariance Tstar T ν + (covariance Tstar T ν / variance T ν) ^ 2 * variance T ν =
            (variance Tstar ν * variance T ν - covariance Tstar T ν ^ 2) / variance T ν := by
          field_simp [hvarT0]; ring
        rw [hcalc] at hspec
        have hnum := mul_nonneg hspec hvarT_pos.le
        rw [div_mul_cancel₀ _ hvarT0] at hnum; linarith
    have hcs : covariance Tstar T ν ≤ σstar * Real.sqrt (variance T ν) := by
      calc covariance Tstar T ν ≤ |covariance Tstar T ν| := le_abs_self _
        _ = Real.sqrt (covariance Tstar T ν ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (variance Tstar ν * variance T ν) := Real.sqrt_le_sqrt hcs_sq
        _ = σstar * Real.sqrt (variance T ν) := Real.sqrt_mul (variance_nonneg _ _) _
    rw [hcov_val]; linarith
  have hdiv_cs : ∫ ω, ((Tstar ω - μstar) / σstar) * (T ω - Tstar ω) ∂ν ≤
      Real.sqrt (variance T ν) - σstar := by
    have hrew : (fun ω ↦ ((Tstar ω - μstar) / σstar) * (T ω - Tstar ω)) =
        fun ω ↦ σstar⁻¹ * ((Tstar ω - μstar) * (T ω - Tstar ω)) := by ext ω; ring
    rw [hrew, integral_const_mul]
    have hmul : σstar⁻¹ * (σstar * Real.sqrt (variance T ν) - variance Tstar ν) =
        Real.sqrt (variance T ν) - σstar := by
      have hsq : σstar * σstar = variance Tstar ν := Real.mul_self_sqrt (variance_nonneg _ _)
      rw [← hsq, mul_sub, inv_mul_cancel_left₀ hstd.ne', ← mul_assoc,
        inv_mul_cancel₀ hstd.ne', one_mul]
    calc σstar⁻¹ * ∫ ω, (Tstar ω - μstar) * (T ω - Tstar ω) ∂ν
        ≤ σstar⁻¹ * (σstar * Real.sqrt (variance T ν) - variance Tstar ν) :=
          mul_le_mul_of_nonneg_left hcov_cs (inv_nonneg.mpr hstd.le)
      _ = Real.sqrt (variance T ν) - σstar := hmul
  have hexpand : ∫ ω, lam ω * (T ω - Tstar ω) ∂ν =
      α * ((∫ ω, T ω ∂ν) - μstar) +
        (1 - α) * ∫ ω, ((Tstar ω - μstar) / σstar) * (T ω - Tstar ω) ∂ν := by
    have hsplit : (fun ω ↦ lam ω * (T ω - Tstar ω)) =
        fun ω ↦ α * (T ω - Tstar ω) +
          (1 - α) * (((Tstar ω - μstar) / σstar) * (T ω - Tstar ω)) := by
      ext ω; simp only [lam]; ring
    have h1 : Integrable (fun ω ↦ α * (T ω - Tstar ω)) ν := (hT1.sub hTstar1).const_mul α
    have h2 : Integrable (fun ω ↦ (1 - α) * (((Tstar ω - μstar) / σstar) * (T ω - Tstar ω))) ν :=
      (hcov_int.const_mul ((1 - α) / σstar)).congr (ae_of_all _ fun ω ↦ by ring)
    rw [hsplit, integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_sub hT1 hTstar1]
  rw [travelReliabilityCost_def, travelReliabilityCost_def]
  have hbound : ∫ ω, lam ω * (T ω - Tstar ω) ∂ν ≤
      α * ((∫ ω, T ω ∂ν) - μstar) + (1 - α) * (Real.sqrt (variance T ν) - σstar) := by
    rw [hexpand]; exact add_le_add_right (mul_le_mul_of_nonneg_left hdiv_cs h1α.le) _
  linarith

private lemma continuousOn_nonneg_of_Ioo' {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn φ (Set.Icc a b)) (hpos : ∀ x ∈ Set.Ioo a b, 0 < φ x) :
    ∀ x ∈ Set.Icc a b, 0 ≤ φ x := fun x hx ↦ by
  have hne : NeBot (𝓝[Set.Ioo a b] x) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hab.ne])
  exact ge_of_tendsto ((hcont x hx).mono_left (nhdsWithin_mono x Set.Ioo_subset_Icc_self))
    (eventually_nhdsWithin_of_forall fun y hy ↦ (hpos y hy).le)

private lemma memLp_id_densityProbMeasure {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ (Set.Icc a b)) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ φ x)
    (hint1 : ∫ x in a..b, φ x = 1) :
    MemLp (fun x : ℝ ↦ x) 2 (densityProbMeasure φ a b) := by
  have : IsProbabilityMeasure (densityProbMeasure φ a b) :=
    isProbabilityMeasure_densityProbMeasure hab hcont hnn hint1
  obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab)
    continuousOn_id.norm
  have hae_meas : AEStronglyMeasurable (fun x : ℝ ↦ x) (densityProbMeasure φ a b) := by
    rw [densityProbMeasure_def]
    exact (continuousOn_id.aestronglyMeasurable measurableSet_Icc).mono_ac
      (MeasureTheory.withDensity_absolutelyContinuous _ _)
  have hae_bound : ∀ᵐ x ∂(densityProbMeasure φ a b), ‖x‖ ≤ ‖x₀‖ := by
    rw [densityProbMeasure_def]
    exact (MeasureTheory.withDensity_absolutelyContinuous
      (volume.restrict (Set.Icc a b)) (fun x ↦ ENNReal.ofReal (φ x)))
      ((ae_restrict_mem measurableSet_Icc).mono fun _ hx ↦ hmax hx)
  exact (memLp_top_of_bound hae_meas ‖x₀‖ hae_bound).mono_exponent le_top

private lemma clippedMean_sub_self_eq' {φ : ℝ → ℝ} {a b r : ℝ}
    (hcont : ContinuousOn φ (Set.Icc a b)) (hint1 : ∫ x in a..b, φ x = 1) (hr : r ∈ Set.Icc a b) :
    clippedMean φ a b r - r = ∫ x in r..b, (x - r) * φ x := by
  have hab : a ≤ b := hr.1.trans hr.2
  have hmem_u : r ∈ Set.uIcc a b := by simpa [Set.uIcc_of_le hab] using hr
  have hint_φ : IntervalIntegrable φ volume a b := hcont.intervalIntegrable_of_Icc hab
  have hP : clippedCdf φ a r + ∫ x in r..b, φ x = 1 := by
    rw [clippedCdf_def, intervalIntegral.integral_add_adjacent_intervals
      (hint_φ.mono_set (Set.uIcc_subset_uIcc_left hmem_u))
      (hint_φ.mono_set (Set.uIcc_subset_uIcc_right hmem_u)), hint1]
  have hint_x : IntervalIntegrable (fun x ↦ x * φ x) volume r b :=
    ((continuous_id.continuousOn.mul hcont).intervalIntegrable_of_Icc hab).mono_set
      (Set.uIcc_subset_uIcc_right hmem_u)
  have hint_r : IntervalIntegrable (fun x ↦ r * φ x) volume r b :=
    (((continuousOn_const (c := r)).mul hcont).intervalIntegrable_of_Icc hab).mono_set
      (Set.uIcc_subset_uIcc_right hmem_u)
  have heq : (fun x ↦ (x - r) * φ x) = fun x ↦ x * φ x - r * φ x := by ext x; ring
  rw [heq, intervalIntegral.integral_sub (f := fun x ↦ x * φ x) (g := fun x ↦ r * φ x)
    hint_x hint_r, intervalIntegral.integral_const_mul, ← clippedUpperM1_def,
    clippedMean_eq_add hcont hr]
  have hPr : r - r * clippedCdf φ a r = r * ∫ x in r..b, φ x := by
    calc r - r * clippedCdf φ a r = r * (1 - clippedCdf φ a r) := by ring
      _ = r * ∫ x in r..b, φ x := by rw [← hP]; ring
  linarith

private lemma clippedVar_pos_of_Ico' {φ : ℝ → ℝ} {a b r : ℝ}
    (hcont : ContinuousOn φ (Set.Icc a b)) (hpos : ∀ x ∈ Set.Ioo a b, 0 < φ x)
    (hint1 : ∫ x in a..b, φ x = 1) (hr : r ∈ Set.Ico a b) : 0 < clippedVar φ a b r := by
  have hab : a ≤ b := hr.1.trans hr.2.le
  have hnn_Icc := continuousOn_nonneg_of_Ioo' (hr.1.trans_lt hr.2) hcont hpos
  have : IsProbabilityMeasure (densityProbMeasure φ a b) :=
    isProbabilityMeasure_densityProbMeasure hab hcont hnn_Icc hint1
  have hnn := variance_nonneg (fun x ↦ max x r) (densityProbMeasure φ a b)
  rw [variance_max_densityProbMeasure hab hcont hnn_Icc hint1 r] at hnn
  by_contra hle; push Not at hle
  have h0 : clippedVar φ a b r = 0 := le_antisymm hle hnn
  have hmem : MemLp (fun x ↦ max x r) 2 (densityProbMeasure φ a b) :=
    (memLp_id_densityProbMeasure hab hcont hnn_Icc hint1).sup (memLp_const r)
  have hae_eq : (fun x ↦ max x r) =ᵐ[densityProbMeasure φ a b]
      fun _ ↦ clippedMean φ a b r := by
    rw [← variance_max_densityProbMeasure hab hcont hnn_Icc hint1 r] at h0
    rw [← integral_max_densityProbMeasure hab hcont hnn_Icc r]
    exact ae_eq_integral_of_variance_eq_zero hmem h0
  have hpos_int : 0 < ∫ x in r..b, (x - clippedMean φ a b r) ^ 2 * φ x := by
    have hcont_q : ContinuousOn (fun x ↦ (x - clippedMean φ a b r) ^ 2 * φ x) (Set.Icc r b) :=
      ((continuous_id.sub continuous_const).pow 2).continuousOn.mul
        (hcont.mono (Set.Icc_subset_Icc_left hr.1))
    have hq_nn : ∀ x ∈ Set.Ioc r b, 0 ≤ (x - clippedMean φ a b r) ^ 2 * φ x :=
      fun x hx ↦ mul_nonneg (sq_nonneg _) (hnn_Icc x ⟨hr.1.trans hx.1.le, hx.2⟩)
    have hq_pos_pt : ∃ x₀ ∈ Set.Icc r b, 0 < (x₀ - clippedMean φ a b r) ^ 2 * φ x₀ := by
      let m₁ : ℝ := (2 * r + b) / 3; let m₂ : ℝ := (r + 2 * b) / 3; have hr2 := hr.2
      have hm₁ : m₁ ∈ Set.Ioo r b := ⟨by simp only [m₁]; linarith, by simp only [m₁]; linarith⟩
      have hm₂ : m₂ ∈ Set.Ioo r b := ⟨by simp only [m₂]; linarith, by simp only [m₂]; linarith⟩
      by_cases h1 : m₁ - clippedMean φ a b r = 0
      · refine ⟨m₂, Set.Ioo_subset_Icc_self hm₂, mul_pos (sq_pos_of_ne_zero ?_)
          (hpos m₂ ⟨hr.1.trans_lt hm₂.1, hm₂.2⟩)⟩
        intro h2; simp only [m₁, m₂] at h1 h2; linarith
      · exact ⟨m₁, Set.Ioo_subset_Icc_self hm₁, mul_pos (sq_pos_of_ne_zero h1)
          (hpos m₁ ⟨hr.1.trans_lt hm₁.1, hm₁.2⟩)⟩
    exact intervalIntegral.integral_pos hr.2 hcont_q hq_nn hq_pos_pt
  have hzero_int : ∫ x in a..b, (max x r - clippedMean φ a b r) ^ 2 * φ x = 0 := by
    have heq_int : ∫ x in a..b, (max x r - clippedMean φ a b r) ^ 2 * φ x =
        ∫ x, (max x r - clippedMean φ a b r) ^ 2 ∂(densityProbMeasure φ a b) := by
      rw [densityProbMeasure_def]
      have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (φ x)) (volume.restrict (Set.Icc a b)) :=
        (hcont.aestronglyMeasurable measurableSet_Icc).aemeasurable.ennreal_ofReal
      have htop : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), ENNReal.ofReal (φ x) < ⊤ :=
        ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
      rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas htop]
      have hae : (fun x ↦ (ENNReal.ofReal (φ x)).toReal •
          (max x r - clippedMean φ a b r) ^ 2) =ᵐ[volume.restrict (Set.Icc a b)]
          fun x ↦ (max x r - clippedMean φ a b r) ^ 2 * φ x :=
        (ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ by
          dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hnn_Icc x hx), mul_comm]
      rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab]
    rw [heq_int]
    have hae0 : (fun x ↦ (max x r - clippedMean φ a b r) ^ 2) =ᵐ[densityProbMeasure φ a b]
        fun _ ↦ 0 := hae_eq.mono fun _ hx ↦ by simp [hx]
    rw [integral_congr_ae hae0, integral_zero]
  have hle_split : ∫ x in r..b, (x - clippedMean φ a b r) ^ 2 * φ x ≤
      ∫ x in a..b, (max x r - clippedMean φ a b r) ^ 2 * φ x := by
    have hcont_g : ContinuousOn (fun x ↦ (max x r - clippedMean φ a b r) ^ 2 * φ x)
        (Set.Icc a b) :=
      (((continuous_id.max continuous_const).sub continuous_const).pow 2).continuousOn.mul hcont
    have hint : IntervalIntegrable
        (fun x ↦ (max x r - clippedMean φ a b r) ^ 2 * φ x) volume a b :=
      hcont_g.intervalIntegrable_of_Icc hab
    have hmem_u : r ∈ Set.uIcc a b := by
      simpa [Set.uIcc_of_le hab] using Set.Ico_subset_Icc_self hr
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc_left hmem_u))
      (hint.mono_set (Set.uIcc_subset_uIcc_right hmem_u))).symm
    have har_nn : 0 ≤ ∫ x in a..r, (max x r - clippedMean φ a b r) ^ 2 * φ x :=
      intervalIntegral.integral_nonneg hr.1 fun x hx ↦
        mul_nonneg (sq_nonneg _) (hnn_Icc x ⟨hx.1, hx.2.trans hr.2.le⟩)
    have hrb_eq : ∫ x in r..b, (max x r - clippedMean φ a b r) ^ 2 * φ x =
        ∫ x in r..b, (x - clippedMean φ a b r) ^ 2 * φ x :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hr.2.le] at hx; rw [max_eq_left hx.1]
    linarith
  linarith

/-- **Corollary 3.3 (`\label{eq:control_function}`, $L^2$ variational optimality)**:
when `α < criticalAlpha a (clippedMean φ a b a) (clippedStd φ a b a)`, any interior
root `rStar ∈ Set.Ioo a b` with `deriv (scalarReliabilityCost α φ a b) rStar = 0` induces an
$L^2$-optimal threshold policy `fun x ↦ max rStar x` for
`travelReliabilityCost α · (densityProbMeasure φ a b)`. -/
theorem travelReliabilityCost_max_optimal_of_lt_criticalAlpha {φ : ℝ → ℝ} {a b α : ℝ}
    (hab : a < b) (hcont : ContinuousOn φ (Set.Icc a b))
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < φ x) (hint1 : ∫ x in a..b, φ x = 1)
    (hα_crit : α < criticalAlpha a (clippedMean φ a b a) (clippedStd φ a b a))
    {rStar : ℝ} (hrStar_Ioo : rStar ∈ Set.Ioo a b)
    (hrStar_deriv : deriv (scalarReliabilityCost α φ a b) rStar = 0) :
    ∀ T : ℝ → ℝ, MemLp T 2 (densityProbMeasure φ a b) →
      (∀ᵐ x ∂(densityProbMeasure φ a b), x ≤ T x) →
      travelReliabilityCost α (fun x ↦ max rStar x) (densityProbMeasure φ a b) ≤
        travelReliabilityCost α T (densityProbMeasure φ a b) := by
  have hnn_Icc := continuousOn_nonneg_of_Ioo' hab hcont hpos
  have : IsProbabilityMeasure (densityProbMeasure φ a b) :=
    isProbabilityMeasure_densityProbMeasure hab.le hcont hnn_Icc hint1
  have hmean_a_gt : a < clippedMean φ a b a := by
    have hsub := clippedMean_sub_self_eq' hcont hint1 (Set.left_mem_Icc.mpr hab.le)
    have hint : IntervalIntegrable (fun x ↦ (x - a) * φ x) volume a b :=
      ((continuous_id.continuousOn.sub (continuousOn_const (c := a))).mul
        hcont).intervalIntegrable_of_Icc hab.le
    have hint_pos := intervalIntegral.intervalIntegral_pos_of_pos_on hint
      (fun x hx ↦ mul_pos (sub_pos.mpr hx.1) (hpos x hx)) hab
    linarith
  have hstd_a : 0 < clippedStd φ a b a :=
    Real.sqrt_pos.mpr (clippedVar_pos_of_Ico' hcont hpos hint1 (Set.left_mem_Ico.mpr hab))
  have hcrit_lt_one : criticalAlpha a (clippedMean φ a b a) (clippedStd φ a b a) < 1 := by
    rw [criticalAlpha_def, div_lt_one (by linarith)]; linarith
  have hα1 : α < 1 := hα_crit.trans hcrit_lt_one
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hTmin_mem := memLp_id_densityProbMeasure hab.le hcont hnn_Icc hint1
  have hmax_comm : (fun x : ℝ ↦ max rStar x) = fun x : ℝ ↦ max x rStar :=
    funext fun _ ↦ max_comm _ _
  have hstd_rStar_pos : 0 < clippedStd φ a b rStar :=
    Real.sqrt_pos.mpr (clippedVar_pos_of_Ico' hcont hpos hint1 (Set.Ioo_subset_Ico_self hrStar_Ioo))
  have hstd_rStar :
      0 < Real.sqrt (variance (fun x ↦ max rStar x) (densityProbMeasure φ a b)) := by
    rw [hmax_comm, variance_max_densityProbMeasure hab.le hcont hnn_Icc hint1 rStar]
    exact hstd_rStar_pos
  have hP_pos : 0 < clippedCdf φ a rStar := by
    have hmem_u : rStar ∈ Set.uIcc a b := by
      simpa [Set.uIcc_of_le hab.le] using Set.Ioo_subset_Icc_self hrStar_Ioo
    have hint_φ : IntervalIntegrable φ volume a b := hcont.intervalIntegrable_of_Icc hab.le
    have hint := hint_φ.mono_set (Set.uIcc_subset_uIcc_left hmem_u)
    exact intervalIntegral.intervalIntegral_pos_of_pos_on hint
      (fun x hx ↦ hpos x ⟨hx.1, hx.2.trans hrStar_Ioo.2⟩) hrStar_Ioo.1
  have hrStar_formula : rStar =
      (∫ x, max rStar x ∂(densityProbMeasure φ a b)) -
        (α / (1 - α)) * Real.sqrt (variance (fun x ↦ max rStar x) (densityProbMeasure φ a b)) := by
    rw [hmax_comm, integral_max_densityProbMeasure hab.le hcont hnn_Icc rStar,
      variance_max_densityProbMeasure hab.le hcont hnn_Icc hint1 rStar, ← clippedStd_def]
    have hd := (hasDerivAt_scalarReliabilityCost α hcont hrStar_Ioo hstd_rStar_pos).deriv
    rw [hrStar_deriv] at hd
    have hnum0 : α * clippedCdf φ a rStar + (1 - α) *
        ((rStar - clippedMean φ a b rStar) * clippedCdf φ a rStar) /
          clippedStd φ a b rStar = 0 := hd.symm
    have hmul : clippedCdf φ a rStar * (α + (1 - α) *
        ((rStar - clippedMean φ a b rStar) / clippedStd φ a b rStar)) = 0 := by
      calc clippedCdf φ a rStar * (α + (1 - α) *
            ((rStar - clippedMean φ a b rStar) / clippedStd φ a b rStar))
          = α * clippedCdf φ a rStar + (1 - α) *
              ((rStar - clippedMean φ a b rStar) * clippedCdf φ a rStar) /
                clippedStd φ a b rStar := by ring
        _ = 0 := hnum0
    have hbrack0 := (mul_eq_zero.mp hmul).resolve_left hP_pos.ne'
    have hdiv : (α * clippedStd φ a b rStar + (1 - α) * (rStar - clippedMean φ a b rStar)) /
        clippedStd φ a b rStar = 0 := by rw [← hbrack0]; field_simp [hstd_rStar_pos.ne']
    have h1 := (div_eq_zero_iff.mp hdiv).resolve_right hstd_rStar_pos.ne'
    have h2 : (1 - α) * rStar =
        (1 - α) * (clippedMean φ a b rStar - (α / (1 - α)) * clippedStd φ a b rStar) := by
      field_simp [h1α.ne']; linarith
    exact mul_left_cancel₀ h1α.ne' h2
  exact travelReliabilityCost_ge_max_threshold hα1 hTmin_mem rStar hstd_rStar
    hrStar_formula.ge (ae_of_all _ fun _ _ ↦ hrStar_formula)

/-- **Corollary 3.3 (`\label{eq:control_function}`, existence, uniqueness, and $L^2$ optimality)**:
when `0 < α < criticalAlpha a (clippedMean φ a b a) (clippedStd φ a b a)` for a continuous strictly
positive density `φ` on `(a, b)` integrating to `1` on `[a, b]` (`a < b`), there exists a unique
`rStar ∈ Set.Ioo a b` with `deriv (scalarReliabilityCost α φ a b) rStar = 0` whose threshold
policy `fun x ↦ max rStar x` minimizes `travelReliabilityCost α · (densityProbMeasure φ a b)` over
all `T ∈ L²(densityProbMeasure φ a b)` with `x ≤ T x` almost everywhere. -/
theorem existsUnique_travelReliabilityCost_max_optimal_of_lt_criticalAlpha
    {φ : ℝ → ℝ} {a b α : ℝ} (hab : a < b) (hcont : ContinuousOn φ (Set.Icc a b))
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < φ x) (hint1 : ∫ x in a..b, φ x = 1)
    (hα0 : 0 < α) (hα_crit : α < criticalAlpha a (clippedMean φ a b a) (clippedStd φ a b a)) :
    ∃! rStar : ℝ, rStar ∈ Set.Ioo a b ∧ deriv (scalarReliabilityCost α φ a b) rStar = 0 ∧
      ∀ T : ℝ → ℝ, MemLp T 2 (densityProbMeasure φ a b) →
        (∀ᵐ x ∂(densityProbMeasure φ a b), x ≤ T x) →
        travelReliabilityCost α (fun x ↦ max rStar x) (densityProbMeasure φ a b) ≤
          travelReliabilityCost α T (densityProbMeasure φ a b) := by
  obtain ⟨rStar, ⟨hrIoo, hrDeriv, _⟩, hrUniq⟩ :=
    existsUnique_deriv_scalarReliabilityCost_eq_zero_Ioo hab hcont hpos hint1 hα0 hα_crit
  refine ⟨rStar, ⟨hrIoo, hrDeriv,
    travelReliabilityCost_max_optimal_of_lt_criticalAlpha hab hcont hpos hint1 hα_crit hrIoo
      hrDeriv⟩, ?_⟩
  intro r' ⟨hr'Ioo, hr'Deriv, hr'Opt⟩
  have hnn_Icc := continuousOn_nonneg_of_Ioo' hab hcont hpos
  have : IsProbabilityMeasure (densityProbMeasure φ a b) :=
    isProbabilityMeasure_densityProbMeasure hab.le hcont hnn_Icc hint1
  refine hrUniq r' ⟨hr'Ioo, hr'Deriv, fun r _ ↦ ?_⟩
  have hmem : MemLp (fun x : ℝ ↦ max r x) 2 (densityProbMeasure φ a b) :=
    (memLp_const r).sup (memLp_id_densityProbMeasure hab.le hcont hnn_Icc hint1)
  have hle := hr'Opt (fun x ↦ max r x) hmem (ae_of_all _ fun x ↦ le_max_right r x)
  have hcomm₁ : (fun x : ℝ ↦ max r' x) = fun x ↦ max x r' := funext fun _ ↦ max_comm _ _
  have hcomm₂ : (fun x : ℝ ↦ max r x) = fun x ↦ max x r := funext fun _ ↦ max_comm _ _
  rw [hcomm₁, travelReliabilityCost_max_densityProbMeasure α hab.le hcont hnn_Icc hint1 r',
    hcomm₂, travelReliabilityCost_max_densityProbMeasure α hab.le hcont hnn_Icc hint1 r] at hle
  exact hle

/-- In the critical/supercritical regime
`criticalAlpha a (clippedMean φ a b a) (clippedStd φ a b a) ≤ α` with `α < 1`, the unclipped
identity `fun x ↦ x` minimizes `travelReliabilityCost α · (densityProbMeasure φ a b)` over all
`T ∈ L²(densityProbMeasure φ a b)` with `x ≤ T x` almost everywhere. -/
theorem travelReliabilityCost_id_optimal_of_criticalAlpha_le {φ : ℝ → ℝ} {a b α : ℝ}
    (hab : a < b) (hcont : ContinuousOn φ (Set.Icc a b))
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < φ x) (hint1 : ∫ x in a..b, φ x = 1)
    (hα_crit : criticalAlpha a (clippedMean φ a b a) (clippedStd φ a b a) ≤ α) (hα1 : α < 1) :
    ∀ T : ℝ → ℝ, MemLp T 2 (densityProbMeasure φ a b) →
      (∀ᵐ x ∂(densityProbMeasure φ a b), x ≤ T x) →
      travelReliabilityCost α (fun x ↦ x) (densityProbMeasure φ a b) ≤
        travelReliabilityCost α T (densityProbMeasure φ a b) := by
  have hnn_Icc := continuousOn_nonneg_of_Ioo' hab hcont hpos
  have : IsProbabilityMeasure (densityProbMeasure φ a b) :=
    isProbabilityMeasure_densityProbMeasure hab.le hcont hnn_Icc hint1
  have hmean_a_ge : 0 ≤ clippedMean φ a b a - a := by
    rw [clippedMean_sub_self_eq' hcont hint1 (Set.left_mem_Icc.mpr hab.le)]
    exact intervalIntegral.integral_nonneg hab.le fun x hx ↦
      mul_nonneg (sub_nonneg.mpr hx.1) (hnn_Icc x hx)
  have hstd_a : 0 < clippedStd φ a b a :=
    Real.sqrt_pos.mpr (clippedVar_pos_of_Ico' hcont hpos hint1 (Set.left_mem_Ico.mpr hab))
  have hTmin_mem := memLp_id_densityProbMeasure hab.le hcont hnn_Icc hint1
  have hae_Icc : ∀ᵐ x ∂(densityProbMeasure φ a b), x ∈ Set.Icc a b := by
    rw [densityProbMeasure_def]
    exact (MeasureTheory.withDensity_absolutelyContinuous
      (volume.restrict (Set.Icc a b)) (fun x ↦ ENNReal.ofReal (φ x)))
      (ae_restrict_mem measurableSet_Icc)
  have hmax_ae : (fun x : ℝ ↦ max a x) =ᵐ[densityProbMeasure φ a b] fun x ↦ x :=
    hae_Icc.mono fun _ hx ↦ max_eq_right hx.1
  have hmax_comm : (fun x : ℝ ↦ max a x) = fun x : ℝ ↦ max x a := funext fun _ ↦ max_comm _ _
  have hvar_eq : variance (fun x ↦ max a x) (densityProbMeasure φ a b) = clippedVar φ a b a := by
    rw [hmax_comm]; exact variance_max_densityProbMeasure hab.le hcont hnn_Icc hint1 a
  have hmean_eq : ∫ x, max a x ∂(densityProbMeasure φ a b) = clippedMean φ a b a := by
    rw [hmax_comm]; exact integral_max_densityProbMeasure hab.le hcont hnn_Icc a
  have hstd_pos : 0 < Real.sqrt (variance (fun x ↦ max a x) (densityProbMeasure φ a b)) := by
    rw [hvar_eq]; exact hstd_a
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hle : (∫ x, max a x ∂(densityProbMeasure φ a b)) -
      (α / (1 - α)) * Real.sqrt (variance (fun x ↦ max a x) (densityProbMeasure φ a b)) ≤ a := by
    rw [hmean_eq, hvar_eq, ← clippedStd_def]
    have hmul : (1 - α) * (clippedMean φ a b a - a) ≤ α * clippedStd φ a b a := by
      rw [criticalAlpha_def] at hα_crit
      have hdiv := (div_le_iff₀ (by linarith : 0 < clippedMean φ a b a - a + clippedStd φ a b a)).mp
        hα_crit
      linarith
    have hstep : (1 - α) * (clippedMean φ a b a - (α / (1 - α)) * clippedStd φ a b a) ≤
        (1 - α) * a := by field_simp [h1α.ne']; linarith
    exact le_of_mul_le_mul_left hstep h1α
  have heq : ∀ᵐ x ∂(densityProbMeasure φ a b), x ≤ a →
      a = (∫ x', max a x' ∂(densityProbMeasure φ a b)) -
        (α / (1 - α)) * Real.sqrt (variance (fun x' ↦ max a x') (densityProbMeasure φ a b)) := by
    rw [densityProbMeasure_def]
    refine (MeasureTheory.withDensity_absolutelyContinuous
      (volume.restrict (Set.Icc a b)) (fun x ↦ ENNReal.ofReal (φ x))) ?_
    have hnull : volume.restrict (Set.Icc a b) {x | ¬¬x ≤ a} = 0 := by
      rw [Measure.restrict_apply (by simp only [not_not]; exact measurableSet_Iic)]
      exact measure_mono_null (fun x hx ↦ le_antisymm (by simpa using hx.1) hx.2.1)
        (measure_singleton a)
    have hae_gt : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), ¬ x ≤ a := by rw [ae_iff]; exact hnull
    exact hae_gt.mono fun _ hx hle' ↦ absurd hle' hx
  intro T hT hfeas
  have hcost_eq : travelReliabilityCost α (fun x ↦ max a x) (densityProbMeasure φ a b) =
      travelReliabilityCost α (fun x ↦ x) (densityProbMeasure φ a b) := by
    rw [travelReliabilityCost_def, travelReliabilityCost_def,
      integral_congr_ae hmax_ae, variance_congr hmax_ae]
  rw [← hcost_eq]
  exact travelReliabilityCost_ge_max_threshold hα1 hTmin_mem a hstd_pos hle heq T hT hfeas

end Papers.arxiv_2505_08059

end
