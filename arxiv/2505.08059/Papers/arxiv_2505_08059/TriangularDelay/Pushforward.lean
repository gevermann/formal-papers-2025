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

public import Papers.arxiv_2505_08059.StochasticDemand
public import Papers.arxiv_2505_08059.TriangularDelay.Regularity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Change-of-Variable Pushforward Density and Critical Risk Weight Bridge

Formalization of the Section 3.5 change-of-variable pushforward density theorem for
$p_{\mathcal{T}_{\mathrm{avg}}}(t) = p_{q_p}(\mathcal{T}_{\mathrm{avg}}^{-1}(t))\,
\lvert \frac{d}{dt}\mathcal{T}_{\mathrm{avg}}^{-1}(t)\rvert$ and its connection to the Section 3.2
critical risk weight $\alpha_{\mathrm{crit}}$ (Hammerl, Seshadri, Rasmussen, and Nielsen,
`arXiv:2505.08059`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_08059.pushforwardDensity`
- `Papers.arxiv_2505_08059.isProbabilityMeasure_pushforwardDensity`
- `Papers.arxiv_2505_08059.map_densityProbMeasure_eq_densityProbMeasure`
- `Papers.arxiv_2505_08059.pushforward_lt_criticalAlpha_optimal`
- `Papers.arxiv_2505_08059.pushforward_criticalAlpha_le_optimal`
- `Papers.arxiv_2505_08059.triAvgTravelTime_pushforward_density_and_criticalAlpha`
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2505_08059

section PushforwardDensityAndCriticalAlpha

/-- Change-of-variable pushforward density
$p_{g(X)}(t) = \varphi(g^{-1}(t))\,|(g^{-1})'(t)|$. -/
def pushforwardDensity (φ gInv gInv' : ℝ → ℝ) (t : ℝ) : ℝ := φ (gInv t) * |gInv' t|
lemma pushforwardDensity_def (φ gInv gInv' : ℝ → ℝ) (t : ℝ) :
    pushforwardDensity φ gInv gInv' t = φ (gInv t) * |gInv' t| := rfl
@[simp, grind =] lemma pushforwardDensity_apply (φ gInv gInv' : ℝ → ℝ) (t : ℝ) :
    pushforwardDensity φ gInv gInv' t = φ (gInv t) * |gInv' t| := rfl

private lemma gInv_mapsTo_and_strictMonoOn {t₀ t₁ : ℝ} {g gInv gInv' : ℝ → ℝ}
    (hg_comp : ∀ t ∈ Set.Icc t₀ t₁, g (gInv t) = t)
    (hgInv_deriv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt gInv (gInv' t) t)
    (hgInv'_nn : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ gInv' t) :
    MonotoneOn gInv (Set.Icc t₀ t₁) ∧ StrictMonoOn gInv (Set.Icc t₀ t₁) ∧
      ContinuousOn gInv (Set.Icc t₀ t₁) := by
  have hcont : ContinuousOn gInv (Set.Icc t₀ t₁) := fun t ht' ↦
    (hgInv_deriv t ht').continuousAt.continuousWithinAt
  have hmono : MonotoneOn gInv (Set.Icc t₀ t₁) :=
    monotoneOn_of_deriv_nonneg (convex_Icc t₀ t₁) hcont
      (fun t ht' ↦ ((hgInv_deriv t (interior_subset ht')).differentiableAt).differentiableWithinAt)
      (fun t ht' ↦ by
        rw [(hgInv_deriv t (interior_subset ht')).deriv]
        exact hgInv'_nn t (interior_subset ht'))
  have hsmono : StrictMonoOn gInv (Set.Icc t₀ t₁) := by
    intro u hu v hv huv
    refine lt_of_le_of_ne (hmono hu hv huv.le) fun heq ↦ huv.ne ?_
    calc u = g (gInv u) := (hg_comp u hu).symm
      _ = g (gInv v) := by rw [heq]
      _ = v := hg_comp v hv
  exact ⟨hmono, hsmono, hcont⟩

/-- Continuity of `pushforwardDensity φ gInv gInv'` on `[t₀, t₁]`. -/
theorem continuousOn_pushforwardDensity {c d t₀ t₁ : ℝ} {φ g gInv gInv' : ℝ → ℝ}
    (ht : t₀ < t₁) (hφ_cont : ContinuousOn φ (Set.Icc c d)) (hgInv_left : gInv t₀ = c)
    (hgInv_right : gInv t₁ = d) (hg_comp : ∀ t ∈ Set.Icc t₀ t₁, g (gInv t) = t)
    (hgInv_deriv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt gInv (gInv' t) t)
    (hgInv'_cont : ContinuousOn gInv' (Set.Icc t₀ t₁))
    (hgInv'_nn : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ gInv' t) :
    ContinuousOn (pushforwardDensity φ gInv gInv') (Set.Icc t₀ t₁) := by
  obtain ⟨hmono, _, hcont⟩ := gInv_mapsTo_and_strictMonoOn hg_comp hgInv_deriv hgInv'_nn
  have hmaps : MapsTo gInv (Set.Icc t₀ t₁) (Set.Icc c d) := fun t ht' ↦
    ⟨hgInv_left ▸ hmono (left_mem_Icc.mpr ht.le) ht' ht'.1,
      hgInv_right ▸ hmono ht' (right_mem_Icc.mpr ht.le) ht'.2⟩
  unfold pushforwardDensity
  exact (hφ_cont.comp hcont hmaps).mul hgInv'_cont.abs

/-- The pushforward density `pushforwardDensity φ gInv gInv'` integrates to `1` on `[t₀, t₁]`. -/
theorem integral_pushforwardDensity_eq_one {c d t₀ t₁ : ℝ} {φ g gInv gInv' : ℝ → ℝ}
    (ht : t₀ < t₁) (hφ_int : ∫ x in c..d, φ x = 1) (hgInv_left : gInv t₀ = c)
    (hgInv_right : gInv t₁ = d) (hg_comp : ∀ t ∈ Set.Icc t₀ t₁, g (gInv t) = t)
    (hgInv_deriv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt gInv (gInv' t) t)
    (hgInv'_nn : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ gInv' t) :
    ∫ t in t₀..t₁, pushforwardDensity φ gInv gInv' t = 1 := by
  obtain ⟨_, _, hcont⟩ := gInv_mapsTo_and_strictMonoOn hg_comp hgInv_deriv hgInv'_nn
  have hcongr : ∫ t in t₀..t₁, pushforwardDensity φ gInv gInv' t =
      ∫ t in t₀..t₁, (φ ∘ gInv) t * gInv' t :=
    intervalIntegral.integral_congr fun t ht' ↦ by
      rw [Set.uIcc_of_le ht.le] at ht'
      rw [pushforwardDensity_def, Function.comp_apply, abs_of_nonneg (hgInv'_nn t ht')]
  rw [hcongr]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := t₀) (b := t₁)
    (g := φ) (by rwa [Set.uIcc_of_le ht.le])
    (fun t ht' ↦ by
      rw [min_eq_left ht.le, max_eq_right ht.le] at ht'
      exact hgInv_deriv t (Set.Ioo_subset_Icc_self ht'))
    (fun t ht' ↦ by
      rw [min_eq_left ht.le, max_eq_right ht.le] at ht'
      exact hgInv'_nn t (Set.Ioo_subset_Icc_self ht'))
  rwa [hsub, hgInv_left, hgInv_right]

/-- The pushforward density induces a genuine `IsProbabilityMeasure`. -/
theorem isProbabilityMeasure_pushforwardDensity {c d t₀ t₁ : ℝ} {φ g gInv gInv' : ℝ → ℝ}
    (ht : t₀ < t₁) (hφ_cont : ContinuousOn φ (Set.Icc c d))
    (hφ_nn : ∀ x ∈ Set.Icc c d, 0 ≤ φ x) (hφ_int : ∫ x in c..d, φ x = 1)
    (hgInv_left : gInv t₀ = c) (hgInv_right : gInv t₁ = d)
    (hg_comp : ∀ t ∈ Set.Icc t₀ t₁, g (gInv t) = t)
    (hgInv_deriv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt gInv (gInv' t) t)
    (hgInv'_cont : ContinuousOn gInv' (Set.Icc t₀ t₁))
    (hgInv'_nn : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ gInv' t) :
    IsProbabilityMeasure (densityProbMeasure (pushforwardDensity φ gInv gInv') t₀ t₁) := by
  obtain ⟨hmono, _, _⟩ := gInv_mapsTo_and_strictMonoOn hg_comp hgInv_deriv hgInv'_nn
  have hnn : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ pushforwardDensity φ gInv gInv' t := fun t ht' ↦ by
    have hmem : gInv t ∈ Set.Icc c d :=
      ⟨hgInv_left ▸ hmono (left_mem_Icc.mpr ht.le) ht' ht'.1,
        hgInv_right ▸ hmono ht' (right_mem_Icc.mpr ht.le) ht'.2⟩
    rw [pushforwardDensity_def]; exact mul_nonneg (hφ_nn _ hmem) (abs_nonneg _)
  exact isProbabilityMeasure_densityProbMeasure ht.le
    (continuousOn_pushforwardDensity ht hφ_cont hgInv_left hgInv_right hg_comp hgInv_deriv
      hgInv'_cont hgInv'_nn)
    hnn
    (integral_pushforwardDensity_eq_one ht hφ_int hgInv_left hgInv_right hg_comp hgInv_deriv
      hgInv'_nn)

private lemma densityProbMeasure_Iic_eq {φ : ℝ → ℝ} {a b r : ℝ}
    (hcont : ContinuousOn φ (Set.Icc a b)) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ φ x)
    (hr : r ∈ Set.Icc a b) :
    densityProbMeasure φ a b (Set.Iic r) = ENNReal.ofReal (∫ x in a..r, φ x) := by
  have h_inter : Set.Iic r ∩ Set.Icc a b = Set.Icc a r := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, ⟨h.1, h.2.trans hr.2⟩⟩⟩
  rw [densityProbMeasure_def, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, h_inter]
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Icc a r)] φ := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    exact ae_of_all _ fun x hx ↦ hnn x ⟨hx.1, hx.2.trans hr.2⟩
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    ((hcont.mono (Set.Icc_subset_Icc_right hr.2)).integrableOn_Icc) hnn_ae,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.1]

/-- **Change-of-variable pushforward density theorem** (`\label{eq:avg_tt_s1}`, lines 592–595 of
`arXiv:2505.08059`): pushing forward `densityProbMeasure φ c d` by `g : [c, d] → [t₀, t₁]`
with differentiable monotone inverse `gInv` equals
`densityProbMeasure (pushforwardDensity φ gInv gInv') t₀ t₁`. -/
theorem map_densityProbMeasure_eq_densityProbMeasure {c d t₀ t₁ : ℝ} {φ g gInv gInv' : ℝ → ℝ}
    (hcd : c < d) (ht : t₀ < t₁) (hφ_cont : ContinuousOn φ (Set.Icc c d))
    (hφ_nn : ∀ x ∈ Set.Icc c d, 0 ≤ φ x) (hφ_int : ∫ x in c..d, φ x = 1)
    (hg_cont : ContinuousOn g (Set.Icc c d)) (hg_mem : ∀ x ∈ Set.Icc c d, g x ∈ Set.Icc t₀ t₁)
    (hgInv_left : gInv t₀ = c) (hgInv_right : gInv t₁ = d)
    (hgInv_comp : ∀ x ∈ Set.Icc c d, gInv (g x) = x)
    (hg_comp : ∀ t ∈ Set.Icc t₀ t₁, g (gInv t) = t)
    (hgInv_deriv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt gInv (gInv' t) t)
    (hgInv'_cont : ContinuousOn gInv' (Set.Icc t₀ t₁))
    (hgInv'_nn : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ gInv' t) :
    (densityProbMeasure φ c d).map g =
      densityProbMeasure (pushforwardDensity φ gInv gInv') t₀ t₁ := by
  have hg_aemeas : AEMeasurable g (densityProbMeasure φ c d) := by
    rw [densityProbMeasure_def]
    exact ((hg_cont.aestronglyMeasurable measurableSet_Icc).aemeasurable).mono_ac
      (MeasureTheory.withDensity_absolutelyContinuous _ _)
  have : IsProbabilityMeasure (densityProbMeasure φ c d) :=
    isProbabilityMeasure_densityProbMeasure hcd.le hφ_cont hφ_nn hφ_int
  have : IsProbabilityMeasure ((densityProbMeasure φ c d).map g) :=
    (Measure.isProbabilityMeasure_map_iff hg_aemeas).mpr inferInstance
  have : IsProbabilityMeasure (densityProbMeasure (pushforwardDensity φ gInv gInv') t₀ t₁) :=
    isProbabilityMeasure_pushforwardDensity ht hφ_cont hφ_nn hφ_int hgInv_left hgInv_right
      hg_comp hgInv_deriv hgInv'_cont hgInv'_nn
  obtain ⟨hmono, hsmono, hcont_gInv⟩ :=
    gInv_mapsTo_and_strictMonoOn hg_comp hgInv_deriv hgInv'_nn
  have hψ_cont := continuousOn_pushforwardDensity ht hφ_cont hgInv_left hgInv_right hg_comp
    hgInv_deriv hgInv'_cont hgInv'_nn
  have hψ_nn : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ pushforwardDensity φ gInv gInv' t := fun t ht' ↦ by
    have hmem : gInv t ∈ Set.Icc c d :=
      ⟨hgInv_left ▸ hmono (left_mem_Icc.mpr ht.le) ht' ht'.1,
        hgInv_right ▸ hmono ht' (right_mem_Icc.mpr ht.le) ht'.2⟩
    rw [pushforwardDensity_def]; exact mul_nonneg (hφ_nn _ hmem) (abs_nonneg _)
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hg_aemeas measurableSet_Iic]
  have hae_c : ∀ᵐ x ∂(densityProbMeasure φ c d), x ∈ Set.Icc c d := by
    rw [densityProbMeasure_def]
    exact (MeasureTheory.withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Icc)
  have hae_t : ∀ᵐ u ∂(densityProbMeasure (pushforwardDensity φ gInv gInv') t₀ t₁),
      u ∈ Set.Icc t₀ t₁ := by
    rw [densityProbMeasure_def]
    exact (MeasureTheory.withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Icc)
  rcases lt_or_ge t t₀ with ht_lt | ht_ge
  · have h_lhs : densityProbMeasure φ c d (g ⁻¹' Set.Iic t) = 0 :=
      measure_mono_null (t := {x | ¬ x ∈ Set.Icc c d})
        (fun x (hle : g x ≤ t) (hx : x ∈ Set.Icc c d) ↦
          absurd (hg_mem x hx).1 (not_le.mpr (lt_of_le_of_lt hle ht_lt))) (ae_iff.mp hae_c)
    have h_rhs : densityProbMeasure (pushforwardDensity φ gInv gInv') t₀ t₁ (Set.Iic t) = 0 :=
      measure_mono_null (t := {u | ¬ u ∈ Set.Icc t₀ t₁})
        (fun u (hle : u ≤ t) (hu : u ∈ Set.Icc t₀ t₁) ↦
          absurd hu.1 (not_le.mpr (lt_of_le_of_lt hle ht_lt))) (ae_iff.mp hae_t)
    rw [h_lhs, h_rhs]
  · rcases le_or_gt t₁ t with ht_ge1 | ht_lt1
    · have h_nm_lhs : NullMeasurableSet (g ⁻¹' Set.Iic t) (densityProbMeasure φ c d) :=
        hg_aemeas.nullMeasurable measurableSet_Iic
      have h_compl_lhs : densityProbMeasure φ c d (g ⁻¹' Set.Iic t)ᶜ = 0 :=
        ae_iff.mp (hae_c.mono fun x hx ↦ (hg_mem x hx).2.trans ht_ge1)
      have h_lhs : densityProbMeasure φ c d (g ⁻¹' Set.Iic t) = 1 := by
        have hsum := measure_add_measure_compl₀ h_nm_lhs
        rw [h_compl_lhs, add_zero, measure_univ] at hsum; exact hsum
      have h_compl_rhs :
          densityProbMeasure (pushforwardDensity φ gInv gInv') t₀ t₁ (Set.Iic t)ᶜ = 0 :=
        ae_iff.mp (hae_t.mono fun u hu ↦ hu.2.trans ht_ge1)
      have h_rhs : densityProbMeasure (pushforwardDensity φ gInv gInv') t₀ t₁ (Set.Iic t) = 1 := by
        have hsum := measure_add_measure_compl (measurableSet_Iic (a := t))
          (μ := densityProbMeasure (pushforwardDensity φ gInv gInv') t₀ t₁)
        rw [h_compl_rhs, add_zero, measure_univ] at hsum; exact hsum
      rw [h_lhs, h_rhs]
    · have ht_mem : t ∈ Set.Icc t₀ t₁ := ⟨ht_ge, ht_lt1.le⟩
      have hgInv_mem : gInv t ∈ Set.Icc c d :=
        ⟨hgInv_left ▸ hmono (left_mem_Icc.mpr ht.le) ht_mem ht_ge,
          hgInv_right ▸ hmono ht_mem (right_mem_Icc.mpr ht.le) ht_lt1.le⟩
      have h_ae_eq : g ⁻¹' Set.Iic t =ᵐ[densityProbMeasure φ c d]
          (Set.Iic (gInv t) : Set ℝ) := by
        filter_upwards [hae_c] with x hx
        simp only [Set.mem_preimage, Set.mem_Iic]
        constructor
        · intro hle
          rw [← hgInv_comp x hx]; exact hmono (hg_mem x hx) ht_mem hle
        · intro hle
          by_contra hlt; push Not at hlt
          have hlt' := hsmono ht_mem (hg_mem x hx) hlt
          rw [hgInv_comp x hx] at hlt'; exact lt_irrefl x (lt_of_le_of_lt hle hlt')
      rw [measure_congr h_ae_eq, densityProbMeasure_Iic_eq hφ_cont hφ_nn hgInv_mem,
        densityProbMeasure_Iic_eq hψ_cont hψ_nn ht_mem]
      congr 1
      have hcongr : ∫ u in t₀..t, pushforwardDensity φ gInv gInv' u =
          ∫ u in t₀..t, (φ ∘ gInv) u * gInv' u :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le ht_ge] at hu
          have hu' : u ∈ Set.Icc t₀ t₁ := ⟨hu.1, hu.2.trans ht_lt1.le⟩
          rw [pushforwardDensity_def, Function.comp_apply, abs_of_nonneg (hgInv'_nn u hu')]
      rw [hcongr]
      have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
        (a := t₀) (b := t) (f := gInv) (f' := gInv') (g := φ)
        (by rw [Set.uIcc_of_le ht_ge]; exact hcont_gInv.mono (Set.Icc_subset_Icc_right ht_lt1.le))
        (fun u hu ↦ by
          rw [min_eq_left ht_ge, max_eq_right ht_ge] at hu
          exact hgInv_deriv u ⟨hu.1.le, hu.2.le.trans ht_lt1.le⟩)
        (fun u hu ↦ by
          rw [min_eq_left ht_ge, max_eq_right ht_ge] at hu
          exact hgInv'_nn u ⟨hu.1.le, hu.2.le.trans ht_lt1.le⟩)
      rw [hsub, hgInv_left]

private lemma pushforwardDensity_pos_on_Ioo {c d t₀ t₁ : ℝ} {φ g gInv gInv' : ℝ → ℝ}
    (ht : t₀ < t₁) (hφ_pos : ∀ x ∈ Set.Ioo c d, 0 < φ x)
    (hgInv_left : gInv t₀ = c) (hgInv_right : gInv t₁ = d)
    (hg_comp : ∀ t ∈ Set.Icc t₀ t₁, g (gInv t) = t)
    (hgInv_deriv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt gInv (gInv' t) t)
    (hgInv'_pos : ∀ t ∈ Set.Ioo t₀ t₁, 0 < gInv' t)
    (hgInv'_nn : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ gInv' t) :
    ∀ t ∈ Set.Ioo t₀ t₁, 0 < pushforwardDensity φ gInv gInv' t := by
  obtain ⟨_, hsmono, _⟩ := gInv_mapsTo_and_strictMonoOn hg_comp hgInv_deriv hgInv'_nn
  intro t ht'
  have hgInv_Ioo : gInv t ∈ Set.Ioo c d :=
    ⟨hgInv_left ▸ hsmono (left_mem_Icc.mpr ht.le) (Set.Ioo_subset_Icc_self ht') ht'.1,
      hgInv_right ▸ hsmono (Set.Ioo_subset_Icc_self ht') (right_mem_Icc.mpr ht.le) ht'.2⟩
  rw [pushforwardDensity_def]
  exact mul_pos (hφ_pos _ hgInv_Ioo) (abs_pos.mpr (hgInv'_pos t ht').ne')

private lemma nonneg_on_Icc_of_pos_on_Ioo {c d : ℝ} {φ : ℝ → ℝ} (hcd : c < d)
    (hφ_cont : ContinuousOn φ (Set.Icc c d)) (hφ_pos : ∀ x ∈ Set.Ioo c d, 0 < φ x) :
    ∀ x ∈ Set.Icc c d, 0 ≤ φ x := fun x hx ↦ by
  have hne : NeBot (𝓝[Set.Ioo c d] x) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hcd.ne])
  exact ge_of_tendsto ((hφ_cont x hx).mono_left (nhdsWithin_mono x Set.Ioo_subset_Icc_self))
    (eventually_nhdsWithin_of_forall fun y hy ↦ (hφ_pos y hy).le)

/-- Connection between the Section 3.5 change-of-variable pushforward density and Section 3.2
subcritical threshold optimality (`0 < α < criticalAlpha`). -/
theorem pushforward_lt_criticalAlpha_optimal {c d t₀ t₁ α : ℝ} {φ g gInv gInv' : ℝ → ℝ}
    (hcd : c < d) (ht : t₀ < t₁) (hφ_cont : ContinuousOn φ (Set.Icc c d))
    (hφ_pos : ∀ x ∈ Set.Ioo c d, 0 < φ x) (hφ_int : ∫ x in c..d, φ x = 1)
    (hg_cont : ContinuousOn g (Set.Icc c d)) (hg_mem : ∀ x ∈ Set.Icc c d, g x ∈ Set.Icc t₀ t₁)
    (hgInv_left : gInv t₀ = c) (hgInv_right : gInv t₁ = d)
    (hgInv_comp : ∀ x ∈ Set.Icc c d, gInv (g x) = x)
    (hg_comp : ∀ t ∈ Set.Icc t₀ t₁, g (gInv t) = t)
    (hgInv_deriv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt gInv (gInv' t) t)
    (hgInv'_cont : ContinuousOn gInv' (Set.Icc t₀ t₁))
    (hgInv'_pos : ∀ t ∈ Set.Ioo t₀ t₁, 0 < gInv' t)
    (hgInv'_nn : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ gInv' t) (hα0 : 0 < α)
    (hα_crit : α < criticalAlpha t₀
      (clippedMean (pushforwardDensity φ gInv gInv') t₀ t₁ t₀)
      (clippedStd (pushforwardDensity φ gInv gInv') t₀ t₁ t₀)) :
    ∃! rStar : ℝ, rStar ∈ Set.Ioo t₀ t₁ ∧
      deriv (scalarReliabilityCost α (pushforwardDensity φ gInv gInv') t₀ t₁) rStar = 0 ∧
      ∀ T : ℝ → ℝ, MemLp T 2 ((densityProbMeasure φ c d).map g) →
        (∀ᵐ t ∂((densityProbMeasure φ c d).map g), t ≤ T t) →
        travelReliabilityCost α (fun t ↦ max rStar t) ((densityProbMeasure φ c d).map g) ≤
          travelReliabilityCost α T ((densityProbMeasure φ c d).map g) := by
  have hmap := map_densityProbMeasure_eq_densityProbMeasure hcd ht hφ_cont
    (nonneg_on_Icc_of_pos_on_Ioo hcd hφ_cont hφ_pos) hφ_int hg_cont hg_mem hgInv_left hgInv_right
    hgInv_comp hg_comp hgInv_deriv hgInv'_cont hgInv'_nn
  rw [hmap]
  exact existsUnique_travelReliabilityCost_max_optimal_of_lt_criticalAlpha ht
    (continuousOn_pushforwardDensity ht hφ_cont hgInv_left hgInv_right hg_comp hgInv_deriv
      hgInv'_cont hgInv'_nn)
    (pushforwardDensity_pos_on_Ioo ht hφ_pos hgInv_left hgInv_right hg_comp hgInv_deriv
      hgInv'_pos hgInv'_nn)
    (integral_pushforwardDensity_eq_one ht hφ_int hgInv_left hgInv_right hg_comp hgInv_deriv
      hgInv'_nn)
    hα0 hα_crit

/-- Connection between the Section 3.5 change-of-variable pushforward density and Section 3.2
critical/supercritical lower-bound optimality (`criticalAlpha ≤ α < 1`). -/
theorem pushforward_criticalAlpha_le_optimal {c d t₀ t₁ α : ℝ} {φ g gInv gInv' : ℝ → ℝ}
    (hcd : c < d) (ht : t₀ < t₁) (hφ_cont : ContinuousOn φ (Set.Icc c d))
    (hφ_pos : ∀ x ∈ Set.Ioo c d, 0 < φ x) (hφ_int : ∫ x in c..d, φ x = 1)
    (hg_cont : ContinuousOn g (Set.Icc c d)) (hg_mem : ∀ x ∈ Set.Icc c d, g x ∈ Set.Icc t₀ t₁)
    (hgInv_left : gInv t₀ = c) (hgInv_right : gInv t₁ = d)
    (hgInv_comp : ∀ x ∈ Set.Icc c d, gInv (g x) = x)
    (hg_comp : ∀ t ∈ Set.Icc t₀ t₁, g (gInv t) = t)
    (hgInv_deriv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt gInv (gInv' t) t)
    (hgInv'_cont : ContinuousOn gInv' (Set.Icc t₀ t₁))
    (hgInv'_pos : ∀ t ∈ Set.Ioo t₀ t₁, 0 < gInv' t)
    (hgInv'_nn : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ gInv' t)
    (hα_crit : criticalAlpha t₀
      (clippedMean (pushforwardDensity φ gInv gInv') t₀ t₁ t₀)
      (clippedStd (pushforwardDensity φ gInv gInv') t₀ t₁ t₀) ≤ α)
    (hα1 : α < 1) :
    ∀ T : ℝ → ℝ, MemLp T 2 ((densityProbMeasure φ c d).map g) →
      (∀ᵐ t ∂((densityProbMeasure φ c d).map g), t ≤ T t) →
      travelReliabilityCost α (fun t ↦ t) ((densityProbMeasure φ c d).map g) ≤
        travelReliabilityCost α T ((densityProbMeasure φ c d).map g) := by
  have hmap := map_densityProbMeasure_eq_densityProbMeasure hcd ht hφ_cont
    (nonneg_on_Icc_of_pos_on_Ioo hcd hφ_cont hφ_pos) hφ_int hg_cont hg_mem hgInv_left hgInv_right
    hgInv_comp hg_comp hgInv_deriv hgInv'_cont hgInv'_nn
  rw [hmap]
  exact travelReliabilityCost_id_optimal_of_criticalAlpha_le ht
    (continuousOn_pushforwardDensity ht hφ_cont hgInv_left hgInv_right hg_comp hgInv_deriv
      hgInv'_cont hgInv'_nn)
    (pushforwardDensity_pos_on_Ioo ht hφ_pos hgInv_left hgInv_right hg_comp hgInv_deriv
      hgInv'_pos hgInv'_nn)
    (integral_pushforwardDensity_eq_one ht hφ_int hgInv_left hgInv_right hg_comp hgInv_deriv
      hgInv'_nn)
    hα_crit hα1

/-- End-to-end Section 3.5 bridge: for any `0 ≤ a < C`, `0 ≤ b < C`, congested interval
`C < c < d`, and continuous strictly positive PDF `φ` on `(c, d)`, the pushforward of
`densityProbMeasure φ c d` by `triAvgTravelTime a b C` has an explicit pushforward density on
`[g c, g d]` satisfying both regimes of the `criticalAlpha` variational threshold theorem. -/
theorem triAvgTravelTime_pushforward_density_and_criticalAlpha {a b C c d : ℝ} {φ : ℝ → ℝ}
    (ha0 : 0 ≤ a) (haC : a < C) (hb0 : 0 ≤ b) (hbC : b < C) (hcC : C < c) (hcd : c < d)
    (hφ_cont : ContinuousOn φ (Set.Icc c d)) (hφ_pos : ∀ x ∈ Set.Ioo c d, 0 < φ x)
    (hφ_int : ∫ x in c..d, φ x = 1) :
    let g := triAvgTravelTime a b C
    let t₀ := g c
    let t₁ := g d
    ∃ gInv gInv' : ℝ → ℝ, t₀ < t₁ ∧
      (densityProbMeasure φ c d).map g =
        densityProbMeasure (pushforwardDensity φ gInv gInv') t₀ t₁ ∧
      IsProbabilityMeasure (densityProbMeasure (pushforwardDensity φ gInv gInv') t₀ t₁) ∧
      (∀ α : ℝ, 0 < α →
        α < criticalAlpha t₀
          (clippedMean (pushforwardDensity φ gInv gInv') t₀ t₁ t₀)
          (clippedStd (pushforwardDensity φ gInv gInv') t₀ t₁ t₀) →
        ∃! rStar : ℝ, rStar ∈ Set.Ioo t₀ t₁ ∧
          deriv (scalarReliabilityCost α (pushforwardDensity φ gInv gInv') t₀ t₁) rStar = 0 ∧
          ∀ T : ℝ → ℝ, MemLp T 2 ((densityProbMeasure φ c d).map g) →
            (∀ᵐ t ∂((densityProbMeasure φ c d).map g), t ≤ T t) →
            travelReliabilityCost α (fun t ↦ max rStar t) ((densityProbMeasure φ c d).map g) ≤
              travelReliabilityCost α T ((densityProbMeasure φ c d).map g)) ∧
      (∀ α : ℝ,
        criticalAlpha t₀
          (clippedMean (pushforwardDensity φ gInv gInv') t₀ t₁ t₀)
          (clippedStd (pushforwardDensity φ gInv gInv') t₀ t₁ t₀) ≤ α →
        α < 1 →
        ∀ T : ℝ → ℝ, MemLp T 2 ((densityProbMeasure φ c d).map g) →
          (∀ᵐ t ∂((densityProbMeasure φ c d).map g), t ≤ T t) →
          travelReliabilityCost α (fun t ↦ t) ((densityProbMeasure φ c d).map g) ≤
            travelReliabilityCost α T ((densityProbMeasure φ c d).map g)) := by
  intro g t₀ t₁
  let c' := (C + c) / 2
  let d' := d + 1
  have hc'C : C < c' := by simp only [c']; linarith
  have hc'c : c' < c := by simp only [c']; linarith
  have hdd' : d < d' := by simp only [d']; linarith
  have hc'd' : c' < d' := by linarith
  let s := Set.Icc c' d'
  let gInv : ℝ → ℝ := Function.invFunOn g s
  let gInv' : ℝ → ℝ := fun t ↦ (deriv g (gInv t))⁻¹
  have hs_sub : s ⊆ Set.Ioi C := fun x hx ↦ hc'C.trans_le hx.1
  have hg_cont_all : Continuous g := continuous_triAvgTravelTime ha0 haC hb0 hbC
  have hg_smono_all : StrictMonoOn g (Set.Ici C) := strictMonoOn_triAvgTravelTime ha0 haC hb0 hbC
  have hg_smono_s : StrictMonoOn g s := hg_smono_all.mono fun x hx ↦ (hs_sub hx).le
  have hg_inj_s : Set.InjOn g s := hg_smono_s.injOn
  have hg_im_Icc : g '' s = Set.Icc (g c') (g d') :=
    hg_cont_all.continuousOn.image_Icc_of_monotoneOn hc'd'.le hg_smono_s.monotoneOn
  have hg_im_Ioo : g '' Set.Ioo c' d' = Set.Ioo (g c') (g d') :=
    hg_cont_all.continuousOn.image_Ioo_of_strictMonoOn hc'd'.le hg_smono_s
  have ht : t₀ < t₁ := hg_smono_all hcC.le (hcC.le.trans hcd.le) hcd
  have ht0_gt : g c' < t₀ := hg_smono_all hc'C.le hcC.le hc'c
  have ht1_lt : t₁ < g d' :=
    hg_smono_all (hcC.le.trans hcd.le) (hcC.le.trans (hcd.trans hdd').le) hdd'
  have hIcc_sub : Set.Icc t₀ t₁ ⊆ Set.Ioo (g c') (g d') := fun t ht' ↦
    ⟨ht0_gt.trans_le ht'.1, ht'.2.trans_lt ht1_lt⟩
  have hIoo_sub_im : Set.Ioo (g c') (g d') ⊆ g '' s := by
    rw [hg_im_Icc]; exact Set.Ioo_subset_Icc_self
  have hleft_inv : ∀ x ∈ s, gInv (g x) = x := fun x hx ↦ hg_inj_s.leftInvOn_invFunOn hx
  have hright_inv_Ioo : ∀ t ∈ Set.Ioo (g c') (g d'), g (gInv t) = t := fun t ht' ↦
    Function.invFunOn_eq (hIoo_sub_im ht')
  have hgInv_left : gInv t₀ = c := hleft_inv c ⟨hc'c.le, hcd.le.trans hdd'.le⟩
  have hgInv_right : gInv t₁ = d := hleft_inv d ⟨hc'c.le.trans hcd.le, hdd'.le⟩
  have hgInv_comp : ∀ x ∈ Set.Icc c d, gInv (g x) = x := fun x hx ↦
    hleft_inv x ⟨hc'c.le.trans hx.1, hx.2.trans hdd'.le⟩
  have hg_comp : ∀ t ∈ Set.Icc t₀ t₁, g (gInv t) = t := fun t ht' ↦
    hright_inv_Ioo t (hIcc_sub ht')
  have hgInv_maps_Ioo : ∀ t ∈ Set.Ioo (g c') (g d'), gInv t ∈ Set.Ioo c' d' := by
    intro t ht'
    obtain ⟨x, hx, rfl⟩ : t ∈ g '' Set.Ioo c' d' := by rw [hg_im_Ioo]; exact ht'
    rw [hleft_inv x (Set.Ioo_subset_Icc_self hx)]; exact hx
  have hgInv_smono_Ioo : StrictMonoOn gInv (Set.Ioo (g c') (g d')) := by
    intro u hu v hv huv
    by_contra hle; push Not at hle
    have hu' := Set.Ioo_subset_Icc_self (hgInv_maps_Ioo u hu)
    have hv' := Set.Ioo_subset_Icc_self (hgInv_maps_Ioo v hv)
    rcases eq_or_lt_of_le hle with heq | hlt
    · have h1 := hright_inv_Ioo u hu; rw [← heq, hright_inv_Ioo v hv] at h1; exact huv.ne' h1
    · have h1 := hg_smono_s hv' hu' hlt
      rw [hright_inv_Ioo v hv, hright_inv_Ioo u hu] at h1; linarith
  have hgInv_im_Ioo : gInv '' Set.Ioo (g c') (g d') = Set.Ioo c' d' := by
    ext x; constructor
    · rintro ⟨t, ht', rfl⟩; exact hgInv_maps_Ioo t ht'
    · intro hx
      refine ⟨g x, ?_, hleft_inv x (Set.Ioo_subset_Icc_self hx)⟩
      rw [← hg_im_Ioo]; exact Set.mem_image_of_mem g hx
  have hgInv_contAt : ∀ t ∈ Set.Icc t₀ t₁, ContinuousAt gInv t := fun t ht' ↦ by
    refine hgInv_smono_Ioo.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds (hIcc_sub ht')) ?_
    rw [hgInv_im_Ioo]; exact isOpen_Ioo.mem_nhds (hgInv_maps_Ioo t (hIcc_sub ht'))
  have hgInv_cont_Icc : ContinuousOn gInv (Set.Icc t₀ t₁) := fun t ht' ↦
    (hgInv_contAt t ht').continuousWithinAt
  have hderiv_cont : ContinuousOn (deriv g) (Set.Ioi C) :=
    (contDiffOn_triAvgTravelTime ha0 haC hb0 hbC).continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)
  have hgInv_deriv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt gInv (gInv' t) t := by
    intro t ht'
    have hx_Ioo : gInv t ∈ Set.Ioo c' d' := hgInv_maps_Ioo t (hIcc_sub ht')
    have hx_C : C < gInv t := hc'C.trans hx_Ioo.1
    have hdg : HasDerivAt g (deriv g (gInv t)) (gInv t) :=
      (((contDiffOn_triAvgTravelTime ha0 haC hb0 hbC).differentiableOn one_ne_zero _
        hx_C).differentiableAt (isOpen_Ioi.mem_nhds hx_C)).hasDerivAt
    have hpos_dg : 0 < deriv g (gInv t) := deriv_triAvgTravelTime_pos ha0 haC hb0 hbC hx_C
    have hev : ∀ᶠ y in 𝓝 t, g (gInv y) = y :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds (hIcc_sub ht')) hright_inv_Ioo
    exact hdg.of_local_left_inverse (hgInv_contAt t ht') hpos_dg.ne' hev
  have hgInv_maps_Ioi : MapsTo gInv (Set.Icc t₀ t₁) (Set.Ioi C) := fun t ht' ↦
    hc'C.trans (hgInv_maps_Ioo t (hIcc_sub ht')).1
  have hgInv'_pos : ∀ t ∈ Set.Icc t₀ t₁, 0 < gInv' t := fun t ht' ↦
    inv_pos.mpr (deriv_triAvgTravelTime_pos ha0 haC hb0 hbC (hgInv_maps_Ioi ht'))
  have hgInv'_cont : ContinuousOn gInv' (Set.Icc t₀ t₁) :=
    (hderiv_cont.comp hgInv_cont_Icc hgInv_maps_Ioi).inv₀ fun t ht' ↦
      (deriv_triAvgTravelTime_pos ha0 haC hb0 hbC (hgInv_maps_Ioi ht')).ne'
  have hg_mem : ∀ x ∈ Set.Icc c d, g x ∈ Set.Icc t₀ t₁ := fun x hx ↦
    ⟨hg_smono_all.monotoneOn hcC.le (hcC.le.trans hx.1) hx.1,
      hg_smono_all.monotoneOn (hcC.le.trans hx.1) (hcC.le.trans hx.1 |>.trans hx.2) hx.2⟩
  have hφ_nn := nonneg_on_Icc_of_pos_on_Ioo hcd hφ_cont hφ_pos
  refine ⟨gInv, gInv', ht, ?_, ?_, ?_, ?_⟩
  · exact map_densityProbMeasure_eq_densityProbMeasure hcd ht hφ_cont hφ_nn hφ_int
      hg_cont_all.continuousOn hg_mem hgInv_left hgInv_right hgInv_comp hg_comp hgInv_deriv
      hgInv'_cont (fun t ht' ↦ (hgInv'_pos t ht').le)
  · exact isProbabilityMeasure_pushforwardDensity ht hφ_cont hφ_nn hφ_int hgInv_left hgInv_right
      hg_comp hgInv_deriv hgInv'_cont (fun t ht' ↦ (hgInv'_pos t ht').le)
  · intro α hα0 hα_crit
    exact pushforward_lt_criticalAlpha_optimal hcd ht hφ_cont hφ_pos hφ_int
      hg_cont_all.continuousOn hg_mem hgInv_left hgInv_right hgInv_comp hg_comp hgInv_deriv
      hgInv'_cont (fun t ht' ↦ hgInv'_pos t (Set.Ioo_subset_Icc_self ht'))
      (fun t ht' ↦ (hgInv'_pos t ht').le) hα0 hα_crit
  · intro α hα_crit hα1
    exact pushforward_criticalAlpha_le_optimal hcd ht hφ_cont hφ_pos hφ_int
      hg_cont_all.continuousOn hg_mem hgInv_left hgInv_right hgInv_comp hg_comp hgInv_deriv
      hgInv'_cont (fun t ht' ↦ hgInv'_pos t (Set.Ioo_subset_Icc_self ht'))
      (fun t ht' ↦ (hgInv'_pos t ht').le) hα_crit hα1

end PushforwardDensityAndCriticalAlpha

end Papers.arxiv_2505_08059

end
