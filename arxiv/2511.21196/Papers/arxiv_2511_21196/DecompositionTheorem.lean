module

public import Papers.arxiv_2511_21196.Model
public import Papers.arxiv_2511_21196.TwoStageFrontier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Order.Zorn
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Disintegration

/-!
# Characterization of Privacy-Constrained Signals (`\label{thm:decomposition}`)

This module formalizes the existence of minimum-informative extensions and Theorem 1
(`\label{thm:decomposition}`) of Zhang Xu and Wei Zhao, *Privacy-Constrained Signals*
(`arXiv:2511.21196v1`, Section 3 `\label{sec:pcs}` and Appendix A.1 `\label{appendix:thm}`):

1. **Weak closedness of Blackwell dominance on compact metrizable spaces
   (`blackwellDom_closed_of_tendsto`)**: if `u₀ n → τ₀` and `u n → τ` weakly on
   `ProbabilityMeasure (ProbabilityMeasure E)` for a compact metrizable space `E`, and
   `BlackwellDom (u₀ n) (u n)` holds for all `n`, then `BlackwellDom τ₀ τ`.
2. **Existence of minimum-informative extensions (`exists_minInformativeExt_blackwellDom`)**:
   for any Bayesian-plausible distribution `τ₀ ∈ 𝒯` with privacy marginal `τ₀^θ = γ`, there exists
   a minimum-informative extension `τ_min ∈ \underline{\mathcal{T}}_\gamma` that is Blackwell
   dominated by `τ₀` (`BlackwellDom τ₀ τ_min`).
3. **Theorem 1 (`\label{thm:decomposition}`, `mem_signalFrontier_iff_decomposition`)**: a signal
   `π` belongs to the Blackwell frontier `signalFrontier S μ₀ θ P` (`\overline{\Pi}_{\mathcal{P}}`)
   if and only if there exist `γ ∈ frontier P`, a minimum-informative extension
   `τ_γ ∈ \underline{\mathcal{T}}_\gamma` realized by a signal `π_γ`, and a Blackwell-undominated
   conditionally privacy-preserving signal `q` given `π_γ` such that `π` is Blackwell equivalent to
   `π_γ.join q`.

## Main declarations

* `Papers.«arxiv-2511.21196».blackwellDom_closed_of_tendsto`: weak sequential closedness of
  Blackwell dominance on compact metrizable spaces.
* `Papers.«arxiv-2511.21196».exists_minInformativeExt_blackwellDom`: Zorn-compactness existence of
  minimum-informative extensions dominating any given extension.
* `Papers.«arxiv-2511.21196».IsUndominatedCondPrivacyPreserving`: Blackwell-undominated
  conditionally privacy-preserving second-stage signals.
* `Papers.«arxiv-2511.21196».mem_signalFrontier_iff_decomposition`: Theorem 1
  (`\label{thm:decomposition}`).

## Source correspondence

* Theorem 1 (`\label{thm:decomposition}`, lines 267–269 and Appendix A.1, lines 610–619):
  `mem_signalFrontier_iff_decomposition`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal unitInterval BoundedContinuousFunction

namespace Papers.arxiv_2511_21196

/-! ### Weak sequential closedness of Blackwell dominance on compact metrizable spaces -/

section WeakClosedness

private lemma ae_eq_zero_of_forall_integral_bcf_mul_eq_zero {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    (P : ProbabilityMeasure X) {h : X → ℝ} (hh_meas : Measurable h)
    (hh_bound : ∃ C : ℝ, ∀ x : X, |h x| ≤ C)
    (horth : ∀ g : X →ᵇ ℝ, ∫ x, g x * h x ∂(P : Measure X) = 0) :
    h =ᵐ[(P : Measure X)] 0 := by
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  rcases hh_bound with ⟨C, hC⟩
  have hC_nn : 0 ≤ C := le_trans (abs_nonneg _) (hC (Classical.arbitrary X))
  let hpos : X → ℝ := fun x ↦ max (h x) 0
  let hneg : X → ℝ := fun x ↦ max (-h x) 0
  have hhpos_meas : Measurable hpos := hh_meas.max measurable_const
  have hhneg_meas : Measurable hneg := hh_meas.neg.max measurable_const
  have hhpos_le : ∀ x : X, ‖hpos x‖ ≤ C := by
    intro x
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hC x)) hC_nn
  have hhneg_le : ∀ x : X, ‖hneg x‖ ≤ C := by
    intro x
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs _).trans (hC x)) hC_nn
  have hhpos_int : Integrable hpos (P : Measure X) :=
    Integrable.of_bound hhpos_meas.aestronglyMeasurable C (Filter.Eventually.of_forall hhpos_le)
  have hhneg_int : Integrable hneg (P : Measure X) :=
    Integrable.of_bound hhneg_meas.aestronglyMeasurable C (Filter.Eventually.of_forall hhneg_le)
  let μpos : Measure X := (P : Measure X).withDensity (fun x ↦ ENNReal.ofReal (hpos x))
  let μneg : Measure X := (P : Measure X).withDensity (fun x ↦ ENNReal.ofReal (hneg x))
  have hμpos_fin : IsFiniteMeasure μpos := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ]
    calc ∫⁻ x in Set.univ, ENNReal.ofReal (hpos x) ∂(P : Measure X)
        ≤ ∫⁻ _ in Set.univ, ENNReal.ofReal C ∂(P : Measure X) := by
          refine setLIntegral_mono' MeasurableSet.univ fun x _ ↦ ENNReal.ofReal_le_ofReal ?_
          exact max_le ((le_abs_self _).trans (hC x)) hC_nn
      _ = ENNReal.ofReal C * (P : Measure X) Set.univ := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hμneg_fin : IsFiniteMeasure μneg := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ]
    calc ∫⁻ x in Set.univ, ENNReal.ofReal (hneg x) ∂(P : Measure X)
        ≤ ∫⁻ _ in Set.univ, ENNReal.ofReal C ∂(P : Measure X) := by
          refine setLIntegral_mono' MeasurableSet.univ fun x _ ↦ ENNReal.ofReal_le_ofReal ?_
          exact max_le ((neg_le_abs _).trans (hC x)) hC_nn
      _ = ENNReal.ofReal C * (P : Measure X) Set.univ := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hbcf_eq : ∀ g : X →ᵇ ℝ, ∫ x, g x ∂μpos = ∫ x, g x ∂μneg := by
    intro g
    have hg_pos : Integrable (fun x ↦ g x * hpos x) (P : Measure X) :=
      Integrable.of_bound (g.continuous.measurable.mul hhpos_meas).aestronglyMeasurable
        (‖g‖ * C) (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (g.norm_coe_le_norm x) (hhpos_le x) (abs_nonneg _) (norm_nonneg _))
    have hg_neg : Integrable (fun x ↦ g x * hneg x) (P : Measure X) :=
      Integrable.of_bound (g.continuous.measurable.mul hhneg_meas).aestronglyMeasurable
        (‖g‖ * C) (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (g.norm_coe_le_norm x) (hhneg_le x) (abs_nonneg _) (norm_nonneg _))
    dsimp only [μpos, μneg]
    have h_wd_pos : ∫ x, g x ∂((P : Measure X).withDensity fun x ↦ ENNReal.ofReal (hpos x)) =
        ∫ x, (ENNReal.ofReal (hpos x)).toReal • g x ∂(P : Measure X) :=
      integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp hhpos_meas)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (g : X → ℝ)
    have h_wd_neg : ∫ x, g x ∂((P : Measure X).withDensity fun x ↦ ENNReal.ofReal (hneg x)) =
        ∫ x, (ENNReal.ofReal (hneg x)).toReal • g x ∂(P : Measure X) :=
      integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp hhneg_meas)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (g : X → ℝ)
    rw [h_wd_pos, h_wd_neg]
    have h1 : (fun x ↦ (ENNReal.ofReal (hpos x)).toReal • g x) = fun x ↦ g x * hpos x := by
      ext x
      rw [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul, mul_comm]
    have h2 : (fun x ↦ (ENNReal.ofReal (hneg x)).toReal • g x) = fun x ↦ g x * hneg x := by
      ext x
      rw [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul, mul_comm]
    rw [h1, h2, ← sub_eq_zero, ← integral_sub hg_pos hg_neg]
    have hsub : (fun x ↦ g x * hpos x - g x * hneg x) = fun x ↦ g x * h x := by
      ext x
      dsimp only [hpos, hneg]
      rcases le_total 0 (h x) with hx | hx
      · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), mul_zero, sub_zero]
      · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), mul_zero, zero_sub, mul_neg,
          neg_neg]
    rw [hsub]
    exact horth g
  have hclosed_eq : ∀ F : Set X, IsClosed F → μpos F = μneg F := by
    intro F hF
    by_cases hF_empty : F = ∅
    · subst hF_empty; simp
    have hF_ne : F.Nonempty := Set.nonempty_iff_ne_empty.mpr hF_empty
    let φ : ℕ → X →ᵇ ℝ := fun n ↦
      ⟨⟨fun x ↦ max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x F),
        continuous_const.max (continuous_const.sub
          (continuous_const.mul (Metric.continuous_infDist_pt F)))⟩,
        1, fun x y ↦ by
          rw [Real.dist_eq]
          have hx0 : 0 ≤ max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x F) := le_max_left _ _
          have hy0 : 0 ≤ max 0 (1 - ((n : ℝ) + 1) * Metric.infDist y F) := le_max_left _ _
          have hx1 : max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x F) ≤ 1 :=
            max_le zero_le_one (sub_le_self _ (mul_nonneg (by positivity) Metric.infDist_nonneg))
          have hy1 : max 0 (1 - ((n : ℝ) + 1) * Metric.infDist y F) ≤ 1 :=
            max_le zero_le_one (sub_le_self _ (mul_nonneg (by positivity) Metric.infDist_nonneg))
          rw [abs_le]
          constructor <;> linarith⟩
    have hφ_lim : ∀ x : X, Filter.Tendsto (fun n ↦ φ n x) Filter.atTop
        (nhds (F.indicator (fun _ ↦ (1 : ℝ)) x)) := by
      intro x
      by_cases hxF : x ∈ F
      · rw [Set.indicator_of_mem hxF]
        have h_eq : (fun n ↦ φ n x) = fun _ ↦ (1 : ℝ) := by
          ext n
          simp [φ, Metric.infDist_zero_of_mem hxF]
        rw [h_eq]
        exact tendsto_const_nhds
      · rw [Set.indicator_of_notMem hxF]
        have hpos_d : 0 < Metric.infDist x F :=
          (hF.notMem_iff_infDist_pos hF_ne).mp hxF
        have hev : ∀ᶠ n : ℕ in Filter.atTop, φ n x = 0 := by
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x F)
          filter_upwards [Filter.eventually_ge_atTop N] with n hn
          have hn' : 1 / Metric.infDist x F < (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          have hmul : 1 ≤ ((n : ℝ) + 1) * Metric.infDist x F := by
            have := (div_lt_iff₀ hpos_d).mp hn'
            linarith
          simp only [φ, BoundedContinuousFunction.coe_mk, max_eq_left_iff]
          linarith
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have h_dom_pos : Filter.Tendsto (fun n ↦ ∫ x, φ n x ∂μpos) Filter.atTop
        (nhds (∫ x, F.indicator (fun _ ↦ (1 : ℝ)) x ∂μpos)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (φ n).continuous.aestronglyMeasurable) (integrable_const 1)
        (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
          dsimp only [φ, BoundedContinuousFunction.coe_mk]
          rw [Real.norm_of_nonneg (le_max_left _ _)]
          exact max_le zero_le_one
            (sub_le_self _ (mul_nonneg (by positivity) Metric.infDist_nonneg)))
        (Filter.Eventually.of_forall hφ_lim)
    have h_dom_neg : Filter.Tendsto (fun n ↦ ∫ x, φ n x ∂μneg) Filter.atTop
        (nhds (∫ x, F.indicator (fun _ ↦ (1 : ℝ)) x ∂μneg)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (φ n).continuous.aestronglyMeasurable) (integrable_const 1)
        (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
          dsimp only [φ, BoundedContinuousFunction.coe_mk]
          rw [Real.norm_of_nonneg (le_max_left _ _)]
          exact max_le zero_le_one
            (sub_le_self _ (mul_nonneg (by positivity) Metric.infDist_nonneg)))
        (Filter.Eventually.of_forall hφ_lim)
    have h_lim_eq : ∫ x, F.indicator (fun _ ↦ (1 : ℝ)) x ∂μpos =
        ∫ x, F.indicator (fun _ ↦ (1 : ℝ)) x ∂μneg :=
      tendsto_nhds_unique h_dom_pos
        ((Filter.tendsto_congr fun n ↦ (hbcf_eq (φ n)).symm).mp h_dom_neg)
    rw [integral_indicator hF.measurableSet, integral_indicator hF.measurableSet,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      Measure.real, Measure.real] at h_lim_eq
    have h_enn := congrArg ENNReal.ofReal h_lim_eq
    rwa [ENNReal.ofReal_toReal (measure_ne_top μpos F),
      ENNReal.ofReal_toReal (measure_ne_top μneg F)] at h_enn
  have hμ_eq : μpos = μneg :=
    MeasureTheory.ext_of_generate_finite {s | IsClosed s}
      (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
      isPiSystem_isClosed (fun F hF ↦ hclosed_eq F hF)
      (hclosed_eq Set.univ isClosed_univ)
  have hae_dens : (fun x ↦ ENNReal.ofReal (hpos x)) =ᵐ[(P : Measure X)]
      fun x ↦ ENNReal.ofReal (hneg x) :=
    (withDensity_eq_iff_of_sigmaFinite (ENNReal.measurable_ofReal.comp hhpos_meas).aemeasurable
      (ENNReal.measurable_ofReal.comp hhneg_meas).aemeasurable).mp hμ_eq
  filter_upwards [hae_dens] with x hx
  have h_eq_r := (ENNReal.ofReal_eq_ofReal_iff (le_max_right _ _) (le_max_right _ _)).mp hx
  dsimp only [Pi.zero_apply]
  rcases le_total 0 (h x) with h0 | h0
  · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0)] at h_eq_r
    exact h_eq_r
  · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0)] at h_eq_r
    linarith

private lemma probabilityMeasure_eq_of_forall_integral_bcf_eq {E : Type*}
    [TopologicalSpace E] [CompactSpace E] [T2Space E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (ν₁ ν₂ : ProbabilityMeasure E)
    (heq : ∀ f : E →ᵇ ℝ, ∫ x, f x ∂(ν₁ : Measure E) = ∫ x, f x ∂(ν₂ : Measure E)) :
    ν₁ = ν₂ := by
  let _ : PseudoMetricSpace E := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  have hclosed_eq : ∀ F : Set E, IsClosed F → (ν₁ : Measure E) F = (ν₂ : Measure E) F := by
    intro F hF
    by_cases hF_empty : F = ∅
    · subst hF_empty; simp
    have hF_ne : F.Nonempty := Set.nonempty_iff_ne_empty.mpr hF_empty
    let φ : ℕ → E →ᵇ ℝ := fun n ↦
      ⟨⟨fun x ↦ max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x F),
        continuous_const.max (continuous_const.sub
          (continuous_const.mul (Metric.continuous_infDist_pt F)))⟩,
        1, fun x y ↦ by
          rw [Real.dist_eq]
          have hx0 : 0 ≤ max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x F) := le_max_left _ _
          have hy0 : 0 ≤ max 0 (1 - ((n : ℝ) + 1) * Metric.infDist y F) := le_max_left _ _
          have hx1 : max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x F) ≤ 1 :=
            max_le zero_le_one (sub_le_self _ (mul_nonneg (by positivity) Metric.infDist_nonneg))
          have hy1 : max 0 (1 - ((n : ℝ) + 1) * Metric.infDist y F) ≤ 1 :=
            max_le zero_le_one (sub_le_self _ (mul_nonneg (by positivity) Metric.infDist_nonneg))
          rw [abs_le]
          constructor <;> linarith⟩
    have hφ_lim : ∀ x : E, Filter.Tendsto (fun n ↦ φ n x) Filter.atTop
        (nhds (F.indicator (fun _ ↦ (1 : ℝ)) x)) := by
      intro x
      by_cases hxF : x ∈ F
      · rw [Set.indicator_of_mem hxF]
        have h_eq : (fun n ↦ φ n x) = fun _ ↦ (1 : ℝ) := by
          ext n
          simp [φ, Metric.infDist_zero_of_mem hxF]
        rw [h_eq]
        exact tendsto_const_nhds
      · rw [Set.indicator_of_notMem hxF]
        have hpos_d : 0 < Metric.infDist x F :=
          (hF.notMem_iff_infDist_pos hF_ne).mp hxF
        have hev : ∀ᶠ n : ℕ in Filter.atTop, φ n x = 0 := by
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x F)
          filter_upwards [Filter.eventually_ge_atTop N] with n hn
          have hn' : 1 / Metric.infDist x F < (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          have hmul : 1 ≤ ((n : ℝ) + 1) * Metric.infDist x F := by
            have := (div_lt_iff₀ hpos_d).mp hn'
            linarith
          simp only [φ, BoundedContinuousFunction.coe_mk, max_eq_left_iff]
          linarith
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have h1 : Filter.Tendsto (fun n ↦ ∫ x, φ n x ∂(ν₁ : Measure E)) Filter.atTop
        (nhds (∫ x, F.indicator (fun _ ↦ (1 : ℝ)) x ∂(ν₁ : Measure E))) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (φ n).continuous.aestronglyMeasurable) (integrable_const 1)
        (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
          dsimp only [φ, BoundedContinuousFunction.coe_mk]
          rw [Real.norm_of_nonneg (le_max_left _ _)]
          exact max_le zero_le_one
            (sub_le_self _ (mul_nonneg (by positivity) Metric.infDist_nonneg)))
        (Filter.Eventually.of_forall hφ_lim)
    have h2 : Filter.Tendsto (fun n ↦ ∫ x, φ n x ∂(ν₂ : Measure E)) Filter.atTop
        (nhds (∫ x, F.indicator (fun _ ↦ (1 : ℝ)) x ∂(ν₂ : Measure E))) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (φ n).continuous.aestronglyMeasurable) (integrable_const 1)
        (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
          dsimp only [φ, BoundedContinuousFunction.coe_mk]
          rw [Real.norm_of_nonneg (le_max_left _ _)]
          exact max_le zero_le_one
            (sub_le_self _ (mul_nonneg (by positivity) Metric.infDist_nonneg)))
        (Filter.Eventually.of_forall hφ_lim)
    have h_lim : ∫ x, F.indicator (fun _ ↦ (1 : ℝ)) x ∂(ν₁ : Measure E) =
        ∫ x, F.indicator (fun _ ↦ (1 : ℝ)) x ∂(ν₂ : Measure E) :=
      tendsto_nhds_unique h1 ((Filter.tendsto_congr fun n ↦ (heq (φ n)).symm).mp h2)
    rw [integral_indicator hF.measurableSet, integral_indicator hF.measurableSet,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      Measure.real, Measure.real] at h_lim
    have h_enn := congrArg ENNReal.ofReal h_lim
    rwa [ENNReal.ofReal_toReal (measure_ne_top _ F),
      ENNReal.ofReal_toReal (measure_ne_top _ F)] at h_enn
  apply ProbabilityMeasure.toMeasure_injective
  exact MeasureTheory.ext_of_generate_finite {s | IsClosed s}
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed (fun F hF ↦ hclosed_eq F hF)
    (hclosed_eq Set.univ isClosed_univ)

/-- On a compact metrizable space `E`, Blackwell dominance is sequentially closed under weak
convergence of probability distributions over beliefs. -/
theorem blackwellDom_closed_of_tendsto {E : Type*}
    [TopologicalSpace E] [CompactSpace E] [T2Space E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E] [Nonempty E]
    [BorelSpace (ProbabilityMeasure E)]
    {u₀ u : ℕ → ProbabilityMeasure (ProbabilityMeasure E)}
    {τ₀ τ : ProbabilityMeasure (ProbabilityMeasure E)}
    (hu₀ : Filter.Tendsto u₀ Filter.atTop (nhds τ₀))
    (hu : Filter.Tendsto u Filter.atTop (nhds τ))
    (hdom : ∀ n : ℕ, BlackwellDom (u₀ n) (u n)) :
    BlackwellDom τ₀ τ := by
  have : BorelSpace (ProbabilityMeasure E × ProbabilityMeasure E) := Prod.borelSpace
  have : StandardBorelSpace (ProbabilityMeasure E) := standardBorelSpace_probabilityMeasure E
  have : Nonempty (ProbabilityMeasure E) := ⟨diracProba (Classical.arbitrary E)⟩
  have h_ex_n : ∀ n : ℕ, ∃ (K : Kernel (ProbabilityMeasure E) (ProbabilityMeasure E)),
      IsMarkovKernel K ∧
      (∀ᵐ ν ∂(u n : Measure (ProbabilityMeasure E)),
        TauCeti.Probability.samplingKernel E ∘ₘ K ν = ↑ν) ∧
      (u₀ n : Measure (ProbabilityMeasure E)) = K ∘ₘ (u n : Measure (ProbabilityMeasure E)) := by
    intro n
    rcases hdom n with ⟨K, ⟨hKm, hKmean⟩, hKu⟩
    exact ⟨K, hKm, hKmean, hKu⟩
  choose K hK_markov hK_mean hK_comp using h_ex_n
  let γ_n : ℕ → ProbabilityMeasure (ProbabilityMeasure E × ProbabilityMeasure E) := fun n ↦
    ⟨(u n : Measure (ProbabilityMeasure E)) ⊗ₘ K n,
      by have := hK_markov n; infer_instance⟩
  have h_coup_n : ∀ n : ℕ, TauCeti.IsCoupling (γ_n n : Measure _)
      (u n : Measure (ProbabilityMeasure E)) (u₀ n : Measure (ProbabilityMeasure E)) := by
    intro n
    change TauCeti.IsCoupling ((u n : Measure (ProbabilityMeasure E)) ⊗ₘ K n)
      (u n : Measure (ProbabilityMeasure E)) (u₀ n : Measure (ProbabilityMeasure E))
    refine ⟨Measure.fst_compProd (u n : Measure (ProbabilityMeasure E)) (K n), ?_⟩
    rw [Measure.snd_compProd, ← hK_comp n]
  obtain ⟨γ_lim, _, φ, hφ, hγ_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := γ_n) (fun _ ↦ Set.mem_univ _)
  have h_coup_lim : TauCeti.IsCoupling (γ_lim : Measure _)
      (τ : Measure (ProbabilityMeasure E)) (τ₀ : Measure (ProbabilityMeasure E)) :=
    TauCeti.isCoupling_of_tendsto (Filter.Eventually.of_forall fun k ↦ h_coup_n (φ k))
      hγ_lim (hu.comp hφ.tendsto_atTop) (hu₀.comp hφ.tendsto_atTop)
  let K_lim : Kernel (ProbabilityMeasure E) (ProbabilityMeasure E) :=
    (γ_lim : Measure (ProbabilityMeasure E × ProbabilityMeasure E)).condKernel
  have hK_lim_markov : IsMarkovKernel K_lim := by
    have : IsProbabilityMeasure
        (γ_lim : Measure (ProbabilityMeasure E × ProbabilityMeasure E)).fst := by
      rw [h_coup_lim.1]
      infer_instance
    dsimp only [K_lim]
    infer_instance
  have h_coup_lim' :
      TauCeti.IsCoupling (γ_lim : Measure (ProbabilityMeasure E × ProbabilityMeasure E))
        (γ_lim : Measure (ProbabilityMeasure E × ProbabilityMeasure E)).fst
        (τ₀ : Measure (ProbabilityMeasure E)) := by
    rwa [h_coup_lim.1]
  have hK_lim_compProd : (τ : Measure (ProbabilityMeasure E)) ⊗ₘ K_lim =
      (γ_lim : Measure (ProbabilityMeasure E × ProbabilityMeasure E)) := by
    rw [← h_coup_lim.1]
    exact TauCeti.IsCoupling.compProd_condKernel h_coup_lim'
  have hK_lim_comp : (τ₀ : Measure (ProbabilityMeasure E)) =
      K_lim ∘ₘ (τ : Measure (ProbabilityMeasure E)) := by
    exact (TauCeti.IsCoupling.condKernel_comp h_coup_lim).symm
  have h_bcf_ae : ∀ f : E →ᵇ ℝ,
      ∀ᵐ ν₁ ∂(τ : Measure (ProbabilityMeasure E)),
        ∫ ν₂, (∫ x, f x ∂(ν₂ : Measure E)) ∂(K_lim ν₁) =
          ∫ x, f x ∂(ν₁ : Measure E) := by
    intro f
    let m_f : ProbabilityMeasure E → ℝ := fun ν ↦ ∫ x, f x ∂(ν : Measure E)
    have hm_f_cont : Continuous m_f :=
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
    have hm_f_meas : Measurable m_f := hm_f_cont.measurable
    have hm_f_bound : ∀ ν : ProbabilityMeasure E, ‖m_f ν‖ ≤ ‖f‖ := by
      intro ν
      dsimp only [m_f]
      calc ‖∫ x, f x ∂(ν : Measure E)‖
          ≤ ∫ x, ‖f x‖ ∂(ν : Measure E) := norm_integral_le_integral_norm _
        _ ≤ ∫ _, ‖f‖ ∂(ν : Measure E) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
        _ = ‖f‖ := by simp
    let m_f_bcf : ProbabilityMeasure E →ᵇ ℝ :=
      ⟨⟨m_f, hm_f_cont⟩, 2 * ‖f‖, fun p q ↦ by
        dsimp only [ContinuousMap.coe_mk]
        rw [Real.dist_eq]
        have hp := hm_f_bound p
        have hq := hm_f_bound q
        rw [Real.norm_eq_abs] at hp hq
        linarith [abs_sub (m_f p) (m_f q)]⟩
    let h : ProbabilityMeasure E → ℝ := fun ν₁ ↦ ∫ ν₂, m_f ν₂ ∂(K_lim ν₁) - m_f ν₁
    have hh_meas : Measurable h :=
      hm_f_meas.stronglyMeasurable.integral_kernel.measurable.sub hm_f_meas
    have hh_bound : ∃ C : ℝ, ∀ ν₁ : ProbabilityMeasure E, |h ν₁| ≤ C := by
      refine ⟨2 * ‖f‖, fun ν₁ ↦ ?_⟩
      dsimp only [h]
      have h1 : ‖∫ ν₂, m_f ν₂ ∂(K_lim ν₁)‖ ≤ ‖f‖ := by
        calc ‖∫ ν₂, m_f ν₂ ∂(K_lim ν₁)‖
            ≤ ∫ ν₂, ‖m_f ν₂‖ ∂(K_lim ν₁) := norm_integral_le_integral_norm _
          _ ≤ ∫ _, ‖f‖ ∂(K_lim ν₁) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall hm_f_bound)
          _ = ‖f‖ := by simp
      rw [Real.norm_eq_abs] at h1
      have h2 := hm_f_bound ν₁
      rw [Real.norm_eq_abs] at h2
      linarith [abs_sub (∫ ν₂, m_f ν₂ ∂(K_lim ν₁)) (m_f ν₁)]
    have horth : ∀ g : ProbabilityMeasure E →ᵇ ℝ,
        ∫ ν₁, g ν₁ * h ν₁ ∂(τ : Measure (ProbabilityMeasure E)) = 0 := by
      intro g
      let Ψ : ProbabilityMeasure E × ProbabilityMeasure E →ᵇ ℝ :=
        ⟨⟨fun p ↦ g p.1 * (m_f p.2 - m_f p.1),
          (g.continuous.comp continuous_fst).mul
            ((hm_f_cont.comp continuous_snd).sub (hm_f_cont.comp continuous_fst))⟩,
          ‖g‖ * (4 * ‖f‖), fun p q ↦ by
            dsimp only [ContinuousMap.coe_mk]
            rw [Real.dist_eq]
            have hp : |g p.1 * (m_f p.2 - m_f p.1)| ≤ ‖g‖ * (2 * ‖f‖) := by
              rw [abs_mul]
              have hg1 := g.norm_coe_le_norm p.1
              rw [Real.norm_eq_abs] at hg1
              have hf1 := hm_f_bound p.1
              have hf2 := hm_f_bound p.2
              rw [Real.norm_eq_abs] at hf1 hf2
              exact mul_le_mul hg1 (by linarith [abs_sub (m_f p.2) (m_f p.1)])
                (abs_nonneg _) (norm_nonneg _)
            have hq : |g q.1 * (m_f q.2 - m_f q.1)| ≤ ‖g‖ * (2 * ‖f‖) := by
              rw [abs_mul]
              have hg1 := g.norm_coe_le_norm q.1
              rw [Real.norm_eq_abs] at hg1
              have hf1 := hm_f_bound q.1
              have hf2 := hm_f_bound q.2
              rw [Real.norm_eq_abs] at hf1 hf2
              exact mul_le_mul hg1 (by linarith [abs_sub (m_f q.2) (m_f q.1)])
                (abs_nonneg _) (norm_nonneg _)
            rw [abs_le]
            constructor <;> linarith [neg_abs_le (g p.1 * (m_f p.2 - m_f p.1)),
              le_abs_self (g p.1 * (m_f p.2 - m_f p.1)),
              neg_abs_le (g q.1 * (m_f q.2 - m_f q.1)),
              le_abs_self (g q.1 * (m_f q.2 - m_f q.1))]⟩
      have hΨ_n : ∀ k : ℕ, ∫ p, Ψ p ∂(γ_n (φ k) : Measure _) = 0 := by
        intro k
        change ∫ p, Ψ p ∂((u (φ k) : Measure (ProbabilityMeasure E)) ⊗ₘ K (φ k)) = 0
        rw [Measure.integral_compProd (Ψ.integrable _)]
        dsimp only [Ψ, BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hK_mean (φ k)] with ν₁ hν₁
        rw [integral_const_mul, integral_sub
          (Integrable.of_bound hm_f_meas.aestronglyMeasurable ‖f‖
            (Filter.Eventually.of_forall hm_f_bound))
          (integrable_const _), integral_const]
        have h_bary : ∫ ν₂, m_f ν₂ ∂(K (φ k) ν₁) = m_f ν₁ := by
          dsimp only [m_f]
          have h_bind : ∫ ν₂, (∫ x, f x ∂(ν₂ : Measure E)) ∂(K (φ k) ν₁) =
              ∫ x, f x ∂(TauCeti.Probability.samplingKernel E ∘ₘ K (φ k) ν₁) := by
            rw [← Measure.snd_compProd (K (φ k) ν₁) (TauCeti.Probability.samplingKernel E),
              Measure.snd,
              integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
            have h_int_snd : Integrable (fun p : ProbabilityMeasure E × E ↦ f p.2)
                ((K (φ k) ν₁) ⊗ₘ TauCeti.Probability.samplingKernel E) :=
              Integrable.of_bound
                (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable ‖f‖
                (Filter.Eventually.of_forall fun p ↦ f.norm_coe_le_norm p.2)
            rw [Measure.integral_compProd h_int_snd]
            refine integral_congr_ae (Filter.Eventually.of_forall fun ν₂ ↦ ?_)
            dsimp only
            rw [TauCeti.Probability.samplingKernel_apply]
          rw [h_bind, hν₁]
        rw [h_bary]
        simp
      have h0 : Filter.Tendsto (fun k : ℕ ↦ ∫ p, Ψ p ∂(γ_n (φ k) : Measure _))
          Filter.atTop (nhds 0) := by
        simp_rw [hΨ_n]
        exact tendsto_const_nhds
      have hΨ_lim : ∫ p, Ψ p ∂(γ_lim : Measure _) = 0 :=
        tendsto_nhds_unique
          ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction Ψ).tendsto γ_lim
            |>.comp hγ_lim)
          h0
      rw [← hK_lim_compProd, Measure.integral_compProd (Ψ.integrable _)] at hΨ_lim
      dsimp only [Ψ, BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk] at hΨ_lim
      have h_eq : (fun ν₁ : ProbabilityMeasure E ↦
          ∫ ν₂, g ν₁ * (m_f ν₂ - m_f ν₁) ∂(K_lim ν₁)) = fun ν₁ ↦ g ν₁ * h ν₁ := by
        ext ν₁
        rw [integral_const_mul, integral_sub
          (Integrable.of_bound hm_f_meas.aestronglyMeasurable ‖f‖
            (Filter.Eventually.of_forall hm_f_bound))
          (integrable_const _), integral_const]
        simp [h]
      rwa [h_eq] at hΨ_lim
    have hae_zero := ae_eq_zero_of_forall_integral_bcf_mul_eq_zero τ hh_meas hh_bound horth
    filter_upwards [hae_zero] with ν₁ hν₁
    exact sub_eq_zero.mp hν₁
  obtain ⟨D_c, hD_c_count, hD_c_dense⟩ := TopologicalSpace.exists_countable_dense C(E, ℝ)
  let D : Set (E →ᵇ ℝ) := ContinuousMap.equivBoundedOfCompact E ℝ '' D_c
  have hD_count : D.Countable := hD_c_count.image _
  have hD_dense : Dense D :=
    (ContinuousMap.equivBoundedOfCompact E ℝ).surjective.denseRange.dense_image
      (ContinuousMap.isUniformInducing_equivBoundedOfCompact E ℝ).isInducing.continuous hD_c_dense
  have : Countable D := hD_count.to_subtype
  have hD_ae : ∀ᵐ ν₁ ∂(τ : Measure (ProbabilityMeasure E)),
      ∀ f : D, ∫ ν₂, (∫ x, (f : E →ᵇ ℝ) x ∂(ν₂ : Measure E)) ∂(K_lim ν₁) =
        ∫ x, (f : E →ᵇ ℝ) x ∂(ν₁ : Measure E) :=
    ae_all_iff.mpr fun f ↦ h_bcf_ae f.1
  refine ⟨K_lim, ⟨hK_lim_markov, ?_⟩, hK_lim_comp⟩
  filter_upwards [hD_ae] with ν₁ hν₁
  have h_bary_eq : ∀ f : E →ᵇ ℝ,
      ∫ x, f x ∂(TauCeti.Probability.samplingKernel E ∘ₘ K_lim ν₁) =
        ∫ x, f x ∂(ν₁ : Measure E) := by
    intro f
    rw [← Measure.snd_compProd (K_lim ν₁) (TauCeti.Probability.samplingKernel E), Measure.snd,
      integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
    have h_int_snd : Integrable (fun p : ProbabilityMeasure E × E ↦ f p.2)
        ((K_lim ν₁) ⊗ₘ TauCeti.Probability.samplingKernel E) :=
      Integrable.of_bound
        (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable ‖f‖
        (Filter.Eventually.of_forall fun p ↦ f.norm_coe_le_norm p.2)
    rw [Measure.integral_compProd h_int_snd]
    have h_lhs_eq : ∫ y, (∫ x, f x ∂(TauCeti.Probability.samplingKernel E y)) ∂(K_lim ν₁) =
        ∫ y, (∫ x, f x ∂(y : Measure E)) ∂(K_lim ν₁) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [TauCeti.Probability.samplingKernel_apply]
    rw [h_lhs_eq]
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨g, hgD, hdist⟩ := Metric.mem_closure_iff.mp (hD_dense f) (ε / 2) (half_pos hε)
    rw [dist_comm] at hdist
    have hdist_norm : ‖g - f‖ < ε / 2 := by rwa [dist_eq_norm] at hdist
    have hg_eq := hν₁ ⟨g, hgD⟩
    have h_diff1 : ‖∫ y, (∫ x, f x ∂(y : Measure E)) ∂(K_lim ν₁) -
        ∫ y, (∫ x, g x ∂(y : Measure E)) ∂(K_lim ν₁)‖ ≤ ‖g - f‖ := by
      rw [← integral_sub
        (Integrable.of_bound
          (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
            ).measurable.aestronglyMeasurable
          ‖f‖ (Filter.Eventually.of_forall fun y ↦ by
            calc ‖∫ x, f x ∂(y : Measure E)‖ ≤ ∫ x, ‖f x‖ ∂(y : Measure E) :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ _, ‖f‖ ∂(y : Measure E) :=
                  integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                    (integrable_const _) (Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
              _ = ‖f‖ := by simp))
        (Integrable.of_bound
          (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g
            ).measurable.aestronglyMeasurable
          ‖g‖ (Filter.Eventually.of_forall fun y ↦ by
            calc ‖∫ x, g x ∂(y : Measure E)‖ ≤ ∫ x, ‖g x‖ ∂(y : Measure E) :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ _, ‖g‖ ∂(y : Measure E) :=
                  integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                    (integrable_const _) (Filter.Eventually.of_forall fun x ↦ g.norm_coe_le_norm x)
              _ = ‖g‖ := by simp))]
      calc ‖∫ y, ((∫ x, f x ∂(y : Measure E)) - ∫ x, g x ∂(y : Measure E)) ∂(K_lim ν₁)‖
          ≤ ∫ y, ‖(∫ x, f x ∂(y : Measure E)) - ∫ x, g x ∂(y : Measure E)‖ ∂(K_lim ν₁) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _, ‖g - f‖ ∂(K_lim ν₁) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [← integral_sub (f.integrable _) (g.integrable _)]
          calc ‖∫ x, (f x - g x) ∂(y : Measure E)‖
              ≤ ∫ x, ‖f x - g x‖ ∂(y : Measure E) := norm_integral_le_integral_norm _
            _ ≤ ∫ _, ‖g - f‖ ∂(y : Measure E) := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                (integrable_const _) (Filter.Eventually.of_forall fun x ↦ ?_)
              dsimp only
              rw [norm_sub_rev]
              exact (g - f).norm_coe_le_norm x
            _ = ‖g - f‖ := by simp
        _ = ‖g - f‖ := by simp
    have h_diff2 : ‖(∫ x, g x ∂(ν₁ : Measure E)) - ∫ x, f x ∂(ν₁ : Measure E)‖ ≤ ‖g - f‖ := by
      rw [← integral_sub (g.integrable _) (f.integrable _)]
      calc ‖∫ x, (g x - f x) ∂(ν₁ : Measure E)‖
          ≤ ∫ x, ‖g x - f x‖ ∂(ν₁ : Measure E) := norm_integral_le_integral_norm _
        _ ≤ ∫ _, ‖g - f‖ ∂(ν₁ : Measure E) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun x ↦ (g - f).norm_coe_le_norm x)
        _ = ‖g - f‖ := by simp
    rw [Real.dist_eq]
    have h_tri : |(∫ y, (∫ x, f x ∂(y : Measure E)) ∂(K_lim ν₁)) -
        ∫ x, f x ∂(ν₁ : Measure E)| ≤
        |(∫ y, (∫ x, f x ∂(y : Measure E)) ∂(K_lim ν₁)) -
          ∫ y, (∫ x, g x ∂(y : Measure E)) ∂(K_lim ν₁)| +
        |(∫ x, g x ∂(ν₁ : Measure E)) - ∫ x, f x ∂(ν₁ : Measure E)| := by
      rw [hg_eq]
      exact abs_sub_le _ _ _
    rw [Real.norm_eq_abs] at h_diff1 h_diff2
    linarith
  let μ_bary : ProbabilityMeasure E :=
    ⟨TauCeti.Probability.samplingKernel E ∘ₘ K_lim ν₁, inferInstance⟩
  exact congrArg ProbabilityMeasure.toMeasure
    (probabilityMeasure_eq_of_forall_integral_bcf_eq μ_bary ν₁ h_bary_eq)

end WeakClosedness

/-! ### Existence of minimum-informative extensions via Zorn's lemma -/

section MinInformativeExistence

private def realToUnitInterval (x : ℝ) : I :=
  ⟨Real.arctan x * Real.pi⁻¹ + 1 / 2, by
    have h1 : -(Real.pi / 2) < Real.arctan x := Real.neg_pi_div_two_lt_arctan x
    have h2 : Real.arctan x < Real.pi / 2 := Real.arctan_lt_pi_div_two x
    have hinv : 0 < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
    have hpi_mul : Real.pi * Real.pi⁻¹ = 1 := mul_inv_cancel₀ Real.pi_pos.ne'
    have hlo : -(1 / 2 : ℝ) < Real.arctan x * Real.pi⁻¹ := by
      have := mul_lt_mul_of_pos_right h1 hinv
      linarith
    have hhi : Real.arctan x * Real.pi⁻¹ < 1 / 2 := by
      have := mul_lt_mul_of_pos_right h2 hinv
      linarith
    constructor <;> linarith⟩

private lemma measurableEmbedding_realToUnitInterval : MeasurableEmbedding realToUnitInterval := by
  have hinj : Function.Injective realToUnitInterval := by
    intro x y hxy
    have h1 : Real.arctan x * Real.pi⁻¹ + 1 / 2 = Real.arctan y * Real.pi⁻¹ + 1 / 2 :=
      congrArg Subtype.val hxy
    have h2 : Real.arctan x = Real.arctan y := by
      have : Real.arctan x * Real.pi⁻¹ = Real.arctan y * Real.pi⁻¹ := by linarith
      exact mul_right_cancel₀ (inv_ne_zero Real.pi_pos.ne') this
    exact Real.arctan_injective h2
  have hcont : Continuous realToUnitInterval :=
    ((Real.continuous_arctan.mul continuous_const).add continuous_const).subtype_mk _
  exact hcont.measurable.measurableEmbedding hinj

private lemma map_injective_of_measurableEmbedding {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {e : α → β} (he : MeasurableEmbedding e)
    {m₁ m₂ : Measure α} (h : m₁.map e = m₂.map e) : m₁ = m₂ := by
  ext B hB
  have h1 := congrArg (fun m : Measure β ↦ m (e '' B)) h
  rwa [Measure.map_apply he.measurable (he.measurableSet_image.mpr hB),
    Measure.map_apply he.measurable (he.measurableSet_image.mpr hB),
    Set.preimage_image_eq B he.injective] at h1

private lemma marginalizeBeliefDist_injective_of_measurableEmbedding {α β : Type*}
    [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β]
    {e : α → β} (he : MeasurableEmbedding e)
    {τ₁ τ₂ : ProbabilityMeasure (ProbabilityMeasure α)}
    (h : marginalizeBeliefDist e τ₁ = marginalizeBeliefDist e τ₂) : τ₁ = τ₂ := by
  have : StandardBorelSpace (ProbabilityMeasure α) := standardBorelSpace_probabilityMeasure α
  have : StandardBorelSpace (ProbabilityMeasure β) := standardBorelSpace_probabilityMeasure β
  have he_marg : MeasurableEmbedding (marginalize e) := by
    refine (measurable_marginalize he.measurable).measurableEmbedding fun μ₁ μ₂ hμ ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    apply map_injective_of_measurableEmbedding he
    have := congrArg ProbabilityMeasure.toMeasure hμ
    rwa [toMeasure_marginalize, toMeasure_marginalize] at this
  apply ProbabilityMeasure.toMeasure_injective
  apply map_injective_of_measurableEmbedding he_marg
  have := congrArg ProbabilityMeasure.toMeasure h
  rwa [toMeasure_marginalizeBeliefDist, toMeasure_marginalizeBeliefDist] at this

private lemma map_marginalize_leftInverse {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {e : α → β} (he : MeasurableEmbedding e)
    {r : β → α} (hr_meas : Measurable r) (hre : ∀ a : α, r (e a) = a)
    {μ₀ : ProbabilityMeasure α} {τ_β : ProbabilityMeasure (ProbabilityMeasure β)}
    (hbary : TauCeti.Probability.samplingKernel β ∘ₘ (τ_β : Measure (ProbabilityMeasure β)) =
      (marginalize e μ₀ : Measure β)) :
    marginalizeBeliefDist e (marginalizeBeliefDist r τ_β) = τ_β := by
  have h_ae_supp : ∀ᵐ (ν : ProbabilityMeasure β) ∂(τ_β : Measure (ProbabilityMeasure β)),
      (ν : Measure β) (Set.range e)ᶜ = 0 := by
    have h0 : ∫⁻ (ν : ProbabilityMeasure β), (ν : Measure β) (Set.range e)ᶜ
        ∂(τ_β : Measure (ProbabilityMeasure β)) = 0 := by
      have h_eq : ∫⁻ (ν : ProbabilityMeasure β), (ν : Measure β) (Set.range e)ᶜ
          ∂(τ_β : Measure (ProbabilityMeasure β)) =
          (TauCeti.Probability.samplingKernel β ∘ₘ (τ_β : Measure (ProbabilityMeasure β)))
            (Set.range e)ᶜ := by
        rw [Measure.bind_apply he.measurableSet_range.compl
          (TauCeti.Probability.samplingKernel β).aemeasurable]
        refine lintegral_congr fun ν ↦ ?_
        rw [TauCeti.Probability.samplingKernel_apply]
      rw [h_eq, hbary, toMeasure_marginalize,
        Measure.map_apply he.measurable he.measurableSet_range.compl]
      have : e ⁻¹' (Set.range e)ᶜ = ∅ := by ext a; simp
      rw [this, measure_empty]
    exact (lintegral_eq_zero_iff
      ((Measure.measurable_coe he.measurableSet_range.compl).comp measurable_subtype_coe)).mp h0
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_marginalizeBeliefDist, toMeasure_marginalizeBeliefDist,
    Measure.map_map (measurable_marginalize he.measurable) (measurable_marginalize hr_meas)]
  ext E hE
  rw [Measure.map_apply
    ((measurable_marginalize he.measurable).comp (measurable_marginalize hr_meas)) hE]
  refine measure_congr ?_
  filter_upwards [h_ae_supp] with ν hν
  have hfix : marginalize e (marginalize r ν) = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [toMeasure_marginalize, toMeasure_marginalize, Measure.map_map he.measurable hr_meas]
    conv_rhs => rw [← Measure.map_id (μ := (ν : Measure β))]
    refine Measure.map_congr ?_
    filter_upwards [compl_mem_ae_iff.mpr hν] with b hb
    rw [compl_compl] at hb
    rcases hb with ⟨a, rfl⟩
    exact congrArg e (hre a)
  change (marginalize e (marginalize r ν) ∈ E) ↔ (ν ∈ E)
  rw [hfix]

/-- For every Bayesian-plausible belief distribution `τ₀ ∈ 𝒯` with privacy marginal
`marginalizeBeliefDist θ τ₀ = γ`, there exists a minimum-informative extension
`τ_min ∈ \underline{\mathcal{T}}_\gamma` that is Blackwell dominated by `τ₀`. -/
theorem exists_minInformativeExt_blackwellDom {Ω Θ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Θ] [StandardBorelSpace Θ]
    {μ₀ : ProbabilityMeasure Ω} {θ : Ω → Θ} (hθ : Measurable θ)
    {γ : ProbabilityMeasure (ProbabilityMeasure Θ)}
    {τ₀ : ProbabilityMeasure (ProbabilityMeasure Ω)}
    (hτ₀_bp : IsBayesianPlausible μ₀ τ₀)
    (hτ₀_marg : marginalizeBeliefDist θ τ₀ = γ) :
    ∃ τ_min : ProbabilityMeasure (ProbabilityMeasure Ω),
      IsMinInformativeExt μ₀ θ γ τ_min ∧ BlackwellDom τ₀ τ_min := by
  have : StandardBorelSpace (ProbabilityMeasure Ω) := standardBorelSpace_probabilityMeasure Ω
  have : StandardBorelSpace (ProbabilityMeasure Θ) := standardBorelSpace_probabilityMeasure Θ
  have : StandardBorelSpace (ProbabilityMeasure (I × I)) :=
    standardBorelSpace_probabilityMeasure (I × I)
  have : BorelSpace (ProbabilityMeasure (I × I)) :=
    TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  let ι_Ω : Ω → I := realToUnitInterval ∘ embeddingReal Ω
  let ι_Θ : Θ → I := realToUnitInterval ∘ embeddingReal Θ
  have hι_Ω : MeasurableEmbedding ι_Ω :=
    measurableEmbedding_realToUnitInterval.comp (measurableEmbedding_embeddingReal Ω)
  have hι_Θ : MeasurableEmbedding ι_Θ :=
    measurableEmbedding_realToUnitInterval.comp (measurableEmbedding_embeddingReal Θ)
  let e : Ω → I × I := fun ω ↦ (ι_Ω ω, ι_Θ (θ ω))
  have he_meas : Measurable e := hι_Ω.measurable.prodMk (hι_Θ.measurable.comp hθ)
  have he_inj : Function.Injective e := fun ω₁ ω₂ h ↦
    hι_Ω.injective (congrArg Prod.fst h)
  have he : MeasurableEmbedding e := he_meas.measurableEmbedding he_inj
  let r : I × I → Ω := he.invFun
  have hr_meas : Measurable r := he.measurable_invFun
  have hre : ∀ ω : Ω, r (e ω) = ω := he.leftInverse_invFun
  let τ₀_I : ProbabilityMeasure (ProbabilityMeasure (I × I)) := marginalizeBeliefDist e τ₀
  let γ_I : ProbabilityMeasure (ProbabilityMeasure I) := marginalizeBeliefDist ι_Θ γ
  let S_I : Set (ProbabilityMeasure (ProbabilityMeasure (I × I))) :=
    {τ_I | IsBayesianPlausible (marginalize e μ₀) τ_I ∧
      marginalizeBeliefDist Prod.snd τ_I = γ_I ∧
      BlackwellDom τ₀_I τ_I}
  have hτ₀_I_mem : τ₀_I ∈ S_I := by
    refine ⟨?_, ?_, BlackwellDom.refl _⟩
    · rw [isBayesianPlausible_def, toMeasure_marginalizeBeliefDist,
        Measure.bind_map (measurable_marginalize he.measurable).aemeasurable
          (TauCeti.Probability.samplingKernel (I × I)).aemeasurable,
        toMeasure_marginalize, ← hτ₀_bp,
        Measure.map_bind (TauCeti.Probability.samplingKernel Ω).aemeasurable he_meas.aemeasurable]
      refine Measure.bind_congr_right (Filter.Eventually.of_forall fun μ ↦ ?_)
      dsimp only
      rw [TauCeti.Probability.samplingKernel_apply, TauCeti.Probability.samplingKernel_apply,
        toMeasure_marginalize]
    · dsimp only [γ_I]
      rw [← hτ₀_marg]
      apply ProbabilityMeasure.toMeasure_injective
      rw [toMeasure_marginalizeBeliefDist, toMeasure_marginalizeBeliefDist,
        Measure.map_map (measurable_marginalize measurable_snd) (measurable_marginalize he_meas),
        toMeasure_marginalizeBeliefDist, toMeasure_marginalizeBeliefDist,
        Measure.map_map (measurable_marginalize hι_Θ.measurable) (measurable_marginalize hθ)]
      congr 1
      ext μ s hs
      rw [Function.comp_apply, Function.comp_apply, toMeasure_marginalize, toMeasure_marginalize,
        Measure.map_map measurable_snd he_meas, toMeasure_marginalize, toMeasure_marginalize,
        Measure.map_map hι_Θ.measurable hθ]
      rfl
  let le_dom : ProbabilityMeasure (ProbabilityMeasure (I × I)) →
      ProbabilityMeasure (ProbabilityMeasure (I × I)) → Prop :=
    fun a b ↦ BlackwellDom a b
  let _ : Preorder (ProbabilityMeasure (ProbabilityMeasure (I × I))) :=
    { le := le_dom, le_refl := fun a ↦ BlackwellDom.refl a,
      le_trans := fun _ _ _ hab hbc ↦ BlackwellDom.trans hbc hab }
  have h_zorn : ∃ τ_I_min ∈ S_I, ∀ z ∈ S_I, le_dom τ_I_min z → le_dom z τ_I_min := by
    refine zorn_le₀ S_I fun c hc_sub hc_chain ↦ ?_
    by_cases hc_empty : c = ∅
    · subst hc_empty
      exact ⟨τ₀_I, hτ₀_I_mem, fun _ hx ↦ False.elim hx⟩
    have hc_ne : c.Nonempty := Set.nonempty_iff_ne_empty.mpr hc_empty
    obtain ⟨D_sub, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense c
    have : Countable D_sub := hD_count.to_subtype
    let enc := Encodable.ofCountable D_sub
    let d₀ : c := Classical.choice hc_ne.to_subtype
    let u_raw : ℕ → c := fun n ↦ (enc.decode n).elim d₀ Subtype.val
    have hu_dense : c ⊆ closure (Set.range
        (fun n : ℕ ↦ (u_raw n : ProbabilityMeasure (ProbabilityMeasure (I × I))))) := by
      intro x hx
      have hx' : (⟨x, hx⟩ : c) ∈ closure D_sub := hD_dense ⟨x, hx⟩
      rw [mem_closure_iff] at hx' ⊢
      intro U hU hxU
      obtain ⟨y, hyU, hyD⟩ := hx' (Subtype.val ⁻¹' U) (hU.preimage continuous_subtype_val) hxU
      have hn : u_raw (enc.encode (⟨y, hyD⟩ : D_sub)) = y := by
        dsimp only [u_raw]
        rw [Encodable.encodek]
        rfl
      exact ⟨(u_raw (enc.encode (⟨y, hyD⟩ : D_sub)) :
          ProbabilityMeasure (ProbabilityMeasure (I × I))),
        by simpa [hn] using hyU, ⟨enc.encode (⟨y, hyD⟩ : D_sub), rfl⟩⟩
    classical
    let seq : ℕ → c := Nat.rec (u_raw 0) fun n prev ↦
      if le_dom prev (u_raw (n + 1)) then u_raw (n + 1) else prev
    have hseq_mono : ∀ n : ℕ, le_dom (seq n).1 (seq (n + 1)).1 := by
      intro n
      dsimp only [seq]
      split_ifs with h
      · exact h
      · exact BlackwellDom.refl _
    have hseq_le : ∀ m n : ℕ, m ≤ n → le_dom (seq m).1 (seq n).1 := by
      intro m n hmn
      induction n, hmn using Nat.le_induction with
      | base => exact BlackwellDom.refl _
      | succ k _ ih => exact BlackwellDom.trans (hseq_mono k) ih
    have hseq_dom_u : ∀ n : ℕ, le_dom (u_raw n).1 (seq n).1 := by
      intro n
      cases n with
      | zero => exact BlackwellDom.refl _
      | succ k =>
        dsimp only [seq]
        split_ifs with h
        · exact BlackwellDom.refl _
        · rcases hc_chain.total (seq k).2 (u_raw (k + 1)).2 with h1 | h2
          · exact False.elim (h h1)
          · exact h2
    obtain ⟨τ_lim, _, φ, hφ, hτ_lim⟩ :=
      isCompact_univ.tendsto_subseq
        (x := fun n : ℕ ↦ (seq n).1)
        (fun _ ↦ Set.mem_univ _)
    have h_dom_lim : ∀ k : ℕ, BlackwellDom (seq (φ k)).1 τ_lim := by
      intro k
      refine blackwellDom_closed_of_tendsto (hu₀ := tendsto_const_nhds)
        (hu := hτ_lim.comp (tendsto_add_atTop_nat k)) fun m ↦ ?_
      exact hseq_le (φ k) (φ (m + k)) (hφ.monotone (Nat.le_add_left k m))
    have hτ_lim_mem : τ_lim ∈ S_I := by
      let sφ0 : c := seq (φ 0)
      have hdom₀ : BlackwellDom τ₀_I τ_lim :=
        BlackwellDom.trans (h_dom_lim 0) (hc_sub sφ0.2).2.2
      refine ⟨hdom₀.isBayesianPlausible_right hτ₀_I_mem.1, ?_, hdom₀⟩
      have hcont_snd : Continuous (marginalizeBeliefDist (Prod.snd : I × I → I)) :=
        (ProbabilityMeasure.continuous_map_of_measurable
          (ProbabilityMeasure.continuous_map_of_measurable continuous_snd measurable_snd)
          (measurable_marginalize measurable_snd))
      have h_lim_γ : Filter.Tendsto (fun k : ℕ ↦ marginalizeBeliefDist Prod.snd (seq (φ k)).1)
          Filter.atTop (nhds γ_I) := by
        simp_rw [fun k ↦ (hc_sub (seq (φ k)).2).2.1]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique (hcont_snd.tendsto τ_lim |>.comp hτ_lim) h_lim_γ
    refine ⟨τ_lim, hτ_lim_mem, fun x hx ↦ ?_⟩
    change BlackwellDom x τ_lim
    have hx_cl := hu_dense hx
    rw [mem_closure_iff_seq_limit] at hx_cl
    obtain ⟨y, hy_range, hy_tendsto⟩ := hx_cl
    choose idx hidx using hy_range
    refine blackwellDom_closed_of_tendsto (hu₀ := hy_tendsto) (hu := tendsto_const_nhds) fun n ↦ ?_
    rw [← hidx n]
    exact BlackwellDom.trans (h_dom_lim (idx n))
      (BlackwellDom.trans (hseq_le (idx n) (φ (idx n)) (hφ.id_le (idx n))) (hseq_dom_u (idx n)))
  rcases h_zorn with ⟨τ_I_min, hτ_I_min_mem, hτ_I_min_max⟩
  let τ_min : ProbabilityMeasure (ProbabilityMeasure Ω) := marginalizeBeliefDist r τ_I_min
  have h_pull_eq : marginalizeBeliefDist e τ_min = τ_I_min :=
    map_marginalize_leftInverse he hr_meas hre hτ_I_min_mem.1
  have hτ_min_bp : IsBayesianPlausible μ₀ τ_min := by
    have h1 : (TauCeti.Probability.samplingKernel Ω ∘ₘ
        (τ_min : Measure (ProbabilityMeasure Ω))).map e =
        TauCeti.Probability.samplingKernel (I × I) ∘ₘ
          (marginalizeBeliefDist e τ_min : Measure (ProbabilityMeasure (I × I))) := by
      rw [toMeasure_marginalizeBeliefDist]
      dsimp only [τ_min]
      rw [toMeasure_marginalizeBeliefDist,
        Measure.bind_map (measurable_marginalize he.measurable).aemeasurable
          (TauCeti.Probability.samplingKernel (I × I)).aemeasurable,
        Measure.map_bind (TauCeti.Probability.samplingKernel Ω).aemeasurable he_meas.aemeasurable]
      refine Measure.bind_congr_right (Filter.Eventually.of_forall fun μ ↦ ?_)
      dsimp only
      rw [TauCeti.Probability.samplingKernel_apply, TauCeti.Probability.samplingKernel_apply,
        toMeasure_marginalize]
    rw [isBayesianPlausible_def]
    apply map_injective_of_measurableEmbedding he
    rw [h1, h_pull_eq, hτ_I_min_mem.1, toMeasure_marginalize]
  have hτ_min_marg : marginalizeBeliefDist θ τ_min = γ := by
    have h1 : marginalizeBeliefDist ι_Θ (marginalizeBeliefDist θ τ_min) =
        marginalizeBeliefDist Prod.snd (marginalizeBeliefDist e τ_min) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [toMeasure_marginalizeBeliefDist, toMeasure_marginalizeBeliefDist]
      dsimp only [τ_min]
      rw [toMeasure_marginalizeBeliefDist, toMeasure_marginalizeBeliefDist,
        toMeasure_marginalizeBeliefDist,
        Measure.map_map (measurable_marginalize hι_Θ.measurable) (measurable_marginalize hθ),
        Measure.map_map (measurable_marginalize measurable_snd) (measurable_marginalize he_meas)]
      congr 1
      ext μ s hs
      rw [Function.comp_apply, Function.comp_apply, toMeasure_marginalize, toMeasure_marginalize,
        Measure.map_map hι_Θ.measurable hθ, toMeasure_marginalize, toMeasure_marginalize,
        Measure.map_map measurable_snd he_meas]
      rfl
    apply marginalizeBeliefDist_injective_of_measurableEmbedding hι_Θ
    rw [h1, h_pull_eq, hτ_I_min_mem.2.1]
  have hdom_min : BlackwellDom τ₀ τ_min := by
    have h_push := blackwellDom_marginalizeBeliefDist hr_meas hτ_I_min_mem.2.2
    have hτ₀_pull : marginalizeBeliefDist r τ₀_I = τ₀ := by
      apply ProbabilityMeasure.toMeasure_injective
      dsimp only [τ₀_I]
      rw [toMeasure_marginalizeBeliefDist, toMeasure_marginalizeBeliefDist,
        Measure.map_map (measurable_marginalize hr_meas) (measurable_marginalize he_meas)]
      have hcomp : (marginalize r ∘ marginalize e) = id := by
        ext μ s hs
        rw [Function.comp_apply, toMeasure_marginalize, toMeasure_marginalize,
          Measure.map_map hr_meas he_meas, id_eq]
        have h_id_fn : r ∘ e = id := funext hre
        rw [h_id_fn, Measure.map_id]
      rw [hcomp, Measure.map_id]
    rwa [hτ₀_pull] at h_push
  refine ⟨τ_min, ⟨hτ_min_bp, hτ_min_marg, fun τ' hτ'_bp hτ'_marg hdom' ↦ ?_⟩, hdom_min⟩
  let τ'_I : ProbabilityMeasure (ProbabilityMeasure (I × I)) := marginalizeBeliefDist e τ'
  have hτ'_I_mem : τ'_I ∈ S_I := by
    refine ⟨?_, ?_, BlackwellDom.trans
      (h_pull_eq ▸ blackwellDom_marginalizeBeliefDist he_meas hdom'.1)
      hτ_I_min_mem.2.2⟩
    · rw [isBayesianPlausible_def, toMeasure_marginalizeBeliefDist,
        Measure.bind_map (measurable_marginalize he.measurable).aemeasurable
          (TauCeti.Probability.samplingKernel (I × I)).aemeasurable,
        toMeasure_marginalize, ← hτ'_bp,
        Measure.map_bind (TauCeti.Probability.samplingKernel Ω).aemeasurable he_meas.aemeasurable]
      refine Measure.bind_congr_right (Filter.Eventually.of_forall fun μ ↦ ?_)
      dsimp only
      rw [TauCeti.Probability.samplingKernel_apply, TauCeti.Probability.samplingKernel_apply,
        toMeasure_marginalize]
    · dsimp only [γ_I, τ'_I]
      apply ProbabilityMeasure.toMeasure_injective
      rw [toMeasure_marginalizeBeliefDist, toMeasure_marginalizeBeliefDist,
        toMeasure_marginalizeBeliefDist,
        Measure.map_map (measurable_marginalize measurable_snd) (measurable_marginalize he_meas),
        ← hτ'_marg, toMeasure_marginalizeBeliefDist,
        Measure.map_map (measurable_marginalize hι_Θ.measurable) (measurable_marginalize hθ)]
      congr 1
      ext μ s hs
      rw [Function.comp_apply, Function.comp_apply, toMeasure_marginalize, toMeasure_marginalize,
        Measure.map_map measurable_snd he_meas, toMeasure_marginalize, toMeasure_marginalize,
        Measure.map_map hι_Θ.measurable hθ]
      rfl
  have h_back_I : BlackwellDom τ'_I τ_I_min :=
    hτ_I_min_max τ'_I hτ'_I_mem (h_pull_eq ▸ blackwellDom_marginalizeBeliefDist he_meas hdom'.1)
  have h_back := blackwellDom_marginalizeBeliefDist hr_meas h_back_I
  have hτ'_pull : marginalizeBeliefDist r τ'_I = τ' := by
    apply ProbabilityMeasure.toMeasure_injective
    dsimp only [τ'_I]
    rw [toMeasure_marginalizeBeliefDist, toMeasure_marginalizeBeliefDist,
      Measure.map_map (measurable_marginalize hr_meas) (measurable_marginalize he_meas)]
    have hcomp : (marginalize r ∘ marginalize e) = id := by
      ext μ s hs
      rw [Function.comp_apply, toMeasure_marginalize, toMeasure_marginalize,
        Measure.map_map hr_meas he_meas, id_eq]
      have h_id_fn : r ∘ e = id := funext hre
      rw [h_id_fn, Measure.map_id]
    rw [hcomp, Measure.map_id]
  rw [hτ'_pull] at h_back
  exact hdom'.2 h_back

end MinInformativeExistence

/-! ### Theorem 1 (`\label{thm:decomposition}`): Two-stage frontier characterization -/

section DecompositionTheorem

private lemma compProd_posteriorKernel_eq_map {Ω S : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace S] (π : Signal Ω S) (μ₀ : ProbabilityMeasure Ω) :
    (π.dist μ₀ : Measure S) ⊗ₘ π.posteriorKernel μ₀ =
      ((μ₀ : Measure Ω).prod unitUniformMeasure).map (fun p : Ω × I ↦ (π.toFun p, p.1)) := by
  have h_snd : (π.kernel ∘ₘ (μ₀ : Measure Ω)) = (π.dist μ₀ : Measure S) := by
    rw [← Signal.toMeasure_dist]
  rw [Signal.posteriorKernel_def, ← h_snd, compProd_posterior_eq_map_swap,
    Signal.compProd_kernel_eq_map,
    Measure.map_map measurable_swap (measurable_fst.prodMk π.measurable_toFun)]
  rfl

private lemma exists_signal_in_space_beliefDist_eq {Ω S : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace S]
    {e_S : ProbabilityMeasure Ω → S} (he_S : MeasurableEmbedding e_S)
    {μ₀ : ProbabilityMeasure Ω} {τ : ProbabilityMeasure (ProbabilityMeasure Ω)}
    (hτ : IsBayesianPlausible μ₀ τ) :
    ∃ π : Signal Ω S, π.beliefDist μ₀ = τ := by
  have : StandardBorelSpace (ProbabilityMeasure Ω) := standardBorelSpace_probabilityMeasure Ω
  have : Nonempty (ProbabilityMeasure Ω) := ⟨diracProba (Classical.arbitrary Ω)⟩
  obtain ⟨π₀, hπ₀⟩ := exists_signal_beliefDist_eq hτ
  let π : Signal Ω S :=
    { toFun := e_S ∘ π₀.toFun
      measurable_toFun := he_S.measurable.comp π₀.measurable_toFun }
  have h_dist : (π.dist μ₀ : Measure S) =
      (π₀.dist μ₀ : Measure (ProbabilityMeasure Ω)).map e_S := by
    rw [Signal.toMeasure_dist_eq_map_prod, Signal.toMeasure_dist_eq_map_prod,
      Measure.map_map he_S.measurable π₀.measurable_toFun]
  have h_cp : ((π.dist μ₀ : Measure S) ⊗ₘ π.posteriorKernel μ₀) =
      ((π₀.dist μ₀ : Measure (ProbabilityMeasure Ω)) ⊗ₘ π₀.posteriorKernel μ₀).map
        (Prod.map e_S id) := by
    rw [compProd_posteriorKernel_eq_map π, compProd_posteriorKernel_eq_map π₀,
      Measure.map_map (he_S.measurable.prodMap measurable_id)
        (π₀.measurable_toFun.prodMk measurable_fst)]
    rfl
  have h_cp2 : ((π₀.dist μ₀ : Measure (ProbabilityMeasure Ω)) ⊗ₘ π₀.posteriorKernel μ₀).map
      (Prod.map e_S id) =
      ((π.dist μ₀ : Measure S) ⊗ₘ
        (π₀.posteriorKernel μ₀).comap he_S.invFun he_S.measurable_invFun) := by
    rw [h_dist]
    ext R hR
    rw [Measure.map_apply (he_S.measurable.prodMap measurable_id) hR,
      Measure.compProd_apply (he_S.measurable.prodMap measurable_id hR),
      Measure.compProd_apply hR,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hR) he_S.measurable]
    refine lintegral_congr fun μ ↦ ?_
    change (π₀.posteriorKernel μ₀ μ) (Prod.mk μ ⁻¹' (Prod.map e_S id ⁻¹' R)) =
      (π₀.posteriorKernel μ₀ (he_S.invFun (e_S μ))) (Prod.mk (e_S μ) ⁻¹' R)
    rw [he_S.leftInverse_invFun μ]
    rfl
  have h_cp_fst : ((π.dist μ₀ : Measure S) ⊗ₘ π.posteriorKernel μ₀).fst = (π.dist μ₀ : Measure S) :=
    Measure.fst_compProd (π.dist μ₀ : Measure S) (π.posteriorKernel μ₀)
  have hun := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
    ((π₀.posteriorKernel μ₀).comap he_S.invFun he_S.measurable_invFun)
    (by rw [h_cp_fst]; exact h_cp.trans h_cp2)
  have hun_self := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
    (π.posteriorKernel μ₀) (by rw [h_cp_fst])
  let f₁ : S → ProbabilityMeasure Ω := π₀.posteriorBelief μ₀ ∘ he_S.invFun
  let f₂ : S → ProbabilityMeasure Ω := π.posteriorBelief μ₀
  have hun' : ∀ᵐ x ∂(π.dist μ₀ : Measure S), f₁ x = f₂ x := by
    rw [h_cp_fst] at hun hun_self
    filter_upwards [hun, hun_self] with x h1 h2
    apply Subtype.ext
    have h_eq_m : ((π₀.posteriorKernel μ₀).comap he_S.invFun he_S.measurable_invFun) x =
        (π.posteriorKernel μ₀) x := h1.trans h2.symm
    change (π₀.posteriorBelief μ₀ (he_S.invFun x) : Measure Ω) =
      (π.posteriorBelief μ₀ x : Measure Ω)
    rw [Signal.toMeasure_posteriorBelief, Signal.toMeasure_posteriorBelief]
    exact h_eq_m
  have h_meas_eq : MeasurableSet {x : S | f₁ x = f₂ x} :=
    measurableSet_eq_fun
      ((π₀.measurable_posteriorBelief μ₀).comp he_S.measurable_invFun)
      (π.measurable_posteriorBelief μ₀)
  have h_ae_post : ∀ᵐ μ ∂(π₀.dist μ₀ : Measure (ProbabilityMeasure Ω)),
      π.posteriorBelief μ₀ (e_S μ) = π₀.posteriorBelief μ₀ μ := by
    rw [h_dist, ae_map_iff he_S.measurable.aemeasurable h_meas_eq] at hun'
    filter_upwards [hun'] with μ hμ
    dsimp only [Set.mem_ofPred_eq, f₁, f₂, Function.comp_apply] at hμ
    rw [he_S.leftInverse_invFun μ] at hμ
    exact hμ.symm
  refine ⟨π, ?_⟩
  rw [← hπ₀]
  apply ProbabilityMeasure.toMeasure_injective
  rw [Signal.toMeasure_beliefDist, Signal.toMeasure_beliefDist, h_dist,
    Measure.map_map (π.measurable_posteriorBelief μ₀) he_S.measurable]
  exact Measure.map_congr h_ae_post

/-- A second-stage signal `q` is **Blackwell-undominated conditionally privacy-preserving**
given a first-stage signal `π₁` if `q` is conditionally privacy-preserving given `π₁` and no
Blackwell-equivalent copy `π₁'` of `π₁` admits a conditionally privacy-preserving signal `q'`
such that `π₁'.join q'` strictly Blackwell-dominates `π₁.join q`. -/
def IsUndominatedCondPrivacyPreserving {Ω Θ S₁ S₂ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Θ] [MeasurableSpace S₁] [MeasurableSpace S₂]
    (μ₀ : ProbabilityMeasure Ω) (θ : Ω → Θ)
    (π₁ : Signal Ω S₁) (q : Signal Ω S₂) : Prop :=
  π₁.IsCondPrivacyPreserving μ₀ θ q ∧
    ∀ (π₁' : Signal Ω (ProbabilityMeasure Ω)) (q' : Signal Ω (ProbabilityMeasure Ω)),
      SignalBlackwellEquiv μ₀ π₁' π₁ →
      π₁'.IsCondPrivacyPreserving μ₀ θ q' →
      ¬ StrictBlackwellDom ((π₁'.join q').beliefDist μ₀) ((π₁.join q).beliefDist μ₀)

/-- **Theorem 1 (`\label{thm:decomposition}`, Characterization of Privacy-Constrained Signals)**
on any standard Borel signal space `S` admitting a measurable embedding of `ProbabilityMeasure Ω`
(in particular `S = ProbabilityMeasure Ω`): a signal `π : Signal Ω S` belongs to the Blackwell
frontier `signalFrontier S μ₀ θ P` (`\overline{\Pi}_{\mathcal{P}}`) if and only if there exist a
distribution `γ ∈ frontier P` on the Blackwell frontier of `P`, a minimum-informative extension
`τ_γ ∈ \underline{\mathcal{T}}_\gamma` realized by a first-stage signal `π_γ`, and a
Blackwell-undominated conditionally privacy-preserving second-stage signal `q` given `π_γ` such
that `π` is Blackwell equivalent to the joint signal `π_γ.join q`. -/
theorem mem_signalFrontier_iff_decomposition_of_measurableEmbedding {Ω Θ S : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace S]
    {e_S : ProbabilityMeasure Ω → S} (he_S : MeasurableEmbedding e_S)
    {μ₀ : ProbabilityMeasure Ω} {θ : Ω → Θ} (hθ : Measurable θ)
    {P : Set (ProbabilityMeasure (ProbabilityMeasure Θ))}
    {π : Signal Ω S} :
    π ∈ signalFrontier S μ₀ θ P ↔
      ∃ (γ : ProbabilityMeasure (ProbabilityMeasure Θ))
        (τ_γ : ProbabilityMeasure (ProbabilityMeasure Ω))
        (π_γ : Signal Ω (ProbabilityMeasure Ω))
        (q : Signal Ω (ProbabilityMeasure Ω)),
        γ ∈ frontier P ∧
        IsMinInformativeExt μ₀ θ γ τ_γ ∧
        π_γ.beliefDist μ₀ = τ_γ ∧
        IsUndominatedCondPrivacyPreserving μ₀ θ π_γ q ∧
        SignalBlackwellEquiv μ₀ π (π_γ.join q) := by
  have : StandardBorelSpace (ProbabilityMeasure Ω) := standardBorelSpace_probabilityMeasure Ω
  have : Nonempty (ProbabilityMeasure Ω) := ⟨diracProba (Classical.arbitrary Ω)⟩
  constructor
  · intro hπ
    have hγ_front : π.privacyBeliefDist θ μ₀ ∈ frontier P := by
      refine ⟨hπ.1, fun ⟨γ', hγ'P, hdomγ, hnotdom⟩ ↦ ?_⟩
      obtain ⟨τ_dom, hτ_dom_dom, hτ_dom_priv⟩ :=
        exists_blackwellDom_marginalize_eq hθ (π.beliefDist μ₀) hdomγ
      obtain ⟨π_dom, hπ_dom_bel⟩ :=
        exists_signal_in_space_beliefDist_eq he_S
          (hτ_dom_dom.isBayesianPlausible (π.isBayesianPlausible_beliefDist μ₀))
      have h_strict_γ : StrictBlackwellDom γ' (π.privacyBeliefDist θ μ₀) :=
        ⟨hdomγ, hnotdom⟩
      have h_strict_π : StrictBlackwellDom (π_dom.beliefDist μ₀) (π.beliefDist μ₀) := by
        rw [hπ_dom_bel]
        refine ⟨hτ_dom_dom, fun hback ↦ h_strict_γ.2 ?_⟩
        rw [← hτ_dom_priv]
        exact blackwellDom_marginalizeBeliefDist hθ hback
      have h_dom_cons : IsPrivacyConstrained μ₀ θ P π_dom := by
        rw [isPrivacyConstrained_def, Signal.privacyBeliefDist_def, hπ_dom_bel, hτ_dom_priv]
        exact hγ'P
      exact hπ.2 ⟨π_dom, h_dom_cons, h_strict_π⟩
    obtain ⟨τ_γ, hτ_γ_min, hdom_min⟩ :=
      exists_minInformativeExt_blackwellDom hθ
        (Signal.isBayesianPlausible_beliefDist π μ₀) rfl
    obtain ⟨π_γ_raw, hπ_γ_raw⟩ :=
      exists_signal_beliefDist_eq hτ_γ_min.isBayesianPlausible
    have hdom_raw : SignalBlackwellDom μ₀ π π_γ_raw := by
      rw [signalBlackwellDom_def, hπ_γ_raw]
      exact hdom_min
    have hpriv_raw : π.privacyBeliefDist θ μ₀ = π_γ_raw.privacyBeliefDist θ μ₀ := by
      rw [Signal.privacyBeliefDist_def, Signal.privacyBeliefDist_def, hπ_γ_raw,
        hτ_γ_min.marginalizeBeliefDist_eq]
    obtain ⟨π_γ, q, hπ_γ_bel, hq_cond, hjoin_bel⟩ :=
      exists_condPrivacyPreserving_join_beliefDist_eq hθ π_γ_raw π hdom_raw hpriv_raw
    have hπ_γ_eq : π_γ.beliefDist μ₀ = τ_γ := hπ_γ_bel.trans hπ_γ_raw
    have hequiv : SignalBlackwellEquiv μ₀ π (π_γ.join q) := by
      rw [signalBlackwellEquiv_def, blackwellEquiv_def, hjoin_bel]
      exact ⟨BlackwellDom.refl _, BlackwellDom.refl _⟩
    refine ⟨π.privacyBeliefDist θ μ₀, τ_γ, π_γ, q, hγ_front, hτ_γ_min, hπ_γ_eq,
      ⟨hq_cond, ?_⟩, hequiv⟩
    intro π_γ' q' hequiv_γ hq' hstrict'
    have hπ_γ'_priv : π_γ'.privacyBeliefDist θ μ₀ = π.privacyBeliefDist θ μ₀ := by
      rw [Signal.privacyBeliefDist_def, BlackwellEquiv.eq hequiv_γ, hπ_γ_eq,
        hτ_γ_min.marginalizeBeliefDist_eq]
      rfl
    have hjoin'_priv : IsPrivacyConstrained μ₀ θ P (π_γ'.join q') := by
      rw [isPrivacyConstrained_def,
        Signal.privacyBeliefDist_join_eq_of_isCondPrivacyPreserving hθ hq', hπ_γ'_priv]
      exact hγ_front.1
    obtain ⟨π₂, hπ₂_bel⟩ := exists_signal_in_space_beliefDist_eq he_S
      (Signal.isBayesianPlausible_beliefDist (π_γ'.join q') μ₀)
    have hπ₂_priv : IsPrivacyConstrained μ₀ θ P π₂ := by
      rw [isPrivacyConstrained_def, Signal.privacyBeliefDist_def, hπ₂_bel]
      exact hjoin'_priv
    have hstrict₂ : StrictBlackwellDom (π₂.beliefDist μ₀) (π.beliefDist μ₀) := by
      rw [hπ₂_bel, ← hjoin_bel]
      exact hstrict'
    exact hπ.2 ⟨π₂, hπ₂_priv, hstrict₂⟩
  · rintro ⟨γ, τ_γ, π_γ, q, hγ_front, hτ_γ_min, hπ_γ_bel, ⟨hq_cond, hq_undom⟩, hequiv⟩
    have hjoin_priv : (π_γ.join q).privacyBeliefDist θ μ₀ = γ := by
      rw [Signal.privacyBeliefDist_join_eq_of_isCondPrivacyPreserving hθ hq_cond,
        Signal.privacyBeliefDist_def, hπ_γ_bel, hτ_γ_min.marginalizeBeliefDist_eq]
    have hπ_priv : π.privacyBeliefDist θ μ₀ = γ := by
      rw [Signal.privacyBeliefDist_def, BlackwellEquiv.eq hequiv, ← Signal.privacyBeliefDist_def]
      exact hjoin_priv
    have hπ_cons : IsPrivacyConstrained μ₀ θ P π := by
      rw [isPrivacyConstrained_def, hπ_priv]
      exact hγ_front.1
    refine ⟨hπ_cons, fun ⟨π₂, hπ₂_priv, hstrict₂⟩ ↦ ?_⟩
    have hpriv₂_dom : BlackwellDom (π₂.privacyBeliefDist θ μ₀) γ := by
      rw [← hπ_priv]
      exact blackwellDom_marginalizeBeliefDist hθ hstrict₂.1
    have hpriv₂_eq : π₂.privacyBeliefDist θ μ₀ = γ := by
      apply BlackwellEquiv.eq
      refine ⟨hpriv₂_dom, ?_⟩
      by_contra hnot
      exact hγ_front.2 ⟨π₂.privacyBeliefDist θ μ₀, hπ₂_priv, hpriv₂_dom, hnot⟩
    obtain ⟨π₂_pm, hπ₂_pm_bel⟩ :=
      exists_signal_beliefDist_eq (Signal.isBayesianPlausible_beliefDist π₂ μ₀)
    have hdom_π_γ : SignalBlackwellDom μ₀ π₂_pm π_γ := by
      have hjoin_dom_γ : BlackwellDom ((π_γ.join q).beliefDist μ₀) (π_γ.beliefDist μ₀) := by
        let μ_join : Measure (ProbabilityMeasure Ω × ProbabilityMeasure Ω) :=
          ((π_γ.join q).dist μ₀ : Measure (ProbabilityMeasure Ω × ProbabilityMeasure Ω))
        let φ_fst : ProbabilityMeasure Ω × ProbabilityMeasure Ω → ProbabilityMeasure Ω :=
          fun z ↦ π_γ.posteriorBelief μ₀ z.1
        have hφ_fst_meas : Measurable φ_fst :=
          (π_γ.measurable_posteriorBelief μ₀).comp measurable_fst
        have h_fst_map : μ_join.map φ_fst =
            (π_γ.beliefDist μ₀ : Measure (ProbabilityMeasure Ω)) := by
          dsimp only [μ_join, φ_fst]
          have h_comp_fst :
              ((π_γ.join q).dist μ₀ : Measure (ProbabilityMeasure Ω × ProbabilityMeasure Ω)).map
                (fun z ↦ π_γ.posteriorBelief μ₀ z.1) =
              (((π_γ.join q).dist μ₀ : Measure (ProbabilityMeasure Ω × ProbabilityMeasure Ω)).map
                Prod.fst).map (π_γ.posteriorBelief μ₀) :=
            (Measure.map_map (π_γ.measurable_posteriorBelief μ₀) measurable_fst).symm
          rw [h_comp_fst]
          have h_fst :
              ((π_γ.join q).dist μ₀ : Measure (ProbabilityMeasure Ω × ProbabilityMeasure Ω)).map
                Prod.fst = (π_γ.dist μ₀ : Measure (ProbabilityMeasure Ω)) := by
            rw [Signal.toMeasure_dist_eq_map_prod, Signal.toMeasure_dist_eq_map_prod,
              Measure.map_map measurable_fst (π_γ.join q).measurable_toFun]
            rfl
          rw [h_fst, Signal.toMeasure_beliefDist]
        have h_pair_meas : Measurable (fun z : ProbabilityMeasure Ω × ProbabilityMeasure Ω ↦
            (φ_fst z, z)) :=
          hφ_fst_meas.prodMk measurable_id
        let μ_pair :
            Measure (ProbabilityMeasure Ω × (ProbabilityMeasure Ω × ProbabilityMeasure Ω)) :=
          μ_join.map (fun z ↦ (φ_fst z, z))
        have hμ_pair_fst :
            μ_pair.fst = (π_γ.beliefDist μ₀ : Measure (ProbabilityMeasure Ω)) := by
          dsimp only [μ_pair]
          rw [Measure.fst, Measure.map_map measurable_fst h_pair_meas]
          exact h_fst_map
        let K_post :
            Kernel (ProbabilityMeasure Ω) (ProbabilityMeasure Ω × ProbabilityMeasure Ω) :=
          μ_pair.condKernel
        have h_disint :
            (π_γ.beliefDist μ₀ : Measure (ProbabilityMeasure Ω)) ⊗ₘ K_post = μ_pair := by
          rw [← hμ_pair_fst]
          exact Measure.disintegrate μ_pair K_post
        have h_snd_pair : μ_pair.snd = μ_join := by
          dsimp only [μ_pair]
          rw [Measure.snd, Measure.map_map measurable_snd h_pair_meas]
          exact Measure.map_id
        have hK_post_comp :
            K_post ∘ₘ (π_γ.beliefDist μ₀ : Measure (ProbabilityMeasure Ω)) = μ_join := by
          rw [← Measure.snd_compProd, h_disint, h_snd_pair]
        let K_join : Kernel (ProbabilityMeasure Ω) (ProbabilityMeasure Ω) :=
          { toFun := fun μ₁ ↦ (K_post μ₁).map ((π_γ.join q).posteriorBelief μ₀)
            measurable' := Measure.measurable_map _ ((π_γ.join q).measurable_posteriorBelief μ₀)
              |>.comp K_post.measurable }
        have hK_join_markov : IsMarkovKernel K_join := by
          refine ⟨fun μ₁ ↦ ?_⟩
          change IsProbabilityMeasure ((K_post μ₁).map ((π_γ.join q).posteriorBelief μ₀))
          infer_instance
        refine ⟨K_join, ⟨hK_join_markov, ?_⟩, ?_⟩
        · have h_eq_bary : (π_γ.beliefDist μ₀ : Measure (ProbabilityMeasure Ω)) ⊗ₘ
              ((TauCeti.Probability.samplingKernel Ω) ∘ₖ K_join) =
              ((π_γ.beliefDist μ₀ : Measure (ProbabilityMeasure Ω)) ⊗ₘ
                ((TauCeti.Probability.samplingKernel Ω) ∘ₖ K_join)).fst ⊗ₘ
                TauCeti.Probability.samplingKernel Ω := by
            rw [Measure.fst_compProd]
            ext R hR
            rw [Measure.compProd_apply hR, Measure.compProd_apply hR]
            have h_lhs : ∫⁻ μ₁,
                (((TauCeti.Probability.samplingKernel Ω) ∘ₖ K_join) μ₁) (Prod.mk μ₁ ⁻¹' R)
                  ∂(π_γ.beliefDist μ₀ : Measure (ProbabilityMeasure Ω)) =
                ∫⁻ z, ((π_γ.join q).posteriorKernel μ₀ z) (Prod.mk (φ_fst z) ⁻¹' R)
                  ∂μ_join := by
              have h_step1 : ∀ μ₁ : ProbabilityMeasure Ω,
                  (((TauCeti.Probability.samplingKernel Ω) ∘ₖ K_join) μ₁) (Prod.mk μ₁ ⁻¹' R) =
                  ∫⁻ z, ((π_γ.join q).posteriorKernel μ₀ z) (Prod.mk μ₁ ⁻¹' R) ∂(K_post μ₁) := by
                intro μ₁
                rw [Kernel.comp_apply' _ _ _ (measurable_prodMk_left hR)]
                change ∫⁻ b, ((TauCeti.Probability.samplingKernel Ω) b) (Prod.mk μ₁ ⁻¹' R)
                  ∂((K_post μ₁).map ((π_γ.join q).posteriorBelief μ₀)) = _
                rw [lintegral_map
                  ((TauCeti.Probability.samplingKernel Ω).measurable_coe
                    (measurable_prodMk_left hR))
                  ((π_γ.join q).measurable_posteriorBelief μ₀)]
                refine lintegral_congr fun z ↦ ?_
                rw [TauCeti.Probability.samplingKernel_apply, Signal.toMeasure_posteriorBelief]
              simp_rw [h_step1]
              let K_lift :
                  Kernel (ProbabilityMeasure Ω × (ProbabilityMeasure Ω × ProbabilityMeasure Ω)) Ω :=
                ((π_γ.join q).posteriorKernel μ₀).comap Prod.snd measurable_snd
              let f_post :
                  ProbabilityMeasure Ω × (ProbabilityMeasure Ω × ProbabilityMeasure Ω) → ℝ≥0∞ :=
                fun p ↦ ((π_γ.join q).posteriorKernel μ₀ p.2) (Prod.mk p.1 ⁻¹' R)
              have hf_post_meas : Measurable f_post :=
                K_lift.measurable_kernel_prodMk_left
                  (((measurable_fst.comp measurable_fst).prodMk measurable_snd) hR)
              rw [← Measure.lintegral_compProd hf_post_meas, h_disint]
              dsimp only [μ_pair, f_post]
              rw [lintegral_map hf_post_meas h_pair_meas]
            have h_rhs : ∫⁻ μ₁, (TauCeti.Probability.samplingKernel Ω μ₁) (Prod.mk μ₁ ⁻¹' R)
                ∂(π_γ.beliefDist μ₀ : Measure (ProbabilityMeasure Ω)) =
                ∫⁻ s₁, (π_γ.posteriorKernel μ₀ s₁) (Prod.mk (π_γ.posteriorBelief μ₀ s₁) ⁻¹' R)
                  ∂(π_γ.dist μ₀ : Measure (ProbabilityMeasure Ω)) := by
              rw [Signal.toMeasure_beliefDist,
                lintegral_map
                  ((TauCeti.Probability.samplingKernel Ω).measurable_kernel_prodMk_left hR)
                  (π_γ.measurable_posteriorBelief μ₀)]
              refine lintegral_congr fun s₁ ↦ ?_
              rw [TauCeti.Probability.samplingKernel_apply, Signal.toMeasure_posteriorBelief]
            rw [h_lhs, h_rhs]
            have h_lhs_prod : ∫⁻ z, ((π_γ.join q).posteriorKernel μ₀ z) (Prod.mk (φ_fst z) ⁻¹' R)
                ∂μ_join =
                ((μ₀ : Measure Ω).prod unitUniformMeasure)
                  {p : Ω × I | (π_γ.posteriorBelief μ₀ (π_γ.toFun p), p.1) ∈ R} := by
              have h_cp : (μ_join ⊗ₘ (π_γ.join q).posteriorKernel μ₀)
                  ((fun t : (ProbabilityMeasure Ω × ProbabilityMeasure Ω) × Ω ↦
                    (φ_fst t.1, t.2)) ⁻¹' R) =
                  ∫⁻ z, ((π_γ.join q).posteriorKernel μ₀ z) (Prod.mk (φ_fst z) ⁻¹' R)
                    ∂μ_join :=
                Measure.compProd_apply
                  ((hφ_fst_meas.comp measurable_fst).prodMk measurable_snd hR)
              rw [← h_cp]
              change (↑((π_γ.join q).dist μ₀) ⊗ₘ (π_γ.join q).posteriorKernel μ₀)
                ((fun t : (ProbabilityMeasure Ω × ProbabilityMeasure Ω) × Ω ↦
                  (φ_fst t.1, t.2)) ⁻¹' R) = _
              rw [compProd_posteriorKernel_eq_map (π_γ.join q)]
              exact Measure.map_apply
                (((π_γ.join q).measurable_toFun).prodMk measurable_fst)
                ((hφ_fst_meas.comp measurable_fst).prodMk measurable_snd hR)
            have h_rhs_prod : ∫⁻ s₁, (π_γ.posteriorKernel μ₀ s₁)
                (Prod.mk (π_γ.posteriorBelief μ₀ s₁) ⁻¹' R)
                ∂(π_γ.dist μ₀ : Measure (ProbabilityMeasure Ω)) =
                ((μ₀ : Measure Ω).prod unitUniformMeasure)
                  {p : Ω × I | (π_γ.posteriorBelief μ₀ (π_γ.toFun p), p.1) ∈ R} := by
              have h_cp :
                  ((π_γ.dist μ₀ : Measure (ProbabilityMeasure Ω)) ⊗ₘ π_γ.posteriorKernel μ₀)
                    ((fun t : ProbabilityMeasure Ω × Ω ↦
                      (π_γ.posteriorBelief μ₀ t.1, t.2)) ⁻¹' R) =
                  ∫⁻ s₁, (π_γ.posteriorKernel μ₀ s₁)
                    (Prod.mk (π_γ.posteriorBelief μ₀ s₁) ⁻¹' R)
                    ∂(π_γ.dist μ₀ : Measure (ProbabilityMeasure Ω)) :=
                Measure.compProd_apply
                  (((π_γ.measurable_posteriorBelief μ₀).comp measurable_fst).prodMk
                    measurable_snd hR)
              rw [← h_cp, compProd_posteriorKernel_eq_map π_γ]
              exact Measure.map_apply
                (π_γ.measurable_toFun.prodMk measurable_fst)
                (((π_γ.measurable_posteriorBelief μ₀).comp measurable_fst).prodMk
                  measurable_snd hR)
            rw [h_lhs_prod, h_rhs_prod]
          have hun1 := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
            (TauCeti.Probability.samplingKernel Ω) h_eq_bary
          have hun2 : ∀ᵐ μ₁ ∂(π_γ.beliefDist μ₀ : Measure (ProbabilityMeasure Ω)),
              ((TauCeti.Probability.samplingKernel Ω) ∘ₖ K_join) μ₁ =
                ((π_γ.beliefDist μ₀ : Measure (ProbabilityMeasure Ω)) ⊗ₘ
                  ((TauCeti.Probability.samplingKernel Ω) ∘ₖ K_join)).condKernel μ₁ := by
            have h_id_cp : (π_γ.beliefDist μ₀ : Measure (ProbabilityMeasure Ω)) ⊗ₘ
                ((TauCeti.Probability.samplingKernel Ω) ∘ₖ K_join) =
                ((π_γ.beliefDist μ₀ : Measure (ProbabilityMeasure Ω)) ⊗ₘ
                  ((TauCeti.Probability.samplingKernel Ω) ∘ₖ K_join)).fst ⊗ₘ
                  ((TauCeti.Probability.samplingKernel Ω) ∘ₖ K_join) := by
              rw [Measure.fst_compProd]
            have h := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
              ((TauCeti.Probability.samplingKernel Ω) ∘ₖ K_join) h_id_cp
            rw [Measure.fst_compProd] at h
            exact h
          rw [Measure.fst_compProd] at hun1
          filter_upwards [hun1, hun2] with μ₁ h1 h2
          have h_app : ((TauCeti.Probability.samplingKernel Ω) ∘ₖ K_join) μ₁ =
              TauCeti.Probability.samplingKernel Ω ∘ₘ K_join μ₁ := by
            ext B hB
            rw [Kernel.comp_apply' _ _ _ hB, Measure.bind_apply hB
              (TauCeti.Probability.samplingKernel Ω).aemeasurable]
          rw [← h1, TauCeti.Probability.samplingKernel_apply] at h2
          rwa [← h_app]
        · rw [Signal.toMeasure_beliefDist, Signal.toMeasure_beliefDist]
          ext E hE
          rw [Measure.map_apply ((π_γ.join q).measurable_posteriorBelief μ₀) hE]
          change μ_join ((π_γ.join q).posteriorBelief μ₀ ⁻¹' E) =
            (K_join ∘ₘ (π_γ.beliefDist μ₀ : Measure (ProbabilityMeasure Ω))) E
          rw [Measure.bind_apply hE K_join.aemeasurable,
            ← hK_post_comp,
            Measure.bind_apply ((π_γ.join q).measurable_posteriorBelief μ₀ hE) K_post.aemeasurable]
          refine lintegral_congr fun μ₁ ↦ ?_
          change (K_post μ₁) ((π_γ.join q).posteriorBelief μ₀ ⁻¹' E) =
            ((K_post μ₁).map ((π_γ.join q).posteriorBelief μ₀)) E
          rw [Measure.map_apply ((π_γ.join q).measurable_posteriorBelief μ₀) hE]
      rw [signalBlackwellDom_def, hπ₂_pm_bel]
      exact BlackwellDom.trans hjoin_dom_γ
        (BlackwellEquiv.eq hequiv ▸ hstrict₂.1)
    have hpriv_eq_γ : π₂_pm.privacyBeliefDist θ μ₀ = π_γ.privacyBeliefDist θ μ₀ := by
      rw [Signal.privacyBeliefDist_def, hπ₂_pm_bel, ← Signal.privacyBeliefDist_def,
        hpriv₂_eq, Signal.privacyBeliefDist_def, hπ_γ_bel, hτ_γ_min.marginalizeBeliefDist_eq]
    obtain ⟨π_γ', q', hπ_γ'_bel, hq'_cond, hjoin'_bel⟩ :=
      exists_condPrivacyPreserving_join_beliefDist_eq hθ π_γ π₂_pm hdom_π_γ hpriv_eq_γ
    have hequiv_γ : SignalBlackwellEquiv μ₀ π_γ' π_γ := by
      rw [signalBlackwellEquiv_def, blackwellEquiv_def, hπ_γ'_bel]
      exact ⟨BlackwellDom.refl _, BlackwellDom.refl _⟩
    have hstrict' : StrictBlackwellDom ((π_γ'.join q').beliefDist μ₀)
        ((π_γ.join q).beliefDist μ₀) := by
      rw [hjoin'_bel, hπ₂_pm_bel, ← BlackwellEquiv.eq hequiv]
      exact hstrict₂
    exact hq_undom π_γ' q' hequiv_γ hq'_cond hstrict'

/-- **Theorem 1 (`\label{thm:decomposition}`, Characterization of Privacy-Constrained Signals)**
on the universal posterior-belief signal space `ProbabilityMeasure Ω`. -/
theorem mem_signalFrontier_iff_decomposition {Ω Θ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    {μ₀ : ProbabilityMeasure Ω} {θ : Ω → Θ} (hθ : Measurable θ)
    {P : Set (ProbabilityMeasure (ProbabilityMeasure Θ))}
    {π : Signal Ω (ProbabilityMeasure Ω)} :
    π ∈ signalFrontier (ProbabilityMeasure Ω) μ₀ θ P ↔
      ∃ (γ : ProbabilityMeasure (ProbabilityMeasure Θ))
        (τ_γ : ProbabilityMeasure (ProbabilityMeasure Ω))
        (π_γ : Signal Ω (ProbabilityMeasure Ω))
        (q : Signal Ω (ProbabilityMeasure Ω)),
        γ ∈ frontier P ∧
        IsMinInformativeExt μ₀ θ γ τ_γ ∧
        π_γ.beliefDist μ₀ = τ_γ ∧
        IsUndominatedCondPrivacyPreserving μ₀ θ π_γ q ∧
        SignalBlackwellEquiv μ₀ π (π_γ.join q) := by
  exact mem_signalFrontier_iff_decomposition_of_measurableEmbedding
    MeasurableEmbedding.id hθ

end DecompositionTheorem

end Papers.arxiv_2511_21196
