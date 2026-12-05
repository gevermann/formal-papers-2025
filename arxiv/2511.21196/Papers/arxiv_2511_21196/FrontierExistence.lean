/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2511_21196.DecompositionTheorem

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Existence of Frontier Dominators and Lemma 1 (`\label{lemma:blackwell-frontier-P}`)

This module proves that under Assumptions 1 and 2 (`IsBlackwellLowerSet P` and
`IsSeqClosedBeliefSet P`) on a Polish Borel privacy space `Θ`, every element `γ ∈ P` is
Blackwell-dominated by at least one element `γbar ∈ frontier P` (`pcs.tex`, lines 192–198), and
deduces **Lemma 1 (`\label{lemma:blackwell-frontier-P}`, lines 249–251)** of Zhang Xu and Wei Zhao,
*Privacy-Constrained Signals* (`arXiv:2511.21196v1`), under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Topological embedding into the Hilbert cube `ℕ → I` (`isEmbedding_hilbertEmbed`,
   `isEmbedding_marginalize`)**: any nonempty Polish space `Θ` embeds topologically into `ℕ → I`,
   and topological embeddings induce topological embeddings on `ProbabilityMeasure` via Portmanteau.
2. **Compactness of Blackwell-dominating slices (`isCompact_blackwellDom_slice`)**: for any
   `γ ∈ P`, the slice `S_P := {γ' ∈ P | BlackwellDom γ' γ}` shares the constant barycenter
   `μ₀^θ = samplingKernel Θ ∘ₘ γ`, so its image in the compact metrizable space
   `ProbabilityMeasure (ProbabilityMeasure (ℕ → I))` is sequentially closed and hence compact.
3. **Zorn's lemma and Lemma 1 (`exists_frontier_dom_of_isSeqClosedBeliefSet`,
   `isPrivacyConstrained_iff_exists_frontier_dom`)**: every chain in `S_P` has an upper bound by
   compactness and weak closedness of `BlackwellDom`, yielding a maximal element `γbar ∈ frontier P`
   dominating `γ`, and hence the signal-level frontier reduction of Lemma 1.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal unitInterval BoundedContinuousFunction

namespace Papers.arxiv_2511_21196

/-! ### Topological embedding of Polish spaces into `ℕ → I` and `ProbabilityMeasure` -/

section HilbertEmbedding

private def hilbertEmbed {Θ : Type*} [PseudoMetricSpace Θ] (d : ℕ → Θ) (x : Θ) (n : ℕ) : I :=
  ⟨min 1 (dist x (d n)), le_min zero_le_one dist_nonneg, min_le_left _ _⟩

private lemma isEmbedding_hilbertEmbed {Θ : Type*}
    [TopologicalSpace Θ] [PolishSpace Θ]
    (hΘ : Nonempty Θ) :
    ∃ e : Θ → (ℕ → I), IsEmbedding e := by
  let _ : MetricSpace Θ := TopologicalSpace.metrizableSpaceMetric Θ
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq Θ
  refine ⟨hilbertEmbed d, ?_, ?_⟩
  · refine isInducing_iff_nhds.mpr fun x ↦ ?_
    refine le_antisymm ?_ ?_
    · have hcont : Continuous (hilbertEmbed d) :=
        continuous_pi_iff.mpr fun n ↦
          ((continuous_const.min (continuous_id.dist continuous_const)).subtype_mk _)
      exact (hcont.tendsto x).le_comap
    · intro U hU
      rw [Metric.mem_nhds_iff] at hU
      rcases hU with ⟨ε, hε, hball⟩
      let r : ℝ := min (1 / 2) (ε / 2)
      have hr : 0 < r := lt_min (by norm_num) (half_pos hε)
      obtain ⟨n, hn⟩ := hd.exists_dist_lt x hr
      let δ : ℝ := r - dist x (d n)
      have hδ : 0 < δ := sub_pos.mpr hn
      let V : Set (ℕ → I) :=
        {z | |(z n : ℝ) - (hilbertEmbed d x n : ℝ)| < δ}
      have hV_open : IsOpen V :=
        isOpen_lt ((continuous_subtype_val.comp (continuous_apply n)).sub continuous_const).abs
          continuous_const
      refine Filter.mem_comap.mpr ⟨V, hV_open.mem_nhds ?_, fun y hy ↦ hball ?_⟩
      · simp [V, hδ]
      · simp only [Set.mem_preimage, Set.mem_ofPred_eq, V, hilbertEmbed] at hy
        have hx_le : dist x (d n) ≤ 1 := (le_of_lt hn).trans (min_le_of_left_le (by norm_num))
        have hx_min : min (1 : ℝ) (dist x (d n)) = dist x (d n) := min_eq_right hx_le
        rw [hx_min] at hy
        have h_lt_r : min (1 : ℝ) (dist y (d n)) < r := by
          have := (abs_lt.mp hy).2
          linarith
        have hy_min : min (1 : ℝ) (dist y (d n)) = dist y (d n) := by
          by_cases h1 : dist y (d n) ≤ 1
          · exact min_eq_right h1
          · push Not at h1
            rw [min_eq_left h1.le] at h_lt_r
            have : r ≤ 1 / 2 := min_le_left _ _
            linarith
        rw [hy_min] at h_lt_r
        have hxy : dist y x < ε := by
          calc dist y x ≤ dist y (d n) + dist (d n) x := dist_triangle _ _ _
            _ = dist y (d n) + dist x (d n) := by rw [dist_comm (d n) x]
            _ < r + r := add_lt_add h_lt_r hn
            _ ≤ ε / 2 + ε / 2 := add_le_add (min_le_right _ _) (min_le_right _ _)
            _ = ε := add_halves ε
        exact Metric.mem_ball.mpr hxy
  · intro x y hxy
    refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let r : ℝ := min (1 / 2) (ε / 2)
    have hr : 0 < r := lt_min (by norm_num) (half_pos hε)
    obtain ⟨n, hn⟩ := hd.exists_dist_lt x hr
    have h_eq_n : (hilbertEmbed d x n : ℝ) = (hilbertEmbed d y n : ℝ) :=
      congrArg Subtype.val (congrFun hxy n)
    simp only [hilbertEmbed] at h_eq_n
    have hx_le : dist x (d n) ≤ 1 := (le_of_lt hn).trans (min_le_of_left_le (by norm_num))
    rw [min_eq_right hx_le] at h_eq_n
    have hy_le : dist y (d n) ≤ 1 := by
      by_contra h1
      push Not at h1
      rw [min_eq_left h1.le] at h_eq_n
      have : r ≤ 1 / 2 := min_le_left _ _
      linarith
    rw [min_eq_right hy_le] at h_eq_n
    calc dist x y ≤ dist x (d n) + dist (d n) y := dist_triangle _ _ _
      _ = dist x (d n) + dist y (d n) := by rw [dist_comm (d n) y]
      _ = dist x (d n) + dist x (d n) := by rw [← h_eq_n]
      _ ≤ r + r := add_le_add hn.le hn.le
      _ ≤ ε / 2 + ε / 2 := add_le_add (min_le_right _ _) (min_le_right _ _)
      _ = ε := add_halves ε

private lemma map_injective_of_isEmbedding {α β : Type*}
    [MeasurableSpace α] [TopologicalSpace α] [StandardBorelSpace α] [BorelSpace α]
    [MeasurableSpace β] [TopologicalSpace β] [StandardBorelSpace β] [BorelSpace β]
    {e : α → β} (he : IsEmbedding e)
    {μ₁ μ₂ : ProbabilityMeasure α}
    (h : marginalize e μ₁ = marginalize e μ₂) : μ₁ = μ₂ := by
  have he_meas : MeasurableEmbedding e := he.continuous.measurable.measurableEmbedding he.injective
  apply ProbabilityMeasure.toMeasure_injective
  ext B hB
  have h1 := congrArg (fun ν : ProbabilityMeasure β ↦ (ν : Measure β) (e '' B)) h
  rwa [toMeasure_marginalize, toMeasure_marginalize,
    Measure.map_apply he_meas.measurable (he_meas.measurableSet_image.mpr hB),
    Measure.map_apply he_meas.measurable (he_meas.measurableSet_image.mpr hB),
    Set.preimage_image_eq B he.injective] at h1

private lemma tendsto_of_tendsto_marginalize_of_isEmbedding {α β : Type*}
    [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    [MeasurableSpace β] [TopologicalSpace β] [OpensMeasurableSpace β] [BorelSpace β]
    [HasOuterApproxClosed β]
    {e : α → β} (he : IsEmbedding e)
    {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    {u : ι → ProbabilityMeasure α} {μ : ProbabilityMeasure α}
    (htend : Tendsto (fun i ↦ marginalize e (u i)) L (nhds (marginalize e μ))) :
    Tendsto u L (nhds μ) := by
  rcases L.eq_or_neBot with rfl | hL
  · exact tendsto_bot
  refine tendsto_of_forall_isOpen_le_liminf fun U hU ↦ ?_
  obtain ⟨V, hV, rfl⟩ := he.isInducing.isOpen_iff.mp hU
  have hopen := ProbabilityMeasure.le_liminf_measure_open_of_tendsto htend hV
  rw [toMeasure_marginalize, Measure.map_apply he.continuous.measurable hV.measurableSet] at hopen
  simp_rw [toMeasure_marginalize,
    Measure.map_apply he.continuous.measurable hV.measurableSet] at hopen
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨b, hb1, hb2⟩ := exists_between hlt
  have hfreq1 : ∃ᶠ i in L, (u i) (e ⁻¹' V) < b := by
    refine frequently_lt_of_liminf_lt (hu := ⟨1, fun a ha ↦ ?_⟩) hb1
    have ha' : ∀ᶠ i in L, a ≤ (u i) (e ⁻¹' V) := Filter.eventually_map.mp ha
    obtain ⟨i, hi1, hi2⟩ :=
      (ha'.and
        (Eventually.of_forall fun i : ι ↦ ProbabilityMeasure.apply_le_one (u i) (e ⁻¹' V))).exists
    exact hi1.trans hi2
  have hb2_coe : (b : ℝ≥0∞) < (μ : Measure α) (e ⁻¹' V) := by
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact ENNReal.coe_lt_coe.mpr hb2
  have hev2 : ∀ᶠ i in L, b < (u i) (e ⁻¹' V) := by
    filter_upwards [eventually_lt_of_lt_liminf (hb2_coe.trans_le hopen)] with i hi
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hi
    exact ENNReal.coe_lt_coe.mp hi
  obtain ⟨i, hi2, hi1⟩ := (hev2.and_frequently hfreq1).exists
  exact lt_asymm hi1 hi2

private lemma isEmbedding_marginalize {α β : Type*}
    [MeasurableSpace α] [TopologicalSpace α]
    [StandardBorelSpace α] [BorelSpace α]
    [MeasurableSpace β] [TopologicalSpace β] [PolishSpace β]
    [StandardBorelSpace β] [BorelSpace β]
    {e : α → β} (he : IsEmbedding e) :
    IsEmbedding (marginalize e) := by
  refine ⟨?_, fun _ _ h ↦ map_injective_of_isEmbedding he h⟩
  refine isInducing_iff_nhds.mpr fun μ ↦ ?_
  refine le_antisymm ((ProbabilityMeasure.continuous_map he.continuous).tendsto μ).le_comap ?_
  intro U hU
  by_contra hnot
  let F : Filter (ProbabilityMeasure α) :=
    Filter.comap (marginalize e) (nhds (marginalize e μ)) ⊓ Filter.principal Uᶜ
  have hF_ne : F.NeBot := by
    refine Filter.inf_principal_neBot_iff.mpr fun V hV ↦ ?_
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    apply hnot
    refine Filter.mem_of_superset hV fun ν hν ↦ ?_
    by_contra hνU
    have : ν ∈ V ∩ Uᶜ := ⟨hν, hνU⟩
    rw [hdisj] at this
    exact this
  have : FirstCountableTopology (ProbabilityMeasure β) :=
    TopologicalSpace.PseudoMetrizableSpace.firstCountableTopology
  have : (nhds (marginalize e μ)).IsCountablyGenerated :=
    FirstCountableTopology.nhds_generated_countable _
  have hF_cg : F.IsCountablyGenerated := inferInstance
  obtain ⟨ν, hν_tend⟩ := Filter.exists_seq_tendsto F
  have htend_e : Tendsto (fun n ↦ marginalize e (ν n)) atTop (nhds (marginalize e μ)) :=
    Filter.tendsto_comap_iff.mp (tendsto_inf.mp hν_tend).1
  have htend : Tendsto ν atTop (nhds μ) :=
    tendsto_of_tendsto_marginalize_of_isEmbedding he htend_e
  have hev_U : ∀ᶠ n in atTop, ν n ∈ U := htend.eventually hU
  have hev_Uc : ∀ᶠ n in atTop, ν n ∈ Uᶜ :=
    Filter.tendsto_principal.mp (tendsto_inf.mp hν_tend).2
  rcases Filter.Eventually.exists (hev_U.and hev_Uc) with ⟨n, hnU, hnUc⟩
  exact hnUc hnU

end HilbertEmbedding

/-! ### Compactness of Blackwell-dominating slices and Zorn's lemma -/

section FrontierExistence

private lemma barycenter_eq_of_blackwellDom {Θ : Type*} [MeasurableSpace Θ]
    {γ' γ : ProbabilityMeasure (ProbabilityMeasure Θ)}
    (hdom : BlackwellDom γ' γ) :
    TauCeti.Probability.samplingKernel Θ ∘ₘ (γ' : Measure (ProbabilityMeasure Θ)) =
      TauCeti.Probability.samplingKernel Θ ∘ₘ (γ : Measure (ProbabilityMeasure Θ)) := by
  rcases hdom with ⟨K, ⟨hK_markov, hK_mean⟩, hγ'⟩
  rw [hγ']
  ext A hA
  rw [Measure.bind_apply hA (TauCeti.Probability.samplingKernel Θ).aemeasurable,
    Measure.lintegral_bind K.aemeasurable
      ((TauCeti.Probability.samplingKernel Θ).measurable_coe hA).aemeasurable]
  have hcongr : (fun ν : ProbabilityMeasure Θ ↦
      ∫⁻ ν', TauCeti.Probability.samplingKernel Θ ν' A ∂(K ν)) =ᵐ[
      (γ : Measure (ProbabilityMeasure Θ))]
      fun ν : ProbabilityMeasure Θ ↦ (ν : Measure Θ) A := by
    filter_upwards [hK_mean] with ν hν
    have hev := congrFun (congrArg (fun m : Measure Θ ↦ (m : Set Θ → ℝ≥0∞)) hν) A
    rw [Measure.bind_apply hA (TauCeti.Probability.samplingKernel Θ).aemeasurable] at hev
    exact hev
  rw [lintegral_congr_ae hcongr]
  rw [Measure.bind_apply hA (TauCeti.Probability.samplingKernel Θ).aemeasurable]
  simp only [TauCeti.Probability.samplingKernel_apply]

private def evalProbaBCF {H : Type*}
    [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] (f : H →ᵇ ℝ) :
    ProbabilityMeasure H →ᵇ ℝ :=
  ⟨⟨fun ν ↦ ∫ x, f x ∂(ν : Measure H),
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction f⟩,
    2 * ‖f‖, fun ν₁ ν₂ ↦ by
      have h1 := norm_integral_le_of_norm_le_const (μ := (ν₁ : Measure H))
        (Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
      have h2 := norm_integral_le_of_norm_le_const (μ := (ν₂ : Measure H))
        (Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one, Real.norm_eq_abs] at h1 h2
      rw [Real.dist_eq]
      calc |∫ x, f x ∂(ν₁ : Measure H) - ∫ x, f x ∂(ν₂ : Measure H)|
          ≤ |∫ x, f x ∂(ν₁ : Measure H)| + |∫ x, f x ∂(ν₂ : Measure H)| := abs_sub _ _
        _ ≤ ‖f‖ + ‖f‖ := add_le_add h1 h2
        _ = 2 * ‖f‖ := (two_mul ‖f‖).symm⟩

private lemma integral_barycenter_eq {H : Type*}
    [TopologicalSpace H] [CompactSpace H] [T2Space H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (τ : ProbabilityMeasure (ProbabilityMeasure H)) (f : H →ᵇ ℝ) :
    ∫ ν, (∫ x, f x ∂(ν : Measure H)) ∂(τ : Measure (ProbabilityMeasure H)) =
      ∫ x, f x ∂(TauCeti.Probability.samplingKernel H ∘ₘ (τ : Measure (ProbabilityMeasure H))) := by
  have : BorelSpace (ProbabilityMeasure H) :=
    TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  let Φf : ProbabilityMeasure H →ᵇ ℝ := evalProbaBCF f
  let b_τ : ProbabilityMeasure H :=
    ⟨TauCeti.Probability.samplingKernel H ∘ₘ (τ : Measure (ProbabilityMeasure H)), inferInstance⟩
  have hg_nonneg : ∀ x, 0 ≤ f x + ‖f‖ := fun x ↦ by
    have hle : |f x| ≤ ‖f‖ := f.norm_coe_le_norm x
    linarith [neg_abs_le (f x)]
  have hg_meas : Measurable (fun x ↦ f x + ‖f‖) :=
    f.continuous.measurable.add continuous_const.measurable
  have h_lint : ∫⁻ x, ENNReal.ofReal (f x + ‖f‖) ∂(b_τ : Measure H) =
      ∫⁻ ν, ∫⁻ x, ENNReal.ofReal (f x + ‖f‖) ∂(ν : Measure H)
        ∂(τ : Measure (ProbabilityMeasure H)) := by
    change ∫⁻ x, ENNReal.ofReal (f x + ‖f‖)
      ∂(TauCeti.Probability.samplingKernel H ∘ₘ (τ : Measure (ProbabilityMeasure H))) = _
    rw [Measure.lintegral_bind (TauCeti.Probability.samplingKernel H).aemeasurable
      hg_meas.ennreal_ofReal.aemeasurable]
    simp only [TauCeti.Probability.samplingKernel_apply]
  have h_each : ∀ ν : ProbabilityMeasure H,
      (∫⁻ x, ENNReal.ofReal (f x + ‖f‖) ∂(ν : Measure H)).toReal = Φf ν + ‖f‖ := by
    intro ν
    rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nonneg) hg_meas.aestronglyMeasurable]
    change ∫ x, (f x + ‖f‖) ∂(ν : Measure H) = (∫ x, f x ∂(ν : Measure H)) + ‖f‖
    rw [integral_add (f.integrable _) (integrable_const _), integral_const]
    simp [Measure.real]
  have h_fin : Filter.Eventually
      (fun ν : ProbabilityMeasure H ↦ (∫⁻ x, ENNReal.ofReal (f x + ‖f‖) ∂(ν : Measure H)) ≠ ⊤)
      (ae (τ : Measure (ProbabilityMeasure H))) := by
    refine ae_of_all _ fun ν ↦ ?_
    have hle : ∫⁻ x, ENNReal.ofReal (f x + ‖f‖) ∂(ν : Measure H) ≤
        ∫⁻ _, ENNReal.ofReal (2 * ‖f‖) ∂(ν : Measure H) :=
      lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (by
        have hle' : |f x| ≤ ‖f‖ := f.norm_coe_le_norm x
        linarith [le_abs_self (f x)])
    exact (hle.trans_lt ((lintegral_const _).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (ν : Measure H) Set.univ)))).ne
  have h_int_Φ : Integrable (fun ν ↦ Φf ν + ‖f‖)
      (τ : Measure (ProbabilityMeasure H)) :=
    (Φf.integrable _).add (integrable_const _)
  have h_big : ∫ ν, (Φf ν + ‖f‖) ∂(τ : Measure (ProbabilityMeasure H)) =
      (∫⁻ ν, ∫⁻ x, ENNReal.ofReal (f x + ‖f‖) ∂(ν : Measure H)
        ∂(τ : Measure (ProbabilityMeasure H))).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ν ↦ by rw [← h_each ν]; exact ENNReal.toReal_nonneg)
      h_int_Φ.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [h_fin] with ν hfin
    rw [← h_each ν, ENNReal.ofReal_toReal hfin]
  have h_bary_int : ∫ x, (f x + ‖f‖) ∂(b_τ : Measure H) =
      ∫ x, f x ∂(b_τ : Measure H) + ‖f‖ := by
    rw [integral_add (f.integrable _) (integrable_const _), integral_const]
    simp [Measure.real]
  have h_tau_int : ∫ ν, (Φf ν + ‖f‖) ∂(τ : Measure (ProbabilityMeasure H)) =
      ∫ ν, Φf ν ∂(τ : Measure (ProbabilityMeasure H)) + ‖f‖ := by
    rw [integral_add (Φf.integrable _) (integrable_const _), integral_const]
    simp [Measure.real]
  have h_rb := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nonneg)
    hg_meas.aestronglyMeasurable (μ := (b_τ : Measure H))
  change ∫ ν, Φf ν ∂(τ : Measure (ProbabilityMeasure H)) = ∫ x, f x ∂(b_τ : Measure H)
  linarith [h_rb, h_bary_int, h_tau_int, h_big, congrArg ENNReal.toReal h_lint]

private lemma barycenter_eq_of_tendsto {H : Type*}
    [TopologicalSpace H] [CompactSpace H] [T2Space H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {u : ℕ → ProbabilityMeasure (ProbabilityMeasure H)}
    {η : ProbabilityMeasure (ProbabilityMeasure H)}
    (htend : Tendsto u atTop (nhds η))
    (μH : ProbabilityMeasure H)
    (hbary : ∀ n : ℕ,
      TauCeti.Probability.samplingKernel H ∘ₘ (u n : Measure (ProbabilityMeasure H)) =
        (μH : Measure H)) :
    TauCeti.Probability.samplingKernel H ∘ₘ (η : Measure (ProbabilityMeasure H)) =
      (μH : Measure H) := by
  have : BorelSpace (ProbabilityMeasure H) :=
    TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  let b_η : ProbabilityMeasure H :=
    ⟨TauCeti.Probability.samplingKernel H ∘ₘ (η : Measure (ProbabilityMeasure H)), inferInstance⟩
  suffices b_η = μH from congrArg ProbabilityMeasure.toMeasure this
  have h_int_eq : ∀ f : H →ᵇ ℝ,
      ∫ x, f x ∂(b_η : Measure H) = ∫ x, f x ∂(μH : Measure H) := by
    intro f
    let Φf : ProbabilityMeasure H →ᵇ ℝ := evalProbaBCF f
    have h_lim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend Φf
    have h_lhs : ∫ ν, Φf ν ∂(η : Measure (ProbabilityMeasure H)) =
        ∫ x, f x ∂(b_η : Measure H) := integral_barycenter_eq η f
    have h_each_n : ∀ n : ℕ,
        ∫ ν, Φf ν ∂(u n : Measure (ProbabilityMeasure H)) = ∫ x, f x ∂(μH : Measure H) := by
      intro n
      have h_n := integral_barycenter_eq (u n) f
      rw [hbary n] at h_n
      exact h_n
    simp_rw [h_each_n] at h_lim
    rw [h_lhs] at h_lim
    exact tendsto_nhds_unique h_lim (tendsto_const_nhds (x := ∫ x, f x ∂(μH : Measure H)))
  have h_tend_b : Tendsto (fun _ : ℕ ↦ b_η) atTop (nhds μH) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f : H →ᵇ ℝ ↦ ?_
    simp_rw [h_int_eq f]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds h_tend_b

private lemma map_marginalize_leftInverse_fe {α β : Type*}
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

private lemma isClosed_blackwellDom_left {Θ : Type*}
    [MeasurableSpace Θ] [TopologicalSpace Θ] [PolishSpace Θ] [BorelSpace Θ]
    (γ : ProbabilityMeasure (ProbabilityMeasure Θ)) :
    IsClosed {γ' : ProbabilityMeasure (ProbabilityMeasure Θ) | BlackwellDom γ' γ} := by
  by_cases hΘ : Nonempty Θ
  · have : StandardBorelSpace Θ := standardBorel_of_polish
    have : StandardBorelSpace (ProbabilityMeasure Θ) := standardBorelSpace_probabilityMeasure Θ
    have : StandardBorelSpace (ProbabilityMeasure (ℕ → I)) :=
      standardBorelSpace_probabilityMeasure (ℕ → I)
    have : BorelSpace (ProbabilityMeasure (ℕ → I)) :=
      TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
    have : PolishSpace (ProbabilityMeasure (ℕ → I)) := by
      let _ :=
        TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure (ℕ → I))
      let _ : MetricSpace (ProbabilityMeasure (ℕ → I)) :=
        MetricSpace.ofT0PseudoMetricSpace (ProbabilityMeasure (ℕ → I))
      exact PolishSpace.mk
    obtain ⟨e, he⟩ := isEmbedding_hilbertEmbed hΘ
    have he_meas : MeasurableEmbedding e :=
      he.continuous.measurable.measurableEmbedding he.injective
    let r : (ℕ → I) → Θ := he_meas.invFun
    have hr_meas : Measurable r := he_meas.measurable_invFun
    have hre : ∀ t : Θ, r (e t) = t := he_meas.leftInverse_invFun
    refine isSeqClosed_iff_isClosed.mp fun u γ_lim hu htend ↦ ?_
    let μ₀θ : ProbabilityMeasure Θ :=
      ⟨TauCeti.Probability.samplingKernel Θ ∘ₘ (γ : Measure (ProbabilityMeasure Θ)), inferInstance⟩
    have hu_e : Tendsto (fun n ↦ marginalizeBeliefDist e (u n)) atTop
        (nhds (marginalizeBeliefDist e γ_lim)) :=
      ((isEmbedding_marginalize (isEmbedding_marginalize he)).continuous.tendsto _).comp htend
    have hdom_e : ∀ n : ℕ,
        BlackwellDom (marginalizeBeliefDist e (u n)) (marginalizeBeliefDist e γ) :=
      fun n ↦ blackwellDom_marginalizeBeliefDist he.continuous.measurable (hu n)
    have hlim_e : BlackwellDom (marginalizeBeliefDist e γ_lim) (marginalizeBeliefDist e γ) :=
      blackwellDom_closed_of_tendsto hu_e tendsto_const_nhds hdom_e
    have hbary_lim : TauCeti.Probability.samplingKernel Θ ∘ₘ
        (γ_lim : Measure (ProbabilityMeasure Θ)) = (μ₀θ : Measure Θ) := by
      have hbary_e : TauCeti.Probability.samplingKernel (ℕ → I) ∘ₘ
          (marginalizeBeliefDist e γ_lim : Measure (ProbabilityMeasure (ℕ → I))) =
          (marginalize e μ₀θ : Measure (ℕ → I)) := by
        rw [barycenter_eq_of_blackwellDom hlim_e, toMeasure_marginalizeBeliefDist,
          Measure.bind_map (measurable_marginalize he.continuous.measurable).aemeasurable
            (TauCeti.Probability.samplingKernel (ℕ → I)).aemeasurable,
          toMeasure_marginalize]
        change (fun a ↦ (TauCeti.Probability.samplingKernel (ℕ → I)) (marginalize e a)) ∘ₘ
          (γ : Measure (ProbabilityMeasure Θ)) =
          Measure.map e (TauCeti.Probability.samplingKernel Θ ∘ₘ
            (γ : Measure (ProbabilityMeasure Θ)))
        rw [Measure.map_bind (TauCeti.Probability.samplingKernel Θ).aemeasurable
          he.continuous.measurable.aemeasurable]
        refine Measure.bind_congr_right (ae_of_all _ fun ν ↦ ?_)
        dsimp only
        rw [TauCeti.Probability.samplingKernel_apply, TauCeti.Probability.samplingKernel_apply,
          toMeasure_marginalize]
      have hpull := congrArg (fun m : Measure (ℕ → I) ↦ m.map r) hbary_e
      rw [Measure.map_bind (TauCeti.Probability.samplingKernel (ℕ → I)).aemeasurable
        hr_meas.aemeasurable, toMeasure_marginalize,
        Measure.map_map hr_meas he.continuous.measurable] at hpull
      have h_id : r ∘ e = id := funext hre
      rw [h_id, Measure.map_id] at hpull
      rw [← hpull, toMeasure_marginalizeBeliefDist]
      have h_bm := Measure.bind_map (measurable_marginalize he.continuous.measurable).aemeasurable
        ((Measure.measurable_map r hr_meas).comp
          (TauCeti.Probability.samplingKernel (ℕ → I)).measurable).aemeasurable
        (m := (γ_lim : Measure (ProbabilityMeasure Θ)))
      rw [show (fun a ↦ Measure.map r ((TauCeti.Probability.samplingKernel (ℕ → I)) a)) =
          ((fun μ ↦ Measure.map r μ) ∘ ⇑(TauCeti.Probability.samplingKernel (ℕ → I))) from rfl,
        h_bm]
      refine Measure.bind_congr_right (ae_of_all _ fun ν ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [TauCeti.Probability.samplingKernel_apply, TauCeti.Probability.samplingKernel_apply,
        toMeasure_marginalize, Measure.map_map hr_meas he.continuous.measurable,
        h_id, Measure.map_id]
    have hpull_id : ∀ τ : ProbabilityMeasure (ProbabilityMeasure Θ),
        TauCeti.Probability.samplingKernel Θ ∘ₘ (τ : Measure (ProbabilityMeasure Θ)) =
          (μ₀θ : Measure Θ) →
        marginalizeBeliefDist r (marginalizeBeliefDist e τ) = τ := by
      intro τ hbτ
      apply ProbabilityMeasure.toMeasure_injective
      rw [toMeasure_marginalizeBeliefDist, toMeasure_marginalizeBeliefDist,
        Measure.map_map (measurable_marginalize hr_meas)
          (measurable_marginalize he.continuous.measurable)]
      have hcomp : marginalize r ∘ marginalize e = id := by
        funext ν
        apply ProbabilityMeasure.toMeasure_injective
        have h_id_fn : r ∘ e = id := funext hre
        rw [Function.comp_apply, toMeasure_marginalize, toMeasure_marginalize,
          Measure.map_map hr_meas he.continuous.measurable, h_id_fn, Measure.map_id, id_eq]
      rw [hcomp, Measure.map_id]
    have h_back := blackwellDom_marginalizeBeliefDist hr_meas hlim_e
    rw [hpull_id γ_lim hbary_lim, hpull_id γ rfl] at h_back
    exact h_back
  · rw [not_nonempty_iff] at hΘ
    have : IsEmpty (ProbabilityMeasure Θ) := ⟨fun ν ↦ by
      have h0 : (ν : Measure Θ) Set.univ = 0 := by
        rw [Set.univ_eq_empty_iff.mpr hΘ, measure_empty]
      exact absurd (h0.symm.trans ν.prop.measure_univ) zero_ne_one⟩
    have : IsEmpty (ProbabilityMeasure (ProbabilityMeasure Θ)) := ⟨fun τ ↦ by
      have h0 : (τ : Measure (ProbabilityMeasure Θ)) Set.univ = 0 := by
        rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty]
      exact absurd (h0.symm.trans τ.prop.measure_univ) zero_ne_one⟩
    exact Set.subsingleton_of_subsingleton.isClosed

private lemma isCompact_blackwellDom_slice {Θ : Type*}
    [MeasurableSpace Θ] [TopologicalSpace Θ] [PolishSpace Θ] [BorelSpace Θ]
    [HasOuterApproxClosed Θ] [HereditarilyLindelofSpace (ProbabilityMeasure Θ)]
    {P : Set (ProbabilityMeasure (ProbabilityMeasure Θ))}
    (hclosed : IsSeqClosedBeliefSet P)
    (γ : ProbabilityMeasure (ProbabilityMeasure Θ)) :
    IsCompact {γ' : ProbabilityMeasure (ProbabilityMeasure Θ) | γ' ∈ P ∧ BlackwellDom γ' γ} := by
  by_cases hΘ : Nonempty Θ
  · have : StandardBorelSpace Θ := standardBorel_of_polish
    have : StandardBorelSpace (ProbabilityMeasure Θ) := standardBorelSpace_probabilityMeasure Θ
    have : StandardBorelSpace (ProbabilityMeasure (ℕ → I)) :=
      standardBorelSpace_probabilityMeasure (ℕ → I)
    have : BorelSpace (ProbabilityMeasure (ℕ → I)) :=
      TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
    have : PolishSpace (ProbabilityMeasure (ℕ → I)) := by
      let _ :=
        TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure (ℕ → I))
      let _ : MetricSpace (ProbabilityMeasure (ℕ → I)) :=
        MetricSpace.ofT0PseudoMetricSpace (ProbabilityMeasure (ℕ → I))
      exact PolishSpace.mk
    obtain ⟨e, he⟩ := isEmbedding_hilbertEmbed hΘ
    have he_meas : MeasurableEmbedding e :=
      he.continuous.measurable.measurableEmbedding he.injective
    let r : (ℕ → I) → Θ := he_meas.invFun
    have hr_meas : Measurable r := he_meas.measurable_invFun
    have hre : ∀ t : Θ, r (e t) = t := he_meas.leftInverse_invFun
    let emb : ProbabilityMeasure (ProbabilityMeasure Θ) →
        ProbabilityMeasure (ProbabilityMeasure (ℕ → I)) :=
      marginalizeBeliefDist e
    have hemb : IsEmbedding emb := isEmbedding_marginalize (isEmbedding_marginalize he)
    let S_P : Set (ProbabilityMeasure (ProbabilityMeasure Θ)) :=
      {γ' | γ' ∈ P ∧ BlackwellDom γ' γ}
    rw [hemb.isCompact_iff]
    refine (isSeqClosed_iff_isClosed.mp ?_).isCompact
    rintro u η hu htend
    choose γ_seq hγ_mem hu_eq using hu
    let μ₀θ : ProbabilityMeasure Θ :=
      ⟨TauCeti.Probability.samplingKernel Θ ∘ₘ (γ : Measure (ProbabilityMeasure Θ)), inferInstance⟩
    let μH : ProbabilityMeasure (ℕ → I) := marginalize e μ₀θ
    have hbary_u : ∀ n : ℕ,
        TauCeti.Probability.samplingKernel (ℕ → I) ∘ₘ
          (u n : Measure (ProbabilityMeasure (ℕ → I))) = (μH : Measure (ℕ → I)) := by
      intro n
      rw [← hu_eq n]
      dsimp only [emb, μH]
      rw [toMeasure_marginalizeBeliefDist,
        Measure.bind_map (measurable_marginalize he.continuous.measurable).aemeasurable
          (TauCeti.Probability.samplingKernel (ℕ → I)).aemeasurable,
        toMeasure_marginalize]
      change (fun a ↦ (TauCeti.Probability.samplingKernel (ℕ → I)) (marginalize e a)) ∘ₘ
        (γ_seq n : Measure (ProbabilityMeasure Θ)) =
        Measure.map e (TauCeti.Probability.samplingKernel Θ ∘ₘ
          (γ : Measure (ProbabilityMeasure Θ)))
      rw [← barycenter_eq_of_blackwellDom (hγ_mem n).2,
        Measure.map_bind (TauCeti.Probability.samplingKernel Θ).aemeasurable
          he.continuous.measurable.aemeasurable]
      refine Measure.bind_congr_right (ae_of_all _ fun ν ↦ ?_)
      dsimp only
      rw [TauCeti.Probability.samplingKernel_apply, TauCeti.Probability.samplingKernel_apply,
        toMeasure_marginalize]
    have hbary_η := barycenter_eq_of_tendsto htend μH hbary_u
    let γ_lim : ProbabilityMeasure (ProbabilityMeasure Θ) := marginalizeBeliefDist r η
    have hemb_lim : emb γ_lim = η :=
      map_marginalize_leftInverse_fe he_meas hr_meas hre hbary_η
    have htend_γ : Tendsto γ_seq atTop (nhds γ_lim) := by
      refine tendsto_of_tendsto_marginalize_of_isEmbedding (isEmbedding_marginalize he) ?_
      change Tendsto (fun n ↦ emb (γ_seq n)) atTop (nhds (emb γ_lim))
      simp_rw [hu_eq, hemb_lim]
      exact htend
    have hγ_lim_P : γ_lim ∈ P := hclosed (fun n ↦ (hγ_mem n).1) htend_γ
    have hγ_lim_dom : BlackwellDom γ_lim γ :=
      (isClosed_blackwellDom_left γ).mem_of_tendsto htend_γ
        (Eventually.of_forall fun n ↦ (hγ_mem n).2)
    exact ⟨γ_lim, ⟨hγ_lim_P, hγ_lim_dom⟩, hemb_lim⟩
  · rw [not_nonempty_iff] at hΘ
    have : IsEmpty (ProbabilityMeasure Θ) := ⟨fun ν ↦ by
      have h0 : (ν : Measure Θ) Set.univ = 0 := by
        rw [Set.univ_eq_empty_iff.mpr hΘ, measure_empty]
      exact absurd (h0.symm.trans ν.prop.measure_univ) zero_ne_one⟩
    have : IsEmpty (ProbabilityMeasure (ProbabilityMeasure Θ)) := ⟨fun τ ↦ by
      have h0 : (τ : Measure (ProbabilityMeasure Θ)) Set.univ = 0 := by
        rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty]
      exact absurd (h0.symm.trans τ.prop.measure_univ) zero_ne_one⟩
    exact Set.subsingleton_of_subsingleton.isCompact

/-- Under Assumption 2 (`IsSeqClosedBeliefSet P`) on a Polish Borel space `Θ`, every element
`γ ∈ P` is Blackwell-dominated by at least one element `γbar ∈ frontier P` (`pcs.tex`, lines
192–198). -/
theorem exists_frontier_dom_of_isSeqClosedBeliefSet {Θ : Type*}
    [MeasurableSpace Θ] [TopologicalSpace Θ] [PolishSpace Θ] [BorelSpace Θ]
    [HasOuterApproxClosed Θ] [HereditarilyLindelofSpace (ProbabilityMeasure Θ)]
    {P : Set (ProbabilityMeasure (ProbabilityMeasure Θ))}
    (hclosed : IsSeqClosedBeliefSet P)
    {γ : ProbabilityMeasure (ProbabilityMeasure Θ)} (hγ : γ ∈ P) :
    ∃ γbar ∈ frontier P, BlackwellDom γbar γ := by
  classical
  let _ : Preorder (ProbabilityMeasure (ProbabilityMeasure Θ)) :=
    { le := fun a b ↦ BlackwellDom b a
      lt := fun a b ↦ BlackwellDom b a ∧ ¬ BlackwellDom a b
      le_refl := BlackwellDom.refl
      le_trans := fun {a b c} (h1 : BlackwellDom b a) (h2 : BlackwellDom c b) ↦ h1.trans h2
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl }
  let S_P : Set (ProbabilityMeasure (ProbabilityMeasure Θ)) :=
    {γ' | γ' ∈ P ∧ BlackwellDom γ' γ}
  have hS_comp : IsCompact S_P := isCompact_blackwellDom_slice hclosed γ
  obtain ⟨γbar, hγbar_mem, hγbar_max⟩ :=
    zorn_le₀ S_P (fun C hC_sub hC_chain ↦ by
      rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
      · exact ⟨γ, ⟨hγ, BlackwellDom.refl γ⟩, fun _ h ↦ h.elim⟩
      · let F : C → Set (ProbabilityMeasure (ProbabilityMeasure Θ)) :=
          fun c ↦ S_P ∩ {γ' | BlackwellDom γ' c.1}
        have hF_closed : ∀ c : C, IsClosed (F c) := fun c ↦
          hS_comp.isClosed.inter (isClosed_blackwellDom_left c.1)
        have h_ex_top : ∀ s : Finset C, ∃ u : C, (s.Nonempty → u ∈ s) ∧
            ∀ c ∈ s, BlackwellDom u.1 c.1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => exact ⟨⟨c₀, hc₀⟩, fun h ↦ by simp at h, fun _ h ↦ by simp at h⟩
          | insert a w ha ih =>
            rcases ih with ⟨u, hu_mem, hu_dom⟩
            rcases w.eq_empty_or_nonempty with rfl | hw_ne
            · refine ⟨a, fun _ ↦ Finset.mem_insert_self a ∅, fun c hc ↦ ?_⟩
              simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hc
              rw [hc]
              exact BlackwellDom.refl _
            · have huw := hu_mem hw_ne
              by_cases h_au : a = u
              · refine ⟨u, fun _ ↦ Finset.mem_insert_of_mem huw, fun c hc ↦ ?_⟩
                rcases Finset.mem_insert.mp hc with rfl | hcw
                · rw [h_au]; exact BlackwellDom.refl _
                · exact hu_dom c hcw
              · have h_val_ne : a.1 ≠ u.1 := fun h ↦ h_au (Subtype.ext h)
                rcases hC_chain a.2 u.2 h_val_ne with h_u_dom_a | h_a_dom_u
                · refine ⟨u, fun _ ↦ Finset.mem_insert_of_mem huw, fun c hc ↦ ?_⟩
                  rcases Finset.mem_insert.mp hc with rfl | hcw
                  · exact h_u_dom_a
                  · exact hu_dom c hcw
                · refine ⟨a, fun _ ↦ Finset.mem_insert_self a w, fun c hc ↦ ?_⟩
                  rcases Finset.mem_insert.mp hc with rfl | hcw
                  · exact BlackwellDom.refl _
                  · exact BlackwellDom.trans (hu_dom c hcw) h_a_dom_u
        rcases hS_comp.inter_iInter_nonempty F hF_closed (fun t ↦ by
          rcases h_ex_top (insert (⟨c₀, hc₀⟩ : C) t) with ⟨v, _, hv_dom⟩
          refine ⟨v.1, hC_sub v.2, Set.mem_iInter.mpr fun c ↦ Set.mem_iInter.mpr fun hc ↦ ?_⟩
          exact ⟨hC_sub v.2, hv_dom c (Finset.mem_insert_of_mem hc)⟩) with ⟨u, huS, hu_all⟩
        simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, F] at hu_all
        exact ⟨u, huS, fun c hc ↦ (hu_all ⟨c, hc⟩).2⟩)
  refine ⟨γbar, ⟨hγbar_mem.1, ?_⟩, hγbar_mem.2⟩
  rintro ⟨γ', hγ'P, hdom_bar, hnot_back⟩
  have hγ'_S : γ' ∈ S_P := ⟨hγ'P, BlackwellDom.trans hγbar_mem.2 hdom_bar⟩
  exact hnot_back (hγbar_max hγ'_S hdom_bar)

/-- **Lemma 1 (`\label{lemma:blackwell-frontier-P}`, `pcs.tex`, lines 249–251)**: under
Assumptions 1 and 2 (`IsBlackwellLowerSet P` and `IsSeqClosedBeliefSet P`) on a Polish Borel
privacy space `Θ`, a signal `π : Signal Ω (ProbabilityMeasure Ω)` is `P`-privacy-constrained if
and only if it is Blackwell-dominated by some signal `π'` whose privacy belief distribution
`⟨π'⟩^θ` lies in `frontier P`. -/
theorem isPrivacyConstrained_iff_exists_frontier_dom {Ω Θ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Θ] [TopologicalSpace Θ] [PolishSpace Θ] [BorelSpace Θ]
    [HasOuterApproxClosed Θ] [HereditarilyLindelofSpace (ProbabilityMeasure Θ)]
    {μ₀ : ProbabilityMeasure Ω} {θ : Ω → Θ} (hθ : Measurable θ)
    {P : Set (ProbabilityMeasure (ProbabilityMeasure Θ))}
    (hlower : IsBlackwellLowerSet P)
    (hclosed : IsSeqClosedBeliefSet P)
    (π : Signal Ω (ProbabilityMeasure Ω)) :
    IsPrivacyConstrained μ₀ θ P π ↔
      ∃ π' : Signal Ω (ProbabilityMeasure Ω),
        π'.privacyBeliefDist θ μ₀ ∈ frontier P ∧
        SignalBlackwellDom μ₀ π' π := by
  have : StandardBorelSpace Θ := standardBorel_of_polish
  have : Nonempty Θ := Nonempty.map θ inferInstance
  let _ : StandardBorelSpace (ProbabilityMeasure Ω) :=
    standardBorelSpace_probabilityMeasure Ω
  have : Nonempty (ProbabilityMeasure Ω) := ⟨diracProba (Classical.arbitrary Ω)⟩
  constructor
  · intro hπ
    obtain ⟨γbar, hγbar_mem, hγbar_dom⟩ :=
      exists_frontier_dom_of_isSeqClosedBeliefSet hclosed hπ
    obtain ⟨τ', hτ'_dom, hτ'_marg⟩ :=
      exists_blackwellDom_marginalize_eq hθ (π.beliefDist μ₀) hγbar_dom
    have hτ'_plaus : IsBayesianPlausible μ₀ τ' :=
      hτ'_dom.isBayesianPlausible (π.isBayesianPlausible_beliefDist μ₀)
    obtain ⟨π', hπ'_bel⟩ := exists_signal_beliefDist_eq hτ'_plaus
    refine ⟨π', ?_, ?_⟩
    · rw [Signal.privacyBeliefDist_def, hπ'_bel, hτ'_marg]
      exact hγbar_mem
    · rw [signalBlackwellDom_def, hπ'_bel]
      exact hτ'_dom
  · rintro ⟨π', hπ'_front, hdom⟩
    exact hlower hπ'_front.1 (blackwellDom_marginalizeBeliefDist hθ hdom)

end FrontierExistence

end Papers.arxiv_2511_21196
