module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander C. Hille, Rainey Lyons, Adrian
   Muntean, "Invariance properties of the solution operator for measure-valued semilinear
   transport equations", arXiv:2501.18026, https://arxiv.org/abs/2501.18026. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18026.MeasureJordan
public import Papers.arxiv_2501_18026.TVBallCompleteness
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Measure-Valued Bochner Integral and Total-Variation Bound for `arXiv:2501.18026v1`

Formalizes Proposition 2.2 (`prop:measure Bochner integral and TV-norm`) from Section 2.1 of Hille,
Lyons, and Muntean (`arXiv:2501.18026v1`), together with `measurable_tvNorm`,
`measureBochnerIntegral` in `FortetMourierMeasure S`, and its measurability, integrability,
linearity, bounded-Lipschitz duality, continuous-linear-operator commutation, monotonicity, and
set-restriction API, under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_18026

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

section MeasurabilityAndIntegrability

private lemma secondCountable_fortetMourierMeasure (S : Type*) [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] : SecondCountableTopology (FortetMourierMeasure S) :=
  let _ := separableSpace_fortetMourierMeasure S
  UniformSpace.secondCountable_of_separable (FortetMourierMeasure S)

/-- The total-variation norm `μ ↦ μ.tvNorm` is Borel measurable on `FortetMourierMeasure S`. -/
theorem measurable_tvNorm (S : Type*) [MetricSpace S] [MeasurableSpace S] [BorelSpace S] :
    Measurable (FortetMourierMeasure.tvNorm (X := S)) :=
  FortetMourierMeasure.lowerSemicontinuous_tvNorm.measurable

/-- If `f` is `ν`-a.e. strongly measurable, so is `toCompletionₗᵢ ∘ f`. -/
theorem aestronglyMeasurable_toCompletion_of_aestronglyMeasurable {S S' : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S'] {ν : Measure S'}
    {f : S' → FortetMourierMeasure S} (hf : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν :=
  FortetMourierMeasure.toCompletionₗᵢ.continuous.comp_aestronglyMeasurable hf

/-- If `f` is strongly measurable, so is `toCompletionₗᵢ ∘ f`. -/
theorem stronglyMeasurable_toCompletion_of_stronglyMeasurable {S S' : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    {f : S' → FortetMourierMeasure S} (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) :=
  FortetMourierMeasure.toCompletionₗᵢ.continuous.comp_stronglyMeasurable hf

/-- If `toCompletionₗᵢ ∘ f` is strongly measurable, then `f` is Borel measurable. -/
theorem measurable_of_stronglyMeasurable_toCompletion {S S' : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S'] {f : S' → FortetMourierMeasure S}
    (hf : StronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s'))) :
    Measurable f := by
  let _ : MeasurableSpace (FortetMourierCompletion S) := borel (FortetMourierCompletion S)
  have _ : BorelSpace (FortetMourierCompletion S) := ⟨rfl⟩
  refine measurable_of_isOpen fun U hU ↦ ?_
  obtain ⟨V, hVo, hVU⟩ :=
    FortetMourierMeasure.toCompletionₗᵢ.isometry.isEmbedding.isInducing.isOpen_iff.mp hU
  rw [← hVU, preimage_preimage]
  exact hf.measurable hVo.measurableSet

/-- If `toCompletionₗᵢ ∘ f` is strongly measurable on a Polish space `S`, `f` is strongly
measurable. -/
theorem stronglyMeasurable_of_stronglyMeasurable_toCompletion {S S' : Type*} [MetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    {f : S' → FortetMourierMeasure S}
    (hf : StronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s'))) :
    StronglyMeasurable f :=
  let _ := secondCountable_fortetMourierMeasure S
  (measurable_of_stronglyMeasurable_toCompletion hf).stronglyMeasurable

/-- If `toCompletionₗᵢ ∘ f` is `ν`-a.e. strongly measurable on a Polish space `S`, then `f` agrees
`ν`-a.e. with a strongly measurable Borel-measurable map `f₀`. -/
theorem exists_stronglyMeasurable_ae_eq_of_aestronglyMeasurable_toCompletion {S S' : Type*}
    [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') {f : S' → FortetMourierMeasure S}
    (hf : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν) :
    ∃ f₀ : S' → FortetMourierMeasure S,
      StronglyMeasurable f₀ ∧ Measurable f₀ ∧ f =ᵐ[ν] f₀ := by
  classical
  have := secondCountable_fortetMourierMeasure S
  let g : S' → FortetMourierCompletion S := hf.mk _
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hf.ae_eq_mk)
  let f₀ : S' → FortetMourierMeasure S := fun s' ↦ if s' ∈ N then 0 else f s'
  have hf₀_meas : Measurable f₀ := by
    let _ : MeasurableSpace (FortetMourierCompletion S) := borel (FortetMourierCompletion S)
    have _ : BorelSpace (FortetMourierCompletion S) := ⟨rfl⟩
    refine measurable_of_isOpen fun U hU ↦ ?_
    obtain ⟨V, hVo, hVU⟩ :=
      FortetMourierMeasure.toCompletionₗᵢ.isometry.isEmbedding.isInducing.isOpen_iff.mp hU
    have hpre : f₀ ⁻¹' U =
        (g ⁻¹' V ∩ Nᶜ) ∪ (if (0 : FortetMourierMeasure S) ∈ U then N else ∅) := by
      ext s'; by_cases hs : s' ∈ N
      · by_cases h0 : (0 : FortetMourierMeasure S) ∈ U <;> simp [f₀, hs, h0]
      · have hgf : g s' = FortetMourierMeasure.toCompletionₗᵢ (f s') :=
          by_contra fun hne ↦ hs (hN_sub (Ne.symm hne))
        simp [f₀, hs, ← hVU, hgf]
    rw [hpre]
    refine ((hf.stronglyMeasurable_mk.measurable hVo.measurableSet).inter hN_meas.compl).union ?_
    split_ifs <;> [exact hN_meas; exact MeasurableSet.empty]
  refine ⟨f₀, hf₀_meas.stronglyMeasurable, hf₀_meas, ?_⟩
  rw [EventuallyEq, ae_iff]
  exact measure_mono_null (fun s' hs ↦ by_contra fun hsN ↦ hs (by simp [f₀, hsN])) hN_zero

/-- If `toCompletionₗᵢ ∘ f` is `ν`-a.e. strongly measurable, then `f` is `ν`-a.e. measurable. -/
theorem aemeasurable_of_aestronglyMeasurable_toCompletion {S S' : Type*}
    [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    {ν : Measure S'} {f : S' → FortetMourierMeasure S}
    (hf : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν) :
    AEMeasurable f ν :=
  let ⟨f₀, _, hf₀_m, hf_ae⟩ := exists_stronglyMeasurable_ae_eq_of_aestronglyMeasurable_toCompletion
    ν hf; ⟨f₀, hf₀_m, hf_ae⟩

/-- If `toCompletionₗᵢ ∘ f` is `ν`-a.e. strongly measurable, `f` is `ν`-a.e. strongly
measurable. -/
theorem aestronglyMeasurable_of_aestronglyMeasurable_toCompletion {S S' : Type*}
    [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    {ν : Measure S'} {f : S' → FortetMourierMeasure S}
    (hf : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν) :
    AEStronglyMeasurable f ν :=
  let ⟨f₀, hf₀_sm, _, hf_ae⟩ := exists_stronglyMeasurable_ae_eq_of_aestronglyMeasurable_toCompletion
    ν hf; ⟨f₀, hf₀_sm, hf_ae⟩

/-- If `f` is Borel measurable, then `s' ↦ (f s').tvNorm` is Borel measurable. -/
theorem measurable_tvNorm_comp_of_measurable {S S' : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [MeasurableSpace S'] {f : S' → FortetMourierMeasure S} (hf : Measurable f) :
    Measurable (fun s' ↦ (f s').tvNorm) := (measurable_tvNorm S).comp hf

/-- If `f` is strongly measurable, then `s' ↦ (f s').tvNorm` is Borel measurable. -/
theorem measurable_tvNorm_comp {S S' : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace S'] {f : S' → FortetMourierMeasure S} (hf : StronglyMeasurable f) :
    Measurable (fun s' ↦ (f s').tvNorm) := (measurable_tvNorm S).comp hf.measurable

/-- If `toCompletionₗᵢ ∘ f` is strongly measurable, `s' ↦ (f s').tvNorm` is Borel measurable. -/
theorem measurable_tvNorm_comp_of_stronglyMeasurable_toCompletion {S S' : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S'] {f : S' → FortetMourierMeasure S}
    (hf : StronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s'))) :
    Measurable (fun s' ↦ (f s').tvNorm) :=
  measurable_tvNorm_comp_of_measurable (measurable_of_stronglyMeasurable_toCompletion hf)

/-- If `toCompletionₗᵢ ∘ f` is `ν`-a.e. strongly measurable, `s' ↦ (f s').tvNorm` is
`ν`-a.e. Borel measurable. -/
theorem aemeasurable_tvNorm_of_aestronglyMeasurable_toCompletion {S S' : Type*}
    [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    {ν : Measure S'} {f : S' → FortetMourierMeasure S}
    (hf : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν) :
    AEMeasurable (fun s' ↦ (f s').tvNorm) ν :=
  (measurable_tvNorm S).comp_aemeasurable (aemeasurable_of_aestronglyMeasurable_toCompletion hf)

/-- If `toCompletionₗᵢ ∘ f` is `ν`-a.e. strongly measurable, `s' ↦ (f s').tvNorm` is
`ν`-a.e. strongly measurable. -/
theorem aestronglyMeasurable_tvNorm_of_aestronglyMeasurable_toCompletion {S S' : Type*}
    [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    {ν : Measure S'} {f : S' → FortetMourierMeasure S}
    (hf : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν) :
    AEStronglyMeasurable (fun s' ↦ (f s').tvNorm) ν :=
  (aemeasurable_tvNorm_of_aestronglyMeasurable_toCompletion hf).aestronglyMeasurable

/-- Bochner integrability of `toCompletionₗᵢ ∘ f` follows from `ν`-a.e. strong measurability and
`ν`-integrability of `s' ↦ (f s').tvNorm`. -/
theorem integrable_toCompletion_of_integrable_tvNorm {S S' : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S'] (ν : Measure S')
    {f : S' → FortetMourierMeasure S}
    (hf_meas : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν)
    (hf_int : Integrable (fun s' ↦ (f s').tvNorm) ν) :
    Integrable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν :=
  hf_int.mono hf_meas (Eventually.of_forall fun s' ↦ by
    rw [FortetMourierMeasure.toCompletionₗᵢ.norm_map, Real.norm_eq_abs,
      abs_of_nonneg (f s').tvNorm_nonneg]
    exact FortetMourierMeasure.norm_le_tvNorm (f s'))

/-- If `f` is `ν`-a.e. strongly measurable and `s' ↦ (f s').tvNorm` is `ν`-integrable, then
`toCompletionₗᵢ ∘ f` is Bochner integrable. -/
theorem integrable_toCompletion_of_aestronglyMeasurable {S S' : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S'] (ν : Measure S')
    {f : S' → FortetMourierMeasure S} (hf_meas : AEStronglyMeasurable f ν)
    (hf_int : Integrable (fun s' ↦ (f s').tvNorm) ν) :
    Integrable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν :=
  integrable_toCompletion_of_integrable_tvNorm ν
    (aestronglyMeasurable_toCompletion_of_aestronglyMeasurable hf_meas) hf_int

/-- If `toCompletionₗᵢ ∘ f` is `ν`-a.e. strongly measurable and `s' ↦ (f s').tvNorm` is
`ν`-integrable, then `s' ↦ ‖f s'‖` is `ν`-integrable. -/
theorem integrable_norm_of_integrable_tvNorm {S S' : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [MeasurableSpace S'] (ν : Measure S') {f : S' → FortetMourierMeasure S}
    (hf_meas : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν)
    (hf_int : Integrable (fun s' ↦ (f s').tvNorm) ν) : Integrable (fun s' ↦ ‖f s'‖) ν := by
  simpa only [FortetMourierMeasure.toCompletionₗᵢ.norm_map] using
    (integrable_toCompletion_of_integrable_tvNorm ν hf_meas hf_int).norm

/-- A map `g : ℝ → FortetMourierMeasure S` that is `ContinuousOn` `[a, b]` is
`(volume.restrict (Ioc a b))`-a.e. strongly measurable in `FortetMourierCompletion S`. -/
theorem aestronglyMeasurable_toCompletion_of_continuousOn_Icc {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] {a b : ℝ} {g : ℝ → FortetMourierMeasure S}
    (hg : ContinuousOn g (Set.Icc a b)) :
    AEStronglyMeasurable (fun s ↦ FortetMourierMeasure.toCompletionₗᵢ (g s))
      (volume.restrict (Set.Ioc a b)) :=
  ((FortetMourierMeasure.toCompletionₗᵢ.continuous.comp_continuousOn hg).mono
    Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc

/-- A map `g : ℝ → FortetMourierMeasure S` that is `ContinuousOn` `[a, b]` with bounded total
variation on `Ioc a b` has `(volume.restrict (Ioc a b))`-integrable total-variation norm. -/
theorem integrable_tvNorm_of_continuousOn_Icc_bdd {S : Type*} [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {a b M : ℝ} {g : ℝ → FortetMourierMeasure S}
    (hg : ContinuousOn g (Set.Icc a b)) (hM : ∀ s ∈ Set.Ioc a b, (g s).tvNorm ≤ M) :
    Integrable (fun s ↦ (g s).tvNorm) (volume.restrict (Set.Ioc a b)) := by
  refine Integrable.of_bound (aestronglyMeasurable_tvNorm_of_aestronglyMeasurable_toCompletion
    (aestronglyMeasurable_toCompletion_of_continuousOn_Icc hg)) (max M 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (g s).tvNorm_nonneg]
  exact (hM s hs).trans (le_max_left M 0)

end MeasurabilityAndIntegrability

section Proposition2_2

private lemma tvNorm_finset_sum_le {S ι : Type*} [MeasurableSpace S]
    (s : Finset ι) (μ : ι → FortetMourierMeasure S) :
    (∑ i ∈ s, μ i).tvNorm ≤ ∑ i ∈ s, (μ i).tvNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (FortetMourierMeasure.tvNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma exists_mem_le_setIntegral_div {S' : Type*} [MeasurableSpace S'] {ν : Measure S'}
    {B : Set S'} (hB_meas : MeasurableSet B) (hB_pos : 0 < ν B) (hB_top : ν B < ∞)
    {g : S' → ℝ} (hg_int : IntegrableOn g B ν) :
    ∃ x ∈ B, g x * ν.real B ≤ ∫ s' in B, g s' ∂ν := by
  have hB_real : 0 < ν.real B := ENNReal.toReal_pos hB_pos.ne' hB_top.ne
  by_contra hcontra; push Not at hcontra
  let c : ℝ := (∫ s' in B, g s' ∂ν) / ν.real B
  have hc_lt : ∀ x ∈ B, c < g x := fun x hx ↦ (div_lt_iff₀ hB_real).mpr (hcontra x hx)
  have : IsFiniteMeasure (ν.restrict B) := ⟨by simpa using hB_top⟩
  have hpos : 0 < ∫ x in B, (g x - c) ∂ν :=
    (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hB_meas fun x hx ↦ (sub_pos.mpr (hc_lt x hx)).le)
      (hg_int.sub integrableOn_const)).mpr
      (hB_pos.trans_le (measure_mono fun x hx ↦ ⟨(sub_pos.mpr (hc_lt x hx)).ne', hx⟩))
  have hzero : ∫ x in B, (g x - c) ∂ν = 0 := by
    rw [integral_sub hg_int integrableOn_const, setIntegral_const, smul_eq_mul]
    simp only [c, mul_comm (ν.real B), div_mul_cancel₀ _ hB_real.ne', sub_self]
  linarith

private lemma tendsto_setIntegral_tvNorm_zero {S S' : Type*} [MeasurableSpace S]
    [MeasurableSpace S'] {ν : Measure S'} {f₀ : S' → FortetMourierMeasure S}
    (htv_m : Measurable (fun s' ↦ (f₀ s').tvNorm))
    (hf₀_int : Integrable (fun s' ↦ (f₀ s').tvNorm) ν) {R : ℕ → Set S'}
    (hR_meas : ∀ m, MeasurableSet (R m)) (hR_ev : ∀ s', ∀ᶠ m in atTop, s' ∉ R m) :
    Tendsto (fun m ↦ ∫ s' in R m, (f₀ s').tvNorm ∂ν) atTop (𝓝 0) := by
  classical
  simp_rw [← integral_indicator (hR_meas _)]
  rw [← integral_zero (μ := ν) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun s' ↦ (f₀ s').tvNorm)
    (fun m ↦ (htv_m.indicator (hR_meas m)).aestronglyMeasurable) hf₀_int
    (fun m ↦ Eventually.of_forall fun s' ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun t _ ↦ (f₀ t).tvNorm_nonneg) _),
        Set.indicator_apply]
      split_ifs <;> simp [(f₀ s').tvNorm_nonneg])
    (Eventually.of_forall fun s' ↦ tendsto_const_nhds.congr'
      ((hR_ev s').mono fun m hm ↦ (indicator_of_notMem hm _).symm))

private lemma exists_approx_of_stronglyMeasurable {S S' : Type*} [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S'] (ν : Measure S') [SigmaFinite ν]
    {f₀ : S' → FortetMourierMeasure S} (hf₀_sm : StronglyMeasurable f₀)
    (hf₀_int : Integrable (fun s' ↦ (f₀ s').tvNorm) ν) (n : ℕ) :
    ∃ μ : FortetMourierMeasure S, μ.tvNorm ≤ ∫ s', (f₀ s').tvNorm ∂ν ∧
      ‖FortetMourierMeasure.toCompletionₗᵢ μ -
        ∫ s', FortetMourierMeasure.toCompletionₗᵢ (f₀ s') ∂ν‖ ≤ 2 / ((n : ℝ) + 1) := by
  classical
  have hf₀_m : Measurable f₀ := hf₀_sm.measurable
  have htv_m : Measurable (fun s' ↦ (f₀ s').tvNorm) := measurable_tvNorm_comp hf₀_sm
  have hf₀_int_compl := integrable_toCompletion_of_aestronglyMeasurable ν
    hf₀_sm.aestronglyMeasurable hf₀_int
  let E : ℕ → Set S' := fun m ↦ spanningSets ν m ∩ {s' | (f₀ s').tvNorm ≤ (m : ℝ) + 1}
  have hE_meas (m : ℕ) : MeasurableSet (E m) :=
    (measurableSet_spanningSets ν m).inter (htv_m measurableSet_Iic)
  have hE_fin (m : ℕ) : ν (E m) < ∞ :=
    (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top ν m)
  have hE_mono : Monotone E := fun m₁ m₂ hm ↦ inter_subset_inter (monotone_spanningSets ν hm)
    fun s' (hs' : (f₀ s').tvNorm ≤ (m₁ : ℝ) + 1) ↦
      hs'.trans (add_le_add (Nat.cast_le.mpr hm) le_rfl)
  have hE_univ : (⋃ m : ℕ, E m) = Set.univ := eq_univ_iff_forall.mpr fun s' ↦ mem_iUnion.mpr (by
    obtain ⟨m₁, hm₁⟩ := mem_iUnion.mp (iUnion_spanningSets ν ▸ mem_univ s')
    obtain ⟨m₂, hm₂⟩ := exists_nat_ge (f₀ s').tvNorm
    exact ⟨max m₁ m₂, monotone_spanningSets ν (le_max_left _ _) hm₁,
      hm₂.trans (by exact_mod_cast (le_max_right m₁ m₂).trans (Nat.le_succ _))⟩)
  have hE_tail : Tendsto (fun m ↦ ∫ s' in (E m)ᶜ, (f₀ s').tvNorm ∂ν) atTop (𝓝 0) :=
    tendsto_setIntegral_tvNorm_zero htv_m hf₀_int (fun m ↦ (hE_meas m).compl) fun s' ↦ by
      obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp (hE_univ.symm ▸ mem_univ s')
      exact eventually_atTop.mpr ⟨m₀, fun m hm ↦ by simp [hE_mono hm hm₀]⟩
  let δn : ℝ := 1 / (2 * ((n : ℝ) + 1))
  have hδn : 0 < δn := by positivity
  obtain ⟨mn, hmn⟩ := eventually_atTop.mp (hE_tail (Iio_mem_nhds hδn))
  let En : Set S' := E mn
  have hEn_meas : MeasurableSet En := hE_meas mn
  have hEn_fin : ν En < ∞ := hE_fin mn
  have := separableSpace_fortetMourierMeasure S
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (FortetMourierMeasure S)
  let εn : ℝ := 1 / ((n : ℝ) + 1) / (2 * (ν.real En + 1))
  have hεn : 0 < εn := by positivity
  let A : ℕ → Set S' := fun j ↦ En ∩ (f₀ ⁻¹' ball (d j) εn)
  have hA_meas (j : ℕ) : MeasurableSet (A j) := hEn_meas.inter (hf₀_m isOpen_ball.measurableSet)
  let B : ℕ → Set S' := disjointed A
  have hB_meas (k : ℕ) : MeasurableSet (B k) := MeasurableSet.disjointed hA_meas k
  have hB_disj : Pairwise (Disjoint on B) := disjoint_disjointed A
  have hB_sub (k : ℕ) : B k ⊆ En := (disjointed_subset A k).trans inter_subset_left
  have hB_ball (k : ℕ) : B k ⊆ f₀ ⁻¹' ball (d k) εn :=
    (disjointed_subset A k).trans inter_subset_right
  have hB_fin (k : ℕ) : ν (B k) < ∞ := (measure_mono (hB_sub k)).trans_lt hEn_fin
  have hB_union : (⋃ k : ℕ, B k) = En := by
    rw [iUnion_disjointed]
    refine subset_antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun s' hs' ↦ ?_
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hd (f₀ s') εn hεn
    exact mem_iUnion.mpr ⟨k, hs', hk⟩
  have hR_tail : Tendsto (fun K ↦ ∫ s' in En \ ⋃ k ∈ Finset.range K, B k, (f₀ s').tvNorm ∂ν)
      atTop (𝓝 0) :=
    tendsto_setIntegral_tvNorm_zero htv_m hf₀_int
      (fun K ↦ hEn_meas.diff (Finset.measurableSet_biUnion _ fun k _ ↦ hB_meas k)) fun s' ↦ by
        by_cases hs' : s' ∈ En
        · obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp (hB_union.symm ▸ hs')
          exact eventually_atTop.mpr ⟨k₀ + 1, fun K hK h ↦
            h.2 (mem_biUnion (Finset.mem_range.mpr (Nat.lt_of_succ_le hK)) hk₀)⟩
        · exact Eventually.of_forall fun K h ↦ hs' h.1
  obtain ⟨Kn, hKn⟩ := eventually_atTop.mp (hR_tail (Iio_mem_nhds hδn))
  let Fn : Finset ℕ := (Finset.range Kn).filter fun k ↦ 0 < ν (B k)
  choose x hx_mem hx_le using fun k : {k // k ∈ Fn} ↦
    exists_mem_le_setIntegral_div (hB_meas k.1) (Finset.mem_filter.mp k.2).2 (hB_fin k.1)
      hf₀_int.integrableOn
  let μn : FortetMourierMeasure S := ∑ k ∈ Fn.attach, ν.real (B k.1) • f₀ (x k)
  have hμn_tv : μn.tvNorm ≤ ∫ s', (f₀ s').tvNorm ∂ν := calc
    μn.tvNorm ≤ ∑ k ∈ Fn.attach, (ν.real (B k.1) • f₀ (x k)).tvNorm :=
      tvNorm_finset_sum_le Fn.attach _
    _ ≤ ∑ k ∈ Fn, ∫ s' in B k, (f₀ s').tvNorm ∂ν := by
      rw [← Finset.sum_attach (s := Fn) (f := fun k ↦ ∫ s' in B k, (f₀ s').tvNorm ∂ν)]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [FortetMourierMeasure.tvNorm_smul, abs_of_nonneg measureReal_nonneg, mul_comm]
      exact hx_le k
    _ = ∫ s' in ⋃ k ∈ Fn, B k, (f₀ s').tvNorm ∂ν :=
      (integral_biUnion_finset Fn (fun k _ ↦ hB_meas k) (fun i _ j _ hij ↦ hB_disj hij)
        (fun k _ ↦ hf₀_int.integrableOn)).symm
    _ ≤ ∫ s', (f₀ s').tvNorm ∂ν :=
      setIntegral_le_integral (s := ⋃ k ∈ Fn, B k) hf₀_int
        (Eventually.of_forall fun s' ↦ (f₀ s').tvNorm_nonneg)
  let An : Set S' := ⋃ k ∈ Finset.range Kn, B k
  have hAn_meas : MeasurableSet An := Finset.measurableSet_biUnion _ fun k _ ↦ hB_meas k
  have hAn_sub : An ⊆ En := iUnion₂_subset fun k _ ↦ hB_sub k
  have hAnc_eq : Anᶜ = Enᶜ ∪ (En \ An) := by
    ext s'
    exact ⟨fun h ↦ by_cases (fun hs : s' ∈ En ↦ Or.inr ⟨hs, h⟩) Or.inl,
      fun h ↦ h.elim (fun h1 h2 ↦ h1 (hAn_sub h2)) (fun h1 ↦ h1.2)⟩
  have hAnc_tail : ∫ s' in Anᶜ, (f₀ s').tvNorm ∂ν < 1 / ((n : ℝ) + 1) := by
    rw [hAnc_eq, setIntegral_union (disjoint_compl_left.mono_right sdiff_subset)
      (hEn_meas.diff hAn_meas) hf₀_int.integrableOn hf₀_int.integrableOn]
    calc (∫ s' in Enᶜ, (f₀ s').tvNorm ∂ν) + ∫ s' in En \ An, (f₀ s').tvNorm ∂ν
        < δn + δn := add_lt_add (hmn mn le_rfl) (hKn Kn le_rfl)
      _ = 1 / ((n : ℝ) + 1) := by dsimp only [δn]; field_simp; ring
  have h_compl_err : ‖∫ s' in Anᶜ, FortetMourierMeasure.toCompletionₗᵢ (f₀ s') ∂ν‖ ≤
      1 / ((n : ℝ) + 1) := by
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
      hf₀_int_compl.integrableOn.norm hf₀_int.integrableOn hAn_meas.compl fun s' _ ↦ ?_).trans
      hAnc_tail.le)
    rw [FortetMourierMeasure.toCompletionₗᵢ.norm_map]
    exact FortetMourierMeasure.norm_le_tvNorm (f₀ s')
  have h_on_An_eq : ∫ s' in An, FortetMourierMeasure.toCompletionₗᵢ (f₀ s') ∂ν =
      ∑ k ∈ Fn.attach, ∫ s' in B k.1, FortetMourierMeasure.toCompletionₗᵢ (f₀ s') ∂ν := by
    rw [integral_biUnion_finset (Finset.range Kn) (fun k _ ↦ hB_meas k)
      (fun i _ j _ hij ↦ hB_disj hij) (fun k _ ↦ hf₀_int_compl.integrableOn),
      ← Finset.sum_filter_of_ne (p := fun k ↦ 0 < ν (B k)) fun k _ hk ↦ by_contra fun h0 ↦ hk
        (setIntegral_measure_zero _ (le_antisymm (not_lt.mp h0) bot_le)),
      ← Finset.sum_attach (s := Fn)
        (f := fun k ↦ ∫ s' in B k, FortetMourierMeasure.toCompletionₗᵢ (f₀ s') ∂ν)]
  have h_μn_eq : FortetMourierMeasure.toCompletionₗᵢ μn =
      ∑ k ∈ Fn.attach, ∫ _ in B k.1, FortetMourierMeasure.toCompletionₗᵢ (f₀ (x k)) ∂ν := by
    simp only [μn, map_sum, map_smul, setIntegral_const, measureReal_def]
  have h_An_err : ‖FortetMourierMeasure.toCompletionₗᵢ μn -
      ∫ s' in An, FortetMourierMeasure.toCompletionₗᵢ (f₀ s') ∂ν‖ ≤ 1 / ((n : ℝ) + 1) := by
    rw [h_μn_eq, h_on_An_eq, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Fn.attach, ‖(∫ _ in B k.1, FortetMourierMeasure.toCompletionₗᵢ (f₀ (x k)) ∂ν) -
            (∫ s' in B k.1, FortetMourierMeasure.toCompletionₗᵢ (f₀ s') ∂ν)‖
        ≤ ∑ k ∈ Fn.attach, ∫ s' in B k.1, ‖FortetMourierMeasure.toCompletionₗᵢ (f₀ (x k)) -
            FortetMourierMeasure.toCompletionₗᵢ (f₀ s')‖ ∂ν := Finset.sum_le_sum fun k _ ↦ by
          rw [← integral_sub (integrableOn_const (hs := (hB_fin k.1).ne))
            hf₀_int_compl.integrableOn]
          exact norm_integral_le_integral_norm _
      _ ≤ ∑ k ∈ Fn.attach, ∫ _ in B k.1, (2 * εn) ∂ν := Finset.sum_le_sum fun k _ ↦
          setIntegral_mono_on
            ((integrableOn_const (hs := (hB_fin k.1).ne)).sub hf₀_int_compl.integrableOn).norm
            (integrableOn_const (hs := (hB_fin k.1).ne)) (hB_meas k.1) fun s' hs' ↦ by
            rw [← map_sub, FortetMourierMeasure.toCompletionₗᵢ.norm_map, ← dist_eq_norm]
            linarith [dist_triangle_right (f₀ (x k)) (f₀ s') (d k.1),
              show dist (f₀ (x k)) (d k.1) < εn from hB_ball k.1 (hx_mem k),
              show dist (f₀ s') (d k.1) < εn from hB_ball k.1 hs']
      _ = (2 * εn) * ν.real (⋃ k ∈ Fn, B k) := by
          rw [Finset.sum_congr rfl fun k _ ↦ by rw [setIntegral_const, smul_eq_mul, mul_comm],
            Finset.sum_attach (s := Fn) (f := fun k ↦ (2 * εn) * ν.real (B k)),
            ← Finset.mul_sum, (measureReal_biUnion_finset (fun i _ j _ hij ↦ hB_disj hij)
              (fun k _ ↦ hB_meas k) (fun k _ ↦ (hB_fin k).ne)).symm]
      _ ≤ (2 * εn) * ν.real En := mul_le_mul_of_nonneg_left
          (measureReal_mono (iUnion₂_subset fun k _ ↦ hB_sub k) hEn_fin.ne) (by positivity)
      _ ≤ 1 / ((n : ℝ) + 1) :=
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)).trans_eq
            (by dsimp only [εn]; field_simp)
  refine ⟨μn, hμn_tv, ?_⟩
  rw [← integral_add_compl hAn_meas hf₀_int_compl, sub_add_eq_sub_sub]
  exact (norm_sub_le _ _).trans ((add_le_add h_An_err h_compl_err).trans_eq (by ring))

/-- **Proposition 2.2 (`prop:measure Bochner integral and TV-norm`)**: if `ν` is `σ`-finite and
`f : S' → FortetMourierMeasure S` is `ν`-a.e. strongly measurable in `FortetMourierCompletion S`
with `s' ↦ (f s').tvNorm` `ν`-integrable, then `∫ s', toCompletionₗᵢ (f s') ∂ν` lies in
`FortetMourierMeasure S` with `μ.tvNorm ≤ ∫ s', (f s').tvNorm ∂ν`. -/
theorem exists_measureBochnerIntegral {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] {f : S' → FortetMourierMeasure S}
    (hf_meas : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν)
    (hf_int : Integrable (fun s' ↦ (f s').tvNorm) ν) :
    ∃ μ : FortetMourierMeasure S,
      FortetMourierMeasure.toCompletionₗᵢ μ =
        ∫ s', FortetMourierMeasure.toCompletionₗᵢ (f s') ∂ν ∧
      μ.tvNorm ≤ ∫ s', (f s').tvNorm ∂ν := by
  obtain ⟨f₀, hf₀_sm, _, hf_ae⟩ :=
    exists_stronglyMeasurable_ae_eq_of_aestronglyMeasurable_toCompletion ν hf_meas
  have hf₀_int : Integrable (fun s' ↦ (f₀ s').tvNorm) ν :=
    hf_int.congr (hf_ae.fun_comp FortetMourierMeasure.tvNorm)
  have hM_eq : ∫ s', (f₀ s').tvNorm ∂ν = ∫ s', (f s').tvNorm ∂ν :=
    integral_congr_ae (hf_ae.symm.fun_comp FortetMourierMeasure.tvNorm)
  have hI_eq : ∫ s', FortetMourierMeasure.toCompletionₗᵢ (f₀ s') ∂ν =
      ∫ s', FortetMourierMeasure.toCompletionₗᵢ (f s') ∂ν :=
    integral_congr_ae (hf_ae.symm.fun_comp FortetMourierMeasure.toCompletionₗᵢ)
  choose μseq hμ_tv hμ_err using
    fun n : ℕ ↦ exists_approx_of_stronglyMeasurable ν hf₀_sm hf₀_int n
  have htend_compl : Tendsto (fun n ↦ FortetMourierMeasure.toCompletionₗᵢ (μseq n)) atTop
      (𝓝 (∫ s', FortetMourierMeasure.toCompletionₗᵢ (f₀ s') ∂ν)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 : (2 : ℝ) / ((n : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) := by gcongr
    have h2 : (2 : ℝ) / ((N : ℝ) + 1) = 2 * (1 / ((N : ℝ) + 1)) := by ring
    exact (hμ_err n).trans_lt (h1.trans_lt (by linarith))
  have hμ_cauchy : CauchySeq μseq := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    simpa only [dist_eq_norm, ← map_sub, FortetMourierMeasure.toCompletionₗᵢ.norm_map] using
      Metric.cauchySeq_iff.mp htend_compl.cauchySeq ε hε
  obtain ⟨μ, hμ_ball, htend⟩ := isComplete_tvBall S (∫ s', (f s').tvNorm ∂ν) (map μseq atTop)
    hμ_cauchy (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall fun n ↦
      (hμ_tv n).trans_eq hM_eq)))
  exact ⟨μ, hI_eq ▸ tendsto_nhds_unique
    ((FortetMourierMeasure.toCompletionₗᵢ.continuous.tendsto μ).comp htend) htend_compl, hμ_ball⟩

end Proposition2_2

section BochnerIntegralAPI

/-- Bochner integral of `f : S' → FortetMourierMeasure S` with respect to a `σ`-finite measure
`ν`, characterized by commuting with `FortetMourierMeasure.toCompletionₗᵢ` when `f` is `ν`-a.e.
strongly measurable in the completion and `s' ↦ (f s').tvNorm` is `ν`-integrable (and returning
`0` otherwise). -/
@[expose]
def measureBochnerIntegral {S S' : Type*} [MetricSpace S] [CompleteSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S'] (ν : Measure S') [SigmaFinite ν]
    (f : S' → FortetMourierMeasure S) : FortetMourierMeasure S :=
  @dite _ (AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν ∧
      Integrable (fun s' ↦ (f s').tvNorm) ν) (Classical.propDecidable _)
    (fun h ↦ (exists_measureBochnerIntegral ν h.1 h.2).choose) (fun _ ↦ 0)

theorem measureBochnerIntegral_def {S S' : Type*} [MetricSpace S] [CompleteSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S'] (ν : Measure S') [SigmaFinite ν]
    (f : S' → FortetMourierMeasure S) :
    measureBochnerIntegral ν f =
      @dite _ (AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν ∧
          Integrable (fun s' ↦ (f s').tvNorm) ν) (Classical.propDecidable _)
        (fun h ↦ (exists_measureBochnerIntegral ν h.1 h.2).choose) (fun _ ↦ 0) := rfl

/-- Outside the domain of Bochner measurability and total-variation integrability,
`measureBochnerIntegral` returns `0`. -/
theorem measureBochnerIntegral_eq_zero_of_not {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] {f : S' → FortetMourierMeasure S}
    (h : ¬ (AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν ∧
      Integrable (fun s' ↦ (f s').tvNorm) ν)) :
    measureBochnerIntegral ν f = 0 := by
  classical
  rw [measureBochnerIntegral_def]; split_ifs; rfl

/-- The embedding `FortetMourierMeasure.toCompletionₗᵢ` commutes with `measureBochnerIntegral`
under measurability and total-variation integrability. -/
@[simp]
theorem toCompletionₗᵢ_measureBochnerIntegral {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] {f : S' → FortetMourierMeasure S}
    (hf_meas : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν)
    (hf_int : Integrable (fun s' ↦ (f s').tvNorm) ν) :
    FortetMourierMeasure.toCompletionₗᵢ (measureBochnerIntegral ν f) =
      ∫ s', FortetMourierMeasure.toCompletionₗᵢ (f s') ∂ν := by
  classical
  rw [measureBochnerIntegral_def]; split_ifs with h
  · exact (exists_measureBochnerIntegral ν hf_meas hf_int).choose_spec.1
  · exact absurd ⟨hf_meas, hf_int⟩ h

/-- Version of `toCompletionₗᵢ_measureBochnerIntegral` taking `AEStronglyMeasurable f ν`. -/
theorem toCompletionₗᵢ_measureBochnerIntegral_of_aestronglyMeasurable {S S' : Type*}
    [MetricSpace S] [CompleteSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace S'] (ν : Measure S') [SigmaFinite ν] {f : S' → FortetMourierMeasure S}
    (hf_meas : AEStronglyMeasurable f ν) (hf_int : Integrable (fun s' ↦ (f s').tvNorm) ν) :
    FortetMourierMeasure.toCompletionₗᵢ (measureBochnerIntegral ν f) =
      ∫ s', FortetMourierMeasure.toCompletionₗᵢ (f s') ∂ν :=
  toCompletionₗᵢ_measureBochnerIntegral ν
    (aestronglyMeasurable_toCompletion_of_aestronglyMeasurable hf_meas) hf_int

/-- Uniqueness characterization of `measureBochnerIntegral` via `toCompletionₗᵢ`. -/
theorem eq_measureBochnerIntegral_of_toCompletionₗᵢ_eq {S S' : Type*} [MetricSpace S]
    [CompleteSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] {f : S' → FortetMourierMeasure S}
    (hf_meas : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν)
    (hf_int : Integrable (fun s' ↦ (f s').tvNorm) ν) {μ : FortetMourierMeasure S}
    (hμ : FortetMourierMeasure.toCompletionₗᵢ μ =
      ∫ s', FortetMourierMeasure.toCompletionₗᵢ (f s') ∂ν) : μ = measureBochnerIntegral ν f :=
  FortetMourierMeasure.toCompletionₗᵢ.injective
    (hμ.trans (toCompletionₗᵢ_measureBochnerIntegral ν hf_meas hf_int).symm)

/-- Total-variation norm inequality `(measureBochnerIntegral ν f).tvNorm ≤ ∫ s', (f s').tvNorm ∂ν`
(unconditional by totalization). -/
theorem tvNorm_measureBochnerIntegral_le {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] (f : S' → FortetMourierMeasure S) :
    (measureBochnerIntegral ν f).tvNorm ≤ ∫ s', (f s').tvNorm ∂ν := by
  classical
  by_cases h : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν ∧
      Integrable (fun s' ↦ (f s').tvNorm) ν
  · rw [measureBochnerIntegral_def]; split_ifs
    exact (exists_measureBochnerIntegral ν h.1 h.2).choose_spec.2
  · rw [measureBochnerIntegral_eq_zero_of_not ν h, FortetMourierMeasure.tvNorm_zero]
    exact integral_nonneg fun s' ↦ (f s').tvNorm_nonneg

/-- Fortet–Mourier norm triangle inequality for `measureBochnerIntegral` (unconditional). -/
theorem norm_measureBochnerIntegral_le {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] (f : S' → FortetMourierMeasure S) :
    ‖measureBochnerIntegral ν f‖ ≤ ∫ s', ‖f s'‖ ∂ν := by
  by_cases h : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν ∧
      Integrable (fun s' ↦ (f s').tvNorm) ν
  · rw [← FortetMourierMeasure.toCompletionₗᵢ.norm_map,
      toCompletionₗᵢ_measureBochnerIntegral ν h.1 h.2]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp_rw [FortetMourierMeasure.toCompletionₗᵢ.norm_map]
  · rw [measureBochnerIntegral_eq_zero_of_not ν h, norm_zero]
    exact integral_nonneg fun s' ↦ norm_nonneg (f s')

/-- Bundled Proposition 2.2 summary under `AEStronglyMeasurable (toCompletionₗᵢ ∘ f) ν`. -/
theorem measureBochnerIntegral_prop {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] {f : S' → FortetMourierMeasure S}
    (hf_meas : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν)
    (hf_int : Integrable (fun s' ↦ (f s').tvNorm) ν) :
    AEMeasurable (fun s' ↦ (f s').tvNorm) ν ∧
      Integrable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν ∧
      FortetMourierMeasure.toCompletionₗᵢ (measureBochnerIntegral ν f) =
        ∫ s', FortetMourierMeasure.toCompletionₗᵢ (f s') ∂ν ∧
      (measureBochnerIntegral ν f).tvNorm ≤ ∫ s', (f s').tvNorm ∂ν :=
  ⟨aemeasurable_tvNorm_of_aestronglyMeasurable_toCompletion hf_meas,
    integrable_toCompletion_of_integrable_tvNorm ν hf_meas hf_int,
    toCompletionₗᵢ_measureBochnerIntegral ν hf_meas hf_int, tvNorm_measureBochnerIntegral_le ν f⟩

/-- Bundled Proposition 2.2 summary under `StronglyMeasurable f`. -/
theorem measureBochnerIntegral_prop_of_stronglyMeasurable {S S' : Type*} [MetricSpace S]
    [CompleteSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] {f : S' → FortetMourierMeasure S}
    (hf_sm : StronglyMeasurable f) (hf_int : Integrable (fun s' ↦ (f s').tvNorm) ν) :
    Measurable (fun s' ↦ (f s').tvNorm) ∧
      Integrable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν ∧
      FortetMourierMeasure.toCompletionₗᵢ (measureBochnerIntegral ν f) =
        ∫ s', FortetMourierMeasure.toCompletionₗᵢ (f s') ∂ν ∧
      (measureBochnerIntegral ν f).tvNorm ≤ ∫ s', (f s').tvNorm ∂ν :=
  ⟨measurable_tvNorm_comp hf_sm,
    integrable_toCompletion_of_aestronglyMeasurable ν hf_sm.aestronglyMeasurable hf_int,
    toCompletionₗᵢ_measureBochnerIntegral_of_aestronglyMeasurable ν hf_sm.aestronglyMeasurable
      hf_int, tvNorm_measureBochnerIntegral_le ν f⟩

/-- Bundled Proposition 2.2 summary on `Ioc a b` for `ContinuousOn g (Icc a b)` with bounded total
variation on `Ioc a b`. -/
theorem measureBochnerIntegral_prop_of_continuousOn_Icc {S : Type*} [MetricSpace S]
    [CompleteSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a b M : ℝ}
    {g : ℝ → FortetMourierMeasure S} (hg : ContinuousOn g (Set.Icc a b))
    (hM : ∀ s ∈ Set.Ioc a b, (g s).tvNorm ≤ M) :
    Integrable (fun s ↦ FortetMourierMeasure.toCompletionₗᵢ (g s))
        (volume.restrict (Set.Ioc a b)) ∧
      FortetMourierMeasure.toCompletionₗᵢ
          (measureBochnerIntegral (volume.restrict (Set.Ioc a b)) g) =
        ∫ s in Set.Ioc a b, FortetMourierMeasure.toCompletionₗᵢ (g s) ∧
      (measureBochnerIntegral (volume.restrict (Set.Ioc a b)) g).tvNorm ≤
        ∫ s in Set.Ioc a b, (g s).tvNorm :=
  let hm := aestronglyMeasurable_toCompletion_of_continuousOn_Icc hg
  let hi := integrable_tvNorm_of_continuousOn_Icc_bdd hg hM
  ⟨integrable_toCompletion_of_integrable_tvNorm _ hm hi,
    toCompletionₗᵢ_measureBochnerIntegral _ hm hi, tvNorm_measureBochnerIntegral_le _ g⟩

/-- Almost-everywhere congruence for `measureBochnerIntegral` (unconditional). -/
theorem measureBochnerIntegral_congr_ae {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    {ν : Measure S'} [SigmaFinite ν] {f g : S' → FortetMourierMeasure S} (h : f =ᵐ[ν] g) :
    measureBochnerIntegral ν f = measureBochnerIntegral ν g := by
  have h1 : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν ↔
      AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (g s')) ν :=
    aestronglyMeasurable_congr (h.fun_comp FortetMourierMeasure.toCompletionₗᵢ)
  have h2 : Integrable (fun s' ↦ (f s').tvNorm) ν ↔ Integrable (fun s' ↦ (g s').tvNorm) ν :=
    integrable_congr (h.fun_comp FortetMourierMeasure.tvNorm)
  by_cases hf : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν ∧
      Integrable (fun s' ↦ (f s').tvNorm) ν
  · apply FortetMourierMeasure.toCompletionₗᵢ.injective
    rw [toCompletionₗᵢ_measureBochnerIntegral ν hf.1 hf.2,
      toCompletionₗᵢ_measureBochnerIntegral ν (h1.mp hf.1) (h2.mp hf.2)]
    exact integral_congr_ae (h.fun_comp FortetMourierMeasure.toCompletionₗᵢ)
  · rw [measureBochnerIntegral_eq_zero_of_not ν hf,
      measureBochnerIntegral_eq_zero_of_not ν fun ⟨a, b⟩ ↦ hf ⟨h1.mpr a, h2.mpr b⟩]

/-- Pointwise congruence for `measureBochnerIntegral`. -/
theorem measureBochnerIntegral_congr {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    {ν : Measure S'} [SigmaFinite ν] {f g : S' → FortetMourierMeasure S} (h : ∀ s', f s' = g s') :
    measureBochnerIntegral ν f = measureBochnerIntegral ν g :=
  measureBochnerIntegral_congr_ae (Eventually.of_forall h)

/-- The `measureBochnerIntegral` of the zero function is `0`. -/
@[simp]
theorem measureBochnerIntegral_zero {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] :
    measureBochnerIntegral ν (fun _ : S' ↦ (0 : FortetMourierMeasure S)) = 0 :=
  (eq_measureBochnerIntegral_of_toCompletionₗᵢ_eq ν
    (by simp only [map_zero]; exact aestronglyMeasurable_zero)
    (by simp only [FortetMourierMeasure.tvNorm_zero]; exact integrable_zero _ _ _) (by simp)).symm

/-- The `measureBochnerIntegral` with respect to the zero measure is `0`. -/
@[simp]
theorem measureBochnerIntegral_zero_measure {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (f : S' → FortetMourierMeasure S) : measureBochnerIntegral (0 : Measure S') f = 0 :=
  (eq_measureBochnerIntegral_of_toCompletionₗᵢ_eq (0 : Measure S')
    (aestronglyMeasurable_zero_measure _) integrable_zero_measure (by simp)).symm

/-- Real scalar multiplication commutes unconditionally with `measureBochnerIntegral`. -/
@[simp]
theorem measureBochnerIntegral_smul {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] (c : ℝ) (f : S' → FortetMourierMeasure S) :
    measureBochnerIntegral ν (fun s' ↦ c • f s') = c • measureBochnerIntegral ν f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h1 : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (c • f s')) ν ↔
      AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν := by
    simp_rw [map_smul]
    exact ⟨fun h ↦ (h.const_smul c⁻¹).congr (Eventually.of_forall fun _ ↦ by simp [hc]),
      fun h ↦ h.const_smul c⟩
  have h2 : Integrable (fun s' ↦ (c • f s').tvNorm) ν ↔ Integrable (fun s' ↦ (f s').tvNorm) ν := by
    simp_rw [FortetMourierMeasure.tvNorm_smul]
    exact ⟨fun h ↦ (h.const_mul |c|⁻¹).congr
      (Eventually.of_forall fun _ ↦ by simp [abs_ne_zero.mpr hc]), fun h ↦ h.const_mul |c|⟩
  by_cases hf : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν ∧
      Integrable (fun s' ↦ (f s').tvNorm) ν
  · apply FortetMourierMeasure.toCompletionₗᵢ.injective
    rw [toCompletionₗᵢ_measureBochnerIntegral ν (h1.mpr hf.1) (h2.mpr hf.2), map_smul,
      toCompletionₗᵢ_measureBochnerIntegral ν hf.1 hf.2]
    simp_rw [map_smul]; exact integral_smul c _
  · rw [measureBochnerIntegral_eq_zero_of_not ν fun ⟨a, b⟩ ↦ hf ⟨h1.mp a, h2.mp b⟩,
      measureBochnerIntegral_eq_zero_of_not ν hf, smul_zero]

/-- Negation commutes unconditionally with `measureBochnerIntegral`. -/
@[simp]
theorem measureBochnerIntegral_neg {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] (f : S' → FortetMourierMeasure S) :
    measureBochnerIntegral ν (fun s' ↦ -f s') = -measureBochnerIntegral ν f := by
  simpa only [neg_one_smul] using measureBochnerIntegral_smul ν (-1) f

/-- Additivity of `measureBochnerIntegral` for measurable, total-variation integrable maps. -/
theorem measureBochnerIntegral_add {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] {f g : S' → FortetMourierMeasure S}
    (hf_meas : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν)
    (hf_int : Integrable (fun s' ↦ (f s').tvNorm) ν)
    (hg_meas : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (g s')) ν)
    (hg_int : Integrable (fun s' ↦ (g s').tvNorm) ν) :
    measureBochnerIntegral ν (fun s' ↦ f s' + g s') =
      measureBochnerIntegral ν f + measureBochnerIntegral ν g := by
  have hfg_m :
      AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s' + g s')) ν := by
    simp_rw [map_add]; exact hf_meas.add hg_meas
  have hfg_i : Integrable (fun s' ↦ (f s' + g s').tvNorm) ν := (hf_int.add hg_int).mono'
    (aestronglyMeasurable_tvNorm_of_aestronglyMeasurable_toCompletion hfg_m)
    (Eventually.of_forall fun s' ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (f s' + g s').tvNorm_nonneg]
      exact FortetMourierMeasure.tvNorm_add_le (f s') (g s'))
  apply FortetMourierMeasure.toCompletionₗᵢ.injective
  rw [toCompletionₗᵢ_measureBochnerIntegral ν hfg_m hfg_i, map_add,
    toCompletionₗᵢ_measureBochnerIntegral ν hf_meas hf_int,
    toCompletionₗᵢ_measureBochnerIntegral ν hg_meas hg_int]
  simp_rw [map_add]
  exact integral_add (integrable_toCompletion_of_integrable_tvNorm ν hf_meas hf_int)
    (integrable_toCompletion_of_integrable_tvNorm ν hg_meas hg_int)

/-- Subtraction for `measureBochnerIntegral`. -/
theorem measureBochnerIntegral_sub {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] {f g : S' → FortetMourierMeasure S}
    (hf_meas : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν)
    (hf_int : Integrable (fun s' ↦ (f s').tvNorm) ν)
    (hg_meas : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (g s')) ν)
    (hg_int : Integrable (fun s' ↦ (g s').tvNorm) ν) :
    measureBochnerIntegral ν (fun s' ↦ f s' - g s') =
      measureBochnerIntegral ν f - measureBochnerIntegral ν g := by
  simp_rw [sub_eq_add_neg]
  rw [measureBochnerIntegral_add ν hf_meas hf_int (by simp_rw [map_neg]; exact hg_meas.neg)
    (by simpa only [FortetMourierMeasure.tvNorm_neg] using hg_int),
    measureBochnerIntegral_neg ν g]

/-- Norm bound for the difference of two `measureBochnerIntegral`s. -/
theorem norm_measureBochnerIntegral_sub_le {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] {f g : S' → FortetMourierMeasure S}
    (hf_meas : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν)
    (hf_int : Integrable (fun s' ↦ (f s').tvNorm) ν)
    (hg_meas : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (g s')) ν)
    (hg_int : Integrable (fun s' ↦ (g s').tvNorm) ν) :
    ‖measureBochnerIntegral ν f - measureBochnerIntegral ν g‖ ≤ ∫ s', ‖f s' - g s'‖ ∂ν :=
  (measureBochnerIntegral_sub ν hf_meas hf_int hg_meas hg_int) ▸
    norm_measureBochnerIntegral_le ν (fun s' ↦ f s' - g s')

/-- Finite-sum linearity for `measureBochnerIntegral`. -/
theorem measureBochnerIntegral_finset_sum {S S' ι : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] (t : Finset ι) (f : ι → S' → FortetMourierMeasure S)
    (hf_meas : ∀ i ∈ t,
      AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f i s')) ν)
    (hf_int : ∀ i ∈ t, Integrable (fun s' ↦ (f i s').tvNorm) ν) :
    measureBochnerIntegral ν (fun s' ↦ ∑ i ∈ t, f i s') =
      ∑ i ∈ t, measureBochnerIntegral ν (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hm : AEStronglyMeasurable
        (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (∑ i ∈ t, f i s')) ν := by
      simp_rw [map_sum]
      exact t.aestronglyMeasurable_fun_sum fun i hi ↦ hf_meas i (Finset.mem_insert_of_mem hi)
    have hi : Integrable (fun s' ↦ (∑ i ∈ t, f i s').tvNorm) ν :=
      (integrable_finsetSum t fun i hi ↦ hf_int i (Finset.mem_insert_of_mem hi)).mono'
        (aestronglyMeasurable_tvNorm_of_aestronglyMeasurable_toCompletion hm)
        (Eventually.of_forall fun s' ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (∑ i ∈ t, f i s').tvNorm_nonneg]
          exact tvNorm_finset_sum_le t fun i ↦ f i s')
    simp_rw [Finset.sum_insert ha]
    rw [measureBochnerIntegral_add ν (hf_meas a (Finset.mem_insert_self a t))
      (hf_int a (Finset.mem_insert_self a t)) hm hi,
      ih (fun i h ↦ hf_meas i (Finset.mem_insert_of_mem h))
        (fun i h ↦ hf_int i (Finset.mem_insert_of_mem h))]

/-- Constant-function rule on a finite measure space. -/
theorem measureBochnerIntegral_const {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [IsFiniteMeasure ν] (μ : FortetMourierMeasure S) :
    measureBochnerIntegral ν (fun _ : S' ↦ μ) = ν.real Set.univ • μ := by
  refine (eq_measureBochnerIntegral_of_toCompletionₗᵢ_eq ν aestronglyMeasurable_const
    (integrable_const _) ?_).symm
  rw [map_smul, integral_const, measureReal_def]

/-- Indicator-constant rule for a measurable finite-measure set `s`. -/
theorem measureBochnerIntegral_indicator_const {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] {s : Set S'} (hs : MeasurableSet s)
    (hs_fin : ν s < ∞) (μ : FortetMourierMeasure S) :
    measureBochnerIntegral ν (s.indicator fun _ ↦ μ) = ν.real s • μ := by
  classical
  have heq : (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (s.indicator (fun _ ↦ μ) s')) =
      s.indicator fun _ ↦ FortetMourierMeasure.toCompletionₗᵢ μ := by
    ext s'; by_cases h : s' ∈ s <;> simp [h]
  have heq_tv : (fun s' ↦ (s.indicator (fun _ ↦ μ) s').tvNorm) = s.indicator fun _ ↦ μ.tvNorm := by
    ext s'; by_cases h : s' ∈ s <;> simp [h]
  refine (eq_measureBochnerIntegral_of_toCompletionₗᵢ_eq ν
    (heq ▸ aestronglyMeasurable_const.indicator hs)
    (heq_tv ▸ (integrable_indicator_iff hs).mpr (integrableOn_const (hs := hs_fin.ne))) ?_).symm
  rw [heq, integral_indicator hs, setIntegral_const, measureReal_def, map_smul]

/-- For every `φ : BoundedLipschitzMap S ℝ`, `s' ↦ (f s').integral φ` is `ν`-integrable. -/
theorem integrable_integral_boundedLipschitz {S S' : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [MeasurableSpace S'] (ν : Measure S') {f : S' → FortetMourierMeasure S}
    (hf_meas : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν)
    (hf_int : Integrable (fun s' ↦ (f s').tvNorm) ν) (φ : BoundedLipschitzMap S ℝ) :
    Integrable (fun s' ↦ (f s').integral φ) ν := by
  simpa only [Function.comp_def, FortetMourierMeasure.evalBLCompletionCLM_toCompletionₗᵢ] using
    (FortetMourierMeasure.evalBLCompletionCLM φ).integrable_comp
      (integrable_toCompletion_of_integrable_tvNorm ν hf_meas hf_int)

/-- Pairing `measureBochnerIntegral ν f` with a bounded Lipschitz function `φ` commutes with
integration over `ν`. -/
theorem measureBochnerIntegral_evalBL {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] {f : S' → FortetMourierMeasure S}
    (hf_meas : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν)
    (hf_int : Integrable (fun s' ↦ (f s').tvNorm) ν) (φ : BoundedLipschitzMap S ℝ) :
    (measureBochnerIntegral ν f).integral φ = ∫ s', (f s').integral φ ∂ν := by
  rw [← FortetMourierMeasure.evalBLCompletionCLM_toCompletionₗᵢ φ (measureBochnerIntegral ν f),
    toCompletionₗᵢ_measureBochnerIntegral ν hf_meas hf_int]
  simpa only [Function.comp_def, FortetMourierMeasure.evalBLCompletionCLM_toCompletionₗᵢ] using
    ((FortetMourierMeasure.evalBLCompletionCLM φ).integral_comp_comm
      (integrable_toCompletion_of_integrable_tvNorm ν hf_meas hf_int)).symm

private def extendHeteroCLM {S Y : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (T : FortetMourierMeasure S →L[ℝ] FortetMourierMeasure Y) :
    FortetMourierCompletion S →L[ℝ] FortetMourierCompletion Y :=
  ((FortetMourierMeasure.toCompletionₗᵢ (X := Y)).toContinuousLinearMap.comp T).extend
    (FortetMourierMeasure.toCompletionₗᵢ (X := S)).toContinuousLinearMap

private lemma extendHeteroCLM_toCompletionₗᵢ {S Y : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (T : FortetMourierMeasure S →L[ℝ] FortetMourierMeasure Y) (μ : FortetMourierMeasure S) :
    extendHeteroCLM T (FortetMourierMeasure.toCompletionₗᵢ μ) =
      FortetMourierMeasure.toCompletionₗᵢ (T μ) :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) μ

private lemma aestronglyMeasurable_clm_comp {S Y S' : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace S']
    {ν : Measure S'} (T : FortetMourierMeasure S →L[ℝ] FortetMourierMeasure Y)
    {f : S' → FortetMourierMeasure S}
    (hf : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν) :
    AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (T (f s'))) ν := by
  simp_rw [← extendHeteroCLM_toCompletionₗᵢ]
  exact (extendHeteroCLM T).continuous.comp_aestronglyMeasurable hf

/-- By Banach's Closed Graph Theorem, every Fortet–Mourier continuous linear operator
`T : FortetMourierMeasure S →L[ℝ] FortetMourierMeasure Y` is total-variation bounded. -/
theorem exists_tvNorm_bound_of_clm {S Y : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (T : FortetMourierMeasure S →L[ℝ] FortetMourierMeasure Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : FortetMourierMeasure S, (T μ).tvNorm ≤ C * μ.tvNorm := by
  let TR : RadonSignedMeasure S →L[ℝ] RadonSignedMeasure Y :=
    ContinuousLinearMap.ofSeqClosedGraph
      (g := { toFun := fun μ ↦
                (T (FortetMourierMeasure.ofRadonSignedMeasure μ)).toRadonSignedMeasure
              map_add' := fun μ ν ↦ by simp [FortetMourierMeasure.ofRadonSignedMeasure_add]
              map_smul' := fun c μ ↦ by simp [FortetMourierMeasure.ofRadonSignedMeasure_smul] })
      fun u x y hux huy ↦ by
        have hTu := T.continuous.tendsto _ |>.comp
          (FortetMourierMeasure.ofRadonCLM.continuous.tendsto x |>.comp hux)
        have hy : Tendsto (fun n ↦ FortetMourierMeasure.ofRadonSignedMeasure
            ((T (FortetMourierMeasure.ofRadonSignedMeasure (u n))).toRadonSignedMeasure))
            atTop (𝓝 (FortetMourierMeasure.ofRadonSignedMeasure y)) :=
          FortetMourierMeasure.ofRadonCLM.continuous.tendsto y |>.comp huy
        simp_rw [FortetMourierMeasure.ofRadonSignedMeasure_toRadonSignedMeasure] at hy
        simpa using congrArg FortetMourierMeasure.toRadonSignedMeasure (tendsto_nhds_unique hy hTu)
  refine ⟨‖TR‖, norm_nonneg TR, fun μ ↦ ?_⟩
  have hTR : TR μ.toRadonSignedMeasure = (T μ).toRadonSignedMeasure := by
    change (T (FortetMourierMeasure.ofRadonSignedMeasure
      μ.toRadonSignedMeasure)).toRadonSignedMeasure = (T μ).toRadonSignedMeasure
    rw [FortetMourierMeasure.ofRadonSignedMeasure_toRadonSignedMeasure]
  simpa only [← FortetMourierMeasure.norm_toRadonSignedMeasure, hTR] using
    TR.le_opNorm μ.toRadonSignedMeasure

/-- A continuous linear operator `T : FortetMourierMeasure S →L[ℝ] FortetMourierMeasure Y`
commutes with `measureBochnerIntegral`. -/
theorem measureBochnerIntegral_apply_of_clm {S Y S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MetricSpace Y] [CompleteSpace Y]
    [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] (T : FortetMourierMeasure S →L[ℝ] FortetMourierMeasure Y)
    {f : S' → FortetMourierMeasure S}
    (hf_meas : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν)
    (hf_int : Integrable (fun s' ↦ (f s').tvNorm) ν)
    (hT_int : Integrable (fun s' ↦ (T (f s')).tvNorm) ν) :
    T (measureBochnerIntegral ν f) = measureBochnerIntegral ν (fun s' ↦ T (f s')) := by
  refine eq_measureBochnerIntegral_of_toCompletionₗᵢ_eq ν
    (aestronglyMeasurable_clm_comp T hf_meas) hT_int ?_
  rw [← extendHeteroCLM_toCompletionₗᵢ T (measureBochnerIntegral ν f),
    toCompletionₗᵢ_measureBochnerIntegral ν hf_meas hf_int]
  simpa only [Function.comp_def, extendHeteroCLM_toCompletionₗᵢ] using
    ((extendHeteroCLM T).integral_comp_comm
      (integrable_toCompletion_of_integrable_tvNorm ν hf_meas hf_int)).symm

/-- Automatic-TV-integrability version of `measureBochnerIntegral_apply_of_clm`. -/
theorem measureBochnerIntegral_apply_of_clm' {S Y S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MetricSpace Y] [CompleteSpace Y]
    [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] (T : FortetMourierMeasure S →L[ℝ] FortetMourierMeasure Y)
    {f : S' → FortetMourierMeasure S}
    (hf_meas : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν)
    (hf_int : Integrable (fun s' ↦ (f s').tvNorm) ν) :
    T (measureBochnerIntegral ν f) = measureBochnerIntegral ν (fun s' ↦ T (f s')) := by
  obtain ⟨C, _, hC⟩ := exists_tvNorm_bound_of_clm T
  refine measureBochnerIntegral_apply_of_clm ν T hf_meas hf_int ((hf_int.const_mul C).mono'
    (aestronglyMeasurable_tvNorm_of_aestronglyMeasurable_toCompletion
      (aestronglyMeasurable_clm_comp T hf_meas))
    (Eventually.of_forall fun s' ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (T (f s')).tvNorm_nonneg]; exact hC (f s')))

/-- Nonnegativity preservation: if `0 ≤ f s'` `ν`-a.e., then `0 ≤ measureBochnerIntegral ν f`. -/
theorem measureBochnerIntegral_nonneg {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] {f : S' → FortetMourierMeasure S}
    (hf : ∀ᵐ s' ∂ν, 0 ≤ f s') : 0 ≤ measureBochnerIntegral ν f := by
  by_cases h : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν ∧
      Integrable (fun s' ↦ (f s').tvNorm) ν
  · rw [FortetMourierMeasure.nonneg_iff_forall_integral_boundedLipschitz]
    exact fun φ hφ ↦ (measureBochnerIntegral_evalBL ν h.1 h.2 φ).symm ▸
      integral_nonneg_of_ae (hf.mono fun s' hs' ↦
        FortetMourierMeasure.integral_nonneg_of_nonneg hs' hφ)
  · rw [measureBochnerIntegral_eq_zero_of_not ν h]

/-- Monotonicity of `measureBochnerIntegral` under `f ≤ᵐ[ν] g`. -/
theorem measureBochnerIntegral_mono {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] {f g : S' → FortetMourierMeasure S}
    (hf_meas : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s')) ν)
    (hf_int : Integrable (fun s' ↦ (f s').tvNorm) ν)
    (hg_meas : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (g s')) ν)
    (hg_int : Integrable (fun s' ↦ (g s').tvNorm) ν) (hfg : f ≤ᵐ[ν] g) :
    measureBochnerIntegral ν f ≤ measureBochnerIntegral ν g := by
  have h0 := measureBochnerIntegral_nonneg ν (f := fun s' ↦ g s' - f s') (hfg.mono fun s' hs' ↦ by
    rw [FortetMourierMeasure.nonneg_iff]; intro s hs
    rw [FortetMourierMeasure.sub_apply, sub_nonneg]; exact FortetMourierMeasure.le_iff.mp hs' s hs)
  rw [measureBochnerIntegral_sub ν hg_meas hg_int hf_meas hf_int, FortetMourierMeasure.nonneg_iff]
    at h0
  exact FortetMourierMeasure.le_iff.mpr fun s hs ↦ sub_nonneg.mp <|
    (FortetMourierMeasure.sub_apply _ _ s).symm ▸ h0 s hs

/-- Restriction to the empty set gives `0`. -/
theorem measureBochnerIntegral_restrict_empty {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] (f : S' → FortetMourierMeasure S) :
    measureBochnerIntegral (ν.restrict ∅) f = 0 := by
  simp only [Measure.restrict_empty, measureBochnerIntegral_zero_measure]

/-- Restriction to `Set.Ioc a b` vanishes whenever `b ≤ a`. -/
theorem measureBochnerIntegral_restrict_eq_zero_of_le {S : Type*} [MetricSpace S]
    [CompleteSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ν : Measure ℝ) [SigmaFinite ν] {a b : ℝ} (hab : b ≤ a) (f : ℝ → FortetMourierMeasure S) :
    measureBochnerIntegral (ν.restrict (Set.Ioc a b)) f = 0 :=
  (Set.Ioc_eq_empty (not_lt.mpr hab)) ▸ measureBochnerIntegral_restrict_empty ν f

/-- Finite additivity over disjoint sets `A, B` with `MeasurableSet B`. -/
theorem measureBochnerIntegral_set_union {S S' : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    (ν : Measure S') [SigmaFinite ν] {A B : Set S'} (hAB : Disjoint A B) (hB : MeasurableSet B)
    {f : S' → FortetMourierMeasure S}
    (hf_meas : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (f s'))
      (ν.restrict (A ∪ B)))
    (hf_int : Integrable (fun s' ↦ (f s').tvNorm) (ν.restrict (A ∪ B))) :
    measureBochnerIntegral (ν.restrict (A ∪ B)) f =
      measureBochnerIntegral (ν.restrict A) f + measureBochnerIntegral (ν.restrict B) f := by
  have hAm := hf_meas.mono_measure (Measure.restrict_mono subset_union_left le_rfl)
  have hBm := hf_meas.mono_measure (Measure.restrict_mono subset_union_right le_rfl)
  have hAi := hf_int.mono_measure (Measure.restrict_mono subset_union_left le_rfl)
  have hBi := hf_int.mono_measure (Measure.restrict_mono subset_union_right le_rfl)
  apply FortetMourierMeasure.toCompletionₗᵢ.injective
  rw [toCompletionₗᵢ_measureBochnerIntegral _ hf_meas hf_int, map_add,
    toCompletionₗᵢ_measureBochnerIntegral _ hAm hAi,
    toCompletionₗᵢ_measureBochnerIntegral _ hBm hBi]
  exact setIntegral_union hAB hB (integrable_toCompletion_of_integrable_tvNorm _ hAm hAi)
    (integrable_toCompletion_of_integrable_tvNorm _ hBm hBi)

/-- Interval additivity over `Ioc a b` and `Ioc b c` for `a ≤ b ≤ c`. -/
theorem measureBochnerIntegral_Ioc_add {S : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (ν : Measure ℝ) [SigmaFinite ν]
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {f : ℝ → FortetMourierMeasure S}
    (hf_meas : AEStronglyMeasurable (fun s ↦ FortetMourierMeasure.toCompletionₗᵢ (f s))
      (ν.restrict (Set.Ioc a c)))
    (hf_int : Integrable (fun s ↦ (f s).tvNorm) (ν.restrict (Set.Ioc a c))) :
    measureBochnerIntegral (ν.restrict (Set.Ioc a c)) f =
      measureBochnerIntegral (ν.restrict (Set.Ioc a b)) f +
        measureBochnerIntegral (ν.restrict (Set.Ioc b c)) f := by
  rw [← Set.Ioc_union_Ioc_eq_Ioc hab hbc] at hf_meas hf_int ⊢
  exact measureBochnerIntegral_set_union ν (Set.Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc hf_meas hf_int

end BochnerIntegralAPI

end Papers.arxiv_2501_18026
