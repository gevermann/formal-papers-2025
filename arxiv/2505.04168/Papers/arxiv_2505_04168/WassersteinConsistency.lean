module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Warren, Anton Afanassiev, Forest
   Kobayashi, Young-Heon Kim, Geoffrey Schiebinger, "Principal Curves In Metric Spaces And The
   Space Of Probability Measures", arXiv:2505.04168, https://arxiv.org/abs/2505.04168v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.WeakStarMMD
public import PaperLib.MeasureTheory.OptimalTransport.CompactWassersteinExt
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
public import TauCeti.MeasureTheory.Measure.ProductKernel
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Basic
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Empirical
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable

/-!
# Wasserstein Space Properties and Iterated Glivenko–Cantelli Consistency

Section 3 items 1–3 and Appendix C.2 of the paper, formalized under standard Lean axioms:
1. Compactness, second countability, Borel structure, and geodesic geometry on `WassersteinSpace`,
   together with the deterministic and noisy curve-distribution examples (`curveDistribution`,
   `noisyCurveDistribution`).
2. Empirical `W₁` perturbation bounds (`wassersteinEDist_one_empiricalMeasureOfFintype_le`,
   `dist_w1_empiricalMeasureOfFintype_le`, `dist_w1_empiricalMeasureOfFintype_lt`).
3. Iterated Glivenko–Cantelli theorem (`iterated_glivenko_cantelli_part1`,
   `iterated_glivenko_cantelli_part2`, variable-batch-size extensions `_var`, and the canonical
   product-space witness `exists_doublyEmpirical_space`).
-/

public section

namespace Papers.arxiv_2505_04168

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti
open TopologicalSpace (SeparableSpace)
open TauCeti.Probability (empiricalMeasure empiricalMeasureOfFintype empiricalMeasure_toMeasure
  empiricalMeasureOfFintype_toMeasure)
open scoped ENNReal NNReal Topology unitInterval

/-! ### 1. Compact Geodesic Wasserstein Spaces and Curve Distribution Examples -/

section WassersteinGeometry

/-- On a compact metric Borel space `V`, the finite-exponent Wasserstein space
`WassersteinSpace p V` (`1 ≤ p < ∞`) is a Borel space. -/
theorem borelSpace_wassersteinSpace {V : Type*} [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    BorelSpace (WassersteinSpace p V) :=
  TauCeti.WassersteinSpace.borelSpace hp

/-- On a compact metric Borel space `V`, the finite-exponent Wasserstein space
`WassersteinSpace p V` (`1 ≤ p < ∞`) has second-countable topology. -/
theorem secondCountableTopology_wassersteinSpace {V : Type*} [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    SecondCountableTopology (WassersteinSpace p V) :=
  (WassersteinCompact.homeomorphProbabilityMeasureOfCompact p V hp).isEmbedding
    |>.secondCountableTopology

/-- Applying Prokhorov's theorem twice, `ProbabilityMeasure (ProbabilityMeasure V)` is compact
when `V` is compact metric Borel. -/
theorem compactSpace_probabilityMeasure_probabilityMeasure {V : Type*} [MetricSpace V]
    [CompactSpace V] [MeasurableSpace V] [BorelSpace V] :
    CompactSpace (ProbabilityMeasure (ProbabilityMeasure V)) :=
  inferInstance

/-- On a compact geodesic metric Borel space `V`, `WassersteinSpace 2 V` is a compact geodesic
metric space. -/
theorem wasserstein2_compact_geodesic {V : Type*} [MetricSpace V] [CompactSpace V]
    [IsGeodesicSpace V] [MeasurableSpace V] [BorelSpace V] :
    let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    CompactSpace (WassersteinSpace 2 V) ∧ IsGeodesicSpace (WassersteinSpace 2 V) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  exact ⟨WassersteinCompact.compactSpace_wassersteinSpace ENNReal.ofNat_ne_top, inferInstance⟩

/-- Any compact convex subset `s` of `EuclideanSpace ℝ (Fin d)` yields a compact geodesic
`2`-Wasserstein space `WassersteinSpace 2 s`. -/
theorem wasserstein2_compact_geodesic_convex_euclidean {d : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace s] [BorelSpace s]
    (hc : IsCompact s) (hv : Convex ℝ s) :
    let _ : CompactSpace s := isCompact_iff_compactSpace.1 hc
    let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    CompactSpace (WassersteinSpace 2 s) ∧ IsGeodesicSpace (WassersteinSpace 2 s) := by
  have _ : CompactSpace s := isCompact_iff_compactSpace.1 hc
  have _ : IsGeodesicSpace s :=
    (WassersteinCompact.compactSpace_and_isGeodesicSpace_of_isCompact_convex hc hv).2
  exact wasserstein2_compact_geodesic

/-- Pushforward of the Lebesgue probability measure on `[0, 1]` along a continuous curve
`ρ : C(I, WassersteinSpace 2 V)`. -/
noncomputable def curveDistribution {V : Type*} [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] (ρ : C(I, WassersteinSpace 2 V)) :
    ProbabilityMeasure (WassersteinSpace 2 V) :=
  ProbabilityMeasure.map (⟨(volume : Measure I), inferInstance⟩ : ProbabilityMeasure I) ρ

/-- Definitional unfolding of `curveDistribution`. -/
theorem curveDistribution_def {V : Type*} [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] (ρ : C(I, WassersteinSpace 2 V)) :
    curveDistribution ρ = ProbabilityMeasure.map
      (⟨(volume : Measure I), inferInstance⟩ : ProbabilityMeasure I) ρ := by
  rfl

/-- Underlying measure of `curveDistribution ρ` equals `(volume : Measure I).map ρ`. -/
theorem curveDistribution_toMeasure {V : Type*} [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] (ρ : C(I, WassersteinSpace 2 V)) :
    (curveDistribution ρ : Measure (WassersteinSpace 2 V)) = (volume : Measure I).map ρ := by
  rw [curveDistribution_def]; rfl

/-- Projecting `curveDistribution ρ` to `ProbabilityMeasure V` gives the pushforward of Lebesgue
measure on `I` along `t ↦ (ρ t : ProbabilityMeasure V)`. -/
theorem curveDistribution_map_toProbabilityMeasure {V : Type*} [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] (ρ : C(I, WassersteinSpace 2 V)) :
    ProbabilityMeasure.map (curveDistribution ρ) TauCeti.WassersteinSpace.toProbabilityMeasure =
      ProbabilityMeasure.map (⟨(volume : Measure I), inferInstance⟩ : ProbabilityMeasure I)
        (fun t ↦ (ρ t : ProbabilityMeasure V)) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have _ : BorelSpace (WassersteinSpace 2 V) := borelSpace_wassersteinSpace ENNReal.ofNat_ne_top
  apply ProbabilityMeasure.toMeasure_injective
  change (curveDistribution ρ : Measure (WassersteinSpace 2 V)).map
      TauCeti.WassersteinSpace.toProbabilityMeasure =
    (volume : Measure I).map (fun t ↦ (ρ t : ProbabilityMeasure V))
  rw [curveDistribution_toMeasure, Measure.map_map
    TauCeti.WassersteinSpace.measurable_toProbabilityMeasure ρ.continuous.measurable]
  rfl

/-- Additive convolution of two probability measures on an additive measurable space. -/
noncomputable def addConv {E : Type*} [Add E] [MeasurableSpace E]
    (μ ν : ProbabilityMeasure E) : ProbabilityMeasure E :=
  ProbabilityMeasure.map (ProbabilityMeasure.prod μ ν) (fun p : E × E ↦ p.1 + p.2)

/-- Definitional unfolding of `addConv`. -/
theorem addConv_def {E : Type*} [Add E] [MeasurableSpace E]
    (μ ν : ProbabilityMeasure E) :
    addConv μ ν =
      ProbabilityMeasure.map (ProbabilityMeasure.prod μ ν) (fun p : E × E ↦ p.1 + p.2) := by
  rfl

/-- Joint weak-* continuity of additive convolution `addConv` on a second-countable
pseudometrizable Borel additive group. -/
theorem continuous_addConv {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] :
    Continuous (fun p : ProbabilityMeasure E × ProbabilityMeasure E ↦ addConv p.1 p.2) := by
  simp_rw [addConv_def]
  exact (ProbabilityMeasure.continuous_map continuous_add).comp ProbabilityMeasure.continuous_prod

/-- Lift a probability measure `ν : ProbabilityMeasure E` supported on a closed subset `V`
(`(ν : Measure E) Vᶜ = 0`) to `ProbabilityMeasure V`. -/
noncomputable def restrictToClosed {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {V : Set E} (hV : IsClosed V) (ν : ProbabilityMeasure E)
    (hν : (ν : Measure E) Vᶜ = 0) : ProbabilityMeasure V :=
  ⟨(ν : Measure E).comap (Subtype.val : V → E), ⟨by
    have hme : MeasurableEmbedding (Subtype.val : V → E) :=
      MeasurableEmbedding.subtype_coe hV.measurableSet
    rw [hme.comap_apply, Set.image_univ, Subtype.range_coe]
    have hadd := measure_add_measure_compl (μ := (ν : Measure E)) hV.measurableSet
    rw [hν, add_zero, measure_univ] at hadd
    exact hadd⟩⟩

/-- Definitional unfolding of `restrictToClosed`. -/
theorem restrictToClosed_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {V : Set E} (hV : IsClosed V) (ν : ProbabilityMeasure E)
    (hν : (ν : Measure E) Vᶜ = 0) :
    restrictToClosed hV ν hν = ⟨(ν : Measure E).comap (Subtype.val : V → E), ⟨by
      have hme : MeasurableEmbedding (Subtype.val : V → E) :=
        MeasurableEmbedding.subtype_coe hV.measurableSet
      rw [hme.comap_apply, Set.image_univ, Subtype.range_coe]
      have hadd := measure_add_measure_compl (μ := (ν : Measure E)) hV.measurableSet
      rw [hν, add_zero, measure_univ] at hadd
      exact hadd⟩⟩ := by
  rfl

/-- Pushing `restrictToClosed hV ν hν` forward along `Subtype.val : V → E` recovers `ν`. -/
@[simp]
theorem map_val_restrictToClosed {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {V : Set E} (hV : IsClosed V) (ν : ProbabilityMeasure E)
    (hν : (ν : Measure E) Vᶜ = 0) :
    ProbabilityMeasure.map (restrictToClosed hV ν hν) Subtype.val = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  have hme : MeasurableEmbedding (Subtype.val : V → E) :=
    MeasurableEmbedding.subtype_coe hV.measurableSet
  change (restrictToClosed hV ν hν : Measure V).map Subtype.val = (ν : Measure E)
  ext s hs
  rw [hme.map_apply,
    show (restrictToClosed hV ν hν : Measure V) = (ν : Measure E).comap Subtype.val from rfl,
    hme.comap_apply, Set.image_preimage_eq_inter_range, Subtype.range_coe]
  have hae : ∀ᵐ x ∂(ν : Measure E), x ∈ V := ae_iff.2 hν
  rw [← Measure.restrict_apply hs, Measure.restrict_eq_self_of_ae_mem hae]

/-- Random additive-noise curve `t, ω ↦ ρ_t * η_ω` embedded into `WassersteinSpace 2 V` when
every convolution `ρ_t * η_ω` is supported inside a compact domain `V ⊆ E`. -/
noncomputable def noisyCurveLaw {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {V : Set E} (hV : IsCompact V)
    (ρ : C(I, ProbabilityMeasure E)) (η : Ω → ProbabilityMeasure E)
    (hsupp : ∀ t ω, (addConv (ρ t) (η ω) : Measure E) Vᶜ = 0) (p : I × Ω) :
    WassersteinSpace 2 V :=
  have _ : CompactSpace V := isCompact_iff_compactSpace.1 hV
  WassersteinSpace.mk (restrictToClosed hV.isClosed (addConv (ρ p.1) (η p.2)) (hsupp p.1 p.2))
    (WassersteinCompact.hasFiniteMoment_of_compactSpace 2 _)

/-- Definitional unfolding of `noisyCurveLaw`. -/
theorem noisyCurveLaw_def {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {V : Set E} (hV : IsCompact V)
    (ρ : C(I, ProbabilityMeasure E)) (η : Ω → ProbabilityMeasure E)
    (hsupp : ∀ t ω, (addConv (ρ t) (η ω) : Measure E) Vᶜ = 0) (p : I × Ω) :
    noisyCurveLaw hV ρ η hsupp p =
      have _ : CompactSpace V := isCompact_iff_compactSpace.1 hV
      WassersteinSpace.mk (restrictToClosed hV.isClosed (addConv (ρ p.1) (η p.2)) (hsupp p.1 p.2))
        (WassersteinCompact.hasFiniteMoment_of_compactSpace 2 _) := by
  rfl

/-- Pushing forward the underlying probability measure of `noisyCurveLaw hV ρ η hsupp p` along
`Subtype.val : V → E` recovers `addConv (ρ p.1) (η p.2)`. -/
@[simp]
theorem map_val_noisyCurveLaw {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {V : Set E} (hV : IsCompact V)
    (ρ : C(I, ProbabilityMeasure E)) (η : Ω → ProbabilityMeasure E)
    (hsupp : ∀ t ω, (addConv (ρ t) (η ω) : Measure E) Vᶜ = 0) (p : I × Ω) :
    ProbabilityMeasure.map (noisyCurveLaw hV ρ η hsupp p : ProbabilityMeasure V) Subtype.val =
      addConv (ρ p.1) (η p.2) := by
  have _ : CompactSpace V := isCompact_iff_compactSpace.1 hV
  rw [noisyCurveLaw_def, WassersteinSpace.coe_mk, map_val_restrictToClosed]

/-- Distribution `Λ ∈ P(W₂(V))` obtained by pushing forward `Leb_{[0,1]} × P` under the random
additive-noise curve `(t, ω) ↦ ρ_t * η_ω`. -/
noncomputable def noisyCurveDistribution {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {V : Set E}
    (hV : IsCompact V) [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (ρ : C(I, ProbabilityMeasure E)) (η : Ω → ProbabilityMeasure E)
    (hsupp : ∀ t ω, (addConv (ρ t) (η ω) : Measure E) Vᶜ = 0) :
    ProbabilityMeasure (WassersteinSpace 2 V) :=
  ProbabilityMeasure.map
    (ProbabilityMeasure.prod (⟨(volume : Measure I), inferInstance⟩ : ProbabilityMeasure I) P)
    (noisyCurveLaw hV ρ η hsupp)

/-- Definitional unfolding of `noisyCurveDistribution`. -/
theorem noisyCurveDistribution_def {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {V : Set E}
    (hV : IsCompact V) [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (ρ : C(I, ProbabilityMeasure E)) (η : Ω → ProbabilityMeasure E)
    (hsupp : ∀ t ω, (addConv (ρ t) (η ω) : Measure E) Vᶜ = 0) :
    noisyCurveDistribution hV P ρ η hsupp =
      ProbabilityMeasure.map
        (ProbabilityMeasure.prod (⟨(volume : Measure I), inferInstance⟩ : ProbabilityMeasure I) P)
        (noisyCurveLaw hV ρ η hsupp) := by
  rfl

/-- Measurability of `noisyCurveLaw` when `η` is measurable. -/
theorem measurable_noisyCurveLaw {E Ω : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {V : Set E}
    (hV : IsCompact V) [MeasurableSpace Ω] (ρ : C(I, ProbabilityMeasure E))
    (η : Ω → ProbabilityMeasure E) (hη : Measurable η)
    (hsupp : ∀ t ω, (addConv (ρ t) (η ω) : Measure E) Vᶜ = 0) :
    Measurable (noisyCurveLaw hV ρ η hsupp) := by
  have _ : CompactSpace V := isCompact_iff_compactSpace.1 hV
  have hme : MeasurableEmbedding (Subtype.val : V → E) :=
    MeasurableEmbedding.subtype_coe hV.isClosed.measurableSet
  let convMeas : I × Ω → Measure E := fun p ↦ (addConv (ρ p.1) (η p.2) : Measure E)
  have hρ_meas : Measurable ρ := ρ.continuous.measurable_probabilityMeasure
  have hconv_meas : Measurable convMeas := by
    change Measurable fun p : I × Ω ↦
      ((ρ p.1).toMeasure.prod (η p.2).toMeasure).map (fun q : E × E ↦ q.1 + q.2)
    exact (Measure.measurable_map _ continuous_add.measurable).comp
      (ProbabilityMeasure.measurable_fun_prod.comp
        ((hρ_meas.comp measurable_fst).prodMk (hη.comp measurable_snd)))
  let f : I × Ω → ProbabilityMeasure V :=
    fun p ↦ restrictToClosed hV.isClosed (addConv (ρ p.1) (η p.2)) (hsupp p.1 p.2)
  have hf_meas : Measurable f := by
    refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_)
    convert (Measure.measurable_coe (hme.measurableSet_image.2 hs)).comp hconv_meas using 1
    ext p
    exact hme.comap_apply _ s
  have heq : (fun p ↦ WassersteinSpace.mk (f p)
      (WassersteinCompact.hasFiniteMoment_of_compactSpace 2 (f p))) =
      noisyCurveLaw hV ρ η hsupp :=
    funext fun p ↦ (noisyCurveLaw_def hV ρ η hsupp p).symm
  rw [← heq]
  exact TauCeti.WassersteinSpace.measurable_mk hf_meas fun p ↦
    WassersteinCompact.hasFiniteMoment_of_compactSpace 2 (f p)

/-- Underlying measure of `noisyCurveDistribution` equals the pushforward of
`(volume : Measure I).prod (P : Measure Ω)` along `noisyCurveLaw`. -/
theorem noisyCurveDistribution_toMeasure {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {V : Set E}
    (hV : IsCompact V) [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (ρ : C(I, ProbabilityMeasure E)) (η : Ω → ProbabilityMeasure E)
    (hsupp : ∀ t ω, (addConv (ρ t) (η ω) : Measure E) Vᶜ = 0) :
    (noisyCurveDistribution hV P ρ η hsupp : Measure (WassersteinSpace 2 V)) =
      ((volume : Measure I).prod (P : Measure Ω)).map (noisyCurveLaw hV ρ η hsupp) := by
  have _ : CompactSpace V := isCompact_iff_compactSpace.1 hV
  rfl

end WassersteinGeometry

/-! ### 2. Empirical W₁ Perturbation Bounds (`lem:doubly empirical random measure`) -/

section DoublyEmpiricalMetric

private lemma measurable_edist_of_separable_borel {V : Type*} [MeasurableSpace V]
    (m : MetricSpace (ProbabilityMeasure V))
    (hsep : @SeparableSpace (ProbabilityMeasure V) m.toUniformSpace.toTopologicalSpace)
    {mP : MeasurableSpace (ProbabilityMeasure V)}
    (hborel : @BorelSpace (ProbabilityMeasure V) m.toUniformSpace.toTopologicalSpace mP) :
    @Measurable (ProbabilityMeasure V × ProbabilityMeasure V) ℝ≥0∞
      (@Prod.instMeasurableSpace _ _ mP mP) _
      (fun z ↦ @edist _ m.toPseudoMetricSpace.toPseudoEMetricSpace.toEDist z.1 z.2) := by
  let _ : MetricSpace (ProbabilityMeasure V) := m
  let _ : TopologicalSpace (ProbabilityMeasure V) := m.toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace (ProbabilityMeasure V) := mP
  have _ : SeparableSpace (ProbabilityMeasure V) := hsep
  have _ : BorelSpace (ProbabilityMeasure V) := hborel
  have _ : SecondCountableTopology (ProbabilityMeasure V) :=
    UniformSpace.secondCountable_of_separable (ProbabilityMeasure V)
  exact continuous_edist.measurable

/-- Extended `W₁` distance between two finite empirical measures of probability measures is bounded
by the average pairwise distance under any separable Borel metric on `ProbabilityMeasure V`
(`lem:doubly empirical random measure`). -/
theorem wassersteinEDist_one_empiricalMeasureOfFintype_le
    {V κ : Type*} [MeasurableSpace V] [Fintype κ] [Nonempty κ]
    (m : MetricSpace (ProbabilityMeasure V))
    (hsep : @SeparableSpace (ProbabilityMeasure V) m.toUniformSpace.toTopologicalSpace)
    {mP : MeasurableSpace (ProbabilityMeasure V)}
    (hborel : @BorelSpace (ProbabilityMeasure V) m.toUniformSpace.toTopologicalSpace mP)
    (μ μ' : κ → ProbabilityMeasure V) :
    let _ := m; let _ := mP
    wassersteinEDist 1 (empiricalMeasureOfFintype μ : Measure (ProbabilityMeasure V))
      (empiricalMeasureOfFintype μ' : Measure (ProbabilityMeasure V)) ≤
      ENNReal.ofReal ((Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, dist (μ k) (μ' k)) := by
  let _ := m; let _ := mP
  have hd : Measurable (fun z : ProbabilityMeasure V × ProbabilityMeasure V ↦ edist z.1 z.2) :=
    measurable_edist_of_separable_borel m hsep hborel
  have hcard : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  refine (WassersteinCompact.wassersteinEDist_one_empiricalMeasureOfFintype_le_of_measurable_edist
    hd μ μ').trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hcard, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg]
  simp_rw [edist_dist]

/-- Real-valued `W₁` distance between two finite empirical measures of probability measures is
bounded by the average pairwise distance under any separable Borel metric on `ProbabilityMeasure V`
(`lem:doubly empirical random measure`). -/
theorem dist_w1_empiricalMeasureOfFintype_le
    {V κ : Type*} [MeasurableSpace V] [Fintype κ] [Nonempty κ]
    (m : MetricSpace (ProbabilityMeasure V))
    (hsep : @SeparableSpace (ProbabilityMeasure V) m.toUniformSpace.toTopologicalSpace)
    {mP : MeasurableSpace (ProbabilityMeasure V)}
    (hborel : @BorelSpace (ProbabilityMeasure V) m.toUniformSpace.toTopologicalSpace mP)
    (μ μ' : κ → ProbabilityMeasure V) :
    let _ := m; let _ := mP
    (wassersteinEDist 1 (empiricalMeasureOfFintype μ : Measure (ProbabilityMeasure V))
      (empiricalMeasureOfFintype μ' : Measure (ProbabilityMeasure V))).toReal ≤
      (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, dist (μ k) (μ' k) := by
  let _ := m; let _ := mP
  have hnn : 0 ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, dist (μ k) (μ' k) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
  exact ENNReal.toReal_le_of_le_ofReal hnn
    (wassersteinEDist_one_empiricalMeasureOfFintype_le m hsep hborel μ μ')

/-- Strict extended `W₁` bound between two finite empirical measures of probability measures whose
atoms are pairwise within `< ε` under any separable Borel metric on `ProbabilityMeasure V`
(`lem:doubly empirical random measure`). -/
theorem dist_w1_empiricalMeasureOfFintype_lt
    {V κ : Type*} [MeasurableSpace V] [Fintype κ] [Nonempty κ]
    (m : MetricSpace (ProbabilityMeasure V))
    (hsep : @SeparableSpace (ProbabilityMeasure V) m.toUniformSpace.toTopologicalSpace)
    {mP : MeasurableSpace (ProbabilityMeasure V)}
    (hborel : @BorelSpace (ProbabilityMeasure V) m.toUniformSpace.toTopologicalSpace mP)
    {μ μ' : κ → ProbabilityMeasure V} {ε : ℝ}
    (hμ : let _ := m; ∀ k : κ, dist (μ k) (μ' k) < ε) :
    let _ := m; let _ := mP
    wassersteinEDist 1 (empiricalMeasureOfFintype μ : Measure (ProbabilityMeasure V))
      (empiricalMeasureOfFintype μ' : Measure (ProbabilityMeasure V)) < ENNReal.ofReal ε := by
  let _ := m; let _ := mP
  have hcard : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hε : 0 < ε := lt_of_le_of_lt dist_nonneg (hμ (Classical.arbitrary κ))
  have hlt : (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, dist (μ k) (μ' k) < ε := by
    calc (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, dist (μ k) (μ' k)
        < (Fintype.card κ : ℝ)⁻¹ * ∑ _k : κ, ε :=
          mul_lt_mul_of_pos_left
            (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hμ k)
            (inv_pos.2 hcard)
      _ = ε := by simp [hcard.ne']
  exact (wassersteinEDist_one_empiricalMeasureOfFintype_le m hsep hborel μ μ').trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).2 hlt)

end DoublyEmpiricalMetric

/-! ### 3. Iterated Glivenko–Cantelli Theorem (`thm:iterated-glivenko-cantelli`) -/

section IteratedGlivenkoCantelli

open ProbabilityTheory.KernelMMD

/-- Within-batch empirical measure `μ̂_{N,n} = (1 / M_{N,n}) ∑_m δ_{X_{N,n,m}}` for possibly
varying batch sizes `M : (N : ℕ) → Fin N → ℕ`. -/
noncomputable def batchEmpVar {V Ω : Type*} [MeasurableSpace V]
    {M : (N : ℕ) → Fin N → ℕ} (hM : ∀ N n, 0 < M N n)
    (X : (N : ℕ) → (n : Fin N) → Fin (M N n) → Ω → V)
    (N : ℕ) (n : Fin N) (ω : Ω) : ProbabilityMeasure V :=
  let _ : Nonempty (Fin (M N n)) := Fin.pos_iff_nonempty.mp (hM N n)
  empiricalMeasureOfFintype (fun m ↦ X N n m ω)

/-- Definitional evaluation of `batchEmpVar`. -/
@[simp]
theorem batchEmpVar_apply {V Ω : Type*} [MeasurableSpace V]
    {M : (N : ℕ) → Fin N → ℕ} (hM : ∀ N n, 0 < M N n)
    (X : (N : ℕ) → (n : Fin N) → Fin (M N n) → Ω → V)
    (N : ℕ) (n : Fin N) (ω : Ω) :
    let _ : Nonempty (Fin (M N n)) := Fin.pos_iff_nonempty.mp (hM N n)
    batchEmpVar hM X N n ω = empiricalMeasureOfFintype (fun m ↦ X N n m ω) := by
  rfl

/-- Doubly empirical measure `Λ̂_{N,M} = (1 / N) ∑_n δ_{μ̂_{N,n}}` for `0 < N` (and a measurable
default Dirac mass at `N = 0`) with possibly varying batch sizes `M N n`. -/
noncomputable def doublyEmpVar {V Ω : Type*} [MeasurableSpace V]
    {M : (N : ℕ) → Fin N → ℕ} (hM : ∀ N n, 0 < M N n)
    (X : (N : ℕ) → (n : Fin N) → Fin (M N n) → Ω → V)
    (N : ℕ) (ω : Ω) : ProbabilityMeasure (ProbabilityMeasure V) :=
  if hN : 0 < N then
    let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    empiricalMeasureOfFintype (fun n ↦ batchEmpVar hM X N n ω)
  else
    diracProba (batchEmpVar hM X 1 ⟨0, Nat.zero_lt_one⟩ ω)

/-- Simplification of `doublyEmpVar` for `0 < N`. -/
@[simp]
theorem doublyEmpVar_of_pos {V Ω : Type*} [MeasurableSpace V]
    {M : (N : ℕ) → Fin N → ℕ} (hM : ∀ N n, 0 < M N n)
    (X : (N : ℕ) → (n : Fin N) → Fin (M N n) → Ω → V)
    {N : ℕ} (hN : 0 < N) (ω : Ω) :
    let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    doublyEmpVar hM X N ω = empiricalMeasureOfFintype (fun n ↦ batchEmpVar hM X N n ω) := by
  dsimp only [doublyEmpVar]
  split_ifs
  rfl

/-- Within-batch empirical measure `μ̂_n` for uniform batch sizes `M : ℕ → ℕ`. -/
noncomputable def batchEmp {V Ω : Type*} [MeasurableSpace V]
    {M : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (X : (N : ℕ) → Fin N → Fin (M N) → Ω → V)
    (N : ℕ) (n : Fin N) (ω : Ω) : ProbabilityMeasure V :=
  batchEmpVar (fun N _ ↦ hM N) X N n ω

/-- Definitional unfolding of `batchEmp`. -/
theorem batchEmp_def {V Ω : Type*} [MeasurableSpace V]
    {M : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (X : (N : ℕ) → Fin N → Fin (M N) → Ω → V) :
    batchEmp hM X = batchEmpVar (fun N _ ↦ hM N) X := by
  rfl

/-- Pointwise evaluation of `batchEmp`. -/
@[simp]
theorem batchEmp_apply {V Ω : Type*} [MeasurableSpace V]
    {M : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (X : (N : ℕ) → Fin N → Fin (M N) → Ω → V)
    (N : ℕ) (n : Fin N) (ω : Ω) :
    let _ : Nonempty (Fin (M N)) := Fin.pos_iff_nonempty.mp (hM N)
    batchEmp hM X N n ω = empiricalMeasureOfFintype (fun m ↦ X N n m ω) := by
  rfl

/-- Doubly empirical measure `Λ̂_{N, M N}` for uniform batch sizes `M : ℕ → ℕ`. -/
noncomputable def doublyEmp {V Ω : Type*} [MeasurableSpace V]
    {M : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (X : (N : ℕ) → Fin N → Fin (M N) → Ω → V)
    (N : ℕ) (ω : Ω) : ProbabilityMeasure (ProbabilityMeasure V) :=
  doublyEmpVar (fun N _ ↦ hM N) X N ω

/-- Definitional unfolding of `doublyEmp`. -/
theorem doublyEmp_def {V Ω : Type*} [MeasurableSpace V]
    {M : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (X : (N : ℕ) → Fin N → Fin (M N) → Ω → V) :
    doublyEmp hM X = doublyEmpVar (fun N _ ↦ hM N) X := by
  rfl

/-- Simplification of `doublyEmp` for `0 < N`. -/
@[simp]
theorem doublyEmp_of_pos {V Ω : Type*} [MeasurableSpace V]
    {M : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (X : (N : ℕ) → Fin N → Fin (M N) → Ω → V)
    {N : ℕ} (hN : 0 < N) (ω : Ω) :
    let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    doublyEmp hM X N ω = empiricalMeasureOfFintype (fun n ↦ batchEmp hM X N n ω) := by
  rw [doublyEmp_def, doublyEmpVar_of_pos _ _ hN]
  rfl

/-- Minimum batch size `min_{n < N} M_{N, n}` for `0 < N` (`0` at `N = 0`). -/
def minBatchSize (M : (N : ℕ) → Fin N → ℕ) (N : ℕ) : ℕ :=
  if hN : 0 < N then
    (Finset.univ : Finset (Fin N)).inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (M N)
  else 0

/-- Definitional unfolding of `minBatchSize`. -/
theorem minBatchSize_def (M : (N : ℕ) → Fin N → ℕ) (N : ℕ) :
    minBatchSize M N =
      if hN : 0 < N then
        (Finset.univ : Finset (Fin N)).inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (M N)
      else 0 := by
  rfl

/-- Every batch size `M N n` (`0 < N`) is at least `minBatchSize M N`. -/
theorem minBatchSize_le {M : (N : ℕ) → Fin N → ℕ} {N : ℕ} (hN : 0 < N) (n : Fin N) :
    minBatchSize M N ≤ M N n := by
  dsimp only [minBatchSize]; split_ifs; exact Finset.inf'_le (M N) (Finset.mem_univ n)

/-- If `∀ N n, 0 < M N n` and `0 < N`, then `0 < minBatchSize M N`. -/
theorem minBatchSize_pos {M : (N : ℕ) → Fin N → ℕ} (hM : ∀ N n, 0 < M N n)
    {N : ℕ} (hN : 0 < N) : 0 < minBatchSize M N := by
  dsimp only [minBatchSize]; split_ifs; exact (Finset.lt_inf'_iff _).2 fun n _ ↦ hM N n

/-- For uniform batch sizes `M : ℕ → ℕ`, `minBatchSize (fun N _ ↦ M N) N = M N` when `0 < N`. -/
@[simp]
theorem minBatchSize_const (M : ℕ → ℕ) {N : ℕ} (hN : 0 < N) :
    minBatchSize (fun N _ ↦ M N) N = M N := by
  dsimp only [minBatchSize]; split_ifs; exact Finset.inf'_const _ _

private lemma compactSpace_weakStarMMD (V : Type*) [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] :
    @CompactSpace (ProbabilityMeasure V)
      (weakStarMMDMetricSpace V).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
  (metricSpace_topology_eq V).symm ▸ (inferInstance : CompactSpace (ProbabilityMeasure V))

private lemma secondCountable_weakStarMMD (V : Type*) [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] :
    @SecondCountableTopology (ProbabilityMeasure V)
      (weakStarMMDMetricSpace V).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
  (metricSpace_topology_eq V).symm ▸
    (inferInstance : SecondCountableTopology (ProbabilityMeasure V))

private lemma borelSpace_weakStarMMD (V : Type*) [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] :
    @BorelSpace (ProbabilityMeasure V)
      (weakStarMMDMetricSpace V).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ :=
  (metricSpace_topology_eq V).symm ▸ (inferInstance : BorelSpace (ProbabilityMeasure V))

private lemma polishSpace_weakStarMMD (V : Type*) [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] :
    @PolishSpace (ProbabilityMeasure V)
      (weakStarMMDMetricSpace V).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
  let _ := weakStarMMDMetricSpace V
  have _ := compactSpace_weakStarMMD V
  have _ := secondCountable_weakStarMMD V
  inferInstance

private lemma separable_weakStarMMD (V : Type*) [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] :
    @SeparableSpace (ProbabilityMeasure V)
      (weakStarMMDMetricSpace V).toUniformSpace.toTopologicalSpace :=
  let _ := weakStarMMDMetricSpace V
  have _ := secondCountable_weakStarMMD V
  inferInstance

private lemma measurable_edist_weakStarMMD (V : Type*) [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] :
    let _ := weakStarMMDMetricSpace V
    Measurable (fun z : ProbabilityMeasure V × ProbabilityMeasure V ↦ edist z.1 z.2) :=
  measurable_edist_of_separable_borel (weakStarMMDMetricSpace V)
    (separable_weakStarMMD V) (borelSpace_weakStarMMD V)

private lemma kernelMMD_weakStar_le_two {V : Type*} [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] (ν₁ ν₂ : ProbabilityMeasure V) :
    kernelMMD (posSemidef_weakStarSeriesKernel V) ν₁ ν₂ ≤ 2 := by
  have hsq : (kernelMMD (posSemidef_weakStarSeriesKernel V) ν₁ ν₂) ^ 2 ≤ 2 ^ 2 := by
    rw [kernelMMD_weakStarSeriesKernel_sq_eq_tsum]
    have hsum_half : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) := by
      simpa [pow_succ, one_div] using summable_geometric_two.mul_right (2⁻¹ : ℝ)
    have htsum_half : ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) = 1 := by
      simp_rw [pow_succ, tsum_mul_right, ← one_div, tsum_geometric_two]; norm_num
    have hle (n : ℕ) : (2⁻¹ : ℝ) ^ (n + 1) *
        (∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(ν₁ : Measure V) -
          ∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(ν₂ : Measure V)) ^ 2 ≤
        (2⁻¹ : ℝ) ^ (n + 1) * 4 := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _)
      have hbd (ρ : ProbabilityMeasure V) :
          |∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(ρ : Measure V)| ≤ 1 := by
        have h := norm_integral_le_of_norm_le_const (μ := (ρ : Measure V))
          (f := fun x ↦ normalizedTestFn (weakStarTestSeq V) n x) (C := 1)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs]
            exact abs_normalizedTestFn_apply_le_one (weakStarTestSeq V) n x)
        simpa [Real.norm_eq_abs] using h
      have habs : |∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(ν₁ : Measure V) -
          ∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(ν₂ : Measure V)| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [hbd ν₁, hbd ν₂])
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact sq_le_sq' (by linarith [abs_le.1 habs]) (abs_le.1 habs).2
    have hsumm : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) *
        (∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(ν₁ : Measure V) -
          ∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(ν₂ : Measure V)) ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle (hsum_half.mul_right 4)
    refine (hsumm.tsum_le_tsum hle (hsum_half.mul_right 4)).trans_eq ?_
    rw [tsum_mul_right, htsum_half]; norm_num
  nlinarith [kernelMMD_nonneg (posSemidef_weakStarSeriesKernel V) ν₁ ν₂]

private lemma wassersteinEDist_one_weakStar_le_two {V : Type*} [MetricSpace V]
    [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (α β : Measure (ProbabilityMeasure V)) [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    let _ := weakStarMMDMetricSpace V
    wassersteinEDist 1 α β ≤ ENNReal.ofReal 2 := by
  let _ := weakStarMMDMetricSpace V
  refine (TauCeti.wassersteinEDist_le (TauCeti.isCoupling_prod α β) 1).trans ?_
  rw [eLpNorm_one_eq_lintegral_eNorm (measurable_edist_weakStarMMD V).aestronglyMeasurable]
  refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal 2) fun z ↦ ?_).trans_eq (by simp)
  rw [eNorm_eq_self, edist_dist, weakStarMMDMetricSpace_dist]
  exact ENNReal.ofReal_le_ofReal (kernelMMD_weakStar_le_two z.1 z.2)

private lemma wassersteinEDist_one_weakStar_toReal_le_two {V : Type*} [MetricSpace V]
    [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (α β : Measure (ProbabilityMeasure V)) [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    let _ := weakStarMMDMetricSpace V
    (wassersteinEDist 1 α β).toReal ≤ 2 :=
  ENNReal.toReal_le_of_le_ofReal (by norm_num) (wassersteinEDist_one_weakStar_le_two α β)

private lemma wassersteinEDist_one_weakStar_ne_top {V : Type*} [MetricSpace V]
    [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (α β : Measure (ProbabilityMeasure V)) [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    let _ := weakStarMMDMetricSpace V
    wassersteinEDist 1 α β ≠ ∞ :=
  ((wassersteinEDist_one_weakStar_le_two α β).trans_lt ENNReal.ofReal_lt_top).ne

private lemma wassersteinEDist_triangle_weakStar {V : Type*} [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] (α β γ : Measure (ProbabilityMeasure V))
    [IsProbabilityMeasure β] :
    let _ := weakStarMMDMetricSpace V
    wassersteinEDist 1 α γ ≤ wassersteinEDist 1 α β + wassersteinEDist 1 β γ :=
  let _ := weakStarMMDMetricSpace V
  let _ : TopologicalSpace (ProbabilityMeasure V) :=
    (weakStarMMDMetricSpace V).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have _ : StandardBorelSpace (ProbabilityMeasure V) :=
    let _ := borelSpace_weakStarMMD V
    let _ := polishSpace_weakStarMMD V
    inferInstance
  TauCeti.wassersteinEDist_triangle (measurable_edist_weakStarMMD V) le_rfl α β γ

private lemma wassersteinEDist_one_weakStar_toReal_triangle {V : Type*} [MetricSpace V]
    [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (α β γ : Measure (ProbabilityMeasure V))
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure γ] :
    let _ := weakStarMMDMetricSpace V
    (wassersteinEDist 1 α γ).toReal ≤
      (wassersteinEDist 1 α β).toReal + (wassersteinEDist 1 β γ).toReal := by
  let _ := weakStarMMDMetricSpace V
  have h1 := wassersteinEDist_one_weakStar_ne_top α β
  have h2 := wassersteinEDist_one_weakStar_ne_top β γ
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩)
    (wassersteinEDist_triangle_weakStar α β γ)).trans_eq (ENNReal.toReal_add h1 h2)

private noncomputable def empPop {V Ω : Type*} [MeasurableSpace V]
    (μ : ℕ → Ω → ProbabilityMeasure V) (N : ℕ) (ω : Ω) :
    ProbabilityMeasure (ProbabilityMeasure V) :=
  if hN : 0 < N then
    let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    empiricalMeasureOfFintype (fun n : Fin N ↦ μ n ω)
  else diracProba (μ 0 ω)

private lemma empPop_of_pos {V Ω : Type*} [MeasurableSpace V]
    (μ : ℕ → Ω → ProbabilityMeasure V) {N : ℕ} (hN : 0 < N) (ω : Ω) :
    let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    empPop μ N ω = empiricalMeasureOfFintype (fun n : Fin N ↦ μ n ω) := by
  dsimp only [empPop]; split_ifs; rfl

private lemma measurable_empPop {V Ω : Type*} [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Ω]
    (μ : ℕ → Ω → ProbabilityMeasure V) (hμ_meas : ∀ i, Measurable (μ i)) (N : ℕ) :
    Measurable (empPop μ N) := by
  by_cases hN : 0 < N
  · have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    rw [show empPop μ N = fun ω ↦ empiricalMeasureOfFintype (fun n : Fin N ↦ μ n ω) from
      funext fun ω ↦ empPop_of_pos μ hN ω]
    exact TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp
      (Measurable.of_eval fun n ↦ hμ_meas n)
  · rw [show empPop μ N = fun ω ↦ diracProba (μ 0 ω) from
      funext fun ω ↦ by dsimp only [empPop]; split_ifs; rfl]
    exact continuous_diracProba.measurable.comp (hμ_meas 0)

private lemma measurable_batchEmpVar {V Ω : Type*}
    [MeasurableSpace V] [MeasurableSpace Ω]
    {M : (N : ℕ) → Fin N → ℕ} (hM : ∀ N n, 0 < M N n)
    (X : (N : ℕ) → (n : Fin N) → Fin (M N n) → Ω → V)
    (hX : ∀ N n m, Measurable (X N n m)) (N : ℕ) (n : Fin N) :
    Measurable (batchEmpVar hM X N n) := by
  have _ : Nonempty (Fin (M N n)) := Fin.pos_iff_nonempty.mp (hM N n)
  exact TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp
    (Measurable.of_eval (hX N n))

private lemma measurable_doublyEmpVar {V Ω : Type*} [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Ω]
    {M : (N : ℕ) → Fin N → ℕ} (hM : ∀ N n, 0 < M N n)
    (X : (N : ℕ) → (n : Fin N) → Fin (M N n) → Ω → V)
    (hX : ∀ N n m, Measurable (X N n m)) (N : ℕ) :
    Measurable (doublyEmpVar hM X N) := by
  by_cases hN : 0 < N
  · have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    rw [show doublyEmpVar hM X N =
        fun ω ↦ empiricalMeasureOfFintype (fun n : Fin N ↦ batchEmpVar hM X N n ω) from
      funext fun ω ↦ doublyEmpVar_of_pos hM X hN ω]
    exact TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp
      (Measurable.of_eval (measurable_batchEmpVar hM X hX N))
  · rw [show doublyEmpVar hM X N =
        fun ω ↦ diracProba (batchEmpVar hM X 1 ⟨0, Nat.zero_lt_one⟩ ω) from
      funext fun ω ↦ by dsimp only [doublyEmpVar]; split_ifs; rfl]
    exact continuous_diracProba.measurable.comp
      (measurable_batchEmpVar hM X hX 1 ⟨0, Nat.zero_lt_one⟩)

private lemma integrable_wassersteinEDist_one_weakStar {V Ω : Type*} [MetricSpace V]
    [CompactSpace V] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f g : Ω → ProbabilityMeasure (ProbabilityMeasure V)}
    (hf : Measurable f) (hg : Measurable g) :
    let _ := weakStarMMDMetricSpace V
    Integrable (fun ω ↦ (wassersteinEDist 1
      (f ω : Measure (ProbabilityMeasure V))
      (g ω : Measure (ProbabilityMeasure V))).toReal) P :=
  let _ := weakStarMMDMetricSpace V
  let _ : TopologicalSpace (ProbabilityMeasure V) :=
    (weakStarMMDMetricSpace V).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have _ := borelSpace_weakStarMMD V
  have _ := polishSpace_weakStarMMD V
  Integrable.of_bound
    (((TauCeti.measurable_wassersteinEDist 1).comp
      (hf.prodMk hg)).ennreal_toReal).aestronglyMeasurable
    2 (ae_of_all P fun _ ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact wassersteinEDist_one_weakStar_toReal_le_two _ _)

private lemma continuous_kernelMMD_empirical {V : Type*} [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] (m : ℕ) [Nonempty (Fin m)] :
    Continuous (fun p : ProbabilityMeasure V × (Fin m → V) ↦
      kernelMMD (posSemidef_weakStarSeriesKernel V) p.1 (empiricalMeasureOfFintype p.2)) :=
  (continuous_kernelMMD (posSemidef_weakStarSeriesKernel V)
    (continuous_weakStarSeriesKernel V)).comp
    (continuous_fst.prodMk
      (TauCeti.Probability.continuous_empiricalMeasureOfFintype.comp continuous_snd))

private lemma integral_kernelMMD_batchEmpVar_le {V Ω : Type*} [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] (Λ : ProbabilityMeasure (ProbabilityMeasure V))
    [MeasurableSpace Ω] (P : Measure Ω)
    {M : (N : ℕ) → Fin N → ℕ} (hM : ∀ N n, 0 < M N n)
    (μ : ℕ → Ω → ProbabilityMeasure V) (hμ_meas : ∀ i, Measurable (μ i))
    (X : (N : ℕ) → (n : Fin N) → Fin (M N n) → Ω → V) (hX_meas : ∀ N n m, Measurable (X N n m))
    (hX_joint : ∀ N, 0 < N → ∀ n : Fin N,
      P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
        (Λ : Measure (ProbabilityMeasure V)) ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N n))
    {N : ℕ} (hN : 0 < N) (n : Fin N) :
    ∫ ω, kernelMMD (posSemidef_weakStarSeriesKernel V) (μ n ω) (batchEmpVar hM X N n ω) ∂P ≤
      Real.sqrt (1 / (M N n : ℝ)) := by
  have hm : 0 < M N n := hM N n
  have _ : Nonempty (Fin (M N n)) := Fin.pos_iff_nonempty.mp hm
  let F : ProbabilityMeasure V × (Fin (M N n) → V) → ℝ := fun p ↦
    kernelMMD (posSemidef_weakStarSeriesKernel V) p.1 (empiricalMeasureOfFintype p.2)
  have hF_meas : Measurable F := (continuous_kernelMMD_empirical (M N n)).measurable
  have hF_bd (p : ProbabilityMeasure V × (Fin (M N n) → V)) : ‖F p‖ ≤ 2 := by
    rw [Real.norm_of_nonneg (kernelMMD_nonneg _ _ _)]
    exact kernelMMD_weakStar_le_two _ _
  let φ : Ω → ProbabilityMeasure V × (Fin (M N n) → V) :=
    fun ω ↦ (μ n ω, fun m ↦ X N n m ω)
  have hφ_meas : Measurable φ := (hμ_meas n).prodMk (Measurable.of_eval (hX_meas N n))
  have hF_int : Integrable F ((Λ : Measure (ProbabilityMeasure V)) ⊗ₘ
      TauCeti.MeasureTheory.iidBlockKernel (M N n)) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 2 (ae_of_all _ hF_bd)
  have hmap_int : ∫ ω, F (φ ω) ∂P = ∫ p, F p ∂(P.map φ) :=
    (integral_map hφ_meas.aemeasurable hF_meas.aestronglyMeasurable).symm
  have hlhs : ∫ ω, kernelMMD (posSemidef_weakStarSeriesKernel V) (μ n ω)
      (batchEmpVar hM X N n ω) ∂P =
      ∫ ν, (∫ x : Fin (M N n) → V, F (ν, x)
        ∂(TauCeti.MeasureTheory.iidBlockKernel (M N n) ν))
        ∂(Λ : Measure (ProbabilityMeasure V)) := by
    change ∫ ω, F (φ ω) ∂P = _
    rw [hmap_int, hX_joint N hN n, Measure.integral_compProd hF_int]
  rw [hlhs]
  have hinner (ν : ProbabilityMeasure V) :
      ∫ x : Fin (M N n) → V, F (ν, x) ∂(TauCeti.MeasureTheory.iidBlockKernel (M N n) ν) ≤
        Real.sqrt (1 / (M N n : ℝ)) := by
    rw [TauCeti.MeasureTheory.iidBlockKernel_apply, ProbabilityMeasure.toMeasure_pi]
    exact integral_kernelMMD_empirical_le (posSemidef_weakStarSeriesKernel V)
      (continuous_weakStarSeriesKernel V) (fun x ↦ (weakStarSeriesKernel_diag_le_one V x).2)
      ν (M N n) hm (fun j ↦ measurable_pi_apply j)
      (ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id))
      (fun j ↦ (MeasureTheory.measurePreserving_eval _ j).map_eq)
  have hint_inner : Integrable (fun ν ↦ ∫ x : Fin (M N n) → V, F (ν, x)
      ∂(TauCeti.MeasureTheory.iidBlockKernel (M N n) ν))
      (Λ : Measure (ProbabilityMeasure V)) :=
    hF_int.integral_compProd
  refine (integral_mono hint_inner (integrable_const _) hinner).trans_eq ?_
  simp

private lemma measureReal_kernelMMD_batchEmpVar_ge_le {V Ω : Type*} [MetricSpace V]
    [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (Λ : ProbabilityMeasure (ProbabilityMeasure V))
    [MeasurableSpace Ω] (P : Measure Ω)
    {M : (N : ℕ) → Fin N → ℕ} (hM : ∀ N n, 0 < M N n)
    (μ : ℕ → Ω → ProbabilityMeasure V) (hμ_meas : ∀ i, Measurable (μ i))
    (X : (N : ℕ) → (n : Fin N) → Fin (M N n) → Ω → V) (hX_meas : ∀ N n m, Measurable (X N n m))
    (hX_joint : ∀ N, 0 < N → ∀ n : Fin N,
      P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
        (Λ : Measure (ProbabilityMeasure V)) ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N n))
    {N : ℕ} (hN : 0 < N) (n : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t + Real.sqrt (1 / (M N n : ℝ)) ≤
        kernelMMD (posSemidef_weakStarSeriesKernel V) (μ n ω) (batchEmpVar hM X N n ω)} ≤
      Real.exp (-(M N n : ℝ) * t ^ 2 / 2) := by
  have hm : 0 < M N n := hM N n
  have _ : Nonempty (Fin (M N n)) := Fin.pos_iff_nonempty.mp hm
  let F : ProbabilityMeasure V × (Fin (M N n) → V) → ℝ := fun p ↦
    kernelMMD (posSemidef_weakStarSeriesKernel V) p.1 (empiricalMeasureOfFintype p.2)
  have hF_meas : Measurable F := (continuous_kernelMMD_empirical (M N n)).measurable
  let S : Set (ProbabilityMeasure V × (Fin (M N n) → V)) :=
    {p | t + Real.sqrt (1 / (M N n : ℝ)) ≤ F p}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const hF_meas
  let φ : Ω → ProbabilityMeasure V × (Fin (M N n) → V) :=
    fun ω ↦ (μ n ω, fun m ↦ X N n m ω)
  have hφ_meas : Measurable φ := (hμ_meas n).prodMk (Measurable.of_eval (hX_meas N n))
  have hpre : {ω | t + Real.sqrt (1 / (M N n : ℝ)) ≤
      kernelMMD (posSemidef_weakStarSeriesKernel V) (μ n ω) (batchEmpVar hM X N n ω)} =
      φ ⁻¹' S := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, F, φ, batchEmpVar_apply]
  have hker_le (ν : ProbabilityMeasure V) :
      (TauCeti.MeasureTheory.iidBlockKernel (M N n) ν) (Prod.mk ν ⁻¹' S) ≤
        ENNReal.ofReal (Real.exp (-(M N n : ℝ) * t ^ 2 / 2)) := by
    let Ppi : Measure (Fin (M N n) → V) := Measure.pi (fun _ : Fin (M N n) ↦ (ν : Measure V))
    have hmean : (∫ x', kernelMMD (posSemidef_weakStarSeriesKernel V) ν
        (empiricalMeasureOfFintype x') ∂Ppi) ≤ Real.sqrt (1 / (M N n : ℝ)) :=
      integral_kernelMMD_empirical_le (posSemidef_weakStarSeriesKernel V)
        (continuous_weakStarSeriesKernel V) (fun x ↦ (weakStarSeriesKernel_diag_le_one V x).2)
        ν (M N n) hm (fun j ↦ measurable_pi_apply j)
        (ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id))
        (fun j ↦ (MeasureTheory.measurePreserving_eval _ j).map_eq)
    have hsub : Prod.mk ν ⁻¹' S ⊆ {x : Fin (M N n) → V | t + (∫ x', kernelMMD
        (posSemidef_weakStarSeriesKernel V) ν (empiricalMeasureOfFintype x') ∂Ppi) ≤
        kernelMMD (posSemidef_weakStarSeriesKernel V) ν (empiricalMeasureOfFintype x)} := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, F] at hx ⊢
      linarith
    have htail := measureReal_kernelMMD_empirical_pi_ge_le (posSemidef_weakStarSeriesKernel V)
      (continuous_weakStarSeriesKernel V) one_pos
      (fun x ↦ (weakStarSeriesKernel_diag_le_one V x).2) ν (M N n) hm ht
    simp only [mul_one] at htail
    rw [TauCeti.MeasureTheory.iidBlockKernel_apply, ProbabilityMeasure.toMeasure_pi]
    change Ppi (Prod.mk ν ⁻¹' S) ≤ _
    calc Ppi (Prod.mk ν ⁻¹' S)
        ≤ Ppi {x | t + (∫ x', kernelMMD (posSemidef_weakStarSeriesKernel V) ν
            (empiricalMeasureOfFintype x') ∂Ppi) ≤
            kernelMMD (posSemidef_weakStarSeriesKernel V) ν (empiricalMeasureOfFintype x)} :=
          measure_mono hsub
      _ = ENNReal.ofReal (Ppi.real {x | t + (∫ x', kernelMMD (posSemidef_weakStarSeriesKernel V)
            ν (empiricalMeasureOfFintype x') ∂Ppi) ≤
            kernelMMD (posSemidef_weakStarSeriesKernel V) ν (empiricalMeasureOfFintype x)}) :=
          (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (Real.exp (-(M N n : ℝ) * t ^ 2 / 2)) := ENNReal.ofReal_le_ofReal htail
  rw [hpre, Measure.real_def, ← Measure.map_apply hφ_meas hS_meas, hX_joint N hN n,
    Measure.compProd_apply hS_meas]
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ?_
  calc ∫⁻ ν, (TauCeti.MeasureTheory.iidBlockKernel (M N n) ν) (Prod.mk ν ⁻¹' S)
        ∂(Λ : Measure (ProbabilityMeasure V))
      ≤ ∫⁻ _ν, ENNReal.ofReal (Real.exp (-(M N n : ℝ) * t ^ 2 / 2))
          ∂(Λ : Measure (ProbabilityMeasure V)) := lintegral_mono hker_le
    _ = ENNReal.ofReal (Real.exp (-(M N n : ℝ) * t ^ 2 / 2)) := by simp

private lemma empPop_tendsto_w1_ae {V Ω : Type*} [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] (Λ : ProbabilityMeasure (ProbabilityMeasure V))
    [MeasurableSpace Ω] (P : Measure Ω)
    (μ : ℕ → Ω → ProbabilityMeasure V) (hμ_meas : ∀ i, Measurable (μ i))
    (hμ_indep : iIndepFun μ P)
    (hμ_law : ∀ i, P.map (μ i) = (Λ : Measure (ProbabilityMeasure V))) :
    let _ := weakStarMMDMetricSpace V
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (wassersteinEDist 1
        (empPop μ N ω : Measure (ProbabilityMeasure V))
        (Λ : Measure (ProbabilityMeasure V))).toReal) atTop (𝓝 0) := by
  let _ := weakStarMMDMetricSpace V
  let _ : TopologicalSpace (ProbabilityMeasure V) :=
    (weakStarMMDMetricSpace V).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have _ := compactSpace_weakStarMMD V
  have _ := secondCountable_weakStarMMD V
  have _ := borelSpace_weakStarMMD V
  have hhasLaw (i : ℕ) : HasLaw (μ i) (Λ : Measure (ProbabilityMeasure V)) P :=
    ⟨(hμ_meas i).aemeasurable, hμ_law i⟩
  have hvar := TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae (p := 1) one_ne_zero
    ENNReal.one_ne_top (WassersteinCompact.hasFiniteMoment_of_compactSpace 1 Λ) hμ_indep hhasLaw
  filter_upwards [hvar] with ω hω
  have hshift : Tendsto (fun k : ℕ ↦ (wassersteinEDist 1
      (empiricalMeasure (fun i ↦ μ i ω) k : Measure (ProbabilityMeasure V))
      (Λ : Measure (ProbabilityMeasure V))).toReal) atTop (𝓝 0) := by
    have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hω
    simpa only [Function.comp_def, ENNReal.toReal_zero] using hcomp
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hshift.congr fun k ↦ ?_
  have hk : 0 < k + 1 := Nat.succ_pos k
  have _ : Nonempty (Fin (k + 1)) := Fin.pos_iff_nonempty.mp hk
  rw [empPop_of_pos μ hk]
  congr 2
  rw [empiricalMeasure_toMeasure, empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  symm
  convert Fin.sum_univ_eq_sum_range
    (fun i : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (μ i ω)) (k + 1) using 1

private lemma empPop_tendsto_w1_integral {V Ω : Type*} [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] (Λ : ProbabilityMeasure (ProbabilityMeasure V))
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : ℕ → Ω → ProbabilityMeasure V) (hμ_meas : ∀ i, Measurable (μ i))
    (hμ_indep : iIndepFun μ P)
    (hμ_law : ∀ i, P.map (μ i) = (Λ : Measure (ProbabilityMeasure V))) :
    let _ := weakStarMMDMetricSpace V
    Tendsto (fun N : ℕ ↦ ∫ ω, (wassersteinEDist 1
        (empPop μ N ω : Measure (ProbabilityMeasure V))
        (Λ : Measure (ProbabilityMeasure V))).toReal ∂P) atTop (𝓝 0) := by
  let _ := weakStarMMDMetricSpace V
  have hlim : Tendsto (fun N : ℕ ↦ ∫ ω, (wassersteinEDist 1
      (empPop μ N ω : Measure (ProbabilityMeasure V))
      (Λ : Measure (ProbabilityMeasure V))).toReal ∂P) atTop (𝓝 (∫ _ω, (0 : ℝ) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
      (fun N ↦ (integrable_wassersteinEDist_one_weakStar P
        (measurable_empPop μ hμ_meas N) measurable_const).aestronglyMeasurable)
      (integrable_const 2)
      (fun N ↦ ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact wassersteinEDist_one_weakStar_toReal_le_two _ _)
      (empPop_tendsto_w1_ae Λ P μ hμ_meas hμ_indep hμ_law)
  simpa using hlim

private lemma tendsto_subseq_ae_of_tendsto_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} (hW_nn : ∀ N ω, 0 ≤ W N ω)
    (hW_int : ∀ N, Integrable (W N) P) (hW_lim : Tendsto (fun N ↦ ∫ ω, W N ω ∂P) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, Tendsto (fun k ↦ W (φ k) ω) atTop (𝓝 0) := by
  have hex : ∀ k n : ℕ, ∃ m > n, ∫ ω, W m ω ∂P ≤ (4 : ℝ)⁻¹ ^ k := fun k n ↦ by
    have hev := (hW_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹ ^ k))).and
      (eventually_gt_atTop n)
    exact hev.exists.imp fun m hm ↦ ⟨hm.2, hm.1.le⟩
  choose g hg_gt hg_le using hex
  let φ : ℕ → ℕ := Nat.rec (g 0 0) (fun k acc ↦ g (k + 1) acc)
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hg_gt (k + 1) (φ k)
  have hφ_le (k : ℕ) : ∫ ω, W (φ k) ω ∂P ≤ (4 : ℝ)⁻¹ ^ k := by
    cases k <;> [exact hg_le 0 0; exact hg_le _ _]
  let E : ℕ → Set Ω := fun k ↦ {ω | (2 : ℝ)⁻¹ ^ k ≤ W (φ k) ω}
  have hE_le (k : ℕ) : P.real (E k) ≤ (2 : ℝ)⁻¹ ^ k := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ hW_nn (φ k) ω)
      (hW_int (φ k)) ((2 : ℝ)⁻¹ ^ k)
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    calc P.real (E k)
        ≤ (∫ ω, W (φ k) ω ∂P) / (2 : ℝ)⁻¹ ^ k := (le_div_iff₀' hpos).2 hmk
      _ ≤ ((4 : ℝ)⁻¹ ^ k) / (2 : ℝ)⁻¹ ^ k := div_le_div_of_nonneg_right (hφ_le k) hpos.le
      _ = (2 : ℝ)⁻¹ ^ k := by
          rw [show (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ by norm_num, mul_pow,
            mul_div_cancel_right₀ _ hpos.ne']
  have hsumm : Summable (fun k ↦ P.real (E k)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hE_le
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hbc : P (limsup E atTop) = 0 :=
    ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal hsumm
  have hae_not : ∀ᵐ ω ∂P, ω ∉ limsup E atTop := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hbc
  refine ⟨φ, hφ_strict, ?_⟩
  have hae : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, W (φ k) ω < (2 : ℝ)⁻¹ ^ k := by
    filter_upwards [hae_not] with ω hω
    rw [limsup_eq_iInf_iSup_of_nat] at hω
    change ¬ (ω ∈ ⨅ n, ⨆ i ≥ n, E i) at hω
    simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion,
      not_forall, not_exists] at hω
    obtain ⟨K, hK⟩ := hω
    exact eventually_atTop.2 ⟨K, fun k hk ↦ lt_of_not_ge (hK k hk)⟩
  have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [hae] with ω hω
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Eventually.of_forall fun k ↦ hW_nn (φ k) ω) (hω.mono fun _ h ↦ h.le)

private lemma tendsto_probabilityMeasure_of_tendsto_w1_weakStar {V : Type*} [MetricSpace V]
    [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {μs : ℕ → ProbabilityMeasure (ProbabilityMeasure V)}
    {Λ : ProbabilityMeasure (ProbabilityMeasure V)}
    (h : let _ := weakStarMMDMetricSpace V
      Tendsto (fun k ↦ (wassersteinEDist 1 (μs k : Measure (ProbabilityMeasure V))
        (Λ : Measure (ProbabilityMeasure V))).toReal) atTop (𝓝 0)) :
    Tendsto μs atTop (𝓝 Λ) := by
  let _ := weakStarMMDMetricSpace V
  let _ : TopologicalSpace (ProbabilityMeasure V) :=
    (weakStarMMDMetricSpace V).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have _ := compactSpace_weakStarMMD V
  have _ := secondCountable_weakStarMMD V
  have _ := borelSpace_weakStarMMD V
  let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let νs (k : ℕ) : WassersteinSpace 1 (ProbabilityMeasure V) :=
    WassersteinSpace.mk (μs k) (WassersteinCompact.hasFiniteMoment_of_compactSpace 1 _)
  let ν₀ : WassersteinSpace 1 (ProbabilityMeasure V) :=
    WassersteinSpace.mk Λ (WassersteinCompact.hasFiniteMoment_of_compactSpace 1 _)
  have hlim : Tendsto νs atTop (𝓝 ν₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    refine (h.eventually (gt_mem_nhds hε)).mono fun k hk ↦ ?_
    simpa [WassersteinSpace.dist_def, νs, ν₀] using hk
  have hconv := (WassersteinCompact.tendsto_wassersteinSpace_iff_tendsto_probabilityMeasure
    (X := ProbabilityMeasure V) ENNReal.one_ne_top).1 hlim
  simp only [νs, ν₀, WassersteinSpace.coe_mk] at hconv
  convert hconv
  exact (metricSpace_topology_eq V).symm

/-- **Iterated Glivenko–Cantelli Theorem, Part 1 (variable batch sizes, `main.tex:871-892`)**:
if `min_{n < N} M_{N,n} → ∞`, then for the weak-* metrizing metric `weakStarMMDMetricSpace V`,
`W₁(Λ̂_{N,M}, Λ) → 0` in `L¹` and in probability, and there exists a deterministic subsequence
along which `Λ̂_{N,M} ⇀* Λ` almost surely. -/
theorem iterated_glivenko_cantelli_part1_var
    {V Ω : Type*} [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (Λ : ProbabilityMeasure (ProbabilityMeasure V))
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M : (N : ℕ) → Fin N → ℕ} (hM : ∀ N n, 0 < M N n)
    (hM_top : Tendsto (minBatchSize M) atTop atTop)
    (μ : ℕ → Ω → ProbabilityMeasure V) (hμ_meas : ∀ i, Measurable (μ i))
    (hμ_indep : iIndepFun μ P) (hμ_law : ∀ i, P.map (μ i) = (Λ : Measure (ProbabilityMeasure V)))
    (X : (N : ℕ) → (n : Fin N) → Fin (M N n) → Ω → V) (hX_meas : ∀ N n m, Measurable (X N n m))
    (hX_joint : ∀ N, 0 < N → ∀ n : Fin N,
      P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
        (Λ : Measure (ProbabilityMeasure V)) ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N n)) :
    let _ := weakStarMMDMetricSpace V
    Tendsto (fun N ↦ ∫ ω, (wassersteinEDist 1
        (doublyEmpVar hM X N ω : Measure (ProbabilityMeasure V))
        (Λ : Measure (ProbabilityMeasure V))).toReal ∂P) atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ P.real {ω | ε ≤ (wassersteinEDist 1
        (doublyEmpVar hM X N ω : Measure (ProbabilityMeasure V))
        (Λ : Measure (ProbabilityMeasure V))).toReal}) atTop (𝓝 0)) ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ doublyEmpVar hM X (φ k) ω) atTop (𝓝 Λ)) := by
  let _ := weakStarMMDMetricSpace V
  let W (N : ℕ) (ω : Ω) : ℝ := (wassersteinEDist 1
    (doublyEmpVar hM X N ω : Measure (ProbabilityMeasure V))
    (Λ : Measure (ProbabilityMeasure V))).toReal
  let W_pop (N : ℕ) (ω : Ω) : ℝ := (wassersteinEDist 1
    (empPop μ N ω : Measure (ProbabilityMeasure V)) (Λ : Measure (ProbabilityMeasure V))).toReal
  let W_gap (N : ℕ) (ω : Ω) : ℝ := (wassersteinEDist 1
    (doublyEmpVar hM X N ω : Measure (ProbabilityMeasure V))
    (empPop μ N ω : Measure (ProbabilityMeasure V))).toReal
  have hW_int (N : ℕ) : Integrable (W N) P :=
    integrable_wassersteinEDist_one_weakStar P
      (measurable_doublyEmpVar hM X hX_meas N) measurable_const
  have hWpop_int (N : ℕ) : Integrable (W_pop N) P :=
    integrable_wassersteinEDist_one_weakStar P
      (measurable_empPop μ hμ_meas N) measurable_const
  have hWgap_int (N : ℕ) : Integrable (W_gap N) P :=
    integrable_wassersteinEDist_one_weakStar P
      (measurable_doublyEmpVar hM X hX_meas N) (measurable_empPop μ hμ_meas N)
  have htri (N : ℕ) (ω : Ω) : W N ω ≤ W_gap N ω + W_pop N ω :=
    wassersteinEDist_one_weakStar_toReal_triangle _ _ _
  have hgap_pt {N : ℕ} (hN : 0 < N) (ω : Ω) :
      W_gap N ω ≤ (N : ℝ)⁻¹ * ∑ n : Fin N,
        kernelMMD (posSemidef_weakStarSeriesKernel V) (batchEmpVar hM X N n ω) (μ n ω) := by
    have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    simpa only [W_gap, doublyEmpVar_of_pos hM X hN, empPop_of_pos μ hN,
        weakStarMMDMetricSpace_dist, Fintype.card_fin]
      using dist_w1_empiricalMeasureOfFintype_le (weakStarMMDMetricSpace V)
        (separable_weakStarMMD V) (borelSpace_weakStarMMD V)
        (fun n : Fin N ↦ batchEmpVar hM X N n ω) (fun n : Fin N ↦ μ n ω)
  have hbatch_int {N : ℕ} (hN : 0 < N) (n : Fin N) :
      Integrable (fun ω ↦ kernelMMD (posSemidef_weakStarSeriesKernel V) (μ n ω)
        (batchEmpVar hM X N n ω)) P :=
    Integrable.of_bound
      ((continuous_kernelMMD (posSemidef_weakStarSeriesKernel V)
        (continuous_weakStarSeriesKernel V)).measurable.comp
          ((hμ_meas n).prodMk (measurable_batchEmpVar hM X hX_meas N n))).aestronglyMeasurable
      2 (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (kernelMMD_nonneg _ _ _)]
        exact kernelMMD_weakStar_le_two _ _)
  have hgap_exp {N : ℕ} (hN : 0 < N) :
      ∫ ω, W_gap N ω ∂P ≤ Real.sqrt (1 / (minBatchSize M N : ℝ)) := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hint_rhs : Integrable (fun ω ↦ (N : ℝ)⁻¹ * ∑ n : Fin N,
        kernelMMD (posSemidef_weakStarSeriesKernel V) (μ n ω) (batchEmpVar hM X N n ω)) P :=
      (integrable_finsetSum Finset.univ fun n _ ↦ hbatch_int hN n).const_mul _
    calc ∫ ω, W_gap N ω ∂P
        ≤ ∫ ω, (N : ℝ)⁻¹ * ∑ n : Fin N, kernelMMD (posSemidef_weakStarSeriesKernel V)
            (μ n ω) (batchEmpVar hM X N n ω) ∂P := by
          refine integral_mono (hWgap_int N) hint_rhs fun ω ↦ ?_
          simpa only [kernelMMD_comm] using hgap_pt hN ω
      _ = (N : ℝ)⁻¹ * ∑ n : Fin N, ∫ ω, kernelMMD (posSemidef_weakStarSeriesKernel V)
            (μ n ω) (batchEmpVar hM X N n ω) ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun n _ ↦ hbatch_int hN n]
      _ ≤ (N : ℝ)⁻¹ * ∑ _n : Fin N, Real.sqrt (1 / (minBatchSize M N : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
          refine (integral_kernelMMD_batchEmpVar_le Λ P hM μ hμ_meas
            X hX_meas hX_joint hN n).trans (Real.sqrt_le_sqrt ?_)
          exact one_div_le_one_div_of_le
            (Nat.cast_pos.2 (minBatchSize_pos hM hN)) (Nat.cast_le.2 (minBatchSize_le hN n))
      _ = Real.sqrt (1 / (minBatchSize M N : ℝ)) := by simp [hN_pos.ne']
  have hsqrt_lim : Tendsto (fun N : ℕ ↦ Real.sqrt (1 / (minBatchSize M N : ℝ))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ 1 / (minBatchSize M N : ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hM_top)).congr
        fun _ ↦ (one_div _).symm
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hinv
  have hgap_lim : Tendsto (fun N ↦ ∫ ω, W_gap N ω ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_lim
      (Eventually.of_forall fun N ↦ integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
      ((eventually_gt_atTop 0).mono fun N hN ↦ hgap_exp hN)
  have hpop_lim : Tendsto (fun N ↦ ∫ ω, W_pop N ω ∂P) atTop (𝓝 0) :=
    empPop_tendsto_w1_integral Λ P μ hμ_meas hμ_indep hμ_law
  have hL1 : Tendsto (fun N ↦ ∫ ω, W N ω ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hgap_lim.add hpop_lim)
      (Eventually.of_forall fun N ↦ integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
      (Eventually.of_forall fun N ↦
        (integral_mono (hW_int N) ((hWgap_int N).add (hWpop_int N)) (htri N)).trans_eq
          (integral_add (hWgap_int N) (hWpop_int N)))
  refine ⟨hL1, fun ε hε ↦ ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hL1.div_const ε)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun N ↦ ?_)
    exact (le_div_iff₀' hε).2 <| mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun _ ↦ ENNReal.toReal_nonneg) (hW_int N) ε
  · obtain ⟨φ, hφ, hae⟩ := tendsto_subseq_ae_of_tendsto_integral P
      (fun _ _ ↦ ENNReal.toReal_nonneg) hW_int hL1
    exact ⟨φ, hφ, hae.mono fun ω hω ↦ tendsto_probabilityMeasure_of_tendsto_w1_weakStar hω⟩

/-- **Iterated Glivenko–Cantelli Theorem, Part 1 (`thm:iterated-glivenko-cantelli`,
`main.tex:871-884`)**: if `M N → ∞`, then for `weakStarMMDMetricSpace V`, `W₁(Λ̂_{N,M}, Λ) → 0`
in `L¹` and in probability, and there exists a deterministic subsequence along which
`Λ̂_{N,M} ⇀* Λ` almost surely. -/
theorem iterated_glivenko_cantelli_part1
    {V Ω : Type*} [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (Λ : ProbabilityMeasure (ProbabilityMeasure V))
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M : ℕ → ℕ} (hM : ∀ N, 0 < M N) (hM_top : Tendsto M atTop atTop)
    (μ : ℕ → Ω → ProbabilityMeasure V) (hμ_meas : ∀ i, Measurable (μ i))
    (hμ_indep : iIndepFun μ P) (hμ_law : ∀ i, P.map (μ i) = (Λ : Measure (ProbabilityMeasure V)))
    (X : (N : ℕ) → Fin N → Fin (M N) → Ω → V) (hX_meas : ∀ N n m, Measurable (X N n m))
    (hX_joint : ∀ N, 0 < N → ∀ n : Fin N,
      P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
        (Λ : Measure (ProbabilityMeasure V)) ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N)) :
    let _ := weakStarMMDMetricSpace V
    Tendsto (fun N ↦ ∫ ω, (wassersteinEDist 1
        (doublyEmp hM X N ω : Measure (ProbabilityMeasure V))
        (Λ : Measure (ProbabilityMeasure V))).toReal ∂P) atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ P.real {ω | ε ≤ (wassersteinEDist 1
        (doublyEmp hM X N ω : Measure (ProbabilityMeasure V))
        (Λ : Measure (ProbabilityMeasure V))).toReal}) atTop (𝓝 0)) ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ doublyEmp hM X (φ k) ω) atTop (𝓝 Λ)) := by
  have hmin : Tendsto (minBatchSize (fun N _ ↦ M N)) atTop atTop :=
    hM_top.congr' ((eventually_gt_atTop 0).mono fun N hN ↦ (minBatchSize_const M hN).symm)
  exact iterated_glivenko_cantelli_part1_var Λ P (fun N _ ↦ hM N) hmin μ hμ_meas hμ_indep hμ_law
    X hX_meas hX_joint

/-- For `c > 0` and `r > 1`, the sequence `N ↦ N * exp (-c * (log N)^r)` is summable. -/
theorem summable_nat_mul_exp_neg_log_rpow {c r : ℝ} (hc : 0 < c) (hr : 1 < r) :
    Summable (fun N : ℕ ↦ (N : ℝ) * Real.exp (-c * (Real.log N) ^ r)) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun N : ℕ ↦ c * (Real.log (N : ℝ)) ^ (r - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.2 hr) |>.comp hlog).const_mul_atTop hc
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((hpow.eventually_ge_atTop 3).and ((hlog.eventually_ge_atTop 1).and (eventually_ge_atTop 2)))
  rw [← summable_nat_add_iff N₀]
  have hsum_inv : Summable (fun k : ℕ ↦ 1 / ((k + N₀ : ℕ) : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).comp_injective fun _ _ h ↦ by omega
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum_inv
  set N := k + N₀
  have hk := hN₀ N (Nat.le_add_left N₀ k)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hk.2.1
  have hrpow_eq : (Real.log (N : ℝ)) ^ r = (Real.log (N : ℝ)) ^ (r - 1) * Real.log (N : ℝ) := by
    conv_rhs => rhs; rw [← Real.rpow_one (Real.log (N : ℝ))]
    rw [← Real.rpow_add hlog_pos]; congr 1; ring
  have h3log : 3 * Real.log (N : ℝ) ≤ c * (Real.log (N : ℝ)) ^ r := by
    rw [hrpow_eq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hk.1 hlog_pos.le
  calc ((k + N₀ : ℕ) : ℝ) * Real.exp (-c * (Real.log ((k + N₀ : ℕ) : ℝ)) ^ r)
      ≤ (N : ℝ) * Real.exp (-(3 * Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hN_pos.le
    _ = (N : ℝ) * ((N : ℝ) ^ (-3 : ℝ)) := by
        rw [show -(3 * Real.log (N : ℝ)) = Real.log (N : ℝ) * (-3) by ring,
          ← Real.rpow_def_of_pos hN_pos]
    _ = 1 / ((k + N₀ : ℕ) : ℝ) ^ 2 := by
        rw [show ((k + N₀ : ℕ) : ℝ) = N from rfl, show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num,
          Real.rpow_intCast, zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]
        field_simp [hN_pos.ne']

/-- **Iterated Glivenko–Cantelli Theorem, Part 2 (variable batch sizes, `main.tex:885-892`)**:
if `∃ C > 0, q > 1` with `min_{n < N} M_{N,n} ≥ C * (log N)^q` eventually, then
`Λ̂_{N,M} ⇀* Λ` almost surely. -/
theorem iterated_glivenko_cantelli_part2_var
    {V Ω : Type*} [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (Λ : ProbabilityMeasure (ProbabilityMeasure V))
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M : (N : ℕ) → Fin N → ℕ} (hM : ∀ N n, 0 < M N n)
    (hM_rate : ∃ C : ℝ, 0 < C ∧ ∃ q : ℝ, 1 < q ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, C * (Real.log N) ^ q ≤ (minBatchSize M N : ℝ))
    (μ : ℕ → Ω → ProbabilityMeasure V) (hμ_meas : ∀ i, Measurable (μ i))
    (hμ_indep : iIndepFun μ P) (hμ_law : ∀ i, P.map (μ i) = (Λ : Measure (ProbabilityMeasure V)))
    (X : (N : ℕ) → (n : Fin N) → Fin (M N n) → Ω → V) (hX_meas : ∀ N n m, Measurable (X N n m))
    (hX_joint : ∀ N, 0 < N → ∀ n : Fin N,
      P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
        (Λ : Measure (ProbabilityMeasure V)) ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N n)) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ doublyEmpVar hM X N ω) atTop (𝓝 Λ) := by
  obtain ⟨C, hC, q, hq, N₀, hN₀⟩ := hM_rate
  let γ : ℝ := (1 - 1 / q) / 4
  have hγ_pos : 0 < γ :=
    div_pos (sub_pos.2 ((div_lt_one (zero_lt_one.trans hq)).2 hq)) (by norm_num)
  have h12γ : 0 < 1 - 2 * γ := by
    have : 1 / q > 0 := one_div_pos.2 (zero_lt_one.trans hq); dsimp only [γ]; linarith
  let r : ℝ := (1 - 2 * γ) * q
  have hr : 1 < r := by
    have hq_ne : q ≠ 0 := (zero_lt_one.trans hq).ne'
    have hr_eq : r = (q + 1) / 2 := by dsimp only [r, γ]; field_simp [hq_ne]; ring
    linarith
  let c₀ : ℝ := C ^ (1 - 2 * γ) / 2
  have hc₀ : 0 < c₀ := by positivity
  let t : ℕ → ℝ := fun N ↦ (minBatchSize M N : ℝ) ^ (-γ)
  let A : ℕ → Set Ω := fun N ↦
    if hN : 0 < N then
      ⋃ n : Fin N, {ω | t N + Real.sqrt (1 / (minBatchSize M N : ℝ)) ≤
        kernelMMD (posSemidef_weakStarSeriesKernel V) (μ n ω) (batchEmpVar hM X N n ω)}
    else ∅
  have hA_eq {N : ℕ} (hN : 0 < N) : A N = ⋃ n : Fin N, {ω |
      t N + Real.sqrt (1 / (minBatchSize M N : ℝ)) ≤
        kernelMMD (posSemidef_weakStarSeriesKernel V) (μ n ω) (batchEmpVar hM X N n ω)} := by
    dsimp only [A]; split_ifs; rfl
  have hA_prob (N : ℕ) (hN : max N₀ 3 ≤ N) :
      P.real (A N) ≤ (N : ℝ) * Real.exp (-c₀ * (Real.log N) ^ r) := by
    have hN_pos : 0 < N := lt_of_lt_of_le (by omega) hN
    have hN_N₀ : N₀ ≤ N := (le_max_left _ _).trans hN
    have hN_3 : 3 ≤ N := (le_max_right _ _).trans hN
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hlog_pow_pos : 0 < C * (Real.log (N : ℝ)) ^ q := by positivity
    have hMmin_ge : C * (Real.log (N : ℝ)) ^ q ≤ (minBatchSize M N : ℝ) := hN₀ N hN_N₀
    have hMmin_pos : (0 : ℝ) < minBatchSize M N := Nat.cast_pos.2 (minBatchSize_pos hM hN_pos)
    have hM_rpow : (C * (Real.log (N : ℝ)) ^ q) ^ (1 - 2 * γ) ≤
        (minBatchSize M N : ℝ) ^ (1 - 2 * γ) :=
      Real.rpow_le_rpow hlog_pow_pos.le hMmin_ge h12γ.le
    have hC_rpow : (C * (Real.log (N : ℝ)) ^ q) ^ (1 - 2 * γ) =
        C ^ (1 - 2 * γ) * (Real.log (N : ℝ)) ^ r := by
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg hlog_pos.le _),
        ← Real.rpow_mul hlog_pos.le, mul_comm q (1 - 2 * γ)]
    have hunion : P.real (A N) ≤ ∑ n : Fin N, P.real {ω |
        t N + Real.sqrt (1 / (minBatchSize M N : ℝ)) ≤
          kernelMMD (posSemidef_weakStarSeriesKernel V) (μ n ω) (batchEmpVar hM X N n ω)} := by
      rw [hA_eq hN_pos]; exact measureReal_iUnion_fintype_le _
    refine hunion.trans ?_
    have hterm (n : Fin N) : P.real {ω | t N + Real.sqrt (1 / (minBatchSize M N : ℝ)) ≤
          kernelMMD (posSemidef_weakStarSeriesKernel V) (μ n ω) (batchEmpVar hM X N n ω)} ≤
        Real.exp (-c₀ * (Real.log N) ^ r) := by
      have hsub : {ω | t N + Real.sqrt (1 / (minBatchSize M N : ℝ)) ≤
            kernelMMD (posSemidef_weakStarSeriesKernel V) (μ n ω) (batchEmpVar hM X N n ω)} ⊆
          {ω | t N + Real.sqrt (1 / (M N n : ℝ)) ≤
            kernelMMD (posSemidef_weakStarSeriesKernel V) (μ n ω) (batchEmpVar hM X N n ω)} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have hsq : Real.sqrt (1 / (M N n : ℝ)) ≤ Real.sqrt (1 / (minBatchSize M N : ℝ)) :=
          Real.sqrt_le_sqrt (one_div_le_one_div_of_le hMmin_pos
            (Nat.cast_le.2 (minBatchSize_le hN_pos n)))
        linarith
      have hbound := (measureReal_mono hsub (measure_ne_top P _)).trans
        (measureReal_kernelMMD_batchEmpVar_ge_le Λ P hM μ hμ_meas X hX_meas hX_joint hN_pos n
          (Real.rpow_nonneg hMmin_pos.le _))
      refine hbound.trans (Real.exp_le_exp.2 ?_)
      have hexp1 : -(M N n : ℝ) * (t N) ^ 2 / 2 ≤
          -(minBatchSize M N : ℝ) * (t N) ^ 2 / 2 := by
        have hMle : (minBatchSize M N : ℝ) ≤ M N n := Nat.cast_le.2 (minBatchSize_le hN_pos n)
        linarith [mul_le_mul_of_nonneg_right hMle (sq_nonneg (t N))]
      have ht_eq : (minBatchSize M N : ℝ) * (t N) ^ 2 = (minBatchSize M N : ℝ) ^ (1 - 2 * γ) := by
        dsimp only [t]
        rw [← Real.rpow_natCast ((minBatchSize M N : ℝ) ^ (-γ)) 2, ← Real.rpow_mul hMmin_pos.le]
        conv_lhs => lhs; rw [← Real.rpow_one (minBatchSize M N : ℝ)]
        rw [← Real.rpow_add hMmin_pos]; congr 1; ring
      have hexp2 : -(minBatchSize M N : ℝ) * (t N) ^ 2 / 2 ≤ -c₀ * (Real.log N) ^ r := by
        rw [neg_mul, ht_eq]; dsimp only [c₀]; linarith [hC_rpow ▸ hM_rpow]
      exact hexp1.trans hexp2
    calc ∑ n : Fin N, P.real {ω | t N + Real.sqrt (1 / (minBatchSize M N : ℝ)) ≤
            kernelMMD (posSemidef_weakStarSeriesKernel V) (μ n ω) (batchEmpVar hM X N n ω)}
        ≤ ∑ _n : Fin N, Real.exp (-c₀ * (Real.log N) ^ r) := Finset.sum_le_sum fun n _ ↦ hterm n
      _ = (N : ℝ) * Real.exp (-c₀ * (Real.log N) ^ r) := by simp
  have hA_summ : Summable (fun N : ℕ ↦ P.real (A N)) := by
    let K := max N₀ 3
    rw [← summable_nat_add_iff K]
    have htail : Summable (fun k : ℕ ↦
        ((k + K : ℕ) : ℝ) * Real.exp (-c₀ * (Real.log ((k + K : ℕ) : ℝ)) ^ r)) :=
      (summable_nat_mul_exp_neg_log_rpow hc₀ hr).comp_injective fun _ _ h ↦ by omega
    exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ hA_prob (k + K) (Nat.le_add_left K k)) htail
  have hbc : P (limsup A atTop) = 0 :=
    ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal hA_summ
  have hae_not_limsup : ∀ᵐ ω ∂P, ω ∉ limsup A atTop := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hbc
  have hae_pop :
      let _ := weakStarMMDMetricSpace V
      ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (wassersteinEDist 1
        (empPop μ N ω : Measure (ProbabilityMeasure V))
        (Λ : Measure (ProbabilityMeasure V))).toReal) atTop (𝓝 0) :=
    empPop_tendsto_w1_ae Λ P μ hμ_meas hμ_indep hμ_law
  have hae_not_A : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ω ∉ A N := by
    filter_upwards [hae_not_limsup] with ω hω
    rw [limsup_eq_iInf_iSup_of_nat] at hω
    change ¬ (ω ∈ ⨅ n, ⨆ i ≥ n, A i) at hω
    simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion,
      not_forall, not_exists] at hω
    obtain ⟨K, hK⟩ := hω
    exact eventually_atTop.2 ⟨K, hK⟩
  have hMmin_top : Tendsto (fun N : ℕ ↦ (minBatchSize M N : ℝ)) atTop atTop := by
    have hlog_rpow : Tendsto (fun N : ℕ ↦ C * (Real.log (N : ℝ)) ^ q) atTop atTop :=
      ((tendsto_rpow_atTop (zero_lt_one.trans hq)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop hC
    exact tendsto_atTop_mono' atTop ((eventually_ge_atTop N₀).mono hN₀) hlog_rpow
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hγ_pos).comp hMmin_top
  have hsqrt_lim : Tendsto (fun N : ℕ ↦ Real.sqrt (1 / (minBatchSize M N : ℝ))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ 1 / (minBatchSize M N : ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hMmin_top).congr fun _ ↦ (one_div _).symm
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hinv
  filter_upwards [hae_pop, hae_not_A] with ω hω_pop hω_A
  refine tendsto_probabilityMeasure_of_tendsto_w1_weakStar ?_
  let _ := weakStarMMDMetricSpace V
  have hgap_ae : Tendsto (fun N : ℕ ↦ (wassersteinEDist 1
      (doublyEmpVar hM X N ω : Measure (ProbabilityMeasure V))
      (empPop μ N ω : Measure (ProbabilityMeasure V))).toReal) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using ht_lim.add hsqrt_lim)
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    refine (hω_A.and (eventually_gt_atTop 0)).mono fun N ⟨hNA, hN⟩ ↦ ?_
    have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    rw [hA_eq hN] at hNA
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hNA
    have hlt := dist_w1_empiricalMeasureOfFintype_lt (weakStarMMDMetricSpace V)
      (separable_weakStarMMD V) (borelSpace_weakStarMMD V)
      (μ := fun n : Fin N ↦ batchEmpVar hM X N n ω) (μ' := fun n : Fin N ↦ μ n ω)
      (ε := t N + Real.sqrt (1 / (minBatchSize M N : ℝ)))
      fun n ↦ by simpa only [weakStarMMDMetricSpace_dist, kernelMMD_comm] using hNA n
    rw [doublyEmpVar_of_pos hM X hN, empPop_of_pos μ hN]
    exact ENNReal.toReal_le_of_le_ofReal
      (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _)) hlt.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hgap_ae.add hω_pop)
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (Eventually.of_forall fun N ↦ wassersteinEDist_one_weakStar_toReal_triangle _ _ _)

/-- **Iterated Glivenko–Cantelli Theorem, Part 2 (`thm:iterated-glivenko-cantelli`,
`main.tex:885-888`)**: if `M N ≥ C * (log N)^q` eventually for some `C > 0` and `q > 1`, then
`Λ̂_{N,M} ⇀* Λ` almost surely. -/
theorem iterated_glivenko_cantelli_part2
    {V Ω : Type*} [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (Λ : ProbabilityMeasure (ProbabilityMeasure V))
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (hM_rate : ∃ C : ℝ, 0 < C ∧ ∃ q : ℝ, 1 < q ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, C * (Real.log N) ^ q ≤ (M N : ℝ))
    (μ : ℕ → Ω → ProbabilityMeasure V) (hμ_meas : ∀ i, Measurable (μ i))
    (hμ_indep : iIndepFun μ P) (hμ_law : ∀ i, P.map (μ i) = (Λ : Measure (ProbabilityMeasure V)))
    (X : (N : ℕ) → Fin N → Fin (M N) → Ω → V) (hX_meas : ∀ N n m, Measurable (X N n m))
    (hX_joint : ∀ N, 0 < N → ∀ n : Fin N,
      P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
        (Λ : Measure (ProbabilityMeasure V)) ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N)) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ doublyEmp hM X N ω) atTop (𝓝 Λ) := by
  obtain ⟨C, hC, q, hq, N₀, hN₀⟩ := hM_rate
  have hrate : ∃ C : ℝ, 0 < C ∧ ∃ q : ℝ, 1 < q ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, C * (Real.log N) ^ q ≤ (minBatchSize (fun N _ ↦ M N) N : ℝ) :=
    ⟨C, hC, q, hq, max N₀ 1, fun N hN ↦ by
      rw [minBatchSize_const M (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hN))]
      exact hN₀ N ((le_max_left N₀ 1).trans hN)⟩
  exact iterated_glivenko_cantelli_part2_var Λ P (fun N _ ↦ hM N) hrate μ hμ_meas hμ_indep
    hμ_law X hX_meas hX_joint

section
universe u

/-- **Canonical product-space witness (`exists_doublyEmpirical_space`)**: explicit construction of
`(Ω, P, μ, X)` on a product probability space (`Measure.infinitePi` + `compProd`) satisfying all
hypotheses of `iterated_glivenko_cantelli_part1_var` and
`iterated_glivenko_cantelli_part2_var`. -/
theorem exists_doublyEmpirical_space
    {V : Type u} [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (Λ : ProbabilityMeasure (ProbabilityMeasure V))
    (M : (N : ℕ) → Fin N → ℕ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μ : ℕ → Ω → ProbabilityMeasure V) (X : (N : ℕ) → (n : Fin N) → Fin (M N n) → Ω → V),
      (∀ i, Measurable (μ i)) ∧
      iIndepFun μ P ∧
      (∀ i, P.map (μ i) = (Λ : Measure (ProbabilityMeasure V))) ∧
      (∀ N n m, Measurable (X N n m)) ∧
      (∀ N, 0 < N → ∀ n : Fin N,
        P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
          (Λ : Measure (ProbabilityMeasure V)) ⊗ₘ
            TauCeti.MeasureTheory.iidBlockKernel (M N n)) := by
  let ι := Σ (N : ℕ), Σ (n : Fin N), Fin (M N n)
  let Ω₁ := ℕ → ProbabilityMeasure V
  let Ω₂ := ι → V
  let P₁ : Measure Ω₁ := Measure.infinitePi (fun _ : ℕ ↦ (Λ : Measure (ProbabilityMeasure V)))
  let κ : Kernel Ω₁ Ω₂ :=
    { toFun := fun ω₁ ↦ Measure.infinitePi (fun p : ι ↦ (ω₁ (p.2.1 : ℕ) : Measure V))
      measurable' := TauCeti.MeasureTheory.measurable_infinitePi.comp
        (Measurable.of_eval fun p ↦ measurable_pi_apply (p.2.1 : ℕ)) }
  have hκ : IsMarkovKernel κ := ⟨fun ω₁ ↦
    (inferInstance : IsProbabilityMeasure
      (Measure.infinitePi (fun p : ι ↦ (ω₁ (p.2.1 : ℕ) : Measure V))))⟩
  let P : Measure (Ω₁ × Ω₂) := P₁ ⊗ₘ κ
  let μ : ℕ → Ω₁ × Ω₂ → ProbabilityMeasure V := fun i ω ↦ ω.1 i
  let X : (N : ℕ) → (n : Fin N) → Fin (M N n) → Ω₁ × Ω₂ → V := fun N n m ω ↦ ω.2 ⟨N, n, m⟩
  have hμ_meas (i : ℕ) : Measurable (μ i) := (measurable_pi_apply i).comp measurable_fst
  have hX_meas (N : ℕ) (n : Fin N) (m : Fin (M N n)) : Measurable (X N n m) :=
    (measurable_pi_apply (⟨N, n, m⟩ : ι)).comp measurable_snd
  have hfst : P.map Prod.fst = P₁ := Measure.fst_compProd P₁ κ
  have hμ_law (i : ℕ) : P.map (μ i) = (Λ : Measure (ProbabilityMeasure V)) := by
    rw [show μ i = (fun ω₁ : Ω₁ ↦ ω₁ i) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply i) measurable_fst, hfst]
    exact (measurePreserving_eval_infinitePi _ i).map_eq
  have hμ_indep : iIndepFun μ P := by
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map hμ_meas]
    change P.map Prod.fst = Measure.infinitePi (fun i ↦ P.map (μ i))
    rw [hfst]; simp_rw [hμ_law]; rfl
  refine ⟨Ω₁ × Ω₂, inferInstance, P, inferInstance, μ, X, hμ_meas, hμ_indep, hμ_law, hX_meas,
    fun N _hN n ↦ ?_⟩
  let k : Fin (M N n) → ι := fun m ↦ ⟨N, n, m⟩
  have hk_inj : Function.Injective k := fun m₁ m₂ hm ↦
    eq_of_heq (Sigma.ext_iff.1 (eq_of_heq (Sigma.ext_iff.1 hm).2)).2
  let ψ : Ω₁ × Ω₂ → ProbabilityMeasure V × (Fin (M N n) → V) :=
    fun ω ↦ (μ n ω, fun m ↦ X N n m ω)
  have hψ_meas : Measurable ψ :=
    (hμ_meas n).prodMk (Measurable.of_eval fun m ↦ hX_meas N n m)
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply hψ_meas hS, Measure.compProd_apply (hψ_meas hS),
    Measure.compProd_apply hS]
  have h_inner (ω₁ : Ω₁) :
      (κ ω₁) (Prod.mk ω₁ ⁻¹' (ψ ⁻¹' S)) =
        (TauCeti.MeasureTheory.iidBlockKernel (M N n) (ω₁ (n : ℕ)))
          (Prod.mk (ω₁ (n : ℕ)) ⁻¹' S) := by
    have hpre : Prod.mk ω₁ ⁻¹' (ψ ⁻¹' S) =
        (fun ω₂ : Ω₂ ↦ fun m : Fin (M N n) ↦ ω₂ (k m)) ⁻¹' (Prod.mk (ω₁ (n : ℕ)) ⁻¹' S) := by
      ext ω₂; rfl
    have hk_meas : Measurable (fun ω₂ : Ω₂ ↦ fun m : Fin (M N n) ↦ ω₂ (k m)) :=
      Measurable.of_eval fun m ↦ measurable_pi_apply (k m)
    have hS_pre : MeasurableSet (Prod.mk (ω₁ (n : ℕ)) ⁻¹' S) := hS.preimage measurable_prodMk_left
    rw [hpre, ← Measure.map_apply hk_meas hS_pre]
    have hmap_k : (κ ω₁).map (fun ω₂ : Ω₂ ↦ fun m : Fin (M N n) ↦ ω₂ (k m)) =
        TauCeti.MeasureTheory.iidBlockKernel (M N n) (ω₁ (n : ℕ)) := by
      change (Measure.infinitePi (fun p : ι ↦ (ω₁ (p.2.1 : ℕ) : Measure V))).map
        (fun ω₂ m ↦ ω₂ (k m)) = _
      rw [Measure.map_infinitePi_infinitePi_of_inj hk_inj, Measure.infinitePi_eq_pi,
        TauCeti.MeasureTheory.iidBlockKernel_apply, ProbabilityMeasure.toMeasure_pi]
    rw [hmap_k]
  simp_rw [h_inner]
  have hker_meas : Measurable (fun ν : ProbabilityMeasure V ↦
      (TauCeti.MeasureTheory.iidBlockKernel (M N n) ν) (Prod.mk ν ⁻¹' S)) :=
    ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hS
  rw [← (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (Λ : Measure (ProbabilityMeasure V)))
    (n : ℕ)).map_eq, lintegral_map hker_meas (measurable_pi_apply (n : ℕ))]

/-- Uniform-batch-size specialization of `exists_doublyEmpirical_space`. -/
theorem exists_doublyEmpirical_space_uniform
    {V : Type u} [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (Λ : ProbabilityMeasure (ProbabilityMeasure V)) (M : ℕ → ℕ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μ : ℕ → Ω → ProbabilityMeasure V) (X : (N : ℕ) → Fin N → Fin (M N) → Ω → V),
      (∀ i, Measurable (μ i)) ∧
      iIndepFun μ P ∧
      (∀ i, P.map (μ i) = (Λ : Measure (ProbabilityMeasure V))) ∧
      (∀ N n m, Measurable (X N n m)) ∧
      (∀ N, 0 < N → ∀ n : Fin N,
        P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
          (Λ : Measure (ProbabilityMeasure V)) ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N)) :=
  exists_doublyEmpirical_space Λ (fun N _ ↦ M N)

end

end IteratedGlivenkoCantelli

end Papers.arxiv_2505_04168
