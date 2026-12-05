module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, Sachin Shivakumar,
   "Uniform Sampling from the Reachable Set Using Optimal Transport", arXiv:2509.15571,
   https://arxiv.org/abs/2509.15571. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.DensityEnergy
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Papers.arxiv_2509_15571.ControlSystem

import PaperLib.MeasureTheory.Constructions.FilippovSelection
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.Topology.Semicontinuity.CompactInfimum

/-!
# Optimal Transport Domains and Energy Functionals (`ROT`, `ROT_ε`, `ROT_{ε,δ}`)

This module defines the compact Polish control-initial domain $\Omega \times \mathcal{U}$, the
endpoint map $E : \Omega \times \mathcal{U} \to \mathcal{R}^T_\Omega$, the target uniform
measure $m_R$, and the energy functionals $\mathcal{G}$, $\mathcal{F}$, $\mathcal{F}_\varepsilon$,
$\mathcal{F}_{\varepsilon,\delta}$, $\mathcal{E}$, $\mathcal{E}_\varepsilon$,
$\mathcal{E}_{\varepsilon,\delta}$, and $\mathcal{E}_{\varepsilon,\delta,N}$ from Section II and
the Particle Method section of Karthik Elamvazhuthi and Sachin Shivakumar, *Uniform Sampling from
the Reachable Set Using Optimal Transport* (`arXiv:2509.15571`).

## Main declarations

* `ControlDomain`, `ReachableDomain`, `compactSpace_controlDomain`, `polishSpace_controlDomain`,
  `endpointOnDomain`, `endpointToReachable`, `surjective_endpointToReachable`,
  `pushforwardEndpoint`, `uniformReachableDomainMeasure`.
* `controlCost`, `barrierEnergy`, `l2DensityEnergy`, `jensen_l2DensityEnergy_ge`,
  `jensen_l2DensityEnergy_eq_iff`, `lowerSemicontinuousOn_l2DensityEnergy_of_isCompact`.
* `rotEnergy`, `rotEpsEnergy`.

## Source correspondence

* Section II (`\eqref{eq:OTsamp}`–`\eqref{eq:OTsamp2}`, `\eqref{eq:L2entropy}`):
  `ControlDomain`, `endpointOnDomain`, `pushforwardEndpoint`, `controlCost`, `barrierEnergy`,
  `rotEnergy`, `l2DensityEnergy`, `jensen_l2DensityEnergy_ge`, `jensen_l2DensityEnergy_eq_iff`,
  `rotEpsEnergy`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2509_15571

/-! ### Domains, Measurable Instances, and Target Measure -/

section Domains

/-- Compact Polish domain $\Omega \times \mathcal{U}$ of admissible initial states and controls. -/
noncomputable abbrev ControlDomain (d m : ℕ) (T : ℝ) (Ω : Set (State d)) (U : Set (Ctrl m)) :
    Type :=
  ↥Ω × AdmissibleCtrl m T U

/-- Reachable set $\mathcal{R}^T_\Omega$ equipped with its subspace topology and Borel
$\sigma$-algebra. -/
noncomputable abbrev ReachableDomain {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) (Ω : Set (State d)) (U : Set (Ctrl m)) : Type :=
  ↥(reachableSet f₀ f T Ω U)

noncomputable instance instMeasurableSpaceControlDomain {d m : ℕ} {T : ℝ} {Ω : Set (State d)}
    {U : Set (Ctrl m)} : MeasurableSpace (ControlDomain d m T Ω U) :=
  inferInstance

instance instBorelSpaceControlDomain {d m : ℕ} {T : ℝ} {Ω : Set (State d)}
    {U : Set (Ctrl m)} : BorelSpace (ControlDomain d m T Ω U) := by
  have : SecondCountableTopology (↥Ω) := inferInstance
  exact Prod.borelSpace

instance instMeasurableSpaceReachableDomain {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} {Ω : Set (State d)} {U : Set (Ctrl m)} :
    MeasurableSpace (ReachableDomain f₀ f T Ω U) :=
  inferInstance

instance instBorelSpaceReachableDomain {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} {Ω : Set (State d)} {U : Set (Ctrl m)} :
    BorelSpace (ReachableDomain f₀ f T Ω U) :=
  Subtype.borelSpace _

theorem compactSpace_controlDomain {d m : ℕ} {T : ℝ} {Ω : Set (State d)}
    (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) :
    CompactSpace (ControlDomain d m T Ω U) := by
  have : CompactSpace ↥Ω := isCompact_iff_compactSpace.mp hΩ
  have : CompactSpace (AdmissibleCtrl m T U) := compactSpace_admissibleCtrl hU_comp hU_conv
  exact inferInstance

theorem polishSpace_controlDomain {d m : ℕ} {T : ℝ} {Ω : Set (State d)}
    (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) :
    PolishSpace (ControlDomain d m T Ω U) := by
  have : PolishSpace ↥Ω := hΩ.isClosed.polishSpace
  have : PolishSpace (AdmissibleCtrl m T U) := polishSpace_admissibleCtrl hU_comp hU_conv
  exact inferInstance

theorem compactSpace_reachableDomain {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) :
    CompactSpace (ReachableDomain f₀ f T Ω U) :=
  isCompact_iff_compactSpace.mp (isCompact_reachableSet hT hf hΩ hU_comp hU_conv)

/-- Endpoint map restricted to $\Omega \times \mathcal{U} \to \mathbb{R}^d$. -/
noncomputable def endpointOnDomain {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) {Ω : Set (State d)} {U : Set (Ctrl m)}
    (p : ControlDomain d m T Ω U) : State d :=
  endpointMap f₀ f T (p.1.1, p.2.1)

@[simp, grind =]
theorem endpointOnDomain_apply {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) {Ω : Set (State d)} {U : Set (Ctrl m)}
    (p : ControlDomain d m T Ω U) :
    endpointOnDomain f₀ f T p = endpointMap f₀ f T (p.1.1, p.2.1) := rfl

theorem continuous_endpointOnDomain {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) :
    Continuous (endpointOnDomain f₀ f T (Ω := Ω) (U := U)) :=
  (continuous_endpointMap_subtype hT hf hU_comp hU_conv).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

theorem endpointOnDomain_mem_reachableSet {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) {Ω : Set (State d)} {U : Set (Ctrl m)}
    (p : ControlDomain d m T Ω U) :
    endpointOnDomain f₀ f T p ∈ reachableSet f₀ f T Ω U :=
  ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩

/-- Endpoint map $\Omega \times \mathcal{U} \to \mathcal{R}^T_\Omega$ valued in the reachable
set. -/
noncomputable def endpointToReachable {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) {Ω : Set (State d)} {U : Set (Ctrl m)}
    (p : ControlDomain d m T Ω U) : ReachableDomain f₀ f T Ω U :=
  ⟨endpointOnDomain f₀ f T p, endpointOnDomain_mem_reachableSet f₀ f T p⟩

theorem continuous_endpointToReachable {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) :
    Continuous (endpointToReachable f₀ f T (Ω := Ω) (U := U)) :=
  (continuous_endpointOnDomain hT hf hU_comp hU_conv).subtype_mk _

theorem surjective_endpointToReachable {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} {Ω : Set (State d)} {U : Set (Ctrl m)} :
    Surjective (endpointToReachable f₀ f T (Ω := Ω) (U := U)) := by
  rintro ⟨xT, x₀, hx₀, u, hu, rfl⟩
  exact ⟨(⟨x₀, hx₀⟩, ⟨u, hu⟩), rfl⟩

/-- Pushforward of a probability measure $\mathbb{P} \in \mathcal{P}(\Omega \times \mathcal{U})$
under the endpoint map $E : \Omega \times \mathcal{U} \to \mathbb{R}^d$. -/
noncomputable def pushforwardEndpoint {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (P : ProbabilityMeasure (ControlDomain d m T Ω U)) : ProbabilityMeasure (State d) :=
  ⟨(P : Measure (ControlDomain d m T Ω U)).map (endpointOnDomain f₀ f T),
    ⟨by
      rw [Measure.map_apply (continuous_endpointOnDomain hT hf hU_comp hU_conv).measurable
        MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩

theorem pushforwardEndpoint_toMeasure {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (P : ProbabilityMeasure (ControlDomain d m T Ω U)) :
    (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P : Measure (State d)) =
      (P : Measure (ControlDomain d m T Ω U)).map (endpointOnDomain f₀ f T) :=
  rfl

theorem continuous_pushforwardEndpoint {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) :
    Continuous (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (Ω := Ω) (U := U)) :=
  (ProbabilityMeasure.continuous_map
    (continuous_endpointOnDomain hT hf hU_comp hU_conv)).congr fun P ↦
      ProbabilityMeasure.toMeasure_injective (by
        rw [pushforwardEndpoint_toMeasure, ProbabilityMeasure.toMeasure_map])

theorem pushforwardEndpoint_compl_reachableSet {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) (P : ProbabilityMeasure (ControlDomain d m T Ω U)) :
    (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P : Measure (State d))
      (reachableSet f₀ f T Ω U)ᶜ = 0 := by
  have hR_mble : MeasurableSet (reachableSet f₀ f T Ω U) :=
    (isCompact_reachableSet hT hf hΩ hU_comp hU_conv).measurableSet
  rw [pushforwardEndpoint_toMeasure,
    Measure.map_apply (continuous_endpointOnDomain hT hf hU_comp hU_conv).measurable hR_mble.compl]
  have hpre : endpointOnDomain f₀ f T (Ω := Ω) (U := U) ⁻¹' (reachableSet f₀ f T Ω U)ᶜ = ∅ := by
    ext p
    exact iff_of_false (fun hp ↦ hp (endpointOnDomain_mem_reachableSet f₀ f T p)) id
  rw [hpre, measure_empty]

/-- The Lebesgue-normalized uniform target probability measure $m_R$ restricted as a
`ProbabilityMeasure` on the subspace `ReachableDomain`. -/
noncomputable def uniformReachableDomainMeasure {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤) :
    ProbabilityMeasure (ReachableDomain f₀ f T Ω U) :=
  let mR := uniformReachableMeasure f₀ f T Ω U hpos hfin
  let μ : Measure (ReachableDomain f₀ f T Ω U) :=
    (mR : Measure (State d)).comap Subtype.val
  have hR_mble : MeasurableSet (reachableSet f₀ f T Ω U) :=
    (isCompact_reachableSet hT hf hΩ hU_comp hU_conv).measurableSet
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp only [μ]
    rw [(MeasurableEmbedding.subtype_coe hR_mble).comap_apply, image_univ,
      Subtype.range_coe_subtype]
    have hmR : (mR : Measure (State d)) (reachableSet f₀ f T Ω U)ᶜ = 0 := by
      rw [uniformReachableMeasure_toMeasure, smul_apply, smul_eq_mul,
        Measure.restrict_apply hR_mble.compl, compl_inter_self, measure_empty, mul_zero]
    exact (prob_compl_eq_zero_iff hR_mble).mp hmR
  ⟨μ, hprob⟩

theorem map_val_uniformReachableDomainMeasure {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤) :
    ProbabilityMeasure.map
        (uniformReachableDomainMeasure f₀ f T hT hf hΩ hU_comp hU_conv hpos hfin)
        (Subtype.val : ReachableDomain f₀ f T Ω U → State d) =
      uniformReachableMeasure f₀ f T Ω U hpos hfin := by
  have hR_mble : MeasurableSet (reachableSet f₀ f T Ω U) :=
    (isCompact_reachableSet hT hf hΩ hU_comp hU_conv).measurableSet
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [ProbabilityMeasure.toMeasure_map]
  ext s hs
  change ((uniformReachableDomainMeasure f₀ f T hT hf hΩ hU_comp hU_conv hpos hfin :
      Measure (ReachableDomain f₀ f T Ω U)).map Subtype.val) s = _
  rw [Measure.map_apply continuous_subtype_val.measurable hs]
  dsimp only [uniformReachableDomainMeasure]
  change ((uniformReachableMeasure f₀ f T Ω U hpos hfin : Measure (State d)).comap
      Subtype.val) (Subtype.val ⁻¹' s) = _
  rw [(MeasurableEmbedding.subtype_coe hR_mble).comap_apply, Subtype.image_preimage_coe,
    uniformReachableMeasure_apply hpos hfin (hR_mble.inter hs),
    uniformReachableMeasure_apply hpos hfin hs,
    inter_comm (reachableSet f₀ f T Ω U) s, inter_assoc, inter_self, inter_comm]

end Domains

/-! ### Core Energy Functionals: $\mathcal{G}$, $\mathcal{F}$, and $\mathcal{F}_\varepsilon$ -/

section CoreFunctionals

/-- Control-effort functional $\mathcal{G}(\mathbb{P}) = \int_{\Omega \times \mathcal{U}}
\int_0^T |u(t)|^2\,dt\,d\mathbb{P}(x_0, u)$ (`ℝ≥0∞`-valued). -/
noncomputable def controlCost {d m : ℕ} (T : ℝ) {Ω : Set (State d)} {U : Set (Ctrl m)}
    (P : ProbabilityMeasure (ControlDomain d m T Ω U)) : ℝ≥0∞ :=
  ∫⁻ p : ControlDomain d m T Ω U,
    ENNReal.ofReal (‖(toWeakSpace ℝ (L2Ctrl m T)).symm p.2.1‖ ^ 2) ∂(P : Measure _)

@[simp, grind =]
theorem controlCost_def {d m : ℕ} (T : ℝ) {Ω : Set (State d)} {U : Set (Ctrl m)}
    (P : ProbabilityMeasure (ControlDomain d m T Ω U)) :
    controlCost T P = ∫⁻ p : ControlDomain d m T Ω U,
      ENNReal.ofReal (‖(toWeakSpace ℝ (L2Ctrl m T)).symm p.2.1‖ ^ 2) ∂(P : Measure _) := rfl

theorem controlCost_eq_integral_intervalIntegral {d m : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (State d)} {U : Set (Ctrl m)}
    (P : ProbabilityMeasure (ControlDomain d m T Ω U)) :
    controlCost T P = ∫⁻ p : ControlDomain d m T Ω U,
      ENNReal.ofReal (∫ t in (0 : ℝ)..T, ‖((toWeakSpace ℝ (L2Ctrl m T)).symm p.2.1) t‖ ^ 2)
        ∂(P : Measure _) := by
  simp_rw [controlCost_def, ← norm_sq_eq_intervalIntegral_l2Ctrl hT]

theorem lowerSemicontinuous_controlCost {d m : ℕ} (T : ℝ) {Ω : Set (State d)}
    (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) :
    LowerSemicontinuous (controlCost (d := d) (m := m) T (Ω := Ω) (U := U)) := by
  let _ : CompactSpace (ControlDomain d m T Ω U) :=
    compactSpace_controlDomain hΩ hU_comp hU_conv
  let _ : PolishSpace (ControlDomain d m T Ω U) :=
    polishSpace_controlDomain hΩ hU_comp hU_conv
  let _ : MetricSpace (ControlDomain d m T Ω U) := TopologicalSpace.completelyMetrizableMetric _
  have hg_lsc : LowerSemicontinuous (fun p : ControlDomain d m T Ω U ↦
      ENNReal.ofReal (‖(toWeakSpace ℝ (L2Ctrl m T)).symm p.2.1‖ ^ 2)) := by
    have h1 : LowerSemicontinuous (fun u : WeakL2Ctrl m T ↦
        ‖(toWeakSpace ℝ (L2Ctrl m T)).symm u‖ ^ 2) := lowerSemicontinuous_norm_sq_weakL2
    have h2 : LowerSemicontinuous (fun p : ControlDomain d m T Ω U ↦
        ‖(toWeakSpace ℝ (L2Ctrl m T)).symm p.2.1‖ ^ 2) :=
      h1.comp (continuous_subtype_val.comp continuous_snd)
    intro p a ha
    have ha_ne : a ≠ ⊤ := ne_top_of_lt (ha.trans_le le_top)
    have hsub : a.toReal < ‖(toWeakSpace ℝ (L2Ctrl m T)).symm p.2.1‖ ^ 2 := by
      rcases eq_or_ne a 0 with rfl | ha0
      · simp only [ENNReal.toReal_zero]
        exact ENNReal.ofReal_pos.mp (lt_of_le_of_lt (by simp : (0 : ℝ≥0∞) ≤ 0) ha)
      have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 ha_ne
      rw [← ENNReal.ofReal_toReal ha_ne] at ha
      exact (ENNReal.ofReal_lt_ofReal_iff (ha_pos.trans (lt_of_not_ge fun hle ↦
        not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) ha))).mp ha
    filter_upwards [h2 p a.toReal hsub] with q hq
    rcases eq_or_ne a 0 with rfl | ha0
    · exact ENNReal.ofReal_pos.mpr hq
    · have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 ha_ne
      rw [← ENNReal.ofReal_toReal ha_ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (ha_pos.trans hq)).mpr hq
  exact TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure hg_lsc

theorem controlCost_lt_top {d m : ℕ} {T : ℝ} (hT : 0 ≤ T) {Ω : Set (State d)}
    {U : Set (Ctrl m)} (hU_comp : IsCompact U)
    (P : ProbabilityMeasure (ControlDomain d m T Ω U)) :
    controlCost T P < ⊤ := by
  obtain ⟨C, hC⟩ := hU_comp.isBounded.subset_closedBall (0 : Ctrl m)
  set R : ℝ := max C 0
  have hU_bdd : ∀ u ∈ U, ‖u‖ ≤ R := fun u hu ↦
    (dist_zero_right u ▸ Metric.mem_closedBall.mp (hC hu)).trans (le_max_left C 0)
  set B : ℝ := (max T 0) ^ (2 : ℝ)⁻¹ * R
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have hle : ∀ p : ControlDomain d m T Ω U,
      ENNReal.ofReal (‖(toWeakSpace ℝ (L2Ctrl m T)).symm p.2.1‖ ^ 2) ≤ ENNReal.ofReal (B ^ 2) := by
    intro p
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    have hp_ae := p.2.prop_ae
    have hnorm := Lp.norm_le_of_ae_bound (le_max_right C 0) (hp_ae.mono fun t ht ↦ hU_bdd _ ht)
    have hmeas : (measureUnivNNReal (volume.restrict (Icc 0 T)) : ℝ) = max T 0 := by
      change ((measureUnivNNReal (volume.restrict (Icc 0 T)) : ℝ≥0∞).toReal) = max T 0
      rw [coe_measureUnivNNReal, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
        max_eq_left hT, ENNReal.toReal_ofReal hT]
    simpa only [ENNReal.toReal_ofNat, hmeas] using hnorm
  calc controlCost T P
    _ ≤ ∫⁻ _ : ControlDomain d m T Ω U, ENNReal.ofReal (B ^ 2) ∂(P : Measure _) :=
        lintegral_mono hle
    _ = ENNReal.ofReal (B ^ 2) := by simp
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Barrier functional $\mathcal{F}(\mu) = 0$ if $\mu = m_R$ and $\infty$ otherwise. -/
noncomputable def barrierEnergy {d m : ℕ} (f₀ : State d → State d) (f : Fin m → State d → State d)
    (T : ℝ) (Ω : Set (State d)) (U : Set (Ctrl m))
    (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤) (μ : ProbabilityMeasure (State d)) : ℝ≥0∞ :=
  @ite _ (μ = uniformReachableMeasure f₀ f T Ω U hpos hfin) (Classical.propDecidable _) 0 ⊤

@[simp, grind =]
theorem barrierEnergy_eq_zero_iff {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} {Ω : Set (State d)} {U : Set (Ctrl m)}
    {hpos : 0 < volume (reachableSet f₀ f T Ω U)}
    {hfin : volume (reachableSet f₀ f T Ω U) < ⊤} {μ : ProbabilityMeasure (State d)} :
    barrierEnergy f₀ f T Ω U hpos hfin μ = 0 ↔
      μ = uniformReachableMeasure f₀ f T Ω U hpos hfin := by
  dsimp only [barrierEnergy]
  split_ifs with h <;> simp [h]

theorem lowerSemicontinuous_barrierEnergy {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) (Ω : Set (State d)) (U : Set (Ctrl m))
    (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤) :
    LowerSemicontinuous (barrierEnergy f₀ f T Ω U hpos hfin) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  by_cases ha : a = ⊤
  · subst ha; simp
  · have heq : barrierEnergy f₀ f T Ω U hpos hfin ⁻¹' Iic a =
        {uniformReachableMeasure f₀ f T Ω U hpos hfin} := by
      ext μ
      change (barrierEnergy f₀ f T Ω U hpos hfin μ ≤ a) ↔ _
      rw [mem_singleton_iff, barrierEnergy]
      split_ifs with h
      · simp [h]
      · simp [h, top_le_iff, ha]
    rw [heq]
    exact isClosed_singleton

/-- Extended $L^2$-density penalization $\mathcal{F}_\varepsilon(\mu) =
\frac{1}{\varepsilon} \int_{\mathbb{R}^d} (d\mu / d\lambda)^2\,dx$ if $\mu \ll \lambda$, and
$\infty$ otherwise (`\eqref{eq:L2entropy}`). -/
noncomputable def l2DensityEnergy {d : ℕ} (ε : ℝ) (μ : ProbabilityMeasure (State d)) : ℝ≥0∞ :=
  (ENNReal.ofReal ε)⁻¹ * (μ : Measure (State d)).sqDensityEnergy volume

@[simp, grind =]
theorem l2DensityEnergy_def {d : ℕ} (ε : ℝ) (μ : ProbabilityMeasure (State d)) :
    l2DensityEnergy ε μ = (ENNReal.ofReal ε)⁻¹ * (μ : Measure (State d)).sqDensityEnergy volume :=
  rfl

private lemma uniformReachableMeasure_eq_withDensity {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤) :
    (uniformReachableMeasure f₀ f T Ω U hpos hfin : Measure (State d)) =
      volume.withDensity ((reachableSet f₀ f T Ω U).indicator
        (fun _ ↦ (volume (reachableSet f₀ f T Ω U))⁻¹)) := by
  have hR_mble : MeasurableSet (reachableSet f₀ f T Ω U) :=
    (isCompact_reachableSet hT hf hΩ hU_comp hU_conv).measurableSet
  rw [uniformReachableMeasure_toMeasure]
  ext s hs
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    withDensity_apply _ hs, setLIntegral_indicator hR_mble, setLIntegral_const,
    inter_comm, mul_comm]

theorem l2DensityEnergy_uniformReachableMeasure {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤) {ε : ℝ} (hε : 0 < ε) :
    l2DensityEnergy ε (uniformReachableMeasure f₀ f T Ω U hpos hfin) =
      (ENNReal.ofReal ε * volume (reachableSet f₀ f T Ω U))⁻¹ := by
  set R := reachableSet f₀ f T Ω U
  have hR_mble : MeasurableSet R := (isCompact_reachableSet hT hf hΩ hU_comp hU_conv).measurableSet
  set c : ℝ≥0∞ := volume R
  have hc0 : c ≠ 0 := hpos.ne'
  have hc_top : c ≠ ⊤ := hfin.ne
  let dens : State d → ℝ≥0∞ := R.indicator (fun _ ↦ c⁻¹)
  have hdens_meas : Measurable dens := measurable_const.indicator hR_mble
  have hmR_eq : (uniformReachableMeasure f₀ f T Ω U hpos hfin : Measure (State d)) =
      volume.withDensity dens :=
    uniformReachableMeasure_eq_withDensity hT hf hΩ hU_comp hU_conv hpos hfin
  have hac : (uniformReachableMeasure f₀ f T Ω U hpos hfin : Measure (State d)) ≪ volume :=
    hmR_eq ▸ withDensity_absolutelyContinuous _ _
  have hrn :
      (uniformReachableMeasure f₀ f T Ω U hpos hfin : Measure (State d)).rnDeriv volume =ᵐ[volume]
        dens := by
    rw [hmR_eq]
    exact Measure.rnDeriv_withDensity volume hdens_meas
  rw [l2DensityEnergy_def, Measure.sqDensityEnergy_eq_lintegral hac]
  have hint_eq : ∫⁻ x : State d,
      ((uniformReachableMeasure f₀ f T Ω U hpos hfin : Measure (State d)).rnDeriv volume x) ^ 2 =
      c⁻¹ := by
    calc ∫⁻ x : State d,
        ((uniformReachableMeasure f₀ f T Ω U hpos hfin : Measure (State d)).rnDeriv volume x) ^ 2
      _ = ∫⁻ x : State d, (dens x) ^ 2 :=
          lintegral_congr_ae (hrn.mono fun x hx ↦ congrArg (· ^ 2) hx)
      _ = ∫⁻ x in R, (c⁻¹) ^ 2 := by
          have hpow : (fun x ↦ (dens x) ^ 2) = R.indicator (fun _ ↦ (c⁻¹) ^ 2) := by
            ext x; by_cases hx : x ∈ R <;> simp [dens, hx]
          rw [hpow, lintegral_indicator hR_mble]
      _ = (c⁻¹) ^ 2 * c := by rw [setLIntegral_const, mul_comm]
      _ = c⁻¹ := by
          rw [sq, mul_assoc, ENNReal.inv_mul_cancel hc0 hc_top, mul_one]
  rw [hint_eq, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hε).ne')
    (Or.inl ENNReal.ofReal_ne_top)]

private lemma ac_uniformReachableMeasure {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤) {μ : Measure (State d)}
    (hac : μ ≪ volume) (hsupp : μ (reachableSet f₀ f T Ω U)ᶜ = 0) :
    μ ≪ (uniformReachableMeasure f₀ f T Ω U hpos hfin : Measure (State d)) := by
  have hR_mble : MeasurableSet (reachableSet f₀ f T Ω U) :=
    (isCompact_reachableSet hT hf hΩ hU_comp hU_conv).measurableSet
  intro s hs
  have hpart : μ s = μ (s ∩ reachableSet f₀ f T Ω U) := by
    have hun : μ (s \ reachableSet f₀ f T Ω U) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono (Set.sdiff_subset_compl _ _)).trans_eq hsupp)
    have hsum := measure_inter_add_sdiff s hR_mble (μ := μ)
    rw [hun, add_zero] at hsum
    exact hsum.symm
  rw [hpart]
  refine hac ?_
  rw [uniformReachableMeasure_toMeasure, smul_apply, smul_eq_mul, mul_eq_zero] at hs
  rcases hs with hcinv | hrest
  · exact absurd hcinv (ENNReal.inv_ne_zero.mpr hfin.ne)
  · rwa [Measure.restrict_apply' hR_mble] at hrest

private lemma sqDensityEnergy_mul_uniformReachableMeasure {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤) {μ : Measure (State d)}
    [IsFiniteMeasure μ] (hac : μ ≪ volume)
    (hac_mR : μ ≪ (uniformReachableMeasure f₀ f T Ω U hpos hfin : Measure (State d))) :
    volume (reachableSet f₀ f T Ω U) * μ.sqDensityEnergy volume =
      μ.sqDensityEnergy (uniformReachableMeasure f₀ f T Ω U hpos hfin : Measure (State d)) := by
  set R := reachableSet f₀ f T Ω U
  have hR_mble : MeasurableSet R := (isCompact_reachableSet hT hf hΩ hU_comp hU_conv).measurableSet
  set c : ℝ≥0∞ := volume R
  have hc0 : c ≠ 0 := hpos.ne'
  have hc_top : c ≠ ⊤ := hfin.ne
  set mR : Measure (State d) := (uniformReachableMeasure f₀ f T Ω U hpos hfin : Measure (State d))
  have hmR_eq : mR = volume.withDensity (R.indicator (fun _ ↦ c⁻¹)) :=
    uniformReachableMeasure_eq_withDensity hT hf hΩ hU_comp hU_conv hpos hfin
  have hmR_fin : IsFiniteMeasure mR :=
    inferInstanceAs (IsFiniteMeasure ((uniformReachableMeasure f₀ f T Ω U hpos hfin :
      ProbabilityMeasure (State d)) : Measure (State d)))
  have hdens_eq : μ.rnDeriv volume =ᵐ[volume]
      fun x ↦ R.indicator (fun _ ↦ c⁻¹) x * μ.rnDeriv mR x := by
    have hrn_mR : (volume.withDensity (R.indicator fun _ ↦ c⁻¹)).rnDeriv volume =ᵐ[volume]
        R.indicator fun _ ↦ c⁻¹ :=
      Measure.rnDeriv_withDensity volume (measurable_const.indicator hR_mble)
    have hmul : μ.rnDeriv mR * mR.rnDeriv volume =ᵐ[volume] μ.rnDeriv volume :=
      Measure.rnDeriv_mul_rnDeriv hac_mR
    filter_upwards [hmul, hrn_mR] with x hx1 hx2
    rw [← hx1, Pi.mul_apply, mul_comm]
    congr 1
    exact (congrArg (fun ν : Measure (State d) ↦ ν.rnDeriv volume x) hmR_eq).trans hx2
  rw [Measure.sqDensityEnergy_eq_lintegral hac, Measure.sqDensityEnergy_eq_lintegral hac_mR]
  have hrw1 : ∫⁻ x, (μ.rnDeriv mR x) ^ 2 ∂mR =
      ∫⁻ x, (μ.rnDeriv mR x) ^ 2 ∂(volume.withDensity (R.indicator (fun _ ↦ c⁻¹))) := by
    rw [← hmR_eq]
  rw [hrw1, lintegral_withDensity_eq_lintegral_mul₀
    (measurable_const.indicator hR_mble).aemeasurable
    ((μ.measurable_rnDeriv mR).pow_const 2).aemeasurable]
  have hfun : (fun x ↦ R.indicator (fun _ ↦ c⁻¹) x * (μ.rnDeriv mR x) ^ 2) =ᵐ[volume]
      fun x ↦ c * (μ.rnDeriv volume x) ^ 2 := by
    filter_upwards [hdens_eq] with x hx
    by_cases hxR : x ∈ R
    · simp only [hx, hxR, indicator_of_mem, sq]
      calc c⁻¹ * (μ.rnDeriv mR x * μ.rnDeriv mR x)
        _ = (c * c⁻¹) * (c⁻¹ * (μ.rnDeriv mR x * μ.rnDeriv mR x)) := by
            rw [ENNReal.mul_inv_cancel hc0 hc_top, one_mul]
        _ = c * (c⁻¹ * μ.rnDeriv mR x * (c⁻¹ * μ.rnDeriv mR x)) := by ring
    · simp [hx, hxR]
  exact (lintegral_congr_ae hfun |>.trans
    (lintegral_const_mul _ ((μ.measurable_rnDeriv volume).pow_const 2))).symm

/-- **Jensen lower bound for $\mathcal{F}_\varepsilon$** (`prop:gamma1` proof & Sec. II):
if $\mu \in \mathcal{P}(\mathbb{R}^d)$ is supported on $\mathcal{R}^T_\Omega$ (i.e.
$\mu((\mathcal{R}^T_\Omega)^c) = 0$), then $\varepsilon \mathcal{F}_\varepsilon(\mu) \ge 1/c$,
with equality if and only if $\mu = m_R$. -/
theorem jensen_l2DensityEnergy_ge {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤) {ε : ℝ} (hε : 0 < ε)
    {μ : ProbabilityMeasure (State d)}
    (hsupp : (μ : Measure (State d)) (reachableSet f₀ f T Ω U)ᶜ = 0) :
    (volume (reachableSet f₀ f T Ω U))⁻¹ ≤ ENNReal.ofReal ε * l2DensityEnergy ε μ := by
  set R := reachableSet f₀ f T Ω U
  set c : ℝ≥0∞ := volume R
  have hc0 : c ≠ 0 := hpos.ne'
  have hc_top : c ≠ ⊤ := hfin.ne
  rw [l2DensityEnergy_def, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hε).ne'
    ENNReal.ofReal_ne_top, one_mul]
  by_cases hac : (μ : Measure (State d)) ≪ volume
  · have hac_mR := ac_uniformReachableMeasure hT hf hΩ hU_comp hU_conv hpos hfin hac hsupp
    have h_mul := sqDensityEnergy_mul_uniformReachableMeasure hT hf hΩ hU_comp hU_conv hpos hfin
      hac hac_mR
    have hmR_le : 1 ≤ (μ : Measure (State d)).sqDensityEnergy
        (uniformReachableMeasure f₀ f T Ω U hpos hfin : Measure (State d)) := by
      simpa using Measure.measure_univ_le_sqDensityEnergy (μ := (μ : Measure (State d)))
        (ν := (uniformReachableMeasure f₀ f T Ω U hpos hfin : Measure (State d))) (by simp)
    rw [← h_mul] at hmR_le
    have hmul := mul_le_mul_left hmR_le c⁻¹
    rw [one_mul, mul_comm c _, mul_assoc, ENNReal.mul_inv_cancel hc0 hc_top, mul_one] at hmul
    exact hmul
  · rw [Measure.sqDensityEnergy_of_not_ac hac]; exact le_top

theorem jensen_l2DensityEnergy_eq_iff {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤) {ε : ℝ} (hε : 0 < ε)
    {μ : ProbabilityMeasure (State d)}
    (hsupp : (μ : Measure (State d)) (reachableSet f₀ f T Ω U)ᶜ = 0) :
    ENNReal.ofReal ε * l2DensityEnergy ε μ = (volume (reachableSet f₀ f T Ω U))⁻¹ ↔
      μ = uniformReachableMeasure f₀ f T Ω U hpos hfin := by
  set R := reachableSet f₀ f T Ω U
  set c : ℝ≥0∞ := volume R
  have hc0 : c ≠ 0 := hpos.ne'
  have hc_top : c ≠ ⊤ := hfin.ne
  constructor
  · intro heq
    rw [l2DensityEnergy_def, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hε).ne'
      ENNReal.ofReal_ne_top, one_mul] at heq
    have hlt : (μ : Measure (State d)).sqDensityEnergy volume < ⊤ := by
      rw [heq]; exact ENNReal.inv_lt_top.mpr hpos
    have hac : (μ : Measure (State d)) ≪ volume :=
      Measure.absolutelyContinuous_of_sqDensityEnergy_lt_top hlt
    have hac_mR := ac_uniformReachableMeasure hT hf hΩ hU_comp hU_conv hpos hfin hac hsupp
    have h_mul := sqDensityEnergy_mul_uniformReachableMeasure hT hf hΩ hU_comp hU_conv hpos hfin
      hac hac_mR
    have hsq_mR : (μ : Measure (State d)).sqDensityEnergy
        (uniformReachableMeasure f₀ f T Ω U hpos hfin : Measure (State d)) = 1 := by
      rw [← h_mul, heq, ENNReal.mul_inv_cancel hc0 hc_top]
    have h_univ_eq : (μ : Measure (State d)) univ =
        (uniformReachableMeasure f₀ f T Ω U hpos hfin : Measure (State d)) univ := by simp
    have h_eq_meas : (μ : Measure (State d)) =
        (uniformReachableMeasure f₀ f T Ω U hpos hfin : Measure (State d)) :=
      (Measure.sqDensityEnergy_eq_measure_univ_iff h_univ_eq).mp (by simpa using hsq_mR)
    exact ProbabilityMeasure.toMeasure_injective h_eq_meas
  · rintro rfl
    rw [l2DensityEnergy_uniformReachableMeasure hT hf hΩ hU_comp hU_conv hpos hfin hε,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hε).ne') (Or.inl ENNReal.ofReal_ne_top),
      ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top,
      one_mul]

/-- Lower semicontinuity of `μ ↦ l2DensityEnergy ε μ` on measures supported inside a compact
set `K ⊆ State d` (`prop:gamma1` (i) and `thm:existence`). -/
theorem lowerSemicontinuousOn_l2DensityEnergy_of_isCompact {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {K : Set (State d)} (hK : IsCompact K) :
    LowerSemicontinuousOn (l2DensityEnergy (d := d) ε)
      {μ : ProbabilityMeasure (State d) | (μ : Measure (State d)) Kᶜ = 0} := by
  let S := {μ : ProbabilityMeasure (State d) | (μ : Measure (State d)) Kᶜ = 0}
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : State d)
  set R : ℝ := max R₀ 1
  have hR_nn : 0 ≤ R := by positivity
  have hKR : K ⊆ Metric.closedBall (0 : State d) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  let X := ↥(Metric.closedBall (0 : State d) R)
  have : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
  have : BorelSpace X := Subtype.borelSpace _
  have hX_closed : IsClosed (Metric.closedBall (0 : State d) R) := Metric.isClosed_closedBall
  have hX_mble : MeasurableSet (Metric.closedBall (0 : State d) R) := hX_closed.measurableSet
  have hEmb : MeasurableEmbedding (Subtype.val : X → State d) :=
    MeasurableEmbedding.subtype_coe hX_mble
  let ν : Measure X := (volume.restrict (Metric.closedBall (0 : State d) R)).comap Subtype.val
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    dsimp only [ν]
    rw [Measure.comap_apply _ hEmb.injective hEmb.measurableSet_image' _ MeasurableSet.univ,
      image_univ, Subtype.range_coe_subtype]
    exact lt_of_le_of_lt (Measure.restrict_apply_le _ _)
      (isCompact_closedBall (0 : State d) R).measure_lt_top
  let τ : C(State d, X) :=
    ⟨TauCeti.radialRetractionToClosedBall hR_nn,
      TauCeti.continuous_radialRetractionToClosedBall hR_nn⟩
  have hτ_val : ∀ x ∈ Metric.closedBall (0 : State d) R, (τ x : State d) = x := fun x hx ↦ by
    dsimp only [τ, ContinuousMap.coe_mk]
    rw [TauCeti.coe_radialRetractionToClosedBall hR_nn,
      TauCeti.radialRetraction_of_norm_le
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)]
  have h_sup_eq : ∀ μ ∈ S, (μ : Measure (State d)).sqDensityEnergy volume =
      ⨆ φ : C(X, ℝ), ENNReal.ofReal
        (2 * ∫ x, (BoundedContinuousFunction.mkOfCompact φ).compContinuous τ x
          ∂(μ : Measure (State d)) - ∫ x, (φ x) ^ 2 ∂ν) := by
    intro μ hμS
    have hμX : (μ : Measure (State d)) (Metric.closedBall (0 : State d) R)ᶜ = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono (compl_subset_compl.mpr hKR)).trans_eq hμS)
    set μX : Measure X := (μ : Measure (State d)).comap Subtype.val
    have hμX_fin : IsFiniteMeasure μX := by
      refine ⟨?_⟩
      dsimp only [μX]
      rw [Measure.comap_apply _ hEmb.injective hEmb.measurableSet_image' _ MeasurableSet.univ,
        image_univ, Subtype.range_coe_subtype]
      exact measure_lt_top _ _
    have hpush_μ : μX.map Subtype.val = (μ : Measure (State d)) := by
      ext s hs
      rw [Measure.map_apply continuous_subtype_val.measurable hs, hEmb.comap_apply,
        Subtype.image_preimage_coe]
      have hsub : (μ : Measure (State d)) (s \ Metric.closedBall 0 R) = 0 :=
        nonpos_iff_eq_zero.mp ((measure_mono (Set.sdiff_subset_compl _ _)).trans_eq hμX)
      have hsum := measure_inter_add_sdiff s hX_mble (μ := (μ : Measure (State d)))
      rw [hsub, add_zero, inter_comm] at hsum
      exact hsum
    have hpush_ν : ν.map Subtype.val = volume.restrict (Metric.closedBall (0 : State d) R) := by
      ext s hs
      dsimp only [ν]
      rw [Measure.map_apply continuous_subtype_val.measurable hs, hEmb.comap_apply,
        Subtype.image_preimage_coe, Measure.restrict_apply (hX_mble.inter hs),
        Measure.restrict_apply hs, inter_comm (Metric.closedBall (0 : State d) R) s,
        inter_assoc, inter_self, inter_comm]
    have h_int_eq : ∀ φ : C(X, ℝ),
        ∫ x, (BoundedContinuousFunction.mkOfCompact φ).compContinuous τ x
          ∂(μ : Measure (State d)) = ∫ x, φ x ∂μX := by
      intro φ
      rw [← hpush_μ, integral_map continuous_subtype_val.measurable.aemeasurable
        ((BoundedContinuousFunction.mkOfCompact φ).compContinuous
          τ).continuous.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hx : τ x.1 = x := Subtype.ext (hτ_val x.1 x.2)
      simp [hx]
    have h_sq_eq : (μ : Measure (State d)).sqDensityEnergy volume = μX.sqDensityEnergy ν := by
      have hac_iff : (μ : Measure (State d)) ≪ volume ↔ μX ≪ ν := by
        constructor
        · intro hac s hs
          obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hs
          dsimp only [ν] at ht0
          rw [Measure.comap_apply _ hEmb.injective hEmb.measurableSet_image' _ htm,
            Measure.restrict_apply (hEmb.measurableSet_image.mpr htm),
            inter_eq_self_of_subset_left (Subtype.coe_image_subset _ _)] at ht0
          refine measure_mono_null hst ?_
          dsimp only [μX]
          rw [Measure.comap_apply _ hEmb.injective hEmb.measurableSet_image' _ htm]
          exact hac ht0
        · intro hac s hs
          obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hs
          refine measure_mono_null hst ?_
          rw [← hpush_μ, Measure.map_apply continuous_subtype_val.measurable htm]
          refine hac ?_
          dsimp only [ν]
          rw [Measure.comap_apply _ hEmb.injective hEmb.measurableSet_image' _
              (continuous_subtype_val.measurable htm),
            Measure.restrict_apply
              (hEmb.measurableSet_image.mpr (continuous_subtype_val.measurable htm)),
            Subtype.image_preimage_coe]
          exact nonpos_iff_eq_zero.mp
            ((measure_mono (Set.inter_subset_left.trans Set.inter_subset_right)).trans_eq ht0)
      by_cases hac : (μ : Measure (State d)) ≪ volume
      · have hacX : μX ≪ ν := hac_iff.mp hac
        rw [Measure.sqDensityEnergy_eq_lintegral hac, Measure.sqDensityEnergy_eq_lintegral hacX]
        let g : State d → ℝ≥0∞ :=
          (Metric.closedBall (0 : State d) R).indicator ((μX.rnDeriv ν) ∘ τ)
        have hg_meas : Measurable g :=
          ((μX.measurable_rnDeriv ν).comp τ.continuous.measurable).indicator hX_mble
        have hg_val : ∀ x : X, g x.1 = μX.rnDeriv ν x := fun x ↦ by
          have hx : τ x.1 = x := Subtype.ext (hτ_val x.1 x.2)
          simp [g, x.2, hx]
        have hwd_g : volume.withDensity g = (μ : Measure (State d)) := by
          ext s hs
          rw [withDensity_apply _ hs, ← hpush_μ,
            Measure.map_apply continuous_subtype_val.measurable hs,
            ← μX.withDensity_rnDeriv_eq ν hacX,
            withDensity_apply _ (continuous_subtype_val.measurable hs)]
          have h1 : ∫⁻ x in Subtype.val ⁻¹' s, μX.rnDeriv ν x ∂ν =
              ∫⁻ z in s, g z ∂(ν.map Subtype.val) := by
            rw [← lintegral_indicator (continuous_subtype_val.measurable hs),
              ← lintegral_indicator hs,
              lintegral_map (hg_meas.indicator hs) continuous_subtype_val.measurable]
            refine lintegral_congr fun x ↦ ?_
            by_cases hx : x.1 ∈ s
            · simp [hx, hg_val x]
            · simp [hx]
          rw [h1, hpush_ν, Measure.restrict_restrict hs, lintegral_indicator hX_mble,
            Measure.restrict_restrict hX_mble]
          rw [← lintegral_indicator (hX_mble.inter hs), ← lintegral_indicator (hs.inter hX_mble)]
          refine lintegral_congr fun z ↦ ?_
          by_cases hz1 : z ∈ Metric.closedBall (0 : State d) R <;>
            by_cases hz2 : z ∈ s <;> simp [g, hz1, hz2]
        have hrn_eq : (μ : Measure (State d)).rnDeriv volume =ᵐ[volume] g := by
          rw [← hwd_g]
          exact Measure.rnDeriv_withDensity volume hg_meas
        calc ∫⁻ x, ((μ : Measure (State d)).rnDeriv volume x) ^ 2
          _ = ∫⁻ x, (g x) ^ 2 := lintegral_congr_ae (hrn_eq.mono fun x hx ↦ congrArg (· ^ 2) hx)
          _ = ∫⁻ x, ((Metric.closedBall (0 : State d) R).indicator
                (fun z ↦ (g z) ^ 2)) x := by
              refine lintegral_congr fun z ↦ ?_
              by_cases hz : z ∈ Metric.closedBall (0 : State d) R <;> simp [g, hz]
          _ = ∫⁻ x in Metric.closedBall (0 : State d) R, (g x) ^ 2 :=
              lintegral_indicator (f := fun z ↦ (g z) ^ 2) hX_mble
          _ = ∫⁻ x, (g x.1) ^ 2 ∂ν := by
              rw [← hpush_ν, lintegral_map (hg_meas.pow_const 2) continuous_subtype_val.measurable]
          _ = ∫⁻ x, (μX.rnDeriv ν x) ^ 2 ∂ν := by
              refine lintegral_congr fun x ↦ ?_
              rw [hg_val x]
      · have hacX : ¬ μX ≪ ν := mt hac_iff.mpr hac
        rw [Measure.sqDensityEnergy_of_not_ac hac, Measure.sqDensityEnergy_of_not_ac hacX]
    rw [h_sq_eq, Measure.sqDensityEnergy_eq_iSup_continuousMap μX ν]
    refine iSup_congr fun φ ↦ ?_
    rw [h_int_eq φ]
  have hsc : LowerSemicontinuousOn (fun μ : ProbabilityMeasure (State d) ↦
      ⨆ φ : C(X, ℝ), ENNReal.ofReal
        (2 * ∫ x, (BoundedContinuousFunction.mkOfCompact φ).compContinuous τ x
          ∂(μ : Measure (State d)) - ∫ x, (φ x) ^ 2 ∂ν)) S := by
    refine LowerSemicontinuous.lowerSemicontinuousOn ?_ S
    refine lowerSemicontinuous_iSup fun φ ↦ ?_
    have hcont_int : Continuous (fun μ : ProbabilityMeasure (State d) ↦
        ∫ x, (BoundedContinuousFunction.mkOfCompact φ).compContinuous τ x
          ∂(μ : Measure (State d))) :=
      (FiniteMeasure.continuous_integral_boundedContinuousFunction
        ((BoundedContinuousFunction.mkOfCompact φ).compContinuous τ)).comp
          ProbabilityMeasure.toFiniteMeasure_continuous
    exact (ENNReal.continuous_ofReal.comp
      ((continuous_const.mul hcont_int).sub continuous_const)).lowerSemicontinuous
  have h_lsc_sq : LowerSemicontinuousOn
      (fun μ : ProbabilityMeasure (State d) ↦ (μ : Measure (State d)).sqDensityEnergy volume) S :=
    fun μ hμ a ha ↦ by
      have ha' : a < ⨆ φ : C(X, ℝ), ENNReal.ofReal
          (2 * ∫ x, (BoundedContinuousFunction.mkOfCompact φ).compContinuous τ x
            ∂(μ : Measure (State d)) - ∫ x, (φ x) ^ 2 ∂ν) := by
        rw [← h_sup_eq μ hμ]
        exact ha
      have hmem : S ∈ 𝓝[S] μ := self_mem_nhdsWithin
      filter_upwards [hsc μ hμ a ha', hmem] with ν' hν' hν'S
      change a < (ν' : Measure (State d)).sqDensityEnergy volume
      rw [h_sup_eq ν' hν'S]
      exact hν'
  intro μ hμ a ha
  change a < l2DensityEnergy ε μ at ha
  rw [l2DensityEnergy_def] at ha
  have h_pos : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hb : ENNReal.ofReal ε * a < (μ : Measure (State d)).sqDensityEnergy volume := by
    have h1 := ENNReal.mul_lt_mul_left h_pos.ne' ENNReal.ofReal_ne_top ha
    have h2 : ((ENNReal.ofReal ε)⁻¹ * (μ : Measure (State d)).sqDensityEnergy volume) *
        ENNReal.ofReal ε = (μ : Measure (State d)).sqDensityEnergy volume := by
      rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h_pos.ne' ENNReal.ofReal_ne_top, one_mul]
    rw [mul_comm a (ENNReal.ofReal ε)] at h1
    exact h2 ▸ h1
  filter_upwards [h_lsc_sq μ hμ (ENNReal.ofReal ε * a) hb] with ν' hν'
  change a < l2DensityEnergy ε ν'
  rw [l2DensityEnergy_def]
  have h_inv_pos : 0 < (ENNReal.ofReal ε)⁻¹ := ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top
  have h_inv_top : (ENNReal.ofReal ε)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr h_pos.ne'
  have h1 := ENNReal.mul_lt_mul_left h_inv_pos.ne' h_inv_top hν'
  have h2 : (ENNReal.ofReal ε * a) * (ENNReal.ofReal ε)⁻¹ = a := by
    rw [mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel h_pos.ne' ENNReal.ofReal_ne_top, one_mul]
  rw [mul_comm (ENNReal.ofReal ε)⁻¹ ((ν' : Measure (State d)).sqDensityEnergy volume)]
  exact h2 ▸ h1

/-- Total objective $\mathcal{E}(\mathbb{P}) = \mathcal{G}(\mathbb{P}) +
\mathcal{F}(E_\#\mathbb{P})$ of problem `\eqref{eq:OTsamp2}`. -/
noncomputable def rotEnergy {d m : ℕ} (f₀ : State d → State d) (f : Fin m → State d → State d)
    (T : ℝ) (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)}
    {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤)
    (P : ProbabilityMeasure (ControlDomain d m T Ω U)) : ℝ≥0∞ :=
  controlCost T P +
    barrierEnergy f₀ f T Ω U hpos hfin (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P)

@[simp, grind =]
theorem rotEnergy_def {d m : ℕ} (f₀ : State d → State d) (f : Fin m → State d → State d)
    (T : ℝ) (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)}
    {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤)
    (P : ProbabilityMeasure (ControlDomain d m T Ω U)) :
    rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin P =
      controlCost T P +
        barrierEnergy f₀ f T Ω U hpos hfin
          (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P) :=
  rfl

/-- Total objective $\mathcal{E}_\varepsilon(\mathbb{P}) = \mathcal{G}(\mathbb{P}) +
\mathcal{F}_\varepsilon(E_\#\mathbb{P})$ of problem `\eqref{eq:OTsamp2ep}`. -/
noncomputable def rotEpsEnergy {d m : ℕ} (f₀ : State d → State d) (f : Fin m → State d → State d)
    (T : ℝ) (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)}
    {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) (ε : ℝ)
    (P : ProbabilityMeasure (ControlDomain d m T Ω U)) : ℝ≥0∞ :=
  controlCost T P + l2DensityEnergy ε (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P)

@[simp, grind =]
theorem rotEpsEnergy_def {d m : ℕ} (f₀ : State d → State d) (f : Fin m → State d → State d)
    (T : ℝ) (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)}
    {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) (ε : ℝ)
    (P : ProbabilityMeasure (ControlDomain d m T Ω U)) :
    rotEpsEnergy f₀ f T hT hf hU_comp hU_conv ε P =
      controlCost T P +
        l2DensityEnergy ε (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P) :=
  rfl

end CoreFunctionals

end Papers.arxiv_2509_15571
