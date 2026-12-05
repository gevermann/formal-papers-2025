module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh
   Srivastava, and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2501_13086.ForwardQuality
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts

/-!
# Poisson Point Process Time-Reversal, Interval Splitting, and Marked Uniformization

This module develops the continuous-time Poisson point-process invariance tools needed to bridge
the genuine forward gossip model (`forwardPoissonMeasure` in `ForwardProcess.lean` and
`ForwardQuality.lean`) with time-reversed exploration and discrete uniformized jump chains:

1. **Generic finite-channel Poisson product measure (`poissonPiMeasure`)**:
   - `channelPoissonIntensity`, `poissonPiMeasure`, `channelMarkPMF`, `channelMarkMeasure`.
   - `iIndepFun_poissonPiMeasure`, `isPoissonRandomMeasure_poissonPiMeasure`,
     `forwardPoissonMeasure_eq_poissonPiMeasure`.
2. **Time-reversal invariance on `(0, t]` (`revTime`)**:
   - `map_revTime_nnvolume_restrict_Ioc`:
     `(nnvolume.restrict (Ioc 0 t)).map (revTime t) = nnvolume.restrict (Ioc 0 t)`.
   - `identDistrib_map_revTime_restrict_Ioc`: time-reversal preserves the joint law of
     `fun η e ↦ (η e).restrict (Ioc 0 t)`.
3. **Disjoint interval splitting `(0, c] ∪ (c, t]`**:
   - `indepFun_split_poissonPiMeasure`, `indepFun_split_Ioc_poissonPiMeasure`.
4. **Marked Poisson point-process uniformization**:
   - `unifTimeMeasure`, `unifSpaceMeasure`, `unifChannelMeasure`, `unifToChannels`.
   - `identDistrib_restrict_Ioc_unifChannelMeasure`: equality in joint distribution between
     `(fun η e ↦ (η e).restrict (Ioc 0 t))` under `poissonPiMeasure r` and
     `unifToChannels t` under `unifChannelMeasure r hr t`.
-/

public section

namespace Papers.arxiv_2501_13086

open Finset MeasureTheory Set SimpleGraph ProbabilityTheory
open _root_.TauCeti _root_.TauCeti.Probability
open scoped BigOperators ENNReal NNReal Nat

/-! ### 1. Generic Finite-Channel Poisson Point Process -/

section GenericPoissonPi

/-- Constant scalar-multiple Lebesgue intensity measure `ENNReal.ofReal c • nnvolume` on
`ℝ≥0`. -/
noncomputable def channelPoissonIntensity (c : ℝ) : Measure ℝ≥0 :=
  ENNReal.ofReal c • nnvolume

lemma channelPoissonIntensity_def (c : ℝ) :
    channelPoissonIntensity c = ENNReal.ofReal c • nnvolume := (rfl)

instance instIsLocallyFiniteChannelPoissonIntensity (c : ℝ) :
    IsLocallyFiniteMeasure (channelPoissonIntensity c) := by
  rw [channelPoissonIntensity_def]
  exact Measure.isLocallyFiniteMeasure_smul nnvolume ENNReal.ofReal_ne_top

instance instSigmaFiniteChannelPoissonIntensity (c : ℝ) :
    SigmaFinite (channelPoissonIntensity c) :=
  inferInstance

variable {ι : Type*} [Fintype ι]

/-- Product Poisson point-process probability measure on `ι → Measure ℝ≥0` with constant
intensity `r e` on channel `e : ι`. -/
noncomputable def poissonPiMeasure (r : ι → ℝ) : Measure (ι → Measure ℝ≥0) :=
  Measure.pi fun e ↦ (channelPoissonIntensity (r e)).poissonLaw

lemma poissonPiMeasure_def (r : ι → ℝ) :
    poissonPiMeasure r = Measure.pi fun e ↦ (channelPoissonIntensity (r e)).poissonLaw := (rfl)

instance instIsProbabilityMeasurePoissonPiMeasure (r : ι → ℝ) :
    IsProbabilityMeasure (poissonPiMeasure r) := by
  rw [poissonPiMeasure_def]
  infer_instance

theorem iIndepFun_poissonPiMeasure (r : ι → ℝ) :
    iIndepFun (fun (e : ι) (η : ι → Measure ℝ≥0) ↦ η e) (poissonPiMeasure r) := by
  rw [poissonPiMeasure_def]
  exact iIndepFun_pi (fun _ ↦ aemeasurable_id)

theorem isPoissonRandomMeasure_poissonPiMeasure (r : ι → ℝ) (e : ι) :
    IsPoissonRandomMeasure (poissonPiMeasure r) (fun η : ι → Measure ℝ≥0 ↦ η e)
      (ENNReal.ofReal (r e) • nnvolume) := by
  have hlaw : IsPoissonRandomMeasure (channelPoissonIntensity (r e)).poissonLaw id
      (channelPoissonIntensity (r e)) :=
    Measure.isPoissonRandomMeasure_poissonLaw _
  have hm : MeasurePreserving (fun η : ι → Measure ℝ≥0 ↦ η e)
      (poissonPiMeasure r) (channelPoissonIntensity (r e)).poissonLaw := by
    rw [poissonPiMeasure_def]
    exact measurePreserving_eval _ e
  have hident : IdentDistrib id (fun η : ι → Measure ℝ≥0 ↦ η e)
      (channelPoissonIntensity (r e)).poissonLaw (poissonPiMeasure r) :=
    { aemeasurable_fst := aemeasurable_id
      aemeasurable_snd := (measurable_pi_apply e).aemeasurable
      map_eq := by rw [Measure.map_id, hm.map_eq] }
  have hres := hlaw.of_identDistrib (measurable_pi_apply e) hident
  simpa only [channelPoissonIntensity_def] using hres

lemma forwardPoissonMeasure_eq_poissonPiMeasure {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (rate : ℝ) :
    forwardPoissonMeasure G rate = poissonPiMeasure (fwdEdgeRate G rate) := by
  rw [forwardPoissonMeasure_def, poissonPiMeasure_def]
  congr 1
  funext e
  have heq : edgePoissonIntensity G rate e = channelPoissonIntensity (fwdEdgeRate G rate e) := by
    rw [edgePoissonIntensity_def, channelPoissonIntensity_def]
  have hprm : IsPoissonRandomMeasure (edgePoissonIntensity G rate e).poissonLaw id
      (channelPoissonIntensity (fwdEdgeRate G rate e)) :=
    heq ▸ Measure.isPoissonRandomMeasure_poissonLaw _
  simpa only [Measure.map_id] using hprm.hasLaw_poissonLaw.map_eq

/-- Discrete channel-selection `PMF ι` with weights proportional to `r e > 0`. -/
noncomputable def channelMarkPMF [Nonempty ι] (r : ι → ℝ) (hr : ∀ e, 0 < r e) : PMF ι :=
  let R := ∑ e : ι, r e
  PMF.ofFintype (fun e ↦ ENNReal.ofReal (r e / R)) <| by
    have hR : 0 < ∑ e : ι, r e := Finset.sum_pos (fun e _ ↦ hr e) Finset.univ_nonempty
    have hsum : ∑ e : ι, r e / R = 1 := by
      rw [← Finset.sum_div]
      exact div_self hR.ne'
    rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ div_nonneg (hr e).le hR.le), hsum,
      ENNReal.ofReal_one]

/-- Probability measure on a finite channel type `ι` induced by `channelMarkPMF`. -/
noncomputable def channelMarkMeasure [Nonempty ι] [MeasurableSpace ι] (r : ι → ℝ)
    (hr : ∀ e, 0 < r e) : Measure ι :=
  (channelMarkPMF r hr).toMeasure

lemma channelMarkMeasure_def [Nonempty ι] [MeasurableSpace ι] (r : ι → ℝ) (hr : ∀ e, 0 < r e) :
    channelMarkMeasure r hr = (channelMarkPMF r hr).toMeasure := (rfl)

instance instIsProbabilityMeasureChannelMarkMeasure [Nonempty ι] [MeasurableSpace ι]
    (r : ι → ℝ) (hr : ∀ e, 0 < r e) :
    IsProbabilityMeasure (channelMarkMeasure r hr) := by
  rw [channelMarkMeasure_def]
  infer_instance

lemma channelMarkMeasure_singleton [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (r : ι → ℝ) (hr : ∀ e, 0 < r e) (e : ι) :
    channelMarkMeasure r hr {e} = ENNReal.ofReal (r e / ∑ e' : ι, r e') := by
  rw [channelMarkMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton e),
    channelMarkPMF, PMF.ofFintype_apply]

end GenericPoissonPi

/-! ### 2. Time-Reversal Invariance on `(0, t]` and Interval Splitting -/

section TimeReversalAndSplitting

/-- Time-reversal map `τ ↦ t - τ` on `ℝ≥0` (truncated at `0` for `τ > t`). -/
@[expose] noncomputable def revTime (t τ : ℝ≥0) : ℝ≥0 := t - τ

lemma measurable_revTime (t : ℝ≥0) : Measurable (revTime t) :=
  (continuous_const.sub continuous_id).measurable

lemma measurable_measure_restrict {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) :
    Measurable fun μ : Measure X ↦ μ.restrict s := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  simpa [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hs)

private lemma measurable_measure_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) :
    Measurable fun μ : Measure X ↦ μ.map f :=
  Measure.measurable_map f hf

private lemma nnvolume_restrict_Ioo_eq_Ioc (a b : ℝ≥0) :
    nnvolume.restrict (Ioo a b) = nnvolume.restrict (Ioc a b) := by
  by_cases hab : a < b
  · have hsub : Ioo a b ⊆ Ioc a b := Ioo_subset_Ioc_self
    have hdiff : Ioc a b \ Ioo a b = {b} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hax, hxb⟩, hnot⟩
        by_contra hne
        exact hnot ⟨hax, lt_of_le_of_ne hxb hne⟩
      · intro hxb
        subst hxb
        exact ⟨⟨hab, le_rfl⟩, fun h ↦ lt_irrefl x h.2⟩
    refine Measure.restrict_congr_set ?_
    rw [ae_eq_set, Set.sdiff_eq_empty.mpr hsub, hdiff]
    exact ⟨measure_empty, measure_singleton b⟩
  · have h1 : Ioo a b = ∅ := Set.Ioo_eq_empty hab
    have h2 : Ioc a b = ∅ := Set.Ioc_eq_empty hab
    rw [h1, h2]

/-- Time-reversal `τ ↦ t - τ` preserves `nnvolume.restrict (Ioc 0 t)`. -/
theorem map_revTime_nnvolume_restrict_Ioc (t : ℝ≥0) :
    (nnvolume.restrict (Ioc 0 t)).map (revTime t) = nnvolume.restrict (Ioc 0 t) := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  refine he.map_injective ?_
  rw [← nnvolume_restrict_Ioo_eq_Ioc 0 t,
    Measure.map_map (NNReal.continuous_coe.measurable) (measurable_revTime t)]
  have hL : (nnvolume.restrict (Ioo 0 t)).map ((↑) : ℝ≥0 → ℝ) =
      (volume : Measure ℝ).restrict (Ioo (0 : ℝ) (t : ℝ)) := by
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioo (0 : ℝ) (t : ℝ) = Ioo (0 : ℝ≥0) t := by
      ext x; simp
    rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioo,
      map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioo]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ici]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h.1.le⟩⟩
  have hcomp :
      ((nnvolume.restrict (Ioo 0 t)).map (((↑) : ℝ≥0 → ℝ) ∘ revTime t)) =
      ((nnvolume.restrict (Ioo 0 t)).map ((↑) : ℝ≥0 → ℝ)).map (fun x : ℝ ↦ (t : ℝ) - x) := by
    have hm_sub : Measurable (fun x : ℝ ↦ (t : ℝ) - x) := measurable_const.sub measurable_id
    have hcongr : (nnvolume.restrict (Ioo 0 t)).map (((↑) : ℝ≥0 → ℝ) ∘ revTime t) =
        (nnvolume.restrict (Ioo 0 t)).map ((fun x : ℝ ↦ (t : ℝ) - x) ∘ ((↑) : ℝ≥0 → ℝ)) := by
      refine Measure.map_congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      simp only [Function.comp_apply, revTime, NNReal.coe_sub hτ.2.le]
    rw [hcongr, ← Measure.map_map hm_sub NNReal.continuous_coe.measurable]
  have hpres : MeasurePreserving (fun x : ℝ ↦ (t : ℝ) - x) volume volume := by
    have h1 := Measure.measurePreserving_neg (volume : Measure ℝ)
    have h2 := measurePreserving_add_left (volume : Measure ℝ) (t : ℝ)
    refine ⟨measurable_const.sub measurable_id, ?_⟩
    simpa only [Function.comp_def, sub_eq_add_neg] using (h2.comp h1).map_eq
  have hmap_vol :
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) (t : ℝ))).map (fun x : ℝ ↦ (t : ℝ) - x) =
      (volume : Measure ℝ).restrict (Ioo (0 : ℝ) (t : ℝ)) := by
    have hpre : (fun x : ℝ ↦ (t : ℝ) - x) ⁻¹' Ioo (0 : ℝ) (t : ℝ) = Ioo (0 : ℝ) (t : ℝ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hme : MeasurableEmbedding (fun x : ℝ ↦ (t : ℝ) - x) :=
      (Homeomorph.subLeft (t : ℝ)).measurableEmbedding
    conv_lhs => rw [← hpre, ← hme.restrict_map]
    rw [hpres.map_eq]
  rw [hcomp, hL, hmap_vol]

private lemma identDistrib_of_isPoissonRandomMeasure
    {Ω₁ Ω₂ X : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace X]
    {P : Measure Ω₁} {Q : Measure Ω₂} {N : Ω₁ → Measure X} {M : Ω₂ → Measure X}
    {Λ : Measure X} [SigmaFinite Λ] (hN : IsPoissonRandomMeasure P N Λ)
    (hM : IsPoissonRandomMeasure Q M Λ) (hNm : Measurable N) (hMm : Measurable M) :
    IdentDistrib N M P Q :=
  ⟨hNm.aemeasurable, hMm.aemeasurable,
    hN.hasLaw_poissonLaw.map_eq.trans hM.hasLaw_poissonLaw.map_eq.symm⟩

/-- **Time-reversal invariance of `poissonPiMeasure` on `(0, t]`**:
pushing each restricted arrival measure `(η e).restrict (Ioc 0 t)` through `revTime t` preserves
the joint distribution of the entire channel configuration under `poissonPiMeasure r`. -/
theorem identDistrib_map_revTime_restrict_Ioc {ι : Type*} [Fintype ι] (r : ι → ℝ) (t : ℝ≥0) :
    IdentDistrib
      (fun (η : ι → Measure ℝ≥0) (e : ι) ↦ ((η e).restrict (Ioc 0 t)).map (revTime t))
      (fun (η : ι → Measure ℝ≥0) (e : ι) ↦ (η e).restrict (Ioc 0 t))
      (poissonPiMeasure r) (poissonPiMeasure r) := by
  have hm_rev : ∀ e : ι, Measurable fun η : ι → Measure ℝ≥0 ↦
      ((η e).restrict (Ioc 0 t)).map (revTime t) := fun e ↦
    (measurable_measure_map (measurable_revTime t)).comp
      ((measurable_measure_restrict measurableSet_Ioc).comp (measurable_pi_apply e))
  have hm_id : ∀ e : ι, Measurable fun η : ι → Measure ℝ≥0 ↦ (η e).restrict (Ioc 0 t) :=
    fun e ↦ (measurable_measure_restrict measurableSet_Ioc).comp (measurable_pi_apply e)
  have hind_id : iIndepFun (fun e (η : ι → Measure ℝ≥0) ↦ (η e).restrict (Ioc 0 t))
      (poissonPiMeasure r) :=
    (iIndepFun_poissonPiMeasure r).comp
      (fun _ μ ↦ μ.restrict (Ioc 0 t)) (fun _ ↦ measurable_measure_restrict measurableSet_Ioc)
  have hind_rev : iIndepFun
      (fun e (η : ι → Measure ℝ≥0) ↦ ((η e).restrict (Ioc 0 t)).map (revTime t))
      (poissonPiMeasure r) :=
    hind_id.comp (fun _ μ ↦ μ.map (revTime t))
      (fun _ ↦ measurable_measure_map (measurable_revTime t))
  have hprm : ∀ e : ι, IdentDistrib
      (fun η : ι → Measure ℝ≥0 ↦ ((η e).restrict (Ioc 0 t)).map (revTime t))
      (fun η : ι → Measure ℝ≥0 ↦ (η e).restrict (Ioc 0 t))
      (poissonPiMeasure r) (poissonPiMeasure r) := by
    intro e
    have h1 : IsPoissonRandomMeasure (poissonPiMeasure r)
        (fun η : ι → Measure ℝ≥0 ↦ (η e).restrict (Ioc 0 t))
        ((ENNReal.ofReal (r e) • nnvolume).restrict (Ioc 0 t)) :=
      (isPoissonRandomMeasure_poissonPiMeasure r e).restrict measurableSet_Ioc
    have h2 : IsPoissonRandomMeasure (poissonPiMeasure r)
        (fun η : ι → Measure ℝ≥0 ↦ ((η e).restrict (Ioc 0 t)).map (revTime t))
        (((ENNReal.ofReal (r e) • nnvolume).restrict (Ioc 0 t)).map (revTime t)) :=
      h1.map (measurable_revTime t)
    have hint_eq :
        (((ENNReal.ofReal (r e) • nnvolume).restrict (Ioc 0 t)).map (revTime t)) =
          (ENNReal.ofReal (r e) • nnvolume).restrict (Ioc 0 t) := by
      rw [Measure.restrict_smul, Measure.map_smul _ (measurable_revTime t).aemeasurable,
        map_revTime_nnvolume_restrict_Ioc t]
    rw [hint_eq] at h2
    have : SigmaFinite ((ENNReal.ofReal (r e) • nnvolume).restrict (Ioc 0 t)) := by
      rw [← channelPoissonIntensity_def]; infer_instance
    exact identDistrib_of_isPoissonRandomMeasure h2 h1 (hm_rev e) (hm_id e)
  have hlaw_rev := hind_rev.hasLaw_pi (fun e ↦ hasLaw_map (hm_rev e).aemeasurable)
  have hlaw_id := hind_id.hasLaw_pi (fun e ↦ hasLaw_map (hm_id e).aemeasurable)
  have hpi_eq :
      (Measure.pi fun e : ι ↦ (poissonPiMeasure r).map
        (fun η : ι → Measure ℝ≥0 ↦ ((η e).restrict (Ioc 0 t)).map (revTime t))) =
      Measure.pi fun e : ι ↦ (poissonPiMeasure r).map
        (fun η : ι → Measure ℝ≥0 ↦ (η e).restrict (Ioc 0 t)) := by
    congr 1
    funext e
    exact (hprm e).map_eq
  refine ⟨(measurable_pi_iff.mpr hm_rev).aemeasurable,
    (measurable_pi_iff.mpr hm_id).aemeasurable, ?_⟩
  rw [hlaw_rev.map_eq, hlaw_id.map_eq, hpi_eq]

/-- **General interval-splitting independence for `poissonPiMeasure`**:
for any two disjoint measurable subsets `s₁, s₂ ⊆ ℝ≥0`, the restricted channel processes on `s₁`
and `s₂` are independent under `poissonPiMeasure r`. -/
theorem indepFun_split_poissonPiMeasure {ι : Type*} [Fintype ι] (r : ι → ℝ)
    {s₁ s₂ : Set ℝ≥0} (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂)
    (hdisj : Disjoint s₁ s₂) :
    IndepFun
      (fun (η : ι → Measure ℝ≥0) (e : ι) ↦ (η e).restrict s₁)
      (fun (η : ι → Measure ℝ≥0) (e : ι) ↦ (η e).restrict s₂)
      (poissonPiMeasure r) := by
  classical
  let Z : ι × Fin 2 → (ι → Measure ℝ≥0) → Measure ℝ≥0 :=
    fun p η ↦ if p.2 = 0 then (η p.1).restrict s₁ else (η p.1).restrict s₂
  have hZm : ∀ p, Measurable (Z p) := by
    rintro ⟨e, b⟩
    dsimp only [Z]
    split_ifs
    · exact (measurable_measure_restrict hs₁).comp (measurable_pi_apply e)
    · exact (measurable_measure_restrict hs₂).comp (measurable_pi_apply e)
  have hZ_indep : iIndepFun Z (poissonPiMeasure r) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let A₀ : ι → Set (Measure ℝ≥0) :=
      fun e ↦ if (e, (0 : Fin 2)) ∈ S then sets (e, 0) else Set.univ
    let A₁ : ι → Set (Measure ℝ≥0) :=
      fun e ↦ if (e, (1 : Fin 2)) ∈ S then sets (e, 1) else Set.univ
    have hA₀ : ∀ e, MeasurableSet (A₀ e) := fun e ↦ by
      dsimp only [A₀]; split_ifs with h <;> [exact hsets _ h; exact MeasurableSet.univ]
    have hA₁ : ∀ e, MeasurableSet (A₁ e) := fun e ↦ by
      dsimp only [A₁]; split_ifs with h <;> [exact hsets _ h; exact MeasurableSet.univ]
    let B₀ : ι → Set (Measure ℝ≥0) := fun e ↦ {μ | μ.restrict s₁ ∈ A₀ e}
    let B₁ : ι → Set (Measure ℝ≥0) := fun e ↦ {μ | μ.restrict s₂ ∈ A₁ e}
    have hB₀ : ∀ e, MeasurableSet (B₀ e) := fun e ↦ measurable_measure_restrict hs₁ (hA₀ e)
    have hB₁ : ∀ e, MeasurableSet (B₁ e) := fun e ↦ measurable_measure_restrict hs₂ (hA₁ e)
    have hinter :
        (⋂ p ∈ S, Z p ⁻¹' sets p) =
          ⋂ e ∈ (Finset.univ : Finset ι), (fun η : ι → Measure ℝ≥0 ↦ η e) ⁻¹' (B₀ e ∩ B₁ e) := by
      ext η
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff, Finset.mem_univ,
        true_implies, B₀, B₁, Set.mem_ofPred_eq]
      constructor
      · intro h e
        refine ⟨?_, ?_⟩
        · dsimp only [A₀]
          split_ifs with h0
          · exact h (e, 0) h0
          · trivial
        · dsimp only [A₁]
          split_ifs with h1
          · exact h (e, 1) h1
          · trivial
      · rintro h ⟨e, b⟩ hb
        fin_cases b
        · have he := (h e).1
          dsimp only [A₀] at he
          simpa [Z, ite_eq_left (by simpa using hb)] using he
        · have he := (h e).2
          dsimp only [A₁] at he
          simpa [Z, ite_eq_left (by simpa using hb)] using he
    have hprod_all :
        (poissonPiMeasure r) (⋂ e ∈ (Finset.univ : Finset ι),
            (fun η : ι → Measure ℝ≥0 ↦ η e) ⁻¹' (B₀ e ∩ B₁ e)) =
          ∏ e : ι, (poissonPiMeasure r) ((fun η : ι → Measure ℝ≥0 ↦ η e) ⁻¹' (B₀ e ∩ B₁ e)) :=
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (iIndepFun_poissonPiMeasure r))
        Finset.univ (fun e _ ↦ (hB₀ e).inter (hB₁ e))
    have hsplit_e : ∀ e : ι,
        (poissonPiMeasure r) ((fun η : ι → Measure ℝ≥0 ↦ η e) ⁻¹' (B₀ e ∩ B₁ e)) =
          (poissonPiMeasure r) ((fun η : ι → Measure ℝ≥0 ↦ η e) ⁻¹' B₀ e) *
            (poissonPiMeasure r) ((fun η : ι → Measure ℝ≥0 ↦ η e) ⁻¹' B₁ e) := by
      intro e
      have hind_e :=
        (isPoissonRandomMeasure_poissonPiMeasure r e).indepFun_restrict hs₁ hs₂ hdisj
      exact indepFun_iff_measure_inter_preimage_eq_mul.mp hind_e (A₀ e) (A₁ e) (hA₀ e) (hA₁ e)
    rw [hinter, hprod_all]
    simp_rw [hsplit_e, Finset.prod_mul_distrib]
    have hf₀ :
        (∏ e : ι, (poissonPiMeasure r) ((fun η : ι → Measure ℝ≥0 ↦ η e) ⁻¹' B₀ e)) =
          ∏ e ∈ Finset.univ with (e, (0 : Fin 2)) ∈ S,
            (poissonPiMeasure r) (Z (e, 0) ⁻¹' sets (e, 0)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun e : ι ↦ (e, (0 : Fin 2)) ∈ S)]
      have hother :
          ∏ e ∈ Finset.univ.filter (fun e : ι ↦ (e, (0 : Fin 2)) ∉ S),
            (poissonPiMeasure r) ((fun η : ι → Measure ℝ≥0 ↦ η e) ⁻¹' B₀ e) = 1 := by
        refine Finset.prod_eq_one fun e he ↦ ?_
        have hnot : (e, (0 : Fin 2)) ∉ S := (Finset.mem_filter.mp he).2
        have hpre : (fun η : ι → Measure ℝ≥0 ↦ η e) ⁻¹' B₀ e = Set.univ := by
          ext η
          simp [B₀, A₀, hnot]
        rw [hpre, measure_univ]
      rw [hother, mul_one]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have hmem : (e, (0 : Fin 2)) ∈ S := (Finset.mem_filter.mp he).2
      congr 1
      ext η
      simp [B₀, A₀, Z, hmem]
    have hf₁ :
        (∏ e : ι, (poissonPiMeasure r) ((fun η : ι → Measure ℝ≥0 ↦ η e) ⁻¹' B₁ e)) =
          ∏ e ∈ Finset.univ with (e, (1 : Fin 2)) ∈ S,
            (poissonPiMeasure r) (Z (e, 1) ⁻¹' sets (e, 1)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun e : ι ↦ (e, (1 : Fin 2)) ∈ S)]
      have hother :
          ∏ e ∈ Finset.univ.filter (fun e : ι ↦ (e, (1 : Fin 2)) ∉ S),
            (poissonPiMeasure r) ((fun η : ι → Measure ℝ≥0 ↦ η e) ⁻¹' B₁ e) = 1 := by
        refine Finset.prod_eq_one fun e he ↦ ?_
        have hnot : (e, (1 : Fin 2)) ∉ S := (Finset.mem_filter.mp he).2
        have hpre : (fun η : ι → Measure ℝ≥0 ↦ η e) ⁻¹' B₁ e = Set.univ := by
          ext η
          simp [B₁, A₁, hnot]
        rw [hpre, measure_univ]
      rw [hother, mul_one]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have hmem : (e, (1 : Fin 2)) ∈ S := (Finset.mem_filter.mp he).2
      congr 1
      ext η
      simp [B₁, A₁, Z, hmem]
    rw [hf₀, hf₁]
    let S₀ : Finset (ι × Fin 2) :=
      (Finset.univ.filter (fun e : ι ↦ (e, (0 : Fin 2)) ∈ S)).image (fun e ↦ (e, (0 : Fin 2)))
    let S₁ : Finset (ι × Fin 2) :=
      (Finset.univ.filter (fun e : ι ↦ (e, (1 : Fin 2)) ∈ S)).image (fun e ↦ (e, (1 : Fin 2)))
    have hS0_eq :
        (∏ e ∈ Finset.univ with (e, (0 : Fin 2)) ∈ S,
            (poissonPiMeasure r) (Z (e, 0) ⁻¹' sets (e, 0))) =
          ∏ p ∈ S₀, (poissonPiMeasure r) (Z p ⁻¹' sets p) := by
      rw [Finset.prod_image]
      intro a _ b _ h
      exact (Prod.mk.inj h).1
    have hS1_eq :
        (∏ e ∈ Finset.univ with (e, (1 : Fin 2)) ∈ S,
            (poissonPiMeasure r) (Z (e, 1) ⁻¹' sets (e, 1))) =
          ∏ p ∈ S₁, (poissonPiMeasure r) (Z p ⁻¹' sets p) := by
      rw [Finset.prod_image]
      intro a _ b _ h
      exact (Prod.mk.inj h).1
    have hdisjS : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]
      rintro ⟨e, b⟩ h0 h1
      rcases Finset.mem_image.mp h0 with ⟨e0, _, he0⟩
      rcases Finset.mem_image.mp h1 with ⟨e1, _, he1⟩
      have hb0 := (Prod.mk.inj he0).2
      have hb1 := (Prod.mk.inj he1).2
      rw [← hb0] at hb1
      exact absurd hb1 (by decide)
    have hunionS : S₀ ∪ S₁ = S := by
      ext ⟨e, b⟩
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, S₀, S₁]
      fin_cases b
      · constructor
        · rintro (⟨a, ha, h⟩ | ⟨a, _, h⟩)
          · rcases Prod.mk.inj h with ⟨rfl, _⟩; exact ha
          · exact absurd (Prod.mk.inj h).2 (by decide)
        · intro h; exact Or.inl ⟨e, h, rfl⟩
      · constructor
        · rintro (⟨a, _, h⟩ | ⟨a, ha, h⟩)
          · exact absurd (Prod.mk.inj h).2 (by decide)
          · rcases Prod.mk.inj h with ⟨rfl, _⟩; exact ha
        · intro h; exact Or.inr ⟨e, h, rfl⟩
    rw [hS0_eq, hS1_eq, ← Finset.prod_union hdisjS, hunionS]
  let S₀ : Finset (ι × Fin 2) := Finset.univ.image (fun e : ι ↦ (e, (0 : Fin 2)))
  let S₁ : Finset (ι × Fin 2) := Finset.univ.image (fun e : ι ↦ (e, (1 : Fin 2)))
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    rintro ⟨e, b⟩ h0 h1
    rcases Finset.mem_image.mp h0 with ⟨e0, _, he0⟩
    rcases Finset.mem_image.mp h1 with ⟨e1, _, he1⟩
    have hb : (0 : Fin 2) = 1 := (Prod.mk.inj he0).2.trans (Prod.mk.inj he1).2.symm
    exact absurd hb (by decide)
  have hind := hZ_indep.indepFun_finset S₀ S₁ hdisj hZm
  let φ₀ : (S₀ → Measure ℝ≥0) → (ι → Measure ℝ≥0) :=
    fun f e ↦ f ⟨(e, 0), Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩⟩
  let φ₁ : (S₁ → Measure ℝ≥0) → (ι → Measure ℝ≥0) :=
    fun f e ↦ f ⟨(e, 1), Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩⟩
  have hφ₀ : Measurable φ₀ :=
    measurable_pi_iff.mpr fun e ↦ measurable_pi_apply _
  have hφ₁ : Measurable φ₁ :=
    measurable_pi_iff.mpr fun e ↦ measurable_pi_apply _
  exact hind.comp hφ₀ hφ₁

/-- **Interval-splitting independence for `poissonPiMeasure`**:
for any `c, t : ℝ≥0`, the restricted channel processes on `(0, c]` and `(c, t]` are independent
under `poissonPiMeasure r`. -/
theorem indepFun_split_Ioc_poissonPiMeasure {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (c t : ℝ≥0) :
    IndepFun
      (fun (η : ι → Measure ℝ≥0) (e : ι) ↦ (η e).restrict (Ioc 0 c))
      (fun (η : ι → Measure ℝ≥0) (e : ι) ↦ (η e).restrict (Ioc c t))
      (poissonPiMeasure r) :=
  indepFun_split_poissonPiMeasure r measurableSet_Ioc measurableSet_Ioc <|
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_le_of_gt hx₂.1 hx₁.2

end TimeReversalAndSplitting

/-! ### 3. Marked Poisson Point-Process Uniformization -/

section PoissonUniformization

/-- Uniform probability measure on `(0, 1] ⊆ ℝ≥0`. -/
noncomputable def unifTimeMeasure : Measure ℝ≥0 :=
  nnvolume.restrict (Ioc 0 1)

lemma unifTimeMeasure_def : unifTimeMeasure = nnvolume.restrict (Ioc 0 1) := (rfl)

instance instIsProbabilityMeasureUnifTimeMeasure : IsProbabilityMeasure unifTimeMeasure := by
  refine ⟨?_⟩
  rw [unifTimeMeasure_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    nnvolume_Ioc]
  simp

theorem ae_mem_Ioc_unifTimeMeasure :
    ∀ᵐ u ∂unifTimeMeasure, u ∈ Ioc (0 : ℝ≥0) 1 := by
  rw [unifTimeMeasure_def]
  exact ae_restrict_mem measurableSet_Ioc

/-- Scaling `unifTimeMeasure` by `t > 0` and multiplying mass by `t` recovers
`nnvolume.restrict (Ioc 0 t)`. -/
theorem smul_map_mul_unifTimeMeasure {t : ℝ≥0} (ht : 0 < t) :
    (t : ℝ≥0∞) • (unifTimeMeasure.map (fun u : ℝ≥0 ↦ t * u)) = nnvolume.restrict (Ioc 0 t) := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  refine he.map_injective ?_
  have ht_real : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr ht.ne'
  have h1 : (nnvolume.restrict (Ioc (0 : ℝ≥0) 1)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) 1) := by
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) 1 = Ioc (0 : ℝ≥0) 1 := by
      ext x; simp
    rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
      map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h.1.le⟩⟩
  have hL :
      ((t : ℝ≥0∞) • (unifTimeMeasure.map (fun u : ℝ≥0 ↦ t * u))).map ((↑) : ℝ≥0 → ℝ) =
        (t : ℝ≥0∞) • ((volume.restrict (Ioc (0 : ℝ) 1)).map (fun x : ℝ ↦ (t : ℝ) * x)) := by
    have hm_nn : Measurable (fun u : ℝ≥0 ↦ t * u) := measurable_const.mul measurable_id
    have hm_r : Measurable (fun x : ℝ ↦ (t : ℝ) * x) := measurable_const.mul measurable_id
    rw [Measure.map_smul _ NNReal.continuous_coe.measurable.aemeasurable,
      unifTimeMeasure_def, Measure.map_map NNReal.continuous_coe.measurable hm_nn]
    have hcomp : ((↑) : ℝ≥0 → ℝ) ∘ (fun u : ℝ≥0 ↦ t * u) =
        (fun x : ℝ ↦ (t : ℝ) * x) ∘ ((↑) : ℝ≥0 → ℝ) := by
      ext u; simp
    rw [hcomp, ← Measure.map_map hm_r NNReal.continuous_coe.measurable, h1]
  have hR : (nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (t : ℝ) = Ioc (0 : ℝ≥0) t := by
      ext x; simp
    rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
      map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h.1.le⟩⟩
  have hpre_mul : (fun x : ℝ ↦ (t : ℝ) * x) ⁻¹' Ioc (0 : ℝ) (t : ℝ) = Ioc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc]
    have ht_pos : (0 : ℝ) < (t : ℝ) := ht
    constructor
    · rintro ⟨h1', h2'⟩
      exact ⟨pos_of_mul_pos_right h1' ht_pos.le, (mul_le_iff_le_one_right ht_pos).mp h2'⟩
    · rintro ⟨h1', h2'⟩
      exact ⟨mul_pos ht_pos h1', (mul_le_iff_le_one_right ht_pos).mpr h2'⟩
  have hme : MeasurableEmbedding (fun x : ℝ ↦ (t : ℝ) * x) :=
    (Homeomorph.mulLeft₀ (t : ℝ) ht_real).measurableEmbedding
  have hmap :
      ((volume.restrict (Ioc (0 : ℝ) 1)).map (fun x : ℝ ↦ (t : ℝ) * x)) =
        (volume.map (fun x : ℝ ↦ (t : ℝ) * x)).restrict (Ioc (0 : ℝ) (t : ℝ)) := by
    conv_lhs => rw [← hpre_mul, ← hme.restrict_map]
  have hsmul : (t : ℝ≥0∞) • (volume.map (fun x : ℝ ↦ (t : ℝ) * x)) = volume := by
    have hs := Real.smul_map_volume_mul_left ht_real
    have h_pos : (0 : ℝ) < (t : ℝ) := ht
    have habs : ENNReal.ofReal |(t : ℝ)| = (t : ℝ≥0∞) := by
      rw [abs_of_pos h_pos, ENNReal.ofReal_coe_nnreal]
    rwa [habs] at hs
  rw [hL, hR, hmap, ← Measure.restrict_smul, hsmul]

section MarkedChannelSpace

variable {ι : Type*}

/-- Rescaling and demultiplexing a marked point configuration `ξ : Measure (ℝ≥0 × ι)` into
per-channel arrival measures on `(0, t]`. -/
noncomputable def unifToChannels [MeasurableSpace ι] (t : ℝ≥0) (ξ : Measure (ℝ≥0 × ι)) (e : ι) :
    Measure ℝ≥0 :=
  (ξ.restrict {p : ℝ≥0 × ι | p.2 = e}).map (fun p ↦ t * p.1)

lemma unifToChannels_def [MeasurableSpace ι] (t : ℝ≥0) (ξ : Measure (ℝ≥0 × ι)) (e : ι) :
    unifToChannels t ξ e = (ξ.restrict {p : ℝ≥0 × ι | p.2 = e}).map (fun p ↦ t * p.1) := (rfl)

lemma measurable_unifToChannels [MeasurableSpace ι] [MeasurableSingletonClass ι] (t : ℝ≥0) :
    Measurable (unifToChannels (ι := ι) t) := by
  refine measurable_pi_iff.mpr fun e ↦ ?_
  have hset : MeasurableSet {p : ℝ≥0 × ι | p.2 = e} :=
    measurable_snd (measurableSet_singleton e)
  have hm_map : Measurable (fun p : ℝ≥0 × ι ↦ t * p.1) :=
    measurable_const.mul measurable_fst
  have hres : Measurable fun ξ : Measure (ℝ≥0 × ι) ↦
      (ξ.restrict {p : ℝ≥0 × ι | p.2 = e}).map (fun p ↦ t * p.1) :=
    (measurable_measure_map hm_map).comp (measurable_measure_restrict hset)
  simpa only [unifToChannels_def] using hres

variable [Fintype ι] [Nonempty ι]

/-- Total nonnegative Poisson jump rate `(∑ e, r e) * t` on `(0, t]`. -/
noncomputable def unifTotalRate (r : ι → ℝ) (hr : ∀ e, 0 < r e) (t : ℝ≥0) : ℝ≥0 :=
  ⟨(∑ e : ι, r e) * (t : ℝ),
    mul_nonneg (Finset.sum_pos (fun e _ ↦ hr e) Finset.univ_nonempty).le t.coe_nonneg⟩

lemma unifTotalRate_coe (r : ι → ℝ) (hr : ∀ e, 0 < r e) (t : ℝ≥0) :
    ((unifTotalRate r hr t : ℝ≥0) : ℝ) = (∑ e : ι, r e) * (t : ℝ) := (rfl)

variable [MeasurableSpace ι]

/-- Joint mark-time probability measure `unifTimeMeasure × channelMarkMeasure r hr` on
`ℝ≥0 × ι`. -/
noncomputable def unifSpaceMeasure (r : ι → ℝ) (hr : ∀ e, 0 < r e) : Measure (ℝ≥0 × ι) :=
  unifTimeMeasure.prod (channelMarkMeasure r hr)

lemma unifSpaceMeasure_def (r : ι → ℝ) (hr : ∀ e, 0 < r e) :
    unifSpaceMeasure r hr = unifTimeMeasure.prod (channelMarkMeasure r hr) := (rfl)

instance instIsProbabilityMeasureUnifSpaceMeasure (r : ι → ℝ) (hr : ∀ e, 0 < r e) :
    IsProbabilityMeasure (unifSpaceMeasure r hr) := by
  rw [unifSpaceMeasure_def]
  infer_instance

/-- Uniformized finite Poisson point-process law on `(0, 1] × ι` with total intensity
`(∑ e, r e) * t`. -/
noncomputable def unifChannelMeasure (r : ι → ℝ) (hr : ∀ e, 0 < r e) (t : ℝ≥0) :
    Measure (Measure (ℝ≥0 × ι)) :=
  finitePoissonLaw (unifTotalRate r hr t) (unifSpaceMeasure r hr)

lemma unifChannelMeasure_def (r : ι → ℝ) (hr : ∀ e, 0 < r e) (t : ℝ≥0) :
    unifChannelMeasure r hr t = finitePoissonLaw (unifTotalRate r hr t) (unifSpaceMeasure r hr) :=
  (rfl)

instance instIsProbabilityMeasureUnifChannelMeasure (r : ι → ℝ) (hr : ∀ e, 0 < r e)
    (t : ℝ≥0) : IsProbabilityMeasure (unifChannelMeasure r hr t) := by
  rw [unifChannelMeasure_def]
  infer_instance

variable [MeasurableSingletonClass ι]

/-- **Poisson Uniformization Theorem**:
for any `t > 0`, the restricted product Poisson random measure
`fun η e ↦ (η e).restrict (Ioc 0 t)` under `poissonPiMeasure r` has the exact same joint
distribution across all channels `e : ι` as the demultiplexed marked finite Poisson sampling
process `unifToChannels t` under `unifChannelMeasure r hr t`. -/
theorem identDistrib_restrict_Ioc_unifChannelMeasure (r : ι → ℝ) (hr : ∀ e, 0 < r e)
    {t : ℝ≥0} (ht : 0 < t) :
    IdentDistrib
      (fun (η : ι → Measure ℝ≥0) (e : ι) ↦ (η e).restrict (Ioc 0 t))
      (unifToChannels (ι := ι) t)
      (poissonPiMeasure r)
      (unifChannelMeasure r hr t) := by
  let R : ℝ := ∑ e : ι, r e
  have hR_pos : 0 < R := Finset.sum_pos (fun e _ ↦ hr e) Finset.univ_nonempty
  have hm_poi : ∀ e : ι, Measurable fun η : ι → Measure ℝ≥0 ↦ (η e).restrict (Ioc 0 t) :=
    fun e ↦ (measurable_measure_restrict measurableSet_Ioc).comp (measurable_pi_apply e)
  have hm_unif : ∀ e : ι, Measurable fun ξ : Measure (ℝ≥0 × ι) ↦ unifToChannels t ξ e :=
    fun e ↦ (measurable_pi_apply e).comp (measurable_unifToChannels t)
  have hind_poi :
      iIndepFun (fun e (η : ι → Measure ℝ≥0) ↦ (η e).restrict (Ioc 0 t)) (poissonPiMeasure r) :=
    (iIndepFun_poissonPiMeasure r).comp
      (fun _ μ ↦ μ.restrict (Ioc 0 t)) (fun _ ↦ measurable_measure_restrict measurableSet_Ioc)
  have hprm_base :
      IsPoissonRandomMeasure (unifChannelMeasure r hr t) id
        (((unifTotalRate r hr t : ℝ≥0) : ℝ≥0∞) • unifSpaceMeasure r hr) := by
    rw [unifChannelMeasure_def]
    exact isPoissonRandomMeasure_finitePoissonLaw (unifTotalRate r hr t) (unifSpaceMeasure r hr)
  let A : ι → Set (ℝ≥0 × ι) := fun e ↦ {p : ℝ≥0 × ι | p.2 = e}
  have hA_meas : ∀ e, MeasurableSet (A e) := fun e ↦ measurable_snd (measurableSet_singleton e)
  have hA_disj : Pairwise fun e₁ e₂ ↦ Disjoint (A e₁) (A e₂) := by
    intro e₁ e₂ hne
    rw [Set.disjoint_left]
    intro p h1 h2
    exact hne (h1.symm.trans h2)
  have hind_unif : iIndepFun (fun e ξ ↦ unifToChannels t ξ e) (unifChannelMeasure r hr t) := by
    have h := (hprm_base.iIndepFun_restrict hA_meas hA_disj).comp
      (fun _ μ ↦ μ.map (fun p : ℝ≥0 × ι ↦ t * p.1))
      (fun _ ↦ measurable_measure_map (measurable_const.mul measurable_fst))
    simpa only [Function.comp_def, id, A, unifToChannels_def] using h
  have hm_map_fst : Measurable (fun p : ℝ≥0 × ι ↦ t * p.1) :=
    measurable_const.mul measurable_fst
  have hm_mul_t : Measurable (fun u : ℝ≥0 ↦ t * u) :=
    measurable_const.mul measurable_id
  have hident_e : ∀ e : ι,
      IdentDistrib
        (fun η : ι → Measure ℝ≥0 ↦ (η e).restrict (Ioc 0 t))
        (fun ξ : Measure (ℝ≥0 × ι) ↦ unifToChannels t ξ e)
        (poissonPiMeasure r) (unifChannelMeasure r hr t) := by
    intro e
    have hp1 : IsPoissonRandomMeasure (poissonPiMeasure r)
        (fun η : ι → Measure ℝ≥0 ↦ (η e).restrict (Ioc 0 t))
        ((ENNReal.ofReal (r e) • nnvolume).restrict (Ioc 0 t)) :=
      (isPoissonRandomMeasure_poissonPiMeasure r e).restrict measurableSet_Ioc
    have hp2 : IsPoissonRandomMeasure (unifChannelMeasure r hr t)
        (fun ξ : Measure (ℝ≥0 × ι) ↦ unifToChannels t ξ e)
        ((((((unifTotalRate r hr t : ℝ≥0) : ℝ≥0∞) • unifSpaceMeasure r hr).restrict (A e)).map
          (fun p : ℝ≥0 × ι ↦ t * p.1))) := by
      have h := (hprm_base.restrict (hA_meas e)).map hm_map_fst
      simpa only [id, A, unifToChannels_def] using h
    have hint_eq :
        (((((unifTotalRate r hr t : ℝ≥0) : ℝ≥0∞) • unifSpaceMeasure r hr).restrict (A e)).map
            (fun p : ℝ≥0 × ι ↦ t * p.1)) =
          (ENNReal.ofReal (r e) • nnvolume).restrict (Ioc 0 t) := by
      ext s hs
      rw [Measure.map_apply hm_map_fst hs, Measure.restrict_apply (hm_map_fst hs),
        smul_apply, smul_eq_mul, unifSpaceMeasure_def]
      have hset : (fun p : ℝ≥0 × ι ↦ t * p.1) ⁻¹' s ∩ A e =
          ((fun u : ℝ≥0 ↦ t * u) ⁻¹' s) ×ˢ {e} := by
        ext p
        simp [A]
      rw [hset, Measure.prod_prod, channelMarkMeasure_singleton, ← Measure.map_apply hm_mul_t hs]
      have hmul_rate :
          ((unifTotalRate r hr t : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r e / R) =
            ENNReal.ofReal (r e) * (t : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, unifTotalRate_coe,
          ← ENNReal.ofReal_mul (mul_nonneg hR_pos.le t.coe_nonneg)]
        have hcalc : R * (t : ℝ) * (r e / R) = r e * (t : ℝ) := by
          field_simp [hR_pos.ne']
        rw [show (∑ e' : ι, r e') * (t : ℝ) * (r e / ∑ e' : ι, r e') = r e * (t : ℝ) from hcalc,
          ENNReal.ofReal_mul (hr e).le, ENNReal.ofReal_coe_nnreal]
      calc ((unifTotalRate r hr t : ℝ≥0) : ℝ≥0∞) *
            ((unifTimeMeasure.map (fun u : ℝ≥0 ↦ t * u)) s *
              ENNReal.ofReal (r e / ∑ e', r e'))
          = (((unifTotalRate r hr t : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r e / R)) *
              (unifTimeMeasure.map (fun u : ℝ≥0 ↦ t * u)) s := by
            dsimp only [R]; ring
        _ = ENNReal.ofReal (r e) *
              ((t : ℝ≥0∞) * (unifTimeMeasure.map (fun u : ℝ≥0 ↦ t * u)) s) := by
            rw [hmul_rate, mul_assoc]
        _ = ((ENNReal.ofReal (r e) • nnvolume).restrict (Ioc 0 t)) s := by
            rw [Measure.restrict_smul, smul_apply, smul_eq_mul,
              ← smul_map_mul_unifTimeMeasure ht, smul_apply, smul_eq_mul]
    rw [hint_eq] at hp2
    have : SigmaFinite ((ENNReal.ofReal (r e) • nnvolume).restrict (Ioc 0 t)) := by
      rw [← channelPoissonIntensity_def]; infer_instance
    exact identDistrib_of_isPoissonRandomMeasure hp1 hp2 (hm_poi e) (hm_unif e)
  have hlaw_poi := hind_poi.hasLaw_pi (fun e ↦ hasLaw_map (hm_poi e).aemeasurable)
  have hlaw_unif := hind_unif.hasLaw_pi (fun e ↦ hasLaw_map (hm_unif e).aemeasurable)
  have hpi_eq :
      (Measure.pi fun e : ι ↦ (poissonPiMeasure r).map
        (fun η : ι → Measure ℝ≥0 ↦ (η e).restrict (Ioc 0 t))) =
      Measure.pi fun e : ι ↦ (unifChannelMeasure r hr t).map
        (fun ξ : Measure (ℝ≥0 × ι) ↦ unifToChannels t ξ e) := by
    congr 1; funext e; exact (hident_e e).map_eq
  refine ⟨(measurable_pi_iff.mpr hm_poi).aemeasurable,
    (measurable_unifToChannels t).aemeasurable, ?_⟩
  rw [hlaw_poi.map_eq, hlaw_unif.map_eq, hpi_eq]

end MarkedChannelSpace

end PoissonUniformization

end Papers.arxiv_2501_13086
