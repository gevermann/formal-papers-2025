module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Baptista, Panagiota Birmpa, Markos
   A. Katsoulakis, Luc Rey-Bellet, Benjamin J. Zhang, "Proximal optimal transport divergences",
   arXiv:2505.12097, https://arxiv.org/abs/2505.12097. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12097.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.TietzeExtension
import Papers.arxiv_2505_12097.DualityCompact
import Papers.arxiv_2505_12097.Properties
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Cost.Mixture
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Stability
import TauCeti.Topology.Semicontinuity.Approximation

/-!
# Proximal Optimal Transport Divergences: Strong Duality on Polish Spaces

This file extends compact strong duality for proximal optimal transport KL divergences to general
Polish Borel spaces, first for bounded continuous ground costs and then for general lower
semicontinuous ground costs, and derives the Lipschitz-regularized KL divergence representation.

## Main declarations

- `dualSupBounded_mono_cost`: Monotonicity of the bounded-continuous dual supremum in the cost.
- `proxKLDiv_eq_dualSupBounded_of_bounded_continuous`: Strong duality on Polish spaces for bounded
  continuous nonnegative costs (Theorem C.4).
- `proxKLDiv_eq_dualSupBounded`, `proxKLDiv_eq_dualSupBounded_of_le_add`: Strong duality on Polish
  spaces for general lower semicontinuous costs, together with finiteness under an integrable
  separable upper bound (Theorem 3.1 / Theorem C.5).
- `proxWassersteinKLDiv_one_eq_lipschitz_dual`,
  `inv_mul_proxWassersteinKLDiv_one_eq_lipschitz_dual`: Lipschitz-regularized KL divergence
  representations for `p = 1` (Example 3.2).

## Source correspondence

- `journal.tex` (`arXiv:2505.12097`):
  - Appendix C.2, Theorem C.4 (`\label{thm:duality.bounded}`):
    `proxKLDiv_eq_dualSupBounded_of_bounded_continuous`.
  - Section 3.2, Theorem 3.1 (`\label{thm:duality.Polish}`) and Appendix C.2, Theorem C.5
    (`\label{thm:duality.general}`): `proxKLDiv_eq_dualSupBounded`,
    `proxKLDiv_eq_dualSupBounded_of_le_add`.
  - Section 3.2, Example 3.2 (Lipschitz-regularized `f`-divergences, KL case):
    `proxWassersteinKLDiv_one_eq_lipschitz_dual`,
    `inv_mul_proxWassersteinKLDiv_one_eq_lipschitz_dual`.
-/

public section

open scoped ENNReal NNReal BoundedContinuousFunction
open MeasureTheory InformationTheory Filter Topology Set

namespace Papers.arxiv_2505_12097

section Helpers

/-- Monotonicity of `dualSupBounded` with respect to the ground cost function `c`. -/
theorem dualSupBounded_mono_cost {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    {c₁ c₂ : X × Y → ℝ≥0∞} (hc : ∀ z, c₁ z ≤ c₂ z) (ε : ℝ≥0)
    (P : Measure X) (Q : Measure Y) :
    dualSupBounded c₁ ε P Q ≤ dualSupBounded c₂ ε P Q := by
  rw [dualSupBounded_def, dualSupBounded_def]
  refine iSup_le fun φ ↦ iSup_le fun ψ ↦ iSup_le fun hadm ↦ ?_
  have hadm₂ : DualAdmissible c₂ φ ψ := by
    rw [dualAdmissible_iff] at hadm ⊢
    intro x y
    exact (hadm x y).trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hc (x, y)))
  exact le_iSup_of_le φ (le_iSup_of_le ψ (le_iSup_of_le hadm₂ le_rfl))

private lemma nonempty_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : Nonempty α := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : μ univ = 0 := by simp [eq_empty_of_isEmpty (univ : Set α)]
  exact one_ne_zero (measure_univ (μ := μ) ▸ h0)

private lemma map_comap_eq_self_of_compl_eq_zero {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {e : α → β} (he : MeasurableEmbedding e) {μ : Measure β}
    (h0 : μ (range e)ᶜ = 0) :
    (μ.comap e).map e = μ := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply he.measurable hs, he.comap_preimage]
  have hdisj : Disjoint (s ∩ range e) (s ∩ (range e)ᶜ) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hsplit : μ s = μ (s ∩ range e) + μ (s ∩ (range e)ᶜ) := by
    rw [← measure_union hdisj (hs.inter he.measurableSet_range.compl), inter_union_compl]
  rw [hsplit, measure_mono_null inter_subset_right h0, add_zero]

private lemma isProbabilityMeasure_comap_of_compl_eq_zero {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {e : α → β} (he : MeasurableEmbedding e) {μ : Measure β}
    [IsProbabilityMeasure μ] (h0 : μ (range e)ᶜ = 0) :
    IsProbabilityMeasure (μ.comap e) := by
  constructor
  rw [he.comap_apply, image_univ]
  have h1 : μ (range e) + μ (range e)ᶜ = 1 := by
    rw [measure_add_measure_compl he.measurableSet_range, measure_univ]
  simpa [h0] using h1

private lemma ac_map_iff_of_measurableEmbedding {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {e : α → β} (he : MeasurableEmbedding e) (μ ν : Measure α) :
    μ.map e ≪ ν.map e ↔ μ ≪ ν := by
  refine ⟨fun h s hs ↦ ?_, fun h ↦ h.map he.measurable⟩
  have hmap : ∀ (ρ : Measure α) (t : Set α), (ρ.map e) (e '' t) = ρ t := fun ρ t ↦ by
    rw [← he.comap_apply, he.comap_map]
  have h1 : (μ.map e) (e '' s) = 0 := h (by rw [hmap, hs])
  rwa [hmap] at h1

private lemma klDiv_map_of_measurableEmbedding {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {e : α → β} (he : MeasurableEmbedding e)
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  by_cases hac : μ ≪ ν
  · have hac_map : μ.map e ≪ ν.map e := hac.map he.measurable
    rw [klDiv_eq_lintegral_klFun_of_ac hac_map, klDiv_eq_lintegral_klFun_of_ac hac,
      he.lintegral_map]
    refine lintegral_congr_ae ?_
    filter_upwards [he.rnDeriv_map μ ν] with x hx
    rw [hx]
  · have hac_map : ¬ μ.map e ≪ ν.map e := by rwa [ac_map_iff_of_measurableEmbedding he]
    rw [klDiv_of_not_ac hac_map, klDiv_of_not_ac hac]

private lemma transportCost_map_of_measurableEmbedding {K L X Y : Type*}
    [MeasurableSpace K] [MeasurableSpace L] [MeasurableSpace X] [MeasurableSpace Y]
    {eX : K → X} (heX : MeasurableEmbedding eX) {eY : L → Y} (heY : MeasurableEmbedding eY)
    (c : X × Y → ℝ≥0∞) (P' : Measure K) (R' : Measure L) :
    TauCeti.transportCost c (P'.map eX) (R'.map eY) =
      TauCeti.transportCost (fun z : K × L ↦ c (eX z.1, eY z.2)) P' R' := by
  have heXY : MeasurableEmbedding (Prod.map eX eY) := heX.prodMap heY
  refine le_antisymm ?_ ?_
  · refine TauCeti.le_transportCost fun π' hπ' ↦ ?_
    have hπ : TauCeti.IsCoupling (π'.map (Prod.map eX eY)) (P'.map eX) (R'.map eY) := by
      refine ⟨?_, ?_⟩
      · rw [Measure.fst, Measure.map_map measurable_fst heXY.measurable]
        have hcomp : Prod.fst ∘ Prod.map eX eY = eX ∘ Prod.fst := rfl
        rw [hcomp, ← Measure.map_map heX.measurable measurable_fst, ← Measure.fst, hπ'.fst_eq]
      · rw [Measure.snd, Measure.map_map measurable_snd heXY.measurable]
        have hcomp : Prod.snd ∘ Prod.map eX eY = eY ∘ Prod.snd := rfl
        rw [hcomp, ← Measure.map_map heY.measurable measurable_snd, ← Measure.snd, hπ'.snd_eq]
    calc TauCeti.transportCost c (P'.map eX) (R'.map eY)
        ≤ ∫⁻ z, c z ∂(π'.map (Prod.map eX eY)) := TauCeti.transportCost_le_lintegral hπ c
      _ = ∫⁻ z, c (eX z.1, eY z.2) ∂π' := heXY.lintegral_map c
  · refine TauCeti.le_transportCost fun π hπ ↦ ?_
    have hcompl_eq : (range (Prod.map eX eY))ᶜ =
        (Prod.fst ⁻¹' (range eX)ᶜ) ∪ (Prod.snd ⁻¹' (range eY)ᶜ) := by
      ext ⟨x, y⟩
      simp only [mem_compl_iff, mem_range, Prod.map_apply, Prod.exists, Prod.mk.injEq,
        mem_union, mem_preimage]
      constructor
      · intro h
        by_cases hx : ∃ a, eX a = x
        · obtain ⟨a, rfl⟩ := hx
          exact Or.inr fun ⟨b, hb⟩ ↦ h ⟨a, b, rfl, hb⟩
        · exact Or.inl hx
      · rintro (hx | hy) ⟨a, b, ha, hb⟩
        · exact hx ⟨a, ha⟩
        · exact hy ⟨b, hb⟩
    have hfst0 : π (Prod.fst ⁻¹' (range eX)ᶜ) = 0 := by
      rw [← Measure.map_apply measurable_fst heX.measurableSet_range.compl, ← Measure.fst,
        hπ.fst_eq, Measure.map_apply heX.measurable heX.measurableSet_range.compl]
      have hemp : eX ⁻¹' (range eX)ᶜ = ∅ := by ext x; simp
      rw [hemp, measure_empty]
    have hsnd0 : π (Prod.snd ⁻¹' (range eY)ᶜ) = 0 := by
      rw [← Measure.map_apply measurable_snd heY.measurableSet_range.compl, ← Measure.snd,
        hπ.snd_eq, Measure.map_apply heY.measurable heY.measurableSet_range.compl]
      have hemp : eY ⁻¹' (range eY)ᶜ = ∅ := by ext y; simp
      rw [hemp, measure_empty]
    have h0 : π (range (Prod.map eX eY))ᶜ = 0 := hcompl_eq ▸ measure_union_null hfst0 hsnd0
    let π' : Measure (K × L) := π.comap (Prod.map eX eY)
    have hπ'_map : π'.map (Prod.map eX eY) = π := map_comap_eq_self_of_compl_eq_zero heXY h0
    have hπ'_coup : TauCeti.IsCoupling π' P' R' := by
      refine ⟨?_, ?_⟩
      · have h1 : (π'.map Prod.fst).map eX = P'.map eX := by
          rw [Measure.map_map heX.measurable measurable_fst]
          have hcomp : eX ∘ Prod.fst = Prod.fst ∘ Prod.map eX eY := rfl
          rw [hcomp, ← Measure.map_map measurable_fst heXY.measurable, hπ'_map, ← Measure.fst,
            hπ.fst_eq]
        rw [Measure.fst]
        simpa [heX.comap_map] using congrArg (Measure.comap eX) h1
      · have h2 : (π'.map Prod.snd).map eY = R'.map eY := by
          rw [Measure.map_map heY.measurable measurable_snd]
          have hcomp : eY ∘ Prod.snd = Prod.snd ∘ Prod.map eX eY := rfl
          rw [hcomp, ← Measure.map_map measurable_snd heXY.measurable, hπ'_map, ← Measure.snd,
            hπ.snd_eq]
        rw [Measure.snd]
        simpa [heY.comap_map] using congrArg (Measure.comap eY) h2
    calc TauCeti.transportCost (fun z : K × L ↦ c (eX z.1, eY z.2)) P' R'
        ≤ ∫⁻ z, c (eX z.1, eY z.2) ∂π' := TauCeti.transportCost_le_lintegral hπ'_coup _
      _ = ∫⁻ z, c z ∂(π'.map (Prod.map eX eY)) := (heXY.lintegral_map c).symm
      _ = ∫⁻ z, c z ∂π := by rw [hπ'_map]

private lemma proxKLDiv_map_of_measurableEmbedding {K L X Y : Type*}
    [MeasurableSpace K] [MeasurableSpace L] [MeasurableSpace X] [MeasurableSpace Y]
    {eX : K → X} (heX : MeasurableEmbedding eX) {eY : L → Y} (heY : MeasurableEmbedding eY)
    (c : X × Y → ℝ≥0∞) {ε : ℝ≥0} (hε : 0 < ε)
    (P' : Measure K)
    (Q' : Measure L) [IsProbabilityMeasure Q'] :
    proxKLDiv (fun z : K × L ↦ c (eX z.1, eY z.2)) ε P' Q' =
      proxKLDiv c ε (P'.map eX) (Q'.map eY) := by
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  simp only [proxKLDiv_def, proxCostOTDiv_def]
  refine le_antisymm ?_ ?_
  · rw [le_proxOTDiv_iff]
    intro R
    rcases eq_or_ne (klDiv (R : Measure Y) (Q'.map eY)) ∞ with htop | hfin
    · rw [htop, ENNReal.mul_top hε0, add_top]
      exact le_top
    · have hac : (R : Measure Y) ≪ Q'.map eY := (klDiv_ne_top_iff.mp hfin).1
      have hQ0 : (Q'.map eY) (range eY)ᶜ = 0 := by
        rw [Measure.map_apply heY.measurable heY.measurableSet_range.compl]
        have hemp : eY ⁻¹' (range eY)ᶜ = ∅ := by ext y; simp
        rw [hemp, measure_empty]
      have hR0 : (R : Measure Y) (range eY)ᶜ = 0 := hac hQ0
      have : IsProbabilityMeasure ((R : Measure Y).comap eY) :=
        isProbabilityMeasure_comap_of_compl_eq_zero heY hR0
      let R' : ProbabilityMeasure L := ⟨(R : Measure Y).comap eY, inferInstance⟩
      have hR'_map : (R' : Measure L).map eY = (R : Measure Y) :=
        map_comap_eq_self_of_compl_eq_zero heY hR0
      calc proxOTDiv (TauCeti.transportCost fun z : K × L ↦ c (eX z.1, eY z.2)) klDiv ε P' Q'
          ≤ TauCeti.transportCost (fun z : K × L ↦ c (eX z.1, eY z.2)) P' (R' : Measure L) +
              (ε : ℝ≥0∞) * klDiv (R' : Measure L) Q' := proxOTDiv_le R'
        _ = TauCeti.transportCost c (P'.map eX) ((R' : Measure L).map eY) +
              (ε : ℝ≥0∞) * klDiv ((R' : Measure L).map eY) (Q'.map eY) := by
            rw [transportCost_map_of_measurableEmbedding heX heY,
              klDiv_map_of_measurableEmbedding heY]
        _ = TauCeti.transportCost c (P'.map eX) (R : Measure Y) +
              (ε : ℝ≥0∞) * klDiv (R : Measure Y) (Q'.map eY) := by rw [hR'_map]
  · rw [le_proxOTDiv_iff]
    intro R'
    have : IsProbabilityMeasure ((R' : Measure L).map eY) :=
      (Measure.isProbabilityMeasure_map_iff heY.measurable.aemeasurable).mpr inferInstance
    let R : ProbabilityMeasure Y := ⟨(R' : Measure L).map eY, inferInstance⟩
    calc proxOTDiv (TauCeti.transportCost c) klDiv ε (P'.map eX) (Q'.map eY)
        ≤ TauCeti.transportCost c (P'.map eX) (R : Measure Y) +
            (ε : ℝ≥0∞) * klDiv (R : Measure Y) (Q'.map eY) := proxOTDiv_le R
      _ = TauCeti.transportCost (fun z : K × L ↦ c (eX z.1, eY z.2)) P' (R' : Measure L) +
            (ε : ℝ≥0∞) * klDiv (R' : Measure L) Q' := by
          change TauCeti.transportCost c (P'.map eX) ((R' : Measure L).map eY) +
              (ε : ℝ≥0∞) * klDiv ((R' : Measure L).map eY) (Q'.map eY) = _
          rw [transportCost_map_of_measurableEmbedding heX heY,
            klDiv_map_of_measurableEmbedding heY]

private lemma isProbabilityMeasure_cond {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {K : Set α} (hK0 : μ K ≠ 0) :
    IsProbabilityMeasure ((μ K)⁻¹ • μ.restrict K) := by
  constructor
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hK0 (measure_ne_top μ K)]

private lemma abs_integral_cond_sub_integral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {K : Set α} (hKm : MeasurableSet K)
    (hK0 : μ K ≠ 0) {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    {B : ℝ} (hfb : ∀ x, |f x| ≤ B) :
    |(∫ x, f x ∂((μ K)⁻¹ • μ.restrict K)) - ∫ x, f x ∂μ| ≤ 2 * B * μ.real Kᶜ := by
  have hfin : Integrable f μ :=
    Integrable.of_bound hf B (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hfb x)
  have hsplit : ∫ x, f x ∂μ = (∫ x in K, f x ∂μ) + ∫ x in Kᶜ, f x ∂μ :=
    (integral_add_compl hKm hfin).symm
  have hcond : ∫ x, f x ∂((μ K)⁻¹ • μ.restrict K) = (μ.real K)⁻¹ * ∫ x in K, f x ∂μ := by
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]; rfl
  have hμK_pos : 0 < μ.real K := ENNReal.toReal_pos hK0 (measure_ne_top μ K)
  have hμK_add : μ.real K + μ.real Kᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hKm.compl, union_compl_self, probReal_univ]
  have hdiff : (∫ x, f x ∂((μ K)⁻¹ • μ.restrict K)) - ∫ x, f x ∂μ =
      (μ.real Kᶜ / μ.real K) * (∫ x in K, f x ∂μ) - ∫ x in Kᶜ, f x ∂μ := by
    rw [hcond, hsplit]
    have hinv : (μ.real K)⁻¹ - 1 = μ.real Kᶜ / μ.real K := by
      field_simp [hμK_pos.ne']; linarith
    calc (μ.real K)⁻¹ * (∫ x in K, f x ∂μ) - ((∫ x in K, f x ∂μ) + ∫ x in Kᶜ, f x ∂μ)
        = ((μ.real K)⁻¹ - 1) * (∫ x in K, f x ∂μ) - ∫ x in Kᶜ, f x ∂μ := by ring
      _ = (μ.real Kᶜ / μ.real K) * (∫ x in K, f x ∂μ) - ∫ x in Kᶜ, f x ∂μ := by rw [hinv]
  have hbdK : |∫ x in K, f x ∂μ| ≤ B * μ.real K := by
    calc |∫ x in K, f x ∂μ|
        ≤ ∫ x in K, |f x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _x in K, B ∂μ :=
          integral_mono hfin.integrableOn.abs (integrableOn_const (measure_ne_top μ K)) hfb
      _ = B * μ.real K := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hbdKc : |∫ x in Kᶜ, f x ∂μ| ≤ B * μ.real Kᶜ := by
    calc |∫ x in Kᶜ, f x ∂μ|
        ≤ ∫ x in Kᶜ, |f x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _x in Kᶜ, B ∂μ :=
          integral_mono hfin.integrableOn.abs (integrableOn_const (measure_ne_top μ Kᶜ)) hfb
      _ = B * μ.real Kᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [hdiff]
  have htri := abs_sub ((μ.real Kᶜ / μ.real K) * ∫ x in K, f x ∂μ) (∫ x in Kᶜ, f x ∂μ)
  rw [abs_mul, abs_of_nonneg (div_nonneg measureReal_nonneg hμK_pos.le)] at htri
  have h1 : (μ.real Kᶜ / μ.real K) * |∫ x in K, f x ∂μ| ≤ B * μ.real Kᶜ := by
    calc (μ.real Kᶜ / μ.real K) * |∫ x in K, f x ∂μ|
        ≤ (μ.real Kᶜ / μ.real K) * (B * μ.real K) :=
          mul_le_mul_of_nonneg_left hbdK (div_nonneg measureReal_nonneg hμK_pos.le)
      _ = B * μ.real Kᶜ := by field_simp [hμK_pos.ne']
  linarith

private lemma tendsto_cond_probabilityMeasure {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (Pprob : ProbabilityMeasure α) {Pn : ℕ → ProbabilityMeasure α}
    {K : ℕ → Set α} (hKm : ∀ n, MeasurableSet (K n))
    (hK0 : ∀ n, (Pprob : Measure α) (K n) ≠ 0)
    (hPn : ∀ n, (Pn n : Measure α) =
      ((Pprob : Measure α) (K n))⁻¹ • (Pprob : Measure α).restrict (K n))
    (hK_le : ∀ n, (Pprob : Measure α).real (K n)ᶜ ≤ 1 / ((n : ℝ) + 2)) :
    Tendsto Pn atTop (𝓝 Pprob) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_atTop]
  intro η hη
  have hinv_tend : Tendsto (fun n : ℕ ↦ (2 * ‖f‖) * (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using h0.const_mul (2 * ‖f‖)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hinv_tend) η hη
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, hPn n]
  have h1 := abs_integral_cond_sub_integral_le (hKm n) (hK0 n)
    f.continuous.aestronglyMeasurable (fun x ↦ by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
  have h2 : 2 * ‖f‖ * (Pprob : Measure α).real (K n)ᶜ ≤ (2 * ‖f‖) * (1 / ((n : ℝ) + 2)) :=
    mul_le_mul_of_nonneg_left (hK_le n) (by positivity)
  have h3 : (2 * ‖f‖) * (1 / ((n : ℝ) + 2)) < η := by
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact hlt
  exact (h1.trans h2).trans_lt h3

private lemma exists_infDist_tube_lt {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {K : Set X} {L : Set Y} (hK : IsCompact K) (hKne : K.Nonempty)
    (hL : IsCompact L) (hLne : L.Nonempty)
    {h : X × Y → ℝ} (hh : Continuous h) {δ : ℝ}
    (hKL : ∀ x ∈ K, ∀ y ∈ L, h (x, y) < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y, Metric.infDist x K < r → Metric.infDist y L < r → h (x, y) < δ := by
  let U : Set (X × Y) := h ⁻¹' Iio δ
  have hU_open : IsOpen U := isOpen_Iio.preimage hh
  have hsub : K ×ˢ L ⊆ U := fun z hz ↦ hKL z.1 hz.1 z.2 hz.2
  have hex : ∀ z ∈ K ×ˢ L, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball z (2 * ρ) ⊆ U := fun z hz ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open z (hsub hz)
    refine ⟨ε / 2, half_pos hε, ?_⟩
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hball
  choose ρ hρ using hex
  have hcov : K ×ˢ L ⊆ ⋃ z : K ×ˢ L, Metric.ball z.1 (ρ z.1 z.2) := fun z hz ↦
    mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hρ z hz).1⟩
  obtain ⟨s, hs⟩ := (hK.prod hL).elim_finite_subcover
    (fun z : K ×ˢ L ↦ Metric.ball z.1 (ρ z.1 z.2))
    (fun _ ↦ Metric.isOpen_ball) hcov
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hKne
    obtain ⟨y₀, hy₀⟩ := hLne
    have hmem := hs (mk_mem_prod hx₀ hy₀)
    simp only [mem_iUnion] at hmem
    obtain ⟨i, hi, _⟩ := hmem
    exact ⟨i, hi⟩
  let r : ℝ := s.inf' hs_ne fun z ↦ ρ z.1 z.2
  have hr_pos : 0 < r := (Finset.lt_inf'_iff hs_ne).mpr fun z _ ↦ (hρ z.1 z.2).1
  refine ⟨r, hr_pos, fun x y hx hy ↦ ?_⟩
  obtain ⟨x', hx'K, hxx'⟩ := (Metric.infDist_lt_iff hKne).mp hx
  obtain ⟨y', hy'L, hyy'⟩ := (Metric.infDist_lt_iff hLne).mp hy
  have hmem := hs (mk_mem_prod hx'K hy'L)
  simp only [mem_iUnion] at hmem
  obtain ⟨z, hz_s, hball⟩ := hmem
  have hr_le : r ≤ ρ z.1 z.2 := Finset.inf'_le (fun w : K ×ˢ L ↦ ρ w.1 w.2) hz_s
  have hdist1 : dist (x, y) (x', y') < ρ z.1 z.2 := by
    rw [Prod.dist_eq]
    exact max_lt (hxx'.trans_le hr_le) (hyy'.trans_le hr_le)
  have hdist2 : dist (x', y') z.1 < ρ z.1 z.2 := Metric.mem_ball.mp hball
  have hdist : dist (x, y) z.1 < 2 * ρ z.1 z.2 := by
    calc dist (x, y) z.1 ≤ dist (x, y) (x', y') + dist (x', y') z.1 := dist_triangle _ _ _
      _ < ρ z.1 z.2 + ρ z.1 z.2 := add_lt_add hdist1 hdist2
      _ = 2 * ρ z.1 z.2 := (two_mul _).symm
  exact (hρ z.1 z.2).2 (Metric.mem_ball.mpr hdist)

private lemma exists_shifted_compact_maximizer {K L : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [MetricSpace L] [CompactSpace L] [MeasurableSpace L] [BorelSpace L]
    (c : C(K × L, ℝ)) {M : ℝ} (hc : ∀ z, 0 ≤ c z ∧ c z ≤ M)
    {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure K) [IsProbabilityMeasure P] (Q : Measure L) [IsProbabilityMeasure Q] :
    ∃ (φ : C(K, ℝ)) (ψ : C(L, ℝ)),
      DualAdmissibleReal c φ ψ ∧
      dualObj ε P Q φ ψ = dualSupCompact c ε P Q ∧
      (∀ x, φ x ∈ Icc (-M) M) ∧ (∀ y, ψ y ∈ Icc (-M) M) := by
  have : Nonempty K := nonempty_of_isProbabilityMeasure P
  have : Nonempty L := nonempty_of_isProbabilityMeasure Q
  obtain ⟨φ₀, ψ₀, hadm₀, _, hmax₀, hψ₀_eq, hφ₀_eq⟩ := exists_dual_maximizer_compact c hε P Q
  obtain ⟨x₀, -, hx₀_min⟩ := isCompact_univ.exists_isMinOn univ_nonempty φ₀.continuous.continuousOn
  let a : ℝ := φ₀ x₀
  let φ : C(K, ℝ) := φ₀ - ContinuousMap.const K a
  let ψ : C(L, ℝ) := ψ₀ + ContinuousMap.const L a
  have hφ_nonneg : ∀ x, 0 ≤ φ x := fun x ↦ sub_nonneg.mpr (hx₀_min (mem_univ x))
  have hφ_x₀ : φ x₀ = 0 := sub_self a
  have hadm : DualAdmissibleReal c φ ψ := by
    rw [dualAdmissibleReal_iff] at hadm₀ ⊢
    intro x y
    change (φ₀ x - a) + (ψ₀ y + a) ≤ c (x, y)
    linarith [hadm₀ x y]
  have hbdd_y : ∀ (ψ' : C(L, ℝ)) (x : K), BddBelow (range fun y : L ↦ c (x, y) - ψ' y) :=
    fun ψ' x ↦ by
      have hc' : Continuous fun y : L ↦ c (x, y) - ψ' y :=
        (c.continuous.comp (continuous_const.prodMk continuous_id)).sub ψ'.continuous
      exact (isCompact_univ.image hc').bddBelow.mono (by rintro _ ⟨y, rfl⟩; exact ⟨y, trivial, rfl⟩)
  have hbdd_x : ∀ (φ' : C(K, ℝ)) (y : L), BddBelow (range fun x : K ↦ c (x, y) - φ' x) :=
    fun φ' y ↦ by
      have hc' : Continuous fun x : K ↦ c (x, y) - φ' x :=
        (c.continuous.comp (continuous_id.prodMk continuous_const)).sub φ'.continuous
      exact (isCompact_univ.image hc').bddBelow.mono (by rintro _ ⟨x, rfl⟩; exact ⟨x, trivial, rfl⟩)
  have hφ_eq : ∀ x : K, φ x = ⨅ y : L, (c (x, y) - ψ y) := fun x ↦ by
    have hshift : (fun y : L ↦ c (x, y) - ψ y) = fun y ↦ (c (x, y) - ψ₀ y) - a := by
      ext y; change c (x, y) - (ψ₀ y + a) = _; ring
    change φ₀ x - a = _
    rw [hshift, hφ₀_eq x]
    have hbdd' : BddBelow (range fun y : L ↦ (c (x, y) - ψ₀ y) - a) := by
      obtain ⟨m, hm⟩ := hbdd_y ψ₀ x
      exact ⟨m - a, by rintro _ ⟨y, rfl⟩; linarith [hm ⟨y, rfl⟩]⟩
    refine le_antisymm (le_ciInf fun y ↦ sub_le_sub_right (ciInf_le (hbdd_y ψ₀ x) y) a) ?_
    have h1 : (⨅ y : L, ((c (x, y) - ψ₀ y) - a)) + a ≤ ⨅ y : L, (c (x, y) - ψ₀ y) :=
      le_ciInf fun y ↦ by linarith [ciInf_le hbdd' y]
    linarith
  have hψ_eq : ∀ y : L, ψ y = ⨅ x : K, (c (x, y) - φ x) := fun y ↦ by
    have hshift : (fun x : K ↦ c (x, y) - φ x) = fun x ↦ (c (x, y) - φ₀ x) + a := by
      ext x; change c (x, y) - (φ₀ x - a) = _; ring
    change ψ₀ y + a = _
    rw [hshift, hψ₀_eq y]
    have hbdd' : BddBelow (range fun x : K ↦ (c (x, y) - φ₀ x) + a) := by
      obtain ⟨m, hm⟩ := hbdd_x φ₀ y
      exact ⟨m + a, by rintro _ ⟨x, rfl⟩; linarith [hm ⟨x, rfl⟩]⟩
    refine le_antisymm (le_ciInf fun x ↦ add_le_add_left (ciInf_le (hbdd_x φ₀ y) x) a) ?_
    have h1 : (⨅ x : K, ((c (x, y) - φ₀ x) + a)) - a ≤ ⨅ x : K, (c (x, y) - φ₀ x) :=
      le_ciInf fun x ↦ by linarith [ciInf_le hbdd' x]
    linarith
  have hcont_x₀ : Continuous fun y : L ↦ c (x₀, y) - ψ y :=
    (c.continuous.comp (continuous_const.prodMk continuous_id)).sub ψ.continuous
  obtain ⟨y₀, -, hy₀_min⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont_x₀.continuousOn
  have hy₀_eq : c (x₀, y₀) - ψ y₀ = 0 := by
    have hle : c (x₀, y₀) - ψ y₀ ≤ ⨅ y : L, (c (x₀, y) - ψ y) :=
      le_ciInf fun y ↦ hy₀_min (mem_univ y)
    have hge : ⨅ y : L, (c (x₀, y) - ψ y) ≤ c (x₀, y₀) - ψ y₀ := ciInf_le (hbdd_y ψ x₀) y₀
    rw [← hφ_eq x₀, hφ_x₀] at hle hge
    linarith
  have hψ_y₀_nonneg : 0 ≤ ψ y₀ := by linarith [(hc (x₀, y₀)).1]
  have hφ_le_M : ∀ x : K, φ x ≤ M := fun x ↦ by
    rw [hφ_eq x]
    have h1 : (⨅ y : L, (c (x, y) - ψ y)) ≤ c (x, y₀) - ψ y₀ := ciInf_le (hbdd_y ψ x) y₀
    linarith [(hc (x, y₀)).2]
  have hψ_le_M : ∀ y : L, ψ y ≤ M := fun y ↦ by
    rw [hψ_eq y]
    have h1 : (⨅ x : K, (c (x, y) - φ x)) ≤ c (x₀, y) - φ x₀ := ciInf_le (hbdd_x φ y) x₀
    rw [hφ_x₀, sub_zero] at h1
    exact h1.trans (hc (x₀, y)).2
  have hψ_ge : ∀ y : L, -M ≤ ψ y := fun y ↦ by
    rw [hψ_eq y]
    refine le_ciInf fun x ↦ ?_
    linarith [(hc (x, y)).1, hφ_le_M x]
  have hM_nonneg : 0 ≤ M := by linarith [hφ_nonneg x₀, hφ_le_M x₀]
  have hφ_int : Integrable (fun x : K ↦ φ₀ x) P :=
    φ₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hψ_exp : Integrable (fun y : L ↦ Real.exp (-(ψ₀ y) / (ε : ℝ))) Q :=
    (Real.continuous_exp.comp
      ((continuous_neg.comp ψ₀.continuous).div_const (ε : ℝ))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hdual_eq : dualObj ε P Q φ ψ = dualSupCompact c ε P Q := by
    rw [← hmax₀]
    have hφ_fun : (fun x : K ↦ φ x) = fun x ↦ φ₀ x + (-a) := by ext x; change φ₀ x - a = _; ring
    have hψ_fun : (fun y : L ↦ ψ y) = fun y ↦ ψ₀ y - (-a) := by ext y; change ψ₀ y + a = _; ring
    rw [show dualObj ε P Q φ ψ = dualObj ε P Q (fun x ↦ φ₀ x + (-a)) (fun y ↦ ψ₀ y - (-a)) by
      rw [← hφ_fun, ← hψ_fun]]
    exact dualObj_add_const_sub_const hε hφ_int hψ_exp (-a)
  refine ⟨φ, ψ, hadm, hdual_eq, fun x ↦ ⟨by linarith [hφ_nonneg x], hφ_le_M x⟩,
    fun y ↦ ⟨hψ_ge y, hψ_le_M y⟩⟩

end Helpers

section BoundedContinuousDuality

/-- **Theorem C.4 (`thm:duality.bounded`)**: Strong duality for proximal optimal transport KL
divergences on Polish Borel spaces `X, Y` for bounded continuous nonnegative ground costs
`c : X × Y → ℝ` and `ε > 0`. -/
theorem proxKLDiv_eq_dualSupBounded_of_bounded_continuous
    {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ} (hc_cont : Continuous c)
    (hc_bdd : ∃ M, ∀ z, 0 ≤ c z ∧ c z ≤ M)
    {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure X) [IsProbabilityMeasure P]
    (Q : Measure Y) [IsProbabilityMeasure Q] :
    proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε P Q =
      dualSupBounded (fun z ↦ ENNReal.ofReal (c z)) ε P Q := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable Y
  obtain ⟨M, hM⟩ := hc_bdd
  have : Nonempty X := nonempty_of_isProbabilityMeasure P
  have : Nonempty Y := nonempty_of_isProbabilityMeasure Q
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    linarith [(hM (x₀, y₀)).1, (hM (x₀, y₀)).2]
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  set cE : X × Y → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (c z)
  have hcE_lsc : LowerSemicontinuous cE :=
    (ENNReal.continuous_ofReal.comp hc_cont).lowerSemicontinuous
  refine le_antisymm ?_ (dualSupBounded_le_proxKLDiv cE hε P Q)
  have hprox_le_M : proxKLDiv cE ε P Q ≤ ENNReal.ofReal M := by
    let Qp : ProbabilityMeasure Y := ⟨Q, inferInstance⟩
    have hprod : TauCeti.IsCoupling (P.prod Q) P Q := ⟨by simp, by simp⟩
    rw [proxKLDiv_def, proxCostOTDiv_def]
    calc proxOTDiv (TauCeti.transportCost cE) klDiv ε P Q
        ≤ TauCeti.transportCost cE P Q + (ε : ℝ≥0∞) * klDiv Q Q := proxOTDiv_le Qp
      _ = TauCeti.transportCost cE P Q := by rw [klDiv_self, mul_zero, add_zero]
      _ ≤ ∫⁻ z, cE z ∂(P.prod Q) := TauCeti.transportCost_le_lintegral hprod cE
      _ ≤ ∫⁻ _z, ENNReal.ofReal M ∂(P.prod Q) :=
          lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hM z).2
      _ = ENNReal.ofReal M := by simp
  have hprox_fin : proxKLDiv cE ε P Q ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hprox_le_M
  -- Tightness of {P} and {Q}: pick compact sets K n, L n with complement mass ≤ 1 / (n + 2)
  have hP_tight := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := P))
  have hQ_tight := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := Q))
  have hK_ex : ∀ n : ℕ, ∃ K : Set X, IsCompact K ∧ P Kᶜ ≤ ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦ by
    obtain ⟨K, hK, hle⟩ := hP_tight ((n + 2 : ℕ) : ℝ≥0∞)⁻¹
      (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
    exact ⟨K, hK, hle P rfl⟩
  have hL_ex : ∀ n : ℕ, ∃ L : Set Y, IsCompact L ∧ Q Lᶜ ≤ ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦ by
    obtain ⟨L, hL, hle⟩ := hQ_tight ((n + 2 : ℕ) : ℝ≥0∞)⁻¹
      (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
    exact ⟨L, hL, hle Q rfl⟩
  choose K hK_comp hK_mass using hK_ex
  choose L hL_comp hL_mass using hL_ex
  have hinv_lt_one : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ < 1 := fun n ↦ by
    rw [ENNReal.inv_lt_one]
    exact_mod_cast (by omega : 1 < n + 2)
  have hK_pos : ∀ n : ℕ, P (K n) ≠ 0 := fun n h0 ↦ by
    have h1 : P (K n) + P (K n)ᶜ = 1 := by
      rw [measure_add_measure_compl (hK_comp n).measurableSet, measure_univ]
    rw [h0, zero_add] at h1
    exact (hinv_lt_one n).not_ge (h1 ▸ hK_mass n)
  have hL_pos : ∀ n : ℕ, Q (L n) ≠ 0 := fun n h0 ↦ by
    have h1 : Q (L n) + Q (L n)ᶜ = 1 := by
      rw [measure_add_measure_compl (hL_comp n).measurableSet, measure_univ]
    rw [h0, zero_add] at h1
    exact (hinv_lt_one n).not_ge (h1 ▸ hL_mass n)
  have hK_ne : ∀ n : ℕ, (K n).Nonempty := fun n ↦ by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hK_pos n (by rw [h, measure_empty])
  have hL_ne : ∀ n : ℕ, (L n).Nonempty := fun n ↦ by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hL_pos n (by rw [h, measure_empty])
  have hK_real_le : ∀ n : ℕ, P.real (K n)ᶜ ≤ 1 / ((n : ℝ) + 2) := fun n ↦ by
    have h := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (by positivity)) (hK_mass n)
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_ofNat] at h
    simpa [Measure.real, one_div] using h
  have hL_real_le : ∀ n : ℕ, Q.real (L n)ᶜ ≤ 1 / ((n : ℝ) + 2) := fun n ↦ by
    have h := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (by positivity)) (hL_mass n)
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_ofNat] at h
    simpa [Measure.real, one_div] using h
  let Pn : ℕ → ProbabilityMeasure X := fun n ↦
    ⟨(P (K n))⁻¹ • P.restrict (K n), isProbabilityMeasure_cond (hK_pos n)⟩
  let Qn : ℕ → ProbabilityMeasure Y := fun n ↦
    ⟨(Q (L n))⁻¹ • Q.restrict (L n), isProbabilityMeasure_cond (hL_pos n)⟩
  let Pprob : ProbabilityMeasure X := ⟨P, inferInstance⟩
  let Qprob : ProbabilityMeasure Y := ⟨Q, inferInstance⟩
  have hPn_tend : Tendsto Pn atTop (𝓝 Pprob) :=
    tendsto_cond_probabilityMeasure Pprob (fun n ↦ (hK_comp n).measurableSet) hK_pos
      (fun _ ↦ rfl) hK_real_le
  have hQn_tend : Tendsto Qn atTop (𝓝 Qprob) :=
    tendsto_cond_probabilityMeasure Qprob (fun n ↦ (hL_comp n).measurableSet) hL_pos
      (fun _ ↦ rfl) hL_real_le
  refine ENNReal.le_of_forall_pos_le_add fun γ hγ _ ↦ ?_
  have hγr : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ
  have hhalf_pos : (0 : ℝ≥0∞) < (γ : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (by exact_mod_cast hγ.ne') ENNReal.ofNat_ne_top
  rcases le_or_gt (proxKLDiv cE ε P Q) ((γ : ℝ≥0∞) / 2) with hsmall | hbig
  · exact hsmall.trans (ENNReal.half_le_self.trans le_add_self)
  set t : ℝ≥0∞ := proxKLDiv cE ε P Q - (γ : ℝ≥0∞) / 2
  have ht_lt : t < proxKLDiv cE ε P Q :=
    ENNReal.sub_lt_self hprox_fin (pos_of_gt hbig).ne' hhalf_pos.ne'
  have hlsc := lowerSemicontinuous_proxKLDiv hcE_lsc hε (Pprob, Qprob) t ht_lt
  have hev : ∀ᶠ n in atTop, t < proxKLDiv cE ε (Pn n : Measure X) (Qn n : Measure Y) :=
    (hPn_tend.prodMk_nhds hQn_tend).eventually hlsc
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  set δ : ℝ := min 1 ((γ : ℝ) / 4)
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_q : δ ≤ (γ : ℝ) / 4 := min_le_right _ _
  set C_err : ℝ := 2 * (4 * M + 1) + 2 * (ε : ℝ) * Real.exp (5 * M / (ε : ℝ))
  have hC_pos : 0 < C_err := by positivity
  have herr_tend : Tendsto (fun n : ℕ ↦ C_err * (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using h0.const_mul C_err
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp herr_tend) ((γ : ℝ) / 4) (by positivity)
  let n : ℕ := max N₀ N₁
  have hn_lsc : proxKLDiv cE ε P Q ≤
      proxKLDiv cE ε (Pn n : Measure X) (Qn n : Measure Y) + (γ : ℝ≥0∞) / 2 := by
    have hlt := hN₀ n (le_max_left N₀ N₁)
    have heq : proxKLDiv cE ε P Q = t + (γ : ℝ≥0∞) / 2 :=
      (tsub_add_cancel_of_le hbig.le).symm
    rw [heq]
    exact add_le_add_left hlt.le _
  have hn_err : C_err * (1 / ((n : ℝ) + 2)) ≤ (γ : ℝ) / 4 := by
    have hlt := hN₁ n (le_max_right N₀ N₁)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact hlt.le
  -- Compact subtype setup on K n × L n
  have : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hK_comp n)
  have : CompactSpace (L n) := isCompact_iff_compactSpace.mp (hL_comp n)
  have heK : MeasurableEmbedding (Subtype.val : K n → X) :=
    MeasurableEmbedding.subtype_coe (hK_comp n).measurableSet
  have heL : MeasurableEmbedding (Subtype.val : L n → Y) :=
    MeasurableEmbedding.subtype_coe (hL_comp n).measurableSet
  let Pn' : Measure (K n) := (Pn n : Measure X).comap Subtype.val
  let Qn' : Measure (L n) := (Qn n : Measure Y).comap Subtype.val
  have hPn_compl : (Pn n : Measure X) (range (Subtype.val : K n → X))ᶜ = 0 := by
    change ((P (K n))⁻¹ • P.restrict (K n)) (range (Subtype.val : K n → X))ᶜ = 0
    rw [Subtype.range_val, smul_apply, smul_eq_mul,
      Measure.restrict_apply (hK_comp n).measurableSet.compl, compl_inter_self, measure_empty,
      mul_zero]
  have hQn_compl : (Qn n : Measure Y) (range (Subtype.val : L n → Y))ᶜ = 0 := by
    change ((Q (L n))⁻¹ • Q.restrict (L n)) (range (Subtype.val : L n → Y))ᶜ = 0
    rw [Subtype.range_val, smul_apply, smul_eq_mul,
      Measure.restrict_apply (hL_comp n).measurableSet.compl, compl_inter_self, measure_empty,
      mul_zero]
  have : IsProbabilityMeasure Pn' := isProbabilityMeasure_comap_of_compl_eq_zero heK hPn_compl
  have : IsProbabilityMeasure Qn' := isProbabilityMeasure_comap_of_compl_eq_zero heL hQn_compl
  have hPn'_map : Pn'.map Subtype.val = (Pn n : Measure X) :=
    map_comap_eq_self_of_compl_eq_zero heK hPn_compl
  have hQn'_map : Qn'.map Subtype.val = (Qn n : Measure Y) :=
    map_comap_eq_self_of_compl_eq_zero heL hQn_compl
  let c_n : C(K n × L n, ℝ) :=
    ⟨fun z ↦ c (z.1.val, z.2.val),
      hc_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩
  have hprox_eq_comp : proxKLDiv cE ε (Pn n : Measure X) (Qn n : Measure Y) =
      ENNReal.ofReal (dualSupCompact c_n ε Pn' Qn') := by
    rw [← hPn'_map, ← hQn'_map, ← proxKLDiv_map_of_measurableEmbedding heK heL cE hε Pn' Qn']
    exact proxKLDiv_eq_dualSupCompact c_n (fun z ↦ (hM (z.1.val, z.2.val)).1) hε Pn' Qn'
  -- Obtain shifted compact maximizer (φ₁, ψ₁) valued in [-M, M]
  obtain ⟨φ₁, ψ₁, hadm₁, hmax₁, hφ₁_mem, hψ₁_mem⟩ :=
    exists_shifted_compact_maximizer c_n (fun z ↦ hM (z.1.val, z.2.val)) hε Pn' Qn'
  -- Tietze extensions to X and Y valued in [-M, M]
  have hIcc_ne : (Icc (-M) M).Nonempty := ⟨0, by linarith, hM_nonneg⟩
  obtain ⟨φ_ext, hφ_ext_mem, hφ_ext_res⟩ :=
    ContinuousMap.exists_restrict_eq_forall_mem_of_closed φ₁ hφ₁_mem hIcc_ne (hK_comp n).isClosed
  obtain ⟨ψ_ext, hψ_ext_mem, hψ_ext_res⟩ :=
    ContinuousMap.exists_restrict_eq_forall_mem_of_closed ψ₁ hψ₁_mem hIcc_ne (hL_comp n).isClosed
  have hφ_ext_on : ∀ x : K n, φ_ext x.val = φ₁ x := fun x ↦ by
    have := ContinuousMap.ext_iff.mp hφ_ext_res x
    simpa [ContinuousMap.restrict_apply] using this
  have hψ_ext_on : ∀ y : L n, ψ_ext y.val = ψ₁ y := fun y ↦ by
    have := ContinuousMap.ext_iff.mp hψ_ext_res y
    simpa [ContinuousMap.restrict_apply] using this
  -- Compactness tube: h(x, y) := φ_ext x + ψ_ext y - c(x, y) < δ near K n × L n
  have hh_cont : Continuous fun z : X × Y ↦ φ_ext z.1 + ψ_ext z.2 - c z :=
    ((φ_ext.continuous.comp continuous_fst).add (ψ_ext.continuous.comp continuous_snd)).sub hc_cont
  obtain ⟨r, hr_pos, hr_tube⟩ := exists_infDist_tube_lt (hK_comp n) (hK_ne n) (hL_comp n) (hL_ne n)
    hh_cont (δ := δ) fun x hx y hy ↦ by
      have h1 : φ₁ ⟨x, hx⟩ + ψ₁ ⟨y, hy⟩ ≤ c (x, y) :=
        (dualAdmissibleReal_iff _ _ _).mp hadm₁ ⟨x, hx⟩ ⟨y, hy⟩
      rw [hφ_ext_on ⟨x, hx⟩, hψ_ext_on ⟨y, hy⟩]
      linarith
  -- Construct Urysohn-bumped bounded continuous potentials φt, ψt
  let bX : X → ℝ := fun x ↦ min 1 (r⁻¹ * Metric.infDist x (K n))
  let bY : Y → ℝ := fun y ↦ min 1 (r⁻¹ * Metric.infDist y (L n))
  have hbX_cont : Continuous bX :=
    continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt (K n)))
  have hbY_cont : Continuous bY :=
    continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt (L n)))
  have hbX_bounds : ∀ x, 0 ≤ bX x ∧ bX x ≤ 1 := fun x ↦
    ⟨le_min zero_le_one (mul_nonneg (inv_nonneg.mpr hr_pos.le) Metric.infDist_nonneg),
      min_le_left _ _⟩
  have hbY_bounds : ∀ y, 0 ≤ bY y ∧ bY y ≤ 1 := fun y ↦
    ⟨le_min zero_le_one (mul_nonneg (inv_nonneg.mpr hr_pos.le) Metric.infDist_nonneg),
      min_le_left _ _⟩
  let φ_fn : X → ℝ := fun x ↦ φ_ext x - 3 * M * bX x - δ
  let ψ_fn : Y → ℝ := fun y ↦ ψ_ext y - 3 * M * bY y
  have hφ_fn_bd : ∀ x, |φ_fn x| ≤ 4 * M + δ := fun x ↦ by
    have h1 := (hφ_ext_mem x).1
    have h2 := (hφ_ext_mem x).2
    have hb := hbX_bounds x
    rw [abs_le]
    constructor <;> dsimp only [φ_fn] <;> nlinarith
  have hψ_fn_bd : ∀ y, |ψ_fn y| ≤ 4 * M := fun y ↦ by
    have h1 := (hψ_ext_mem y).1
    have h2 := (hψ_ext_mem y).2
    have hb := hbY_bounds y
    rw [abs_le]
    constructor <;> dsimp only [ψ_fn] <;> nlinarith
  let φt : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup φ_fn
    ((φ_ext.continuous.sub (continuous_const.mul hbX_cont)).sub continuous_const) (4 * M + δ)
    (fun x ↦ by simpa [Real.norm_eq_abs] using hφ_fn_bd x)
  let ψt : Y →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup ψ_fn
    (ψ_ext.continuous.sub (continuous_const.mul hbY_cont)) (4 * M)
    (fun y ↦ by simpa [Real.norm_eq_abs] using hψ_fn_bd y)
  have hψt_bd : ∀ y, |ψt y| ≤ 4 * M := hψ_fn_bd
  have hadm_tilde : DualAdmissible cE φt ψt := by
    rw [dualAdmissible_ofReal_iff (fun z ↦ (hM z).1), dualAdmissibleReal_iff]
    intro x y
    change φ_fn x + ψ_fn y ≤ c (x, y)
    by_cases hx : Metric.infDist x (K n) < r
    · by_cases hy : Metric.infDist y (L n) < r
      · have hlt := hr_tube x y hx hy
        have hbx := (hbX_bounds x).1
        have hby := (hbY_bounds y).1
        dsimp only [φ_fn, ψ_fn]
        nlinarith
      · push Not at hy
        have hby1 : bY y = 1 := min_eq_left (by
          rw [← inv_mul_cancel₀ hr_pos.ne']
          exact mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hr_pos.le))
        have hbx := (hbX_bounds x).1
        have h1 := (hφ_ext_mem x).2
        have h2 := (hψ_ext_mem y).2
        have hc0 := (hM (x, y)).1
        dsimp only [φ_fn, ψ_fn]
        rw [hby1]
        nlinarith
    · push Not at hx
      have hbx1 : bX x = 1 := min_eq_left (by
        rw [← inv_mul_cancel₀ hr_pos.ne']
        exact mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hr_pos.le))
      have hby := (hbY_bounds y).1
      have h1 := (hφ_ext_mem x).2
      have h2 := (hψ_ext_mem y).2
      have hc0 := (hM (x, y)).1
      dsimp only [φ_fn, ψ_fn]
      rw [hbx1]
      nlinarith
  -- Quantitative comparison of dualObj ε Pn' Qn' φ₁ ψ₁ vs dualObj ε P Q φt ψt
  have hφ_on : ∀ x : K n, φt x.val = φ₁ x - δ := fun x ↦ by
    change φ_ext x.val - 3 * M * min 1 (r⁻¹ * Metric.infDist x.val (K n)) - δ = φ₁ x - δ
    rw [Metric.infDist_zero_of_mem x.2, mul_zero, min_eq_right zero_le_one, mul_zero, sub_zero,
      hφ_ext_on x]
  have hψ_on : ∀ y : L n, ψt y.val = ψ₁ y := fun y ↦ by
    change ψ_ext y.val - 3 * M * min 1 (r⁻¹ * Metric.infDist y.val (L n)) = ψ₁ y
    rw [Metric.infDist_zero_of_mem y.2, mul_zero, min_eq_right zero_le_one, mul_zero, sub_zero,
      hψ_ext_on y]
  have hint_φ_eq : ∫ x, φt x ∂(Pn n : Measure X) = (∫ x : K n, φ₁ x ∂Pn') - δ := by
    rw [← hPn'_map, integral_map heK.measurable.aemeasurable φt.continuous.aestronglyMeasurable]
    have hcongr : (fun x : K n ↦ φt x.val) = fun x : K n ↦ φ₁ x - δ := funext hφ_on
    rw [hcongr, integral_sub
      (φ₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const δ), integral_const, probReal_univ, one_smul]
  have hint_φ_diff : (∫ x : K n, φ₁ x ∂Pn') - ∫ x, φt x ∂P ≤
      δ + 2 * (4 * M + δ) * P.real (K n)ᶜ := by
    have h1 := abs_integral_cond_sub_integral_le (hK_comp n).measurableSet (hK_pos n)
      φt.continuous.aestronglyMeasurable hφ_fn_bd
    have h2 : (∫ x, φt x ∂(Pn n : Measure X)) - ∫ x, φt x ∂P ≤ 2 * (4 * M + δ) * P.real (K n)ᶜ :=
      (le_abs_self _).trans h1
    linarith [hint_φ_eq]
  let gψ : Y → ℝ := fun y ↦ Real.exp (-(ψt y) / (ε : ℝ))
  have hgψ_cont : Continuous gψ :=
    Real.continuous_exp.comp ((continuous_neg.comp ψt.continuous).div_const (ε : ℝ))
  have hgψ_bd : ∀ y, |gψ y| ≤ Real.exp (4 * M / (ε : ℝ)) := fun y ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hεr.le)
    linarith [(abs_le.mp (hψt_bd y)).1]
  have hint_ψ_eq :
      ∫ y, gψ y ∂(Qn n : Measure Y) = ∫ y : L n, Real.exp (-(ψ₁ y) / (ε : ℝ)) ∂Qn' := by
    rw [← hQn'_map, integral_map heL.measurable.aemeasurable hgψ_cont.aestronglyMeasurable]
    congr 1; ext y; simp only [gψ, hψ_on y]
  set I₁ : ℝ := ∫ y : L n, Real.exp (-(ψ₁ y) / (ε : ℝ)) ∂Qn'
  set I₂ : ℝ := ∫ y, gψ y ∂Q
  have hI₁_ge : Real.exp (-M / (ε : ℝ)) ≤ I₁ := by
    have hint₁ : Integrable (fun y : L n ↦ Real.exp (-(ψ₁ y) / (ε : ℝ))) Qn' :=
      (Real.continuous_exp.comp
        ((continuous_neg.comp ψ₁.continuous).div_const (ε : ℝ))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have h := integral_mono (integrable_const (Real.exp (-M / (ε : ℝ)))) hint₁ fun y ↦
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [(hψ₁_mem y).2]) hεr.le)
    simpa [I₁, integral_const, probReal_univ] using h
  have hI₁_pos : 0 < I₁ := lt_of_lt_of_le (Real.exp_pos _) hI₁_ge
  have hI₂_pos : 0 < I₂ := by
    have hint₂ : Integrable gψ Q := Integrable.of_bound hgψ_cont.aestronglyMeasurable
      (Real.exp (4 * M / (ε : ℝ))) (Eventually.of_forall fun y ↦ by
        simpa [Real.norm_eq_abs] using hgψ_bd y)
    have h := integral_mono (integrable_const (Real.exp (-(4 * M) / (ε : ℝ)))) hint₂ fun y ↦
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hψt_bd y)).2])
        hεr.le)
    have hle : Real.exp (-(4 * M) / (ε : ℝ)) ≤ I₂ := by
      simpa [I₂, integral_const, probReal_univ] using h
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  have hI_diff : I₂ - I₁ ≤ 2 * Real.exp (4 * M / (ε : ℝ)) * Q.real (L n)ᶜ := by
    have h1 := abs_integral_cond_sub_integral_le (hL_comp n).measurableSet (hL_pos n)
      hgψ_cont.aestronglyMeasurable hgψ_bd
    change |(∫ y, gψ y ∂(Qn n : Measure Y)) - I₂| ≤ _ at h1
    rw [hint_ψ_eq] at h1
    linarith [(abs_le.mp h1).1]
  have hlog_diff : Real.log I₂ - Real.log I₁ ≤ 2 * Real.exp (5 * M / (ε : ℝ)) * Q.real (L n)ᶜ := by
    rw [← Real.log_div hI₂_pos.ne' hI₁_pos.ne']
    have hlog_le : Real.log (I₂ / I₁) ≤ I₂ / I₁ - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hI₂_pos hI₁_pos)
    have hdiv_sub : I₂ / I₁ - 1 = (I₂ - I₁) / I₁ := by field_simp [hI₁_pos.ne']
    have hexp_eq : Real.exp (4 * M / (ε : ℝ)) / Real.exp (-M / (ε : ℝ)) =
        Real.exp (5 * M / (ε : ℝ)) := by
      rw [← Real.exp_sub]; congr 1; ring
    have hquot : (I₂ - I₁) / I₁ ≤ 2 * Real.exp (5 * M / (ε : ℝ)) * Q.real (L n)ᶜ := by
      rcases le_or_gt (I₂ - I₁) 0 with hneg | hpos
      · exact (div_nonpos_of_nonpos_of_nonneg hneg hI₁_pos.le).trans (by positivity)
      · calc (I₂ - I₁) / I₁
            ≤ (2 * Real.exp (4 * M / (ε : ℝ)) * Q.real (L n)ᶜ) / Real.exp (-M / (ε : ℝ)) :=
              div_le_div₀ (by positivity) hI_diff (Real.exp_pos _) hI₁_ge
          _ = 2 * (Real.exp (4 * M / (ε : ℝ)) / Real.exp (-M / (ε : ℝ))) * Q.real (L n)ᶜ := by ring
          _ = 2 * Real.exp (5 * M / (ε : ℝ)) * Q.real (L n)ᶜ := by rw [hexp_eq]
    exact hlog_le.trans (hdiv_sub ▸ hquot)
  have hdual_diff : dualObj ε Pn' Qn' φ₁ ψ₁ ≤ dualObj ε P Q φt ψt + (γ : ℝ) / 2 := by
    rw [dualObj_def, dualObj_def]
    have h1 : 2 * (4 * M + δ) * P.real (K n)ᶜ ≤ 2 * (4 * M + 1) * (1 / ((n : ℝ) + 2)) := by
      have ha : 2 * (4 * M + δ) ≤ 2 * (4 * M + 1) := by linarith
      exact mul_le_mul ha (hK_real_le n) measureReal_nonneg (by positivity)
    have h2 : (ε : ℝ) * (2 * Real.exp (5 * M / (ε : ℝ)) * Q.real (L n)ᶜ) ≤
        2 * (ε : ℝ) * Real.exp (5 * M / (ε : ℝ)) * (1 / ((n : ℝ) + 2)) := by
      have : (ε : ℝ) * (2 * Real.exp (5 * M / (ε : ℝ)) * Q.real (L n)ᶜ) =
          (2 * (ε : ℝ) * Real.exp (5 * M / (ε : ℝ))) * Q.real (L n)ᶜ := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (hL_real_le n) (by positivity)
    have h3 : 2 * (4 * M + 1) * (1 / ((n : ℝ) + 2)) +
        2 * (ε : ℝ) * Real.exp (5 * M / (ε : ℝ)) * (1 / ((n : ℝ) + 2)) =
        C_err * (1 / ((n : ℝ) + 2)) := by dsimp only [C_err]; ring
    have hlog_mul : (ε : ℝ) * (Real.log I₂ - Real.log I₁) ≤
        (ε : ℝ) * (2 * Real.exp (5 * M / (ε : ℝ)) * Q.real (L n)ᶜ) :=
      mul_le_mul_of_nonneg_left hlog_diff hεr.le
    change (∫ x : K n, φ₁ x ∂Pn') - (ε : ℝ) * Real.log I₁ ≤
      (∫ x, φt x ∂P) - (ε : ℝ) * Real.log I₂ + (γ : ℝ) / 2
    linarith
  have hdual_le_sup : ENNReal.ofReal (dualObj ε P Q φt ψt) ≤ dualSupBounded cE ε P Q := by
    rw [dualSupBounded_def]
    exact le_iSup_of_le φt (le_iSup_of_le ψt (le_iSup_of_le hadm_tilde le_rfl))
  have hhalf_eq : ENNReal.ofReal ((γ : ℝ) / 2) = (γ : ℝ≥0∞) / 2 := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
  calc proxKLDiv cE ε P Q
      ≤ proxKLDiv cE ε (Pn n : Measure X) (Qn n : Measure Y) + (γ : ℝ≥0∞) / 2 := hn_lsc
    _ = ENNReal.ofReal (dualObj ε Pn' Qn' φ₁ ψ₁) + (γ : ℝ≥0∞) / 2 := by
        rw [hprox_eq_comp, hmax₁]
    _ ≤ ENNReal.ofReal (dualObj ε P Q φt ψt + (γ : ℝ) / 2) + (γ : ℝ≥0∞) / 2 := by
        gcongr
    _ ≤ (ENNReal.ofReal (dualObj ε P Q φt ψt) + ENNReal.ofReal ((γ : ℝ) / 2)) +
          (γ : ℝ≥0∞) / 2 := add_le_add_left ENNReal.ofReal_add_le _
    _ = ENNReal.ofReal (dualObj ε P Q φt ψt) + (γ : ℝ≥0∞) := by
        rw [hhalf_eq, add_assoc, ENNReal.add_halves]
    _ ≤ dualSupBounded cE ε P Q + (γ : ℝ≥0∞) := add_le_add_left hdual_le_sup _

end BoundedContinuousDuality

section GeneralPolishDuality

private lemma lowerSemicontinuous_const_mul_ennreal' {Z : Type*} [TopologicalSpace Z]
    {f : Z → ℝ≥0∞} (hf : LowerSemicontinuous f) {c : ℝ≥0} (hc : 0 < c) :
    LowerSemicontinuous (fun z ↦ (c : ℝ≥0∞) * f z) := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  rw [lowerSemicontinuous_iff_isClosed_preimage] at hf ⊢
  intro y
  have hpre : (fun z ↦ (c : ℝ≥0∞) * f z) ⁻¹' Iic y = f ⁻¹' Iic (y / (c : ℝ≥0∞)) := by
    ext z
    simp only [mem_preimage, mem_Iic]
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl ENNReal.coe_ne_top), mul_comm]
  rw [hpre]
  exact hf (y / (c : ℝ≥0∞))

private lemma le_of_lsc_tendsto_eventually_le {Z : Type*} [TopologicalSpace Z]
    {f : Z → ℝ≥0∞} (hf : LowerSemicontinuous f) {u : ℕ → Z} {z : Z}
    (hu : Tendsto u atTop (𝓝 z)) {a : ℝ≥0∞} (hle : ∀ᶠ n in atTop, f (u n) ≤ a) :
    f z ≤ a := by
  by_contra hlt
  push Not at hlt
  obtain ⟨n, hn1, hn2⟩ := ((hu.eventually (hf z a hlt)).and hle).exists
  exact not_lt_of_ge hn2 hn1

private lemma tendsto_map_probabilityMeasure {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    {g : α → β} (hg : Continuous g)
    {μs : ℕ → ProbabilityMeasure α} {μ : ProbabilityMeasure α}
    {νs : ℕ → ProbabilityMeasure β} {ν : ProbabilityMeasure β}
    (hνs : ∀ n, (νs n : Measure β) = (μs n : Measure α).map g)
    (hν : (ν : Measure β) = (μ : Measure α).map g)
    (hμ : Tendsto μs atTop (𝓝 μ)) :
    Tendsto νs atTop (𝓝 ν) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hμ ⊢
  intro f
  let fg : α →ᵇ ℝ := f.compContinuous ⟨g, hg⟩
  have h1 : ∀ n, ∫ y, f y ∂(νs n : Measure β) = ∫ x, fg x ∂(μs n : Measure α) := fun n ↦ by
    rw [hνs n]
    exact integral_map hg.measurable.aemeasurable f.continuous.aestronglyMeasurable
  have h2 : ∫ y, f y ∂(ν : Measure β) = ∫ x, fg x ∂(μ : Measure α) := by
    rw [hν]
    exact integral_map hg.measurable.aemeasurable f.continuous.aestronglyMeasurable
  simpa only [h1, h2] using hμ fg

/-- **Theorem C.5 / Theorem 3.1 (`thm:duality.general`, `thm:duality.Polish`, unconditional form)**:
On Polish Borel spaces `X, Y`, strong duality `proxKLDiv c ε P Q = dualSupBounded c ε P Q` holds
for every lower semicontinuous ground cost `c : X × Y → ℝ≥0∞` and `ε > 0`. -/
theorem proxKLDiv_eq_dualSupBounded
    {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure X) [IsProbabilityMeasure P]
    (Q : Measure Y) [IsProbabilityMeasure Q] :
    proxKLDiv c ε P Q = dualSupBounded c ε P Q := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable Y
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  refine le_antisymm ?_ (dualSupBounded_le_proxKLDiv c hε P Q)
  let cn : ℕ → X × Y → ℝ≥0∞ := fun n z ↦ ENNReal.ofReal (TauCeti.lscApproxAux c n z)
  have hcn_lsc : ∀ n, LowerSemicontinuous (cn n) := fun n ↦
    (ENNReal.continuous_ofReal.comp (TauCeti.continuous_lscApproxAux c n)).lowerSemicontinuous
  have hcn_le : ∀ n z, cn n z ≤ c z := fun n z ↦ TauCeti.ofReal_lscApproxAux_le c n z
  have hcn_mono : ∀ z, Monotone fun n ↦ cn n z := fun z m n hmn ↦
    ENNReal.ofReal_le_ofReal (TauCeti.monotone_lscApproxAux c z hmn)
  have hcn_sup : ∀ z, ⨆ n, cn n z = c z := fun z ↦ TauCeti.iSup_ofReal_lscApproxAux (hc z)
  have hsup_le : ⨆ n, proxKLDiv (cn n) ε P Q ≤ dualSupBounded c ε P Q := by
    refine iSup_le fun n ↦ ?_
    rw [proxKLDiv_eq_dualSupBounded_of_bounded_continuous
      (TauCeti.continuous_lscApproxAux c n)
      ⟨(n : ℝ), fun z ↦ ⟨TauCeti.lscApproxAux_nonneg c n z, TauCeti.lscApproxAux_le_natCast c n z⟩⟩
      hε P Q]
    exact dualSupBounded_mono_cost (hcn_le n) ε P Q
  refine le_trans ?_ hsup_le
  set S : ℝ≥0∞ := ⨆ n, proxKLDiv (cn n) ε P Q
  rcases eq_or_ne S ∞ with hStop | hSfin
  · rw [hStop]; exact le_top
  let Pprob : ProbabilityMeasure X := ⟨P, inferInstance⟩
  let Qprob : ProbabilityMeasure Y := ⟨Q, inferInstance⟩
  have hRn_ex : ∀ n : ℕ, ∃ R : ProbabilityMeasure Y,
      TauCeti.transportCost (cn n) P (R : Measure Y) + (ε : ℝ≥0∞) * klDiv (R : Measure Y) Q =
        proxKLDiv (cn n) ε P Q := fun n ↦ by
    have hfin_n : proxOTDiv (TauCeti.transportCost (cn n)) klDiv ε P (Qprob : Measure Y) ≠ ∞ := by
      have h0 : proxKLDiv (cn n) ε P Q ≠ ∞ :=
        ne_top_of_le_ne_top hSfin (le_iSup (fun k ↦ proxKLDiv (cn k) ε P Q) n)
      rwa [proxKLDiv_def, proxCostOTDiv_def] at h0
    have hT_conv : ∀ (R₁ R₂ : ProbabilityMeasure Y) (a b : ℝ≥0), a + b = 1 →
        TauCeti.transportCost (cn n) P (a • (R₁ : Measure Y) + b • (R₂ : Measure Y)) ≤
          (a : ℝ≥0∞) * TauCeti.transportCost (cn n) P (R₁ : Measure Y) +
            (b : ℝ≥0∞) * TauCeti.transportCost (cn n) P (R₂ : Measure Y) := by
      intro R₁ R₂ a b hab
      have hP : (a : ℝ≥0∞) • P + (b : ℝ≥0∞) • P = P := by
        have h : a • P + b • P = P := by rw [← add_smul, hab, one_smul]
        exact h
      calc TauCeti.transportCost (cn n) P (a • (R₁ : Measure Y) + b • (R₂ : Measure Y))
          = TauCeti.transportCost (cn n)
              ((a : ℝ≥0∞) • P + (b : ℝ≥0∞) • P)
              ((a : ℝ≥0∞) • (R₁ : Measure Y) + (b : ℝ≥0∞) • (R₂ : Measure Y)) := by
              rw [hP]; rfl
        _ ≤ TauCeti.transportCost (cn n) ((a : ℝ≥0∞) • P) ((a : ℝ≥0∞) • (R₁ : Measure Y)) +
              TauCeti.transportCost (cn n) ((b : ℝ≥0∞) • P) ((b : ℝ≥0∞) • (R₂ : Measure Y)) :=
            TauCeti.transportCost_add_le (cn n) _ _ _ _
        _ = (a : ℝ≥0∞) * TauCeti.transportCost (cn n) P (R₁ : Measure Y) +
              (b : ℝ≥0∞) * TauCeti.transportCost (cn n) P (R₂ : Measure Y) := by
            rw [TauCeti.transportCost_smul ENNReal.coe_ne_top,
              TauCeti.transportCost_smul ENNReal.coe_ne_top]
    have hT_lsc : LowerSemicontinuous fun R : ProbabilityMeasure Y ↦
        TauCeti.transportCost (cn n) P (R : Measure Y) :=
      (TauCeti.lowerSemicontinuous_transportCost (hcn_lsc n)).comp
        ((continuous_const (y := Pprob)).prodMk continuous_id)
    rw [proxKLDiv_def, proxCostOTDiv_def]
    exact (existsUnique_proxOTDiv_minimizer hε hT_conv hT_lsc (klDiv_assumptionAD (Y := Y))
      (Q := Qprob) hfin_n).exists
  choose Rn hRn using hRn_ex
  have hπ_ex : ∀ n : ℕ, ∃ π : Measure (X × Y),
      TauCeti.IsOptimalCoupling (cn n) π P (Rn n : Measure Y) := fun n ↦
    TauCeti.exists_isOptimalCoupling P (Rn n : Measure Y) (hcn_lsc n)
  choose πn hπn using hπ_ex
  let πp : ℕ → ProbabilityMeasure (X × Y) := fun n ↦
    ⟨πn n, (hπn n).toIsCoupling.isProbabilityMeasure⟩
  -- Tightness of {Rn n} via KL sublevel bound, hence tightness of {πp n}
  have hR_kl : ∀ n : ℕ, klDiv (Rn n : Measure Y) Q ≤ S / (ε : ℝ≥0∞) := fun n ↦ by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hε0) (Or.inl ENNReal.coe_ne_top), mul_comm]
    calc (ε : ℝ≥0∞) * klDiv (Rn n : Measure Y) Q
        ≤ TauCeti.transportCost (cn n) P (Rn n : Measure Y) +
            (ε : ℝ≥0∞) * klDiv (Rn n : Measure Y) Q := le_add_self
      _ = proxKLDiv (cn n) ε P Q := hRn n
      _ ≤ S := le_iSup (fun k ↦ proxKLDiv (cn k) ε P Q) n
  have hR_tight : IsTightMeasureSet (range fun n : ℕ ↦ (Rn n : Measure Y)) := by
    have hsub_tight := TauCeti.isTightMeasureSet_setOf_klDiv_le
      (isTightMeasureSet_singleton (μ := Q)) (ENNReal.div_ne_top hSfin hε0)
    refine hsub_tight.subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨inferInstance, hR_kl n⟩
  have hπ_tight : IsTightMeasureSet {((π : ProbabilityMeasure (X × Y)) : Measure (X × Y)) |
      π ∈ range πp} := by
    have hc_tight := TauCeti.isTightMeasureSet_setOfPred_exists_isCoupling
      (isTightMeasureSet_singleton (μ := P)) hR_tight
    refine hc_tight.subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨P, rfl, (Rn n : Measure Y), ⟨n, rfl⟩, (hπn n).toIsCoupling⟩
  have hcomp : IsCompact (closure (range πp)) := isCompact_closure_of_isTightMeasureSet hπ_tight
  obtain ⟨πstar, -, φ, hφ_mono, hφ_tend⟩ :=
    hcomp.isSeqCompact (fun n ↦ subset_closure ⟨n, rfl⟩)
  -- Identify marginals of πstar
  let Pstar : ProbabilityMeasure X :=
    ⟨(πstar : Measure (X × Y)).map Prod.fst,
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance⟩
  have hfst_tend : Tendsto (fun _ : ℕ ↦ Pprob) atTop (𝓝 Pstar) :=
    tendsto_map_probabilityMeasure (μs := fun k ↦ πp (φ k)) continuous_fst
      (fun k ↦ by
        change P = (πn (φ k)).map Prod.fst
        simpa [Measure.fst] using (hπn (φ k)).toIsCoupling.fst_eq.symm) rfl hφ_tend
  have hπstar_fst : (πstar : Measure (X × Y)).map Prod.fst = P :=
    congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hfst_tend tendsto_const_nhds)
  let Rstar : ProbabilityMeasure Y :=
    ⟨(πstar : Measure (X × Y)).map Prod.snd,
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance⟩
  have hR_tend : Tendsto (fun k ↦ Rn (φ k)) atTop (𝓝 Rstar) :=
    tendsto_map_probabilityMeasure (μs := fun k ↦ πp (φ k)) continuous_snd
      (fun k ↦ by
        change (Rn (φ k) : Measure Y) = (πn (φ k)).map Prod.snd
        simpa [Measure.snd] using (hπn (φ k)).toIsCoupling.snd_eq.symm) rfl hφ_tend
  have hπstar_coup : TauCeti.IsCoupling (πstar : Measure (X × Y)) P (Rstar : Measure Y) :=
    ⟨hπstar_fst, rfl⟩
  -- For every fixed m, lower semicontinuity gives ∫⁻ c_m dπ* + ε KL(R* ‖ Q) ≤ S
  have hm_bound : ∀ m : ℕ,
      (∫⁻ z, cn m z ∂(πstar : Measure (X × Y))) + (ε : ℝ≥0∞) * klDiv (Rstar : Measure Y) Q ≤ S := by
    intro m
    have hFm_lsc : LowerSemicontinuous fun p : ProbabilityMeasure (X × Y) × ProbabilityMeasure Y ↦
        (∫⁻ z, cn m z ∂(p.1 : Measure (X × Y))) + (ε : ℝ≥0∞) * klDiv (p.2 : Measure Y) Q := by
      refine LowerSemicontinuous.add ?_ ?_
      · exact (TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure (hcn_lsc m)).comp
          continuous_fst
      · exact lowerSemicontinuous_const_mul_ennreal'
          ((klDiv_assumptionAD (Y := Y)).lowerSemicontinuous.comp
            (continuous_snd.prodMk (continuous_const (y := Qprob)))) hε
    refine le_of_lsc_tendsto_eventually_le hFm_lsc (hφ_tend.prodMk_nhds hR_tend) ?_
    refine eventually_atTop.mpr ⟨m, fun k hk ↦ ?_⟩
    have hm_le : m ≤ φ k := hk.trans (hφ_mono.id_le k)
    calc (∫⁻ z, cn m z ∂(πp (φ k) : Measure (X × Y))) + (ε : ℝ≥0∞) * klDiv (Rn (φ k) : Measure Y) Q
        ≤ (∫⁻ z, cn (φ k) z ∂(πp (φ k) : Measure (X × Y))) +
            (ε : ℝ≥0∞) * klDiv (Rn (φ k) : Measure Y) Q :=
          add_le_add_left (lintegral_mono fun z ↦ hcn_mono z hm_le) _
      _ = TauCeti.transportCost (cn (φ k)) P (Rn (φ k) : Measure Y) +
            (ε : ℝ≥0∞) * klDiv (Rn (φ k) : Measure Y) Q := by
          change (∫⁻ z, cn (φ k) z ∂(πn (φ k))) + _ = _
          rw [(hπn (φ k)).lintegral_eq]
      _ = proxKLDiv (cn (φ k)) ε P Q := hRn (φ k)
      _ ≤ S := le_iSup (fun j ↦ proxKLDiv (cn j) ε P Q) (φ k)
  -- Take supremum over m via monotone convergence
  have hMCT : (∫⁻ z, c z ∂(πstar : Measure (X × Y))) + (ε : ℝ≥0∞) * klDiv (Rstar : Measure Y) Q ≤
      S := by
    have hsup_eq : ∫⁻ z, c z ∂(πstar : Measure (X × Y)) =
        ⨆ m, ∫⁻ z, cn m z ∂(πstar : Measure (X × Y)) := by
      rw [← lintegral_iSup (fun m ↦ (hcn_lsc m).measurable) (fun m k hmk z ↦ hcn_mono z hmk)]
      exact lintegral_congr fun z ↦ (hcn_sup z).symm
    rw [hsup_eq, ENNReal.iSup_add]
    exact iSup_le hm_bound
  rw [proxKLDiv_def, proxCostOTDiv_def]
  calc proxOTDiv (TauCeti.transportCost c) klDiv ε P Q
      ≤ TauCeti.transportCost c P (Rstar : Measure Y) + (ε : ℝ≥0∞) * klDiv (Rstar : Measure Y) Q :=
        proxOTDiv_le Rstar
    _ ≤ (∫⁻ z, c z ∂(πstar : Measure (X × Y))) + (ε : ℝ≥0∞) * klDiv (Rstar : Measure Y) Q :=
        add_le_add_left (TauCeti.transportCost_le_lintegral hπstar_coup c) _
    _ ≤ S := hMCT

/-- **Theorem 3.1 / Theorem C.5 (`thm:duality.Polish`, `thm:duality.general`, with integrable
separable upper bound)**: Under `c (x, y) ≤ ENNReal.ofReal (a x + b y)` with `Integrable a P` and
`Integrable b Q`, `proxKLDiv c ε P Q` is both finite and equal to `dualSupBounded c ε P Q`. -/
theorem proxKLDiv_eq_dualSupBounded_of_le_add
    {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    {a : X → ℝ} {b : Y → ℝ}
    (hcab : ∀ x y, c (x, y) ≤ ENNReal.ofReal (a x + b y))
    {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure X) [IsProbabilityMeasure P]
    (Q : Measure Y) [IsProbabilityMeasure Q]
    (ha : Integrable a P) (hb : Integrable b Q) :
    proxKLDiv c ε P Q ≠ ∞ ∧ proxKLDiv c ε P Q = dualSupBounded c ε P Q := by
  refine ⟨?_, proxKLDiv_eq_dualSupBounded hc hε P Q⟩
  let Qp : ProbabilityMeasure Y := ⟨Q, inferInstance⟩
  have hfst_prod : (P.prod Q).map Prod.fst = P := by simp
  have hsnd_prod : (P.prod Q).map Prod.snd = Q := by simp
  have hprod : TauCeti.IsCoupling (P.prod Q) P Q := ⟨hfst_prod, hsnd_prod⟩
  have hle_pt : ∀ z : X × Y, c z ≤ ‖a z.1‖ₑ + ‖b z.2‖ₑ := fun ⟨x, y⟩ ↦ by
    calc c (x, y) ≤ ENNReal.ofReal (a x + b y) := hcab x y
      _ ≤ ENNReal.ofReal (|a x| + |b y|) :=
          ENNReal.ofReal_le_ofReal (add_le_add (le_abs_self _) (le_abs_self _))
      _ = ENNReal.ofReal |a x| + ENNReal.ofReal |b y| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ = ‖a x‖ₑ + ‖b y‖ₑ := by simp [Real.eNorm_eq_ofReal_abs]
  have hfa : AEMeasurable (fun z : X × Y ↦ ‖a z.1‖ₑ) (P.prod Q) :=
    (ha.aestronglyMeasurable.eNorm).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hint_a : ∫⁻ z : X × Y, ‖a z.1‖ₑ ∂(P.prod Q) = ∫⁻ x, ‖a x‖ₑ ∂P := by
    have h := (lintegral_map' (μ := P.prod Q) (g := Prod.fst) (f := fun x ↦ ‖a x‖ₑ)
      (by rw [hfst_prod]; exact ha.aestronglyMeasurable.eNorm) measurable_fst.aemeasurable).symm
    rwa [hfst_prod] at h
  have hint_b : ∫⁻ z : X × Y, ‖b z.2‖ₑ ∂(P.prod Q) = ∫⁻ y, ‖b y‖ₑ ∂Q := by
    have h := (lintegral_map' (μ := P.prod Q) (g := Prod.snd) (f := fun y ↦ ‖b y‖ₑ)
      (by rw [hsnd_prod]; exact hb.aestronglyMeasurable.eNorm) measurable_snd.aemeasurable).symm
    rwa [hsnd_prod] at h
  have hfin_prod : ∫⁻ z, c z ∂(P.prod Q) < ∞ := by
    calc ∫⁻ z, c z ∂(P.prod Q)
        ≤ ∫⁻ z, (‖a z.1‖ₑ + ‖b z.2‖ₑ) ∂(P.prod Q) := lintegral_mono hle_pt
      _ = (∫⁻ z, ‖a z.1‖ₑ ∂(P.prod Q)) + ∫⁻ z, ‖b z.2‖ₑ ∂(P.prod Q) :=
          lintegral_add_left' hfa _
      _ = (∫⁻ x, ‖a x‖ₑ ∂P) + ∫⁻ y, ‖b y‖ₑ ∂Q := by rw [hint_a, hint_b]
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨ha.hasFiniteIntegral, hb.hasFiniteIntegral⟩
  have hprox_le : proxKLDiv c ε P Q ≤ ∫⁻ z, c z ∂(P.prod Q) := by
    rw [proxKLDiv_def, proxCostOTDiv_def]
    calc proxOTDiv (TauCeti.transportCost c) klDiv ε P Q
        ≤ TauCeti.transportCost c P Q + (ε : ℝ≥0∞) * klDiv Q Q := proxOTDiv_le Qp
      _ = TauCeti.transportCost c P Q := by rw [klDiv_self, mul_zero, add_zero]
      _ ≤ ∫⁻ z, c z ∂(P.prod Q) := TauCeti.transportCost_le_lintegral hprod c
  exact ne_top_of_le_ne_top hfin_prod.ne hprox_le

end GeneralPolishDuality

section LipschitzRegularizedKL

/-- **Example 3.2 (Lipschitz-regularized KL divergence, unscaled form)**: For `p = 1` on a Polish
metric Borel space `X`, `proxWassersteinKLDiv 1 ε P Q` is the supremum of
`E_P[φ] - ε log E_Q[exp (φ / ε)]` over bounded 1-Lipschitz functions `φ`. -/
theorem proxWassersteinKLDiv_one_eq_lipschitz_dual
    {X : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {ε : ℝ≥0} (hε : 0 < ε)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    proxWassersteinKLDiv 1 ε P Q =
      ⨆ (φ : X →ᵇ ℝ) (_ : LipschitzWith 1 φ),
        ENNReal.ofReal ((∫ x, φ x ∂P) - (ε : ℝ) * Real.log (∫ y, Real.exp (φ y / (ε : ℝ)) ∂Q)) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure P
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hW1 : proxWassersteinKLDiv 1 ε P Q = proxKLDiv (fun z : X × X ↦ edist z.1 z.2) ε P Q := by
    rw [proxWassersteinKLDiv_eq_proxKLDiv continuous_edist.measurable one_ne_zero
      ENNReal.one_ne_top]
    simp
  rw [hW1, proxKLDiv_eq_dualSupBounded continuous_edist.lowerSemicontinuous hε P Q,
    dualSupBounded_def]
  have hadm_dist : ∀ (φ ψ : X → ℝ),
      DualAdmissible (fun z : X × X ↦ edist z.1 z.2) φ ψ ↔ ∀ x y, φ x + ψ y ≤ dist x y := by
    intro φ ψ
    have heq : (fun z : X × X ↦ edist z.1 z.2) =
        fun z : X × X ↦ ENNReal.ofReal (dist z.1 z.2) := by
      ext z; exact edist_dist z.1 z.2
    rw [heq, dualAdmissible_ofReal_iff (fun z ↦ dist_nonneg), dualAdmissibleReal_iff]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun φ ↦ iSup_le fun ψ ↦ iSup_le fun hadm ↦ ?_
    have hxy := (hadm_dist φ ψ).mp hadm
    have hbdd : ∀ x : X, BddBelow (range fun y : X ↦ dist x y - ψ y) := fun x ↦
      ⟨φ x, by rintro _ ⟨y, rfl⟩; linarith [hxy x y]⟩
    let φ_fn : X → ℝ := fun x ↦ ⨅ y : X, (dist x y - ψ y)
    have hφ_le : ∀ x, φ x ≤ φ_fn x := fun x ↦ le_ciInf fun y ↦ by linarith [hxy x y]
    have hφ_le_neg : ∀ x, φ_fn x ≤ -ψ x := fun x ↦ by
      have h := ciInf_le (hbdd x) x
      rw [dist_self, zero_sub] at h
      exact h
    have hψ_le : ∀ y, ψ y ≤ -φ_fn y := fun y ↦ by linarith [hφ_le_neg y]
    have hlip : LipschitzWith 1 φ_fn := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x₁ x₂
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
      have h1 : φ_fn x₁ - φ_fn x₂ ≤ dist x₁ x₂ := by
        have hle : φ_fn x₁ - dist x₁ x₂ ≤ φ_fn x₂ :=
          le_ciInf fun y ↦ by
            have h := ciInf_le (hbdd x₁) y
            have htri := dist_triangle x₁ x₂ y
            linarith
        linarith
      have h2 : φ_fn x₂ - φ_fn x₁ ≤ dist x₁ x₂ := by
        have hle : φ_fn x₂ - dist x₂ x₁ ≤ φ_fn x₁ :=
          le_ciInf fun y ↦ by
            have h := ciInf_le (hbdd x₂) y
            have htri := dist_triangle x₂ x₁ y
            linarith
        rw [dist_comm] at hle
        linarith
      exact ⟨by linarith, h1⟩
    have hbd : ∀ x, |φ_fn x| ≤ max ‖φ‖ ‖ψ‖ := fun x ↦ by
      have h1 : |φ x| ≤ ‖φ‖ := by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm x
      have h2 : |ψ x| ≤ ‖ψ‖ := by simpa [Real.norm_eq_abs] using ψ.norm_coe_le_norm x
      rw [abs_le]
      exact ⟨by linarith [(abs_le.mp h1).1, hφ_le x, le_max_left ‖φ‖ ‖ψ‖],
        by linarith [(abs_le.mp h2).1, hφ_le_neg x, le_max_right ‖φ‖ ‖ψ‖]⟩
    let φt : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup φ_fn hlip.continuous
      (max ‖φ‖ ‖ψ‖) (fun x ↦ by simpa [Real.norm_eq_abs] using hbd x)
    have hlip_bcf : LipschitzWith 1 φt := hlip
    have hint_bcf : ∀ f : X →ᵇ ℝ, Integrable (fun x ↦ f x) P := fun f ↦
      Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
    have hint_exp : ∀ f : X →ᵇ ℝ, Integrable (fun y ↦ Real.exp (-(f y) / (ε : ℝ))) Q := fun f ↦ by
      refine Integrable.of_bound
        (Real.continuous_exp.comp
          ((continuous_neg.comp f.continuous).div_const (ε : ℝ))).aestronglyMeasurable
        (Real.exp (‖f‖ / (ε : ℝ))) (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hεr.le)
      have h := f.norm_coe_le_norm y
      rw [Real.norm_eq_abs] at h
      linarith [(abs_le.mp h).1]
    have hmono := dualObj_mono hε (hint_bcf φ) (hint_bcf φt) (hint_exp ψ) (hint_exp (-φt))
      hφ_le hψ_le
    have hobj_eq : dualObj ε P Q φt (-φt) =
        (∫ x, φt x ∂P) - (ε : ℝ) * Real.log (∫ y, Real.exp (φt y / (ε : ℝ)) ∂Q) := by
      rw [dualObj_def]
      simp only [Pi.neg_apply, neg_neg]
    calc ENNReal.ofReal (dualObj ε P Q φ ψ)
        ≤ ENNReal.ofReal (dualObj ε P Q φt (-φt)) := ENNReal.ofReal_le_ofReal hmono
      _ = ENNReal.ofReal ((∫ x, φt x ∂P) -
            (ε : ℝ) * Real.log (∫ y, Real.exp (φt y / (ε : ℝ)) ∂Q)) := by rw [hobj_eq]
      _ ≤ _ := le_iSup₂_of_le φt hlip_bcf le_rfl
  · refine iSup_le fun φ ↦ iSup_le fun hlip ↦ ?_
    have hadm : DualAdmissible (fun z : X × X ↦ edist z.1 z.2) φ (-φ) := by
      rw [hadm_dist]
      intro x y
      have h := (lipschitzWith_iff_dist_le_mul.mp hlip) x y
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
      change φ x + -(φ y) ≤ dist x y
      linarith [(abs_le.mp h).2]
    have hobj_eq : dualObj ε P Q φ (-φ) =
        (∫ x, φ x ∂P) - (ε : ℝ) * Real.log (∫ y, Real.exp (φ y / (ε : ℝ)) ∂Q) := by
      rw [dualObj_def]
      simp only [Pi.neg_apply, neg_neg]
    rw [← hobj_eq]
    exact le_iSup_of_le φ (le_iSup_of_le (-φ) (le_iSup_of_le hadm le_rfl))

/-- **Example 3.2 (Lipschitz-regularized KL divergence, scaled form)**: For `p = 1` and `ε > 0`
on a Polish metric Borel space `X`,
`ε⁻¹ * proxWassersteinKLDiv 1 ε P Q = sup_{φ ∈ Lip_{1/ε}(X)} (E_P[φ] - log E_Q[exp φ])`. -/
theorem inv_mul_proxWassersteinKLDiv_one_eq_lipschitz_dual
    {X : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {ε : ℝ≥0} (hε : 0 < ε)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (ε : ℝ≥0∞)⁻¹ * proxWassersteinKLDiv 1 ε P Q =
      ⨆ (φ : X →ᵇ ℝ) (_ : LipschitzWith ε⁻¹ φ),
        ENNReal.ofReal ((∫ x, φ x ∂P) - Real.log (∫ y, Real.exp (φ y) ∂Q)) := by
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  have hεinv : (ε : ℝ≥0∞)⁻¹ = ENNReal.ofReal (ε : ℝ)⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_inv_of_pos hεr]
  rw [proxWassersteinKLDiv_one_eq_lipschitz_dual hε P Q]
  refine le_antisymm ?_ ?_
  · rw [ENNReal.inv_mul_le_iff hε0 ENNReal.coe_ne_top]
    refine iSup_le fun φ ↦ iSup_le fun hlip ↦ ?_
    let ψ : X →ᵇ ℝ := (ε : ℝ)⁻¹ • φ
    have hlip_ψ : LipschitzWith ε⁻¹ ψ := by
      rw [lipschitzWith_iff_dist_le_mul] at hlip ⊢
      intro x y
      have h := hlip x y
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
      change dist ((ε : ℝ)⁻¹ * φ x) ((ε : ℝ)⁻¹ * φ y) ≤ (ε⁻¹ : ℝ≥0) * dist x y
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hεr), NNReal.coe_inv]
      exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hεr.le)
    have hscale : ENNReal.ofReal ((∫ x, φ x ∂P) -
        (ε : ℝ) * Real.log (∫ y, Real.exp (φ y / (ε : ℝ)) ∂Q)) =
        (ε : ℝ≥0∞) * ENNReal.ofReal ((∫ x, ψ x ∂P) - Real.log (∫ y, Real.exp (ψ y) ∂Q)) := by
      have hint : ∫ x, ψ x ∂P = (ε : ℝ)⁻¹ * ∫ x, φ x ∂P := integral_const_mul _ _
      have hexp : (fun y ↦ Real.exp (ψ y)) = fun y ↦ Real.exp (φ y / (ε : ℝ)) := by
        ext y; change Real.exp ((ε : ℝ)⁻¹ * φ y) = _; rw [div_eq_inv_mul]
      rw [hint, hexp, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg ε)]
      congr 1
      field_simp [hεr.ne']
    rw [hscale]
    gcongr
    exact le_iSup₂_of_le ψ hlip_ψ le_rfl
  · refine iSup_le fun ψ ↦ iSup_le fun hlip ↦ ?_
    let φ : X →ᵇ ℝ := (ε : ℝ) • ψ
    have hlip_φ : LipschitzWith 1 φ := by
      rw [lipschitzWith_iff_dist_le_mul] at hlip ⊢
      intro x y
      have h := hlip x y
      rw [Real.dist_eq, NNReal.coe_inv] at h
      change dist ((ε : ℝ) * ψ x) ((ε : ℝ) * ψ y) ≤ (1 : ℝ≥0) * dist x y
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hεr, NNReal.coe_one, one_mul]
      calc (ε : ℝ) * |ψ x - ψ y| ≤ (ε : ℝ) * ((ε : ℝ)⁻¹ * dist x y) :=
            mul_le_mul_of_nonneg_left h hεr.le
        _ = dist x y := by field_simp [hεr.ne']
    have hscale : ENNReal.ofReal ((∫ x, ψ x ∂P) - Real.log (∫ y, Real.exp (ψ y) ∂Q)) =
        (ε : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((∫ x, φ x ∂P) -
          (ε : ℝ) * Real.log (∫ y, Real.exp (φ y / (ε : ℝ)) ∂Q)) := by
      have hint : ∫ x, φ x ∂P = (ε : ℝ) * ∫ x, ψ x ∂P := integral_const_mul _ _
      have hexp : (fun y ↦ Real.exp (φ y / (ε : ℝ))) = fun y ↦ Real.exp (ψ y) := by
        ext y; change Real.exp ((ε : ℝ) * ψ y / (ε : ℝ)) = _
        rw [mul_div_cancel_left₀ _ hεr.ne']
      rw [hint, hexp, hεinv, ← ENNReal.ofReal_mul (inv_nonneg.mpr hεr.le)]
      congr 1
      field_simp [hεr.ne']
    rw [hscale]
    gcongr
    exact le_iSup₂_of_le φ hlip_φ le_rfl

end LipschitzRegularizedKL

end Papers.arxiv_2505_12097
