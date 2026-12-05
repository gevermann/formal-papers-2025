module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bank, Gemma Sedrakjan, "How much
   should we care about what others know? Jump signals in optimal investment under relative
   performance concerns", arXiv:2503.16039, https://arxiv.org/abs/2503.16039. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.Process.Predictable.Basic
public import TauCeti.Probability.Process.Predictable.Measure

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Predictable Poisson Campbell Identity and Integrability Corollaries

Predictable Poisson Campbell identity (`lintegral_poisson_predictable_eq`), Bochner integrability
(`integrable_integral_poisson_predictable`), dominated `L¹` convergence
(`tendsto_integral_poisson_predictable_in_L1`), and Poisson null-set / integrability helpers
(`ae_poisson_null_of_null`, `ae_integrableOn_L_bound_poisson`) for arXiv:2503.16039.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

/-! ### Predictable Poisson Campbell Identity -/

section PredictableCampbell

section CampbellPrivate

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]

private lemma measurable_setLIntegral_poisson_predictable
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (T : ℝ≥0)
    {F : (ℝ≥0 × Ω) × E → ℝ≥0∞} (hF : Measurable[ℱ.predictable.prod inferInstance] F) :
    AEMeasurable (fun ω ↦ ∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, F ((p.1, ω), p.2) ∂(N ω)) P := by
  have hB : MeasurableSet (Set.Ioc 0 T ×ˢ (Set.univ : Set E)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hg : Measurable fun q : Ω × (ℝ≥0 × E) × Measure (ℝ≥0 × E) ↦ F ((q.2.1.1, q.1), q.2.1.2) :=
    (hF.mono (MeasurableSpace.prod_mono ℱ.predictable_le_prod le_rfl) le_rfl).comp
      (((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst).prodMk
        (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  refine ⟨_, (Measure.measurable_indicator_lt_top_setLIntegral_param hB hg).comp
    (measurable_id.prodMk hN.measurable), (hN.ae_lt_top hB <| by
      rw [Measure.prod_prod, nnvolume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ν _)).mono fun ω hω ↦ ?_⟩
  rw [Function.comp_apply, Set.indicator_of_mem (show (id ω, N ω) ∈
    {p : Ω × Measure (ℝ≥0 × E) | p.2 (Set.Ioc 0 T ×ˢ Set.univ) < ∞} from hω)]; rfl

private lemma lintegral_poisson_predictable_prod_eq
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hN_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    (T : ℝ≥0) {U : Set ((ℝ≥0 × Ω) × E)} (hU_mem : ∃ u ∈ ℱ.elementarySets, ∃ C : Set E,
      MeasurableSet C ∧ U = u ×ˢ C) :
    ∫⁻ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, U.indicator (fun _ ↦ 1) ((p.1, ω), p.2) ∂(N ω) ∂P =
      (((timeMeasure T).prod P).prod ν) U := by
  have := hN.isProbabilityMeasure
  obtain ⟨u, hu, C, hC, rfl⟩ := hU_mem; rw [ℱ.mem_elementarySets_iff] at hu
  rcases hu with ⟨A, hA, rfl⟩ | ⟨s, t, A, hA, rfl⟩
  · have hzero (ω : Ω) : (∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ,
        (({(⊥ : ℝ≥0)} ×ˢ A) ×ˢ C).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω)) = 0 := by
      rw [setLIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp ↦
        Set.indicator_of_notMem (s := ({(⊥ : ℝ≥0)} ×ˢ A) ×ˢ C)
          (fun h ↦ hp.1.1.ne' (by simpa [NNReal.bot_eq_zero] using h.1.1)) _, lintegral_zero]
    simp_rw [hzero, lintegral_zero, Measure.prod_prod, NNReal.bot_eq_zero,
      timeMeasure_singleton_zero, zero_mul]
  · let t' : ℝ≥0 := min t T
    have hI_eq (ω : Ω) : (∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ,
        ((Set.Ioc s t ×ˢ A) ×ˢ C).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω)) =
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω * N ω (Set.Ioc s t' ×ˢ C) := by
      by_cases hωA : ω ∈ A
      · rw [Set.indicator_of_mem hωA, one_mul, setLIntegral_congr_fun
          (measurableSet_Ioc.prod MeasurableSet.univ)
          (g := (Set.Ioc s t' ×ˢ C).indicator (fun _ ↦ (1 : ℝ≥0∞))) (fun p hp ↦ by
            by_cases hpc : p ∈ Set.Ioc s t' ×ˢ C
            · rw [Set.indicator_of_mem (s := (Set.Ioc s t ×ˢ A) ×ˢ C)
                ⟨⟨⟨hpc.1.1, hpc.1.2.trans (min_le_left _ _)⟩, hωA⟩, hpc.2⟩,
                Set.indicator_of_mem hpc]
            · rw [Set.indicator_of_notMem (s := (Set.Ioc s t ×ˢ A) ×ˢ C)
                (fun h ↦ hpc ⟨⟨h.1.1.1, le_min h.1.1.2 hp.1.2⟩, h.2⟩),
                Set.indicator_of_notMem hpc]),
          setLIntegral_indicator (measurableSet_Ioc.prod hC), setLIntegral_one,
          Set.inter_eq_self_of_subset_left (Set.prod_mono
            (Set.Ioc_subset_Ioc (show (0 : ℝ≥0) ≤ s from bot_le) (min_le_right _ _))
            (Set.subset_univ C))]
      · rw [Set.indicator_of_notMem hωA, zero_mul, setLIntegral_congr_fun
          (measurableSet_Ioc.prod MeasurableSet.univ) (fun p _ ↦ Set.indicator_of_notMem
            (s := (Set.Ioc s t ×ˢ A) ×ˢ C) (fun h ↦ hωA h.1.2) _), lintegral_zero]
    simp_rw [hI_eq]; rw [Measure.prod_prod, Measure.prod_prod, timeMeasure_Ioc]
    by_cases hst' : s < t'
    · let X : Ω → ℝ≥0∞ := A.indicator (fun _ ↦ 1)
      let Y : Ω → ℝ≥0∞ := fun ω ↦ N ω (Set.Ioc s t' ×ˢ C)
      have hm_C := Measure.measurable_coe
        (measurableSet_Ioc.prod hC : MeasurableSet (Set.Ioc s t' ×ˢ C))
      have hY_eq : Y = (fun μ : Measure (ℝ≥0 × E) ↦ μ (Set.Ioc s t' ×ˢ C)) ∘
          fun ω ↦ (N ω).restrict (Set.Ioc s t' ×ˢ Set.univ) := funext fun ω ↦ by
        simp [Y, Measure.restrict_apply (measurableSet_Ioc.prod hC),
          Set.inter_eq_self_of_subset_left (Set.prod_mono_right (Set.subset_univ _))]
      have hind_XY : IndepFun X Y P := by
        rw [IndepFun_iff_Indep, hY_eq, ← MeasurableSpace.comap_comp]
        exact indep_of_indep_of_le_left (indep_of_indep_of_le_right (hN_indep hst'.le).symm
          (MeasurableSpace.comap_mono hm_C.comap_le))
          ((measurable_const : Measurable[ℱ s] (fun _ : Ω ↦ (1 : ℝ≥0∞))).indicator hA).comap_le
      have hEY : ∫⁻ ω, Y ω ∂P = ENNReal.ofReal ((t' : ℝ) - s) * ν C := by
        simp_rw [Y, ← lintegral_indicator_one (measurableSet_Ioc.prod hC)]
        rw [hN.lintegral_lintegral_eq (measurable_one.indicator (measurableSet_Ioc.prod hC)),
          lintegral_indicator_one (measurableSet_Ioc.prod hC), Measure.prod_prod, nnvolume_Ioc]; rfl
      have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (f := X) (g := Y)
        (measurable_one.indicator (ℱ.le s A hA)) (hm_C.comp hN.measurable) hind_XY
      change ∫⁻ ω, (X * Y) ω ∂P = _
      rw [hprod, show ∫⁻ ω, X ω ∂P = P A from lintegral_indicator_one (ℱ.le s A hA), hEY,
        mul_left_comm, ← mul_assoc]
    · have hle : t' ≤ s := not_lt.mp hst'
      rw [Set.Ioc_eq_empty (not_lt.mpr hle), Set.empty_prod]
      simp_rw [measure_empty, mul_zero, lintegral_zero]
      rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hle)), zero_mul, zero_mul]

end CampbellPrivate

/-- **Predictable Poisson Campbell identity**: for any `ℱ.predictable ⊗ ℬ(E)`-measurable
nonnegative function `F : (ℝ≥0 × Ω) × E → ℝ≥0∞`, integrating `F` against the Poisson random
measure `N` on `(0, T] × E` and taking expectation under `P` equals integrating `F` against
`((timeMeasure T).prod P).prod ν`. -/
theorem lintegral_poisson_predictable_eq {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hN_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
        inferInstance) (ℱ s) P)
    (T : ℝ≥0) {F : (ℝ≥0 × Ω) × E → ℝ≥0∞}
    (hF : Measurable[ℱ.predictable.prod inferInstance] F) :
    ∫⁻ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, F ((p.1, ω), p.2) ∂(N ω) ∂P =
      ∫⁻ q : (ℝ≥0 × Ω) × E, F q ∂(((timeMeasure T).prod P).prod ν) := by
  have := hN.isProbabilityMeasure
  let mℝΩ : MeasurableSpace (ℝ≥0 × Ω) := @MeasurableSpace.prod ℝ≥0 Ω inferInstance mΩ
  let mPred : MeasurableSpace ((ℝ≥0 × Ω) × E) := ℱ.predictable.prod inferInstance
  let mAmb : MeasurableSpace ((ℝ≥0 × Ω) × E) := @MeasurableSpace.prod (ℝ≥0 × Ω) E mℝΩ inferInstance
  have hle : mPred ≤ mAmb := @MeasurableSpace.prod_mono (ℝ≥0 × Ω) E ℱ.predictable mℝΩ
    inferInstance inferInstance ℱ.predictable_le_prod le_rfl
  have hm_one : Measurable[mPred] (fun _ : (ℝ≥0 × Ω) × E ↦ (1 : ℝ≥0∞)) :=
    @measurable_const ℝ≥0∞ ((ℝ≥0 × Ω) × E) _ mPred 1
  have hgω_meas (ω : Ω) : @Measurable (ℝ≥0 × E) ((ℝ≥0 × Ω) × E) inferInstance mAmb
      fun p ↦ ((p.1, ω), p.2) :=
    @Measurable.prodMk (ℝ≥0 × E) inferInstance (ℝ≥0 × Ω) E mℝΩ inferInstance _ _
      (@Measurable.prodMk (ℝ≥0 × E) inferInstance ℝ≥0 Ω inferInstance mΩ _ _
        measurable_fst (@measurable_const _ _ mΩ _ ω)) measurable_snd
  let fμ₁ (U : Set ((ℝ≥0 × Ω) × E)) (_ : MeasurableSet[mPred] U) : ℝ≥0∞ :=
    ∫⁻ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, U.indicator (fun _ ↦ 1) ((p.1, ω), p.2) ∂(N ω) ∂P
  have hfμ₁_empty : fμ₁ ∅ (@MeasurableSet.empty _ mPred) = 0 := by
    simp only [fμ₁, Set.indicator_empty, lintegral_zero]
  have hfμ₁_iUnion (f : ℕ → Set ((ℝ≥0 × Ω) × E)) (hf : ∀ i, MeasurableSet[mPred] (f i))
      (hdisj : Pairwise (Function.onFun Disjoint f)) :
      fμ₁ (⋃ i, f i) (@MeasurableSet.iUnion _ _ mPred _ f hf) = ∑' i, fμ₁ (f i) (hf i) := by
    have hterm (ω : Ω) : (∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ,
          (⋃ i, f i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω)) =
        ∑' i, ∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ,
          (f i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2) ∂(N ω) := by
      have hpre (i : ℕ) : MeasurableSet ((fun p : ℝ≥0 × E ↦ ((p.1, ω), p.2)) ⁻¹' f i) :=
        (hle _ (hf i)).preimage (hgω_meas ω)
      have h_eq (S' : Set ((ℝ≥0 × Ω) × E))
          (hS' : MeasurableSet ((fun p : ℝ≥0 × E ↦ ((p.1, ω), p.2)) ⁻¹' S')) :
          (∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, S'.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, ω), p.2)
            ∂(N ω)) = ((N ω).restrict (Set.Ioc 0 T ×ˢ Set.univ))
              ((fun p : ℝ≥0 × E ↦ ((p.1, ω), p.2)) ⁻¹' S') := by
        rw [← lintegral_indicator_one hS']; rfl
      rw [h_eq _ (Set.preimage_iUnion.symm ▸ MeasurableSet.iUnion hpre), Set.preimage_iUnion]
      simp_rw [fun i ↦ h_eq (f i) (hpre i)]
      exact measure_iUnion (fun i j hij ↦ (hdisj hij).preimage _) hpre
    simp_rw [fμ₁, hterm]
    exact lintegral_tsum fun i ↦ measurable_setLIntegral_poisson_predictable hN T
      (hm_one.indicator (hf i))
  let μ₁ : @Measure ((ℝ≥0 × Ω) × E) mPred :=
    @Measure.ofMeasurable _ mPred fμ₁ hfμ₁_empty hfμ₁_iUnion
  let μ₂ : @Measure ((ℝ≥0 × Ω) × E) mPred := (((timeMeasure T).prod P).prod ν).trim hle
  let 𝒞 : Set (Set ((ℝ≥0 × Ω) × E)) :=
    {U | ∃ u ∈ ℱ.elementarySets, ∃ C : Set E, MeasurableSet C ∧ U = u ×ˢ C}
  have hpi : IsPiSystem 𝒞 := by
    rintro _ ⟨u₁, hu₁, C₁, hC₁, rfl⟩ _ ⟨u₂, hu₂, C₂, hC₂, rfl⟩ ⟨q, hq1, hq2⟩
    exact ⟨u₁ ∩ u₂, ℱ.isPiSystem_elementarySets u₁ hu₁ u₂ hu₂ ⟨q.1, hq1.1, hq2.1⟩,
      C₁ ∩ C₂, hC₁.inter hC₂, Set.prod_inter_prod⟩
  obtain ⟨v, hv_mem, hv_union⟩ := ℱ.isCountablySpanning_elementarySets
  have hgen : mPred = MeasurableSpace.generateFrom 𝒞 := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rw [MeasurableSpace.comap_le_iff_le_map, ℱ.predictable_eq_generateFrom_elementarySets]
      exact MeasurableSpace.generateFrom_le fun u hu ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨u, hu, Set.univ, MeasurableSet.univ, by ext ⟨q, e⟩; simp⟩
    · rw [MeasurableSpace.comap_le_iff_le_map]; intro C hC
      change MeasurableSet[MeasurableSpace.generateFrom 𝒞] (Prod.snd ⁻¹' C)
      rw [show (Prod.snd ⁻¹' C : Set ((ℝ≥0 × Ω) × E)) = ⋃ n : ℕ, (v n ×ˢ C) from by
        ext ⟨q, e⟩; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod]
        exact ⟨fun he ↦ let ⟨n, hn⟩ := Set.mem_iUnion.mp (hv_union.symm ▸ Set.mem_univ q);
          ⟨n, hn, he⟩, fun ⟨_, _, he⟩ ↦ he⟩]
      exact MeasurableSet.iUnion fun n ↦
        MeasurableSpace.measurableSet_generateFrom ⟨v n, hv_mem n, C, hC, rfl⟩
    · rintro _ ⟨u, hu, C, hC, rfl⟩
      exact (ℱ.measurableSet_predictable_of_mem_elementarySets hu).prod hC
  have hμ₁_eq_μ₂ : μ₁ = μ₂ := by
    refine Measure.ext_of_generateFrom_of_iUnion 𝒞 (fun i ↦ v i ×ˢ Set.univ) hgen hpi
      (by rw [← Set.iUnion_prod_const, hv_union, Set.univ_prod_univ])
      (fun i ↦ ⟨v i, hv_mem i, Set.univ, MeasurableSet.univ, rfl⟩) (fun i ↦ ?_) (fun s hs ↦ ?_)
    · have hsm : MeasurableSet[mPred] (v i ×ˢ Set.univ) :=
        (ℱ.measurableSet_predictable_of_mem_elementarySets (hv_mem i)).prod MeasurableSet.univ
      rw [@Measure.ofMeasurable_apply _ mPred fμ₁ hfμ₁_empty hfμ₁_iUnion _ hsm]
      change fμ₁ (v i ×ˢ Set.univ) hsm ≠ ⊤; dsimp only [fμ₁]
      rw [lintegral_poisson_predictable_prod_eq hN hN_indep T
        ⟨v i, hv_mem i, Set.univ, MeasurableSet.univ, rfl⟩]
      exact ((measure_mono (Set.subset_univ _)).trans_lt (by
        rw [← Set.univ_prod_univ, ← Set.univ_prod_univ, Measure.prod_prod, Measure.prod_prod,
          timeMeasure_univ]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top P _))
          (measure_lt_top ν _))).ne
    · obtain ⟨u, hu, C, hC, rfl⟩ := hs
      have hsm : MeasurableSet[mPred] (u ×ˢ C) :=
        (ℱ.measurableSet_predictable_of_mem_elementarySets hu).prod hC
      rw [@Measure.ofMeasurable_apply _ mPred fμ₁ hfμ₁_empty hfμ₁_iUnion _ hsm]
      change fμ₁ (u ×ˢ C) hsm = μ₂ (u ×ˢ C); dsimp only [fμ₁]
      rw [lintegral_poisson_predictable_prod_eq hN hN_indep T ⟨u, hu, C, hC, rfl⟩]
      exact (trim_measurableSet_eq hle hsm).symm
  have hind : ∀ ⦃G : (ℝ≥0 × Ω) × E → ℝ≥0∞⦄, Measurable[mPred] G →
      ∫⁻ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, G ((p.1, ω), p.2) ∂(N ω) ∂P =
        @lintegral _ mPred μ₁ G := by
    refine @Measurable.ennreal_induction ((ℝ≥0 × Ω) × E) mPred
      (fun G ↦ ∫⁻ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, G ((p.1, ω), p.2) ∂(N ω) ∂P =
        @lintegral _ mPred μ₁ G) ?_ ?_ ?_
    · intro c U hU
      have h_in (ω : Ω) : (∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, (U.indicator fun _ ↦ c)
            ((p.1, ω), p.2) ∂(N ω)) = c * ∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ,
              U.indicator (fun _ ↦ 1) ((p.1, ω), p.2) ∂(N ω) := by
        rw [← lintegral_const_mul (f := fun p : ℝ≥0 × E ↦ U.indicator (fun _ ↦ (1 : ℝ≥0∞))
            ((p.1, ω), p.2)) c (((hm_one.indicator hU).mono hle le_rfl).comp (hgω_meas ω))]
        exact setLIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ)
          fun p _ ↦ by by_cases hq : ((p.1, ω), p.2) ∈ U <;> simp [hq]
      simp_rw [h_in]
      rw [lintegral_const_mul'' c (measurable_setLIntegral_poisson_predictable hN T
          (hm_one.indicator hU)),
        show (∫⁻ a, ∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, U.indicator (fun _ ↦ 1) ((p.1, a), p.2)
          ∂(N a) ∂P) = μ₁ U from (@Measure.ofMeasurable_apply _ mPred fμ₁ hfμ₁_empty
            hfμ₁_iUnion U hU).symm,
        show (U.indicator fun _ : (ℝ≥0 × Ω) × E ↦ c) = fun q ↦ c * U.indicator (fun _ ↦ 1) q
          from funext fun q ↦ by by_cases hq : q ∈ U <;> simp [hq],
        @lintegral_const_mul _ mPred μ₁ c _ (hm_one.indicator hU),
        show (fun _ : (ℝ≥0 × Ω) × E ↦ (1 : ℝ≥0∞)) = 1 from rfl,
        @lintegral_indicator_one _ mPred μ₁ _ hU]
    · intro f g _ hf hg ihf ihg
      have h_in (ω : Ω) : (∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, (f + g) ((p.1, ω), p.2) ∂(N ω)) =
          (∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, f ((p.1, ω), p.2) ∂(N ω)) +
          ∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, g ((p.1, ω), p.2) ∂(N ω) :=
        lintegral_add_left ((hf.mono hle le_rfl).comp (hgω_meas ω)) _
      simp_rw [h_in]
      rw [lintegral_add_left' (measurable_setLIntegral_poisson_predictable hN T hf), ihf, ihg,
        ← @lintegral_add_left _ mPred μ₁ f hf g]; rfl
    · intro f hf hmono ih
      have h_in (ω : Ω) : (∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, ⨆ n, f n ((p.1, ω), p.2) ∂(N ω)) =
          ⨆ n, ∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, f n ((p.1, ω), p.2) ∂(N ω) :=
        lintegral_iSup (fun n ↦ ((hf n).mono hle le_rfl).comp (hgω_meas ω))
          fun _ _ hij _ ↦ hmono hij _
      simp_rw [h_in]
      rw [lintegral_iSup' (fun n ↦ measurable_setLIntegral_poisson_predictable hN T (hf n))
          (.of_forall fun ω _ _ hij ↦ setLIntegral_mono'
            (measurableSet_Ioc.prod MeasurableSet.univ) fun p _ ↦ hmono hij _),
        @lintegral_iSup _ mPred μ₁ _ hf hmono]
      exact congrArg iSup (funext ih)
  rw [hind hF, hμ₁_eq_μ₂, lintegral_trim hle hF]

private lemma integrable_integral_poisson_predictable_nonneg {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hN_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    (T : ℝ≥0) {u : (ℝ≥0 × Ω) × E → ℝ} (hu_meas : Measurable[ℱ.predictable.prod inferInstance] u)
    (hu0 : ∀ q, 0 ≤ u q) (hu_int : Integrable u (((timeMeasure T).prod P).prod ν)) :
    (∀ᵐ ω ∂P, IntegrableOn (fun p ↦ u ((p.1, ω), p.2)) (Set.Ioc 0 T ×ˢ Set.univ) (N ω)) ∧
      Integrable (fun ω ↦ ∫ p in Set.Ioc 0 T ×ˢ Set.univ, u ((p.1, ω), p.2) ∂(N ω)) P ∧
      ∫ ω, (∫ p in Set.Ioc 0 T ×ˢ Set.univ, u ((p.1, ω), p.2) ∂(N ω)) ∂P =
        ∫ q : (ℝ≥0 × Ω) × E, u q ∂(((timeMeasure T).prod P).prod ν) := by
  have hu_amb : Measurable u :=
    hu_meas.mono (MeasurableSpace.prod_mono ℱ.predictable_le_prod le_rfl) le_rfl
  let G : Ω → ℝ≥0∞ := fun ω ↦
    ∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, ENNReal.ofReal (u ((p.1, ω), p.2)) ∂(N ω)
  have hG_aem : AEMeasurable G P := measurable_setLIntegral_poisson_predictable hN T
    (F := fun q ↦ ENNReal.ofReal (u q)) (ENNReal.measurable_ofReal.comp hu_meas)
  have hG_eq : ∫⁻ ω, G ω ∂P = ∫⁻ q, ENNReal.ofReal (u q) ∂(((timeMeasure T).prod P).prod ν) :=
    lintegral_poisson_predictable_eq hN hN_indep T (ENNReal.measurable_ofReal.comp hu_meas)
  have heq_norm (q) : ENNReal.ofReal (u q) = ‖u q‖ₑ := by
    rw [← ofReal_norm, Real.norm_of_nonneg (hu0 q)]
  have hG_lt : ∫⁻ ω, G ω ∂P < ∞ := by rw [hG_eq]; simp_rw [heq_norm]; exact hu_int.2
  have hG_ae_lt : ∀ᵐ ω ∂P, G ω < ∞ := ae_lt_top' hG_aem hG_lt.ne
  have hm_sec (ω) : AEStronglyMeasurable (fun p : ℝ≥0 × E ↦ u ((p.1, ω), p.2))
      ((N ω).restrict (Set.Ioc 0 T ×ˢ Set.univ)) :=
    (hu_amb.comp ((measurable_fst.prodMk measurable_const).prodMk
      measurable_snd)).aestronglyMeasurable
  simp_rw [fun ω ↦ integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ hu0 _) (hm_sec ω)]
  refine ⟨hG_ae_lt.mono fun ω hω ↦ ⟨hm_sec ω, ?_⟩,
    integrable_toReal_of_lintegral_ne_top hG_aem hG_lt.ne, ?_⟩
  · change ∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, ‖u ((p.1, ω), p.2)‖ₑ ∂(N ω) < ∞
    simp_rw [← heq_norm]; exact hω
  · rw [integral_toReal hG_aem hG_ae_lt, hG_eq,
      ← integral_eq_lintegral_of_nonneg_ae (.of_forall hu0) hu_amb.aestronglyMeasurable]

/-- **Bochner integrability and expectation identity for predictable Poisson integrals**:
if `F : (ℝ≥0 × Ω) × E → ℝ` is `ℱ.predictable ⊗ ℬ(E)`-measurable and
`((timeMeasure T).prod P).prod ν`-integrable, then `F ((·, ω), ·)` is `P`-a.s. `N ω`-integrable on
`(0, T] × E`, `ω ↦ ∫_{(0,T]×E} F dN(ω)` is `P`-integrable, and its expectation equals
`∫ F d(((timeMeasure T).prod P).prod ν)`. -/
theorem integrable_integral_poisson_predictable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hN_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
        inferInstance) (ℱ s) P)
    (T : ℝ≥0) {F : (ℝ≥0 × Ω) × E → ℝ}
    (hF_meas : Measurable[ℱ.predictable.prod inferInstance] F)
    (hF_int : Integrable F (((timeMeasure T).prod P).prod ν)) :
    (∀ᵐ ω ∂P, IntegrableOn (fun p ↦ F ((p.1, ω), p.2)) (Set.Ioc 0 T ×ˢ Set.univ) (N ω)) ∧
      Integrable (fun ω ↦ ∫ p in Set.Ioc 0 T ×ˢ Set.univ, F ((p.1, ω), p.2) ∂(N ω)) P ∧
      ∫ ω, (∫ p in Set.Ioc 0 T ×ˢ Set.univ, F ((p.1, ω), p.2) ∂(N ω)) ∂P =
        ∫ q : (ℝ≥0 × Ω) × E, F q ∂(((timeMeasure T).prod P).prod ν) := by
  have h1 := integrable_integral_poisson_predictable_nonneg hN hN_indep T
    (hF_meas.max measurable_const) (fun _ ↦ le_max_right _ _) hF_int.pos_part
  have h2 := integrable_integral_poisson_predictable_nonneg hN hN_indep T
    (show Measurable[ℱ.predictable.prod inferInstance] fun q ↦ max (-F q) 0 from
      hF_meas.neg.max measurable_const) (fun _ ↦ le_max_right _ _) hF_int.neg_part
  have hae_val : (fun ω ↦ ∫ p in Set.Ioc 0 T ×ˢ Set.univ, F ((p.1, ω), p.2) ∂(N ω)) =ᵐ[P]
      fun ω ↦ (∫ p in Set.Ioc 0 T ×ˢ Set.univ, max (F ((p.1, ω), p.2)) 0 ∂(N ω)) -
        ∫ p in Set.Ioc 0 T ×ˢ Set.univ, max (-F ((p.1, ω), p.2)) 0 ∂(N ω) := by
    filter_upwards [h1.1, h2.1] with ω hω1 hω2
    rw [← integral_sub hω1 hω2]; congr 1 with p; exact (max_zero_sub_max_neg_zero_eq_self _).symm
  refine ⟨h1.1.mp (h2.1.mono fun ω hω2 hω1 ↦ (show (fun p : ℝ≥0 × E ↦ F ((p.1, ω), p.2)) =
      fun p ↦ max (F ((p.1, ω), p.2)) 0 - max (-F ((p.1, ω), p.2)) 0 from
      funext fun p ↦ (max_zero_sub_max_neg_zero_eq_self _).symm) ▸ hω1.sub hω2),
    (h1.2.1.sub h2.2.1).congr hae_val.symm, ?_⟩
  rw [integral_congr_ae hae_val, integral_sub h1.2.1 h2.2.1, h1.2.2, h2.2.2,
    ← integral_sub hF_int.pos_part hF_int.neg_part]
  congr 1 with q; exact max_zero_sub_max_neg_zero_eq_self _

/-- **Dominated `L¹` convergence for predictable Poisson integrals**: if `F_m → F_lim` a.e.
with respect to `((timeMeasure T).prod P).prod ν` and is dominated by an integrable majorant `G`,
then `E[|∫_{(0, T] × E} F_m dN - ∫_{(0, T] × E} F_lim dN|] → 0`. -/
theorem tendsto_integral_poisson_predictable_in_L1 {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hN_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
        inferInstance) (ℱ s) P)
    (T : ℝ≥0) {F : ℕ → (ℝ≥0 × Ω) × E → ℝ} {F_lim G : (ℝ≥0 × Ω) × E → ℝ}
    (hF_meas : ∀ m, Measurable[ℱ.predictable.prod inferInstance] (F m))
    (hF_lim_meas : Measurable[ℱ.predictable.prod inferInstance] F_lim)
    (hG_int : Integrable G (((timeMeasure T).prod P).prod ν))
    (hF_bound : ∀ m, ∀ᵐ q ∂(((timeMeasure T).prod P).prod ν), ‖F m q‖ ≤ G q)
    (hF_lim : ∀ᵐ q ∂(((timeMeasure T).prod P).prod ν),
      Tendsto (fun m ↦ F m q) atTop (𝓝 (F_lim q))) :
    Tendsto (fun m ↦ ∫ ω, |∫ p in Set.Ioc 0 T ×ˢ Set.univ, F m ((p.1, ω), p.2) ∂(N ω) -
      ∫ p in Set.Ioc 0 T ×ˢ Set.univ, F_lim ((p.1, ω), p.2) ∂(N ω)| ∂P) atTop (𝓝 0) := by
  let μ_prod := ((timeMeasure T).prod P).prod ν
  have hle : (ℱ.predictable.prod (inferInstance : MeasurableSpace E)) ≤
      (inferInstance : MeasurableSpace ((ℝ≥0 × Ω) × E)) :=
    MeasurableSpace.prod_mono ℱ.predictable_le_prod le_rfl
  have hF_int (m : ℕ) : Integrable (F m) μ_prod := hG_int.mono'
    ((hF_meas m).mono hle le_rfl).stronglyMeasurable.aestronglyMeasurable (hF_bound m)
  have hF_lim_bound : ∀ᵐ q ∂μ_prod, ‖F_lim q‖ ≤ G q :=
    (ae_all_iff.mpr hF_bound).mp <| hF_lim.mono fun q hlim hq ↦
      le_of_tendsto (continuous_norm.tendsto _ |>.comp hlim) (.of_forall hq)
  have hF_lim_int : Integrable F_lim μ_prod := hG_int.mono'
    (hF_lim_meas.mono hle le_rfl).stronglyMeasurable.aestronglyMeasurable hF_lim_bound
  have hdiff_m (m : ℕ) :
      Measurable[ℱ.predictable.prod inferInstance] fun q ↦ |F m q - F_lim q| := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using @Measurable.norm ℝ ((ℝ≥0 × Ω) × E) _ _ _
      (ℱ.predictable.prod inferInstance) _ ((hF_meas m).sub hF_lim_meas)
  have hL1_dom : Tendsto (fun m ↦ ∫ q, |F m q - F_lim q| ∂μ_prod) atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ)) (fun q ↦ 2 * G q)
      (fun m ↦ ((hdiff_m m).mono hle le_rfl).stronglyMeasurable.aestronglyMeasurable)
      (hG_int.const_mul 2) (fun m ↦ (hF_bound m).mp <| hF_lim_bound.mono fun q hl hm ↦ by
        rw [Real.norm_eq_abs, abs_abs] at *; linarith [abs_sub (F m q) (F_lim q)])
      (hF_lim.mono fun q hq ↦ by simpa only [sub_self, abs_zero] using
        (hq.sub (tendsto_const_nhds : Tendsto (fun _ ↦ F_lim q) atTop (𝓝 (F_lim q)))).abs)
    rwa [integral_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1_dom
    (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun m ↦ ?_
  have hm_int := integrable_integral_poisson_predictable hN hN_indep T (hF_meas m) (hF_int m)
  have hl_int := integrable_integral_poisson_predictable hN hN_indep T hF_lim_meas hF_lim_int
  have ha_int := integrable_integral_poisson_predictable hN hN_indep T (hdiff_m m)
    ((hF_int m).sub hF_lim_int).abs
  rw [← ha_int.2.2]; refine integral_mono_ae ((hm_int.2.1.sub hl_int.2.1).abs) ha_int.2.1 ?_
  filter_upwards [hm_int.1, hl_int.1] with ω hωm hωl
  rw [← integral_sub hωm hωl]
  exact norm_integral_le_integral_norm
    (fun p : ℝ≥0 × E ↦ F m ((p.1, ω), p.2) - F_lim ((p.1, ω), p.2))

/-- A `ν`-null bad mark set almost surely yields zero Poisson jumps on `(0, T]`. -/
theorem ae_poisson_null_of_null {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}
    [IsFiniteMeasure ν] (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hN_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    (T : ℝ≥0) {Bad : Set E} (hBad_m : MeasurableSet Bad) (hBad0 : ν Bad = 0) :
    ∀ᵐ ω ∂P, N ω (Set.Ioc 0 T ×ˢ Bad) = 0 := by
  let F_bad : (ℝ≥0 × Ω) × E → ℝ≥0∞ := (Set.univ ×ˢ Bad).indicator (fun _ ↦ 1)
  have hF_m : Measurable[ℱ.predictable.prod inferInstance] F_bad :=
    (@measurable_const ℝ≥0∞ ((ℝ≥0 × Ω) × E) _ (ℱ.predictable.prod inferInstance) 1).indicator
      (MeasurableSet.univ.prod hBad_m)
  have h0 : ∫⁻ ω, N ω (Set.Ioc 0 T ×ˢ Bad) ∂P = 0 := by
    simp_rw [show ∀ ω, N ω (Set.Ioc 0 T ×ˢ Bad) =
        ∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, F_bad ((p.1, ω), p.2) ∂(N ω) from fun ω ↦ by
      rw [setLIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ)
        (g := (Set.univ ×ˢ Bad : Set (ℝ≥0 × E)).indicator (fun _ ↦ 1)) fun ⟨t, e⟩ _ ↦ by
          by_cases he : e ∈ Bad <;> simp [F_bad, he],
        setLIntegral_indicator (MeasurableSet.univ.prod hBad_m), setLIntegral_one]
      congr 1; ext ⟨t, e⟩; simp [and_comm]]
    rw [lintegral_poisson_predictable_eq hN hN_indep T hF_m,
      lintegral_indicator (MeasurableSet.univ.prod hBad_m), setLIntegral_one, Measure.prod_prod,
      hBad0, mul_zero]
  exact (lintegral_eq_zero_iff' ((Measure.measurable_coe
    (measurableSet_Ioc.prod hBad_m)).comp hN.measurable).aemeasurable).mp h0

/-- Any `L¹(ν)` mark function is almost surely `N ω`-integrable on `(s, t] × Set.univ`. -/
theorem ae_integrableOn_L_bound_poisson {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × E)}
    {ν : Measure E} [IsFiniteMeasure ν] (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hN_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    {s t : ℝ≥0} {L_bound : E → ℝ} (hL_meas : Measurable L_bound) (hL_int : Integrable L_bound ν) :
    ∀ᵐ ω ∂P, IntegrableOn (fun p : ℝ≥0 × E ↦ L_bound p.2) (Set.Ioc s t ×ˢ Set.univ) (N ω) := by
  have : IsFiniteMeasure (timeMeasure t) := ⟨by rw [timeMeasure_univ]; exact ENNReal.coe_lt_top⟩
  have := hN.isProbabilityMeasure
  filter_upwards [(integrable_integral_poisson_predictable hN hN_indep t
    (hL_meas.comp measurable_snd) (hL_int.comp_snd ((timeMeasure t).prod P))).1] with ω hω
  exact hω.mono_set (Set.prod_mono (Set.Ioc_subset_Ioc_left bot_le) Set.Subset.rfl)

end PredictableCampbell

end Papers.arxiv_2503_16039

end
