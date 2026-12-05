module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Leblanc, "Exponential moments for
   Hawkes processes under minimal assumptions", arXiv:2505.15253 (v1),
   https://arxiv.org/abs/2505.15253v1, DOI: https://doi.org/10.1214/24-ECP625. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15253.InteractingWitnessSpace
public import Papers.arxiv_2505_15253.PredictableIntensity

import PaperLib.Probability.PointProcess.EuclideanPointConfig
import PaperLib.Probability.PointProcess.PoissonConfigMeasure
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Hawkes Compensator Verification for the Interacting Witness (`arXiv:2505.15253v1`)

Verifies that the Mecke-thinned bivariate process `witnessProcess` constructed in
`InteractingWitnessSpace` is a genuine multivariate linear Hawkes process (`IsHawkesProcess`) with
respect to `witnessFiltration`, unit base rates `witnessMu`, and nonzero interaction kernel
`witnessKernel`, and computes its exact type-1 arrival intensity `3` (`> witnessMu 1 = 1`).

## Main declarations

* `isHawkesProcess_witnessProcess`: proof that `(witnessProb, witnessFiltration, witnessProcess)`
  satisfies `IsHawkesProcess` with parameters `witnessMu`, `witnessKernel`.
* `lintegral_witnessProcess_one_Ioc`: exact expected type-1 arrival count `3 * (b - a)` on
  `(a, b]`, confirming strict excitation above the base rate `witnessMu 1 = 1`.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Set TopologicalSpace
open TauCeti.Probability ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2505_15253

section WitnessHawkesProperties

private lemma toMeasure_witnessProcess_one_eq_of_mem {ω₁ : PointConfig ℝ}
    {ω₂ : Measure (ℝ × ℝ≥0)} (hgood : ω₂ ∈ goodSimple) :
    (witnessProcess (ω₁, ω₂) 1).toMeasure = thinMeasure ω₁ ω₂ := by
  obtain ⟨_, hint, hsimp⟩ := isSimpleLocallyFiniteIntegerValued_thinMeasure_of_mem hgood
  rw [witnessProcess_one]
  exact PointConfig.toMeasure_ofMeasure hint hsimp

private lemma predictable_eq_of_window_eq {C : ℝ × WitnessSpace → ℝ≥0∞}
    (hC : Measurable[fullPredictableSigma witnessFiltration, inferInstance] C)
    {t : ℝ} {ω ω' : WitnessSpace}
    (hwin : ∀ s : ℝ, s < t →
      (fun m : Fin 2 ↦ (witnessProcess ω m).window (Set.Iic s)) =
        fun m : Fin 2 ↦ (witnessProcess ω' m).window (Set.Iic s)) :
    C (t, ω) = C (t, ω') := by
  let _ : MeasurableSpace (ℝ × WitnessSpace) := fullPredictableSigma witnessFiltration
  have hset : ∀ S : Set (ℝ × WitnessSpace), MeasurableSet S →
      ∀ (t : ℝ) (ω ω' : WitnessSpace),
        (∀ s : ℝ, s < t →
          (fun m : Fin 2 ↦ (witnessProcess ω m).window (Set.Iic s)) =
            fun m : Fin 2 ↦ (witnessProcess ω' m).window (Set.Iic s)) →
        ((t, ω) ∈ S ↔ (t, ω') ∈ S) := by
    intro S hS
    refine MeasurableSpace.generateFrom_induction
      {S : Set (ℝ × WitnessSpace) | ∃ (s u : ℝ) (_ : s < u) (A : Set WitnessSpace),
        MeasurableSet[witnessFiltration.seq s] A ∧ S = Set.Ioc s u ×ˢ A}
      (fun S _ ↦ ∀ (t : ℝ) (ω ω' : WitnessSpace),
        (∀ s : ℝ, s < t →
          (fun m : Fin 2 ↦ (witnessProcess ω m).window (Set.Iic s)) =
            fun m : Fin 2 ↦ (witnessProcess ω' m).window (Set.Iic s)) →
        ((t, ω) ∈ S ↔ (t, ω') ∈ S))
      ?_ ?_ ?_ ?_ S hS
    · rintro _ ⟨s, u, _, A, hA, rfl⟩ _ t ω ω' hw
      by_cases ht : t ∈ Set.Ioc s u
      · have hvec := hw s ht.1
        have hfil_eq : witnessFiltration.seq s =
            MeasurableSpace.comap
              (fun q : WitnessSpace ↦ fun m : Fin 2 ↦ (witnessProcess q m).window (Set.Iic s))
              inferInstance := by
          rw [witnessFiltration_seq_def]
          change ⨆ m : Fin 2, MeasurableSpace.comap
            (fun q : WitnessSpace ↦ (witnessProcess q m).window (Set.Iic s)) inferInstance =
            MeasurableSpace.comap
              (fun q : WitnessSpace ↦ fun m : Fin 2 ↦ (witnessProcess q m).window (Set.Iic s))
              MeasurableSpace.pi
          rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
          exact iSup_congr fun m ↦ (MeasurableSpace.comap_comp
            (g := fun q : WitnessSpace ↦ fun m' : Fin 2 ↦
              (witnessProcess q m').window (Set.Iic s))
            (f := fun b : Fin 2 → PointConfig ℝ ↦ b m)).symm
        rw [hfil_eq] at hA
        rcases hA with ⟨E, _, rfl⟩
        simp only [Set.mem_prod, ht, true_and, Set.mem_preimage]
        rw [hvec]
      · simp [ht]
    · intro _ _ _ _; rfl
    · intro S _ ih t ω ω' hw
      exact not_congr (ih t ω ω' hw)
    · intro f _ ih t ω ω' hw
      simp only [Set.mem_iUnion]
      exact exists_congr fun i ↦ ih i t ω ω' hw
  refine @Measurable.ennreal_induction (ℝ × WitnessSpace) (fullPredictableSigma witnessFiltration)
    (fun F ↦ ∀ (t : ℝ) (ω ω' : WitnessSpace),
      (∀ s : ℝ, s < t →
        (fun m : Fin 2 ↦ (witnessProcess ω m).window (Set.Iic s)) =
          fun m : Fin 2 ↦ (witnessProcess ω' m).window (Set.Iic s)) →
      F (t, ω) = F (t, ω'))
    ?_ ?_ ?_ C hC t ω ω' hwin
  · intro c S hS t ω ω' hw
    by_cases hm : (t, ω') ∈ S
    · rw [Set.indicator_of_mem ((hset S hS t ω ω' hw).mpr hm), Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem (mt (hset S hS t ω ω' hw).mp hm), Set.indicator_of_notMem hm]
  · intro F₁ F₂ _ _ _ ih₁ ih₂ t ω ω' hw
    simp [ih₁ t ω ω' hw, ih₂ t ω ω' hw]
  · intro Fn _ _ ih t ω ω' hw
    simp [ih _ t ω ω' hw]

private lemma window_witnessProcess_one_insertPt {ω₁ : PointConfig ℝ} {ω₂ : Measure (ℝ × ℝ≥0)}
    (hgood : ω₂ ∈ goodSimple) {s t : ℝ} (hst : s < t) :
    (witnessProcess (ω₁.insertPt t, ω₂) 1).window (Set.Iic s) =
      (witnessProcess (ω₁, ω₂) 1).window (Set.Iic s) := by
  have hthin_eq (u : ℝ) (hu : u ≤ s) :
      thinMeasure (ω₁.insertPt t) ω₂ {u} = thinMeasure ω₁ ω₂ {u} := by
    have hut : u < t := hu.trans_lt hst
    rw [thinMeasure_of_mem hgood.1, thinMeasure_of_mem hgood.1,
      Measure.map_apply measurable_fst (measurableSet_singleton u),
      Measure.map_apply measurable_fst (measurableSet_singleton u),
      Measure.restrict_apply (measurable_fst (measurableSet_singleton u)),
      Measure.restrict_apply (measurable_fst (measurableSet_singleton u))]
    congr 1
    ext ⟨x, z⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, thinRegion_def,
      Set.mem_ofPred_eq]
    refine and_congr_right fun hx ↦ ?_
    rw [hx]
    have hwin : (ω₁.insertPt t).window (Set.Iio u) = ω₁.window (Set.Iio u) := by
      ext y
      simp only [PointConfig.pts_window, PointConfig.pts_insertPt, Set.mem_inter_iff,
        Set.mem_insert_iff, Set.mem_Iio]
      exact ⟨fun ⟨hy, hyu⟩ ↦ ⟨hy.resolve_left (hyu.trans hut).ne, hyu⟩,
        fun ⟨hy, hyu⟩ ↦ ⟨Or.inr hy, hyu⟩⟩
    have hti : thinIntensity (ω₁.insertPt t) u = thinIntensity ω₁ u := by
      rw [thinIntensity_def, thinIntensity_def, hawkesIntensityENN_def, hawkesIntensityENN_def]
      congr 1
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [← (ω₁.insertPt t).toMeasure_window measurableSet_Iio,
        ← ω₁.toMeasure_window measurableSet_Iio, hwin]
    rw [hti]
  have htm_ins := toMeasure_witnessProcess_one_eq_of_mem (ω₁ := ω₁.insertPt t) hgood
  have htm_base := toMeasure_witnessProcess_one_eq_of_mem (ω₁ := ω₁) hgood
  ext u
  rw [PointConfig.pts_window, PointConfig.pts_window, Set.mem_inter_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨hu_pts, hu_le : u ≤ s⟩
    refine ⟨?_, hu_le⟩
    have hpos : 0 < (witnessProcess (ω₁, ω₂) 1).toMeasure {u} := by
      rw [htm_base, ← hthin_eq u hu_le, ← htm_ins, PointConfig.toMeasure_singleton_apply,
        Set.indicator_of_mem hu_pts]
      exact zero_lt_one
    rw [PointConfig.toMeasure_singleton_apply] at hpos
    by_contra hnot
    rw [Set.indicator_of_notMem hnot] at hpos
    exact (lt_irrefl 0) hpos
  · rintro ⟨hu_pts, hu_le : u ≤ s⟩
    refine ⟨?_, hu_le⟩
    have hpos : 0 < (witnessProcess (ω₁.insertPt t, ω₂) 1).toMeasure {u} := by
      rw [htm_ins, hthin_eq u hu_le, ← htm_base, PointConfig.toMeasure_singleton_apply,
        Set.indicator_of_mem hu_pts]
      exact zero_lt_one
    rw [PointConfig.toMeasure_singleton_apply] at hpos
    by_contra hnot
    rw [Set.indicator_of_notMem hnot] at hpos
    exact (lt_irrefl 0) hpos

private lemma predictable_eq_insertPt {C : ℝ × WitnessSpace → ℝ≥0∞}
    (hC : Measurable[fullPredictableSigma witnessFiltration, inferInstance] C)
    {ω₁ : PointConfig ℝ} {ω₂ : Measure (ℝ × ℝ≥0)} (hgood : ω₂ ∈ goodSimple) (t : ℝ) :
    C (t, (ω₁.insertPt t, ω₂)) = C (t, (ω₁, ω₂)) := by
  refine predictable_eq_of_window_eq hC fun s hst ↦ ?_
  funext m
  rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
  · ext y
    simp only [witnessProcess_zero, PointConfig.pts_window, PointConfig.pts_insertPt,
      Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_Iic]
    exact ⟨fun ⟨hy, hys⟩ ↦ ⟨hy.resolve_left (hys.trans_lt hst).ne, hys⟩,
      fun ⟨hy, hys⟩ ↦ ⟨Or.inr hy, hys⟩⟩
  · exact window_witnessProcess_one_insertPt hgood hst

private lemma window_witnessProcess_one_add_dirac {ω₁ : PointConfig ℝ}
    {ω₂ : Measure (ℝ × ℝ≥0)} (hgood : ω₂ ∈ goodSimple) {s t : ℝ} (hst : s < t)
    (hz0 : ω₂ ({t} ×ˢ Set.univ) = 0) (z : ℝ≥0) :
    (witnessProcess (ω₁, ω₂ + Measure.dirac (t, z)) 1).window (Set.Iic s) =
      (witnessProcess (ω₁, ω₂) 1).window (Set.Iic s) := by
  have hgood' : ω₂ + Measure.dirac (t, z) ∈ goodBoxes := by
    intro k n
    simp only [add_apply]
    have hdir_le : Measure.dirac (t, z) (Set.Icc (-(k : ℝ)) k ×ˢ Set.Iic (n : ℝ≥0)) ≤ 1 := by
      rw [Measure.dirac_apply]; exact Set.indicator_le_self _ _ _
    exact ENNReal.add_lt_top.mpr ⟨hgood.1 k n, hdir_le.trans_lt ENNReal.one_lt_top⟩
  have hlf' : IsLocallyFiniteMeasure (thinMeasure ω₁ (ω₂ + Measure.dirac (t, z))) :=
    isLocallyFiniteMeasure_thinMeasure_of_mem hgood'
  have hint' : (thinMeasure ω₁ (ω₂ + Measure.dirac (t, z))).IsIntegerValued := by
    rw [thinMeasure_of_mem hgood']
    exact Measure.IsIntegerValued.map
      (Measure.IsIntegerValued.restrict (hgood.2.1.add (Measure.isIntegerValued_dirac _)))
  have hsimp' : ∀ u : ℝ, thinMeasure ω₁ (ω₂ + Measure.dirac (t, z)) {u} ≤ 1 := by
    intro u
    rw [thinMeasure_of_mem hgood', Measure.map_apply measurable_fst (measurableSet_singleton u),
      Measure.restrict_apply (measurable_fst (measurableSet_singleton u))]
    refine (measure_mono Set.inter_subset_left).trans ?_
    have hpre : (Prod.fst : ℝ × ℝ≥0 → ℝ) ⁻¹' {u} = {u} ×ˢ Set.univ := by ext ⟨x, y⟩; simp
    rw [hpre, add_apply]
    by_cases hut : u = t
    · subst hut
      rw [hz0, zero_add, Measure.dirac_apply]
      exact Set.indicator_le_self _ _ _
    · have hdir : Measure.dirac (t, z) ({u} ×ˢ Set.univ) = 0 := by
        rw [Measure.dirac_apply' _ ((measurableSet_singleton u).prod MeasurableSet.univ)]
        simp [Ne.symm hut]
      rw [hdir, add_zero]
      exact hgood.2.2 u
  have hthin_eq (u : ℝ) (hu : u ≤ s) :
      thinMeasure ω₁ (ω₂ + Measure.dirac (t, z)) {u} = thinMeasure ω₁ ω₂ {u} := by
    rw [thinMeasure_of_mem hgood', thinMeasure_of_mem hgood.1,
      Measure.map_apply measurable_fst (measurableSet_singleton u),
      Measure.map_apply measurable_fst (measurableSet_singleton u),
      Measure.restrict_apply (measurable_fst (measurableSet_singleton u)),
      Measure.restrict_apply (measurable_fst (measurableSet_singleton u)),
      add_apply]
    have hne : u ≠ t := (hu.trans_lt hst).ne
    have hdir : Measure.dirac (t, z) (Prod.fst ⁻¹' {u} ∩ thinRegion ω₁) = 0 := by
      refine measure_mono_null Set.inter_subset_left ?_
      rw [Measure.dirac_apply' _ (measurable_fst (measurableSet_singleton u))]
      simp [Ne.symm hne]
    rw [hdir, add_zero]
  have htm' : (witnessProcess (ω₁, ω₂ + Measure.dirac (t, z)) 1).toMeasure =
      thinMeasure ω₁ (ω₂ + Measure.dirac (t, z)) := by
    rw [witnessProcess_one]; exact PointConfig.toMeasure_ofMeasure hint' hsimp'
  have htm := toMeasure_witnessProcess_one_eq_of_mem (ω₁ := ω₁) hgood
  ext u
  rw [PointConfig.pts_window, PointConfig.pts_window, Set.mem_inter_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨hu_pts, hu_le : u ≤ s⟩
    refine ⟨?_, hu_le⟩
    have hpos : 0 < (witnessProcess (ω₁, ω₂) 1).toMeasure {u} := by
      rw [htm, ← hthin_eq u hu_le, ← htm', PointConfig.toMeasure_singleton_apply,
        Set.indicator_of_mem hu_pts]
      exact zero_lt_one
    rw [PointConfig.toMeasure_singleton_apply] at hpos
    by_contra hnot
    rw [Set.indicator_of_notMem hnot] at hpos
    exact (lt_irrefl 0) hpos
  · rintro ⟨hu_pts, hu_le : u ≤ s⟩
    refine ⟨?_, hu_le⟩
    have hpos : 0 < (witnessProcess (ω₁, ω₂ + Measure.dirac (t, z)) 1).toMeasure {u} := by
      rw [htm', hthin_eq u hu_le, ← htm, PointConfig.toMeasure_singleton_apply,
        Set.indicator_of_mem hu_pts]
      exact zero_lt_one
    rw [PointConfig.toMeasure_singleton_apply] at hpos
    by_contra hnot
    rw [Set.indicator_of_notMem hnot] at hpos
    exact (lt_irrefl 0) hpos

private lemma predictable_eq_add_dirac {C : ℝ × WitnessSpace → ℝ≥0∞}
    (hC : Measurable[fullPredictableSigma witnessFiltration, inferInstance] C)
    {ω₁ : PointConfig ℝ} {ω₂ : Measure (ℝ × ℝ≥0)} (hgood : ω₂ ∈ goodSimple) (t : ℝ)
    (hz0 : ω₂ ({t} ×ˢ Set.univ) = 0) (z : ℝ≥0) :
    C (t, (ω₁, ω₂ + Measure.dirac (t, z))) = C (t, (ω₁, ω₂)) := by
  refine predictable_eq_of_window_eq hC fun s hst ↦ ?_
  funext m
  rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
  · simp only [witnessProcess_zero]
  · exact window_witnessProcess_one_add_dirac hgood hst hz0 z

private lemma ae_pairwise_disjoint_witnessProcess :
    ∀ᵐ ω ∂witnessProb, Pairwise (fun m₁ m₂ : Fin 2 ↦
      Disjoint (witnessProcess ω m₁).pts (witnessProcess ω m₂).pts) := by
  let _ : SigmaFinite TauCeti.nnvolume := sigmaFinite_nnvolume
  let g : PointConfig ℝ × ℝ → ℝ≥0∞ :=
    fun p ↦ {q : ℝ × PointConfig ℝ | q.1 ∈ q.2.pts}.indicator 1 (p.2, p.1)
  have hg : Measurable g :=
    (measurable_one.indicator measurableSet_mem_pts).comp measurable_swap
  let F (k : ℕ) : PointConfig ℝ × PointConfig ℝ → ℝ≥0∞ :=
    fun p ↦ ∑' y : ↑(p.2.pts ∩ Metric.closedBall (0 : ℝ) k), g (p.1, y.1)
  have hFm (k : ℕ) : Measurable (F k) :=
    measurable_tsum_window_prod Metric.isBounded_closedBall measurableSet_closedBall hg
  have hF_ae (k : ℕ) : ∀ᵐ ω ∂witnessProb, F k (witnessProcess ω 1, ω.1) = 0 := by
    have hm_comp : Measurable (fun ω : WitnessSpace ↦ F k (witnessProcess ω 1, ω.1)) :=
      (hFm k).comp ((measurable_witnessProcess 1).prodMk measurable_fst)
    refine (lintegral_eq_zero_iff hm_comp).mp ?_
    rw [witnessProb_def, lintegral_prod _ hm_comp.aemeasurable]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun ω₁ ↦ ?_)
    let _ : Finite ↑(ω₁.pts ∩ Metric.closedBall (0 : ℝ) k) :=
      (ω₁.finite_inter Metric.isBounded_closedBall).to_subtype
    have hgm (y : ↑(ω₁.pts ∩ Metric.closedBall (0 : ℝ) k)) :
        Measurable (fun ω₂ : Measure (ℝ × ℝ≥0) ↦ g (witnessProcess (ω₁, ω₂) 1, y.1)) :=
      hg.comp (((measurable_witnessProcess 1).comp (measurable_const.prodMk measurable_id)).prodMk
        measurable_const)
    dsimp only [F]
    rw [lintegral_tsum fun y ↦ (hgm y).aemeasurable]
    refine tsum_eq_zero_iff.mpr fun y ↦ ?_
    have hle :
        (fun ω₂ : Measure (ℝ × ℝ≥0) ↦ g (witnessProcess (ω₁, ω₂) 1, y.1))
          ≤ᵐ[witnessRef₂.poissonLaw]
        fun ω₂ ↦ ω₂ ({y.1} ×ˢ Set.univ) := by
      filter_upwards [ae_goodSimple_poissonLaw] with ω₂ hgood
      by_cases hy : y.1 ∈ (witnessProcess (ω₁, ω₂) 1).pts
      · have h1 : (1 : ℝ≥0∞) ≤ (witnessProcess (ω₁, ω₂) 1).toMeasure {y.1} := by
          rw [PointConfig.toMeasure_singleton_apply, Set.indicator_of_mem hy, Pi.one_apply]
        rw [toMeasure_witnessProcess_one_eq_of_mem hgood, thinMeasure_of_mem hgood.1,
          Measure.map_apply measurable_fst (measurableSet_singleton y.1),
          Measure.restrict_apply (measurable_fst (measurableSet_singleton y.1))] at h1
        have hsub : Prod.fst ⁻¹' {y.1} ∩ thinRegion ω₁ ⊆ {y.1} ×ˢ Set.univ := by
          rintro ⟨u, z⟩ ⟨hu, _⟩; exact ⟨hu, trivial⟩
        have hg_eq : g (witnessProcess (ω₁, ω₂) 1, y.1) = 1 := by
          dsimp only [g]
          exact Set.indicator_of_mem (show (y.1, witnessProcess (ω₁, ω₂) 1) ∈
            {q : ℝ × PointConfig ℝ | q.1 ∈ q.2.pts} from hy) _
        rw [hg_eq]
        exact h1.trans (measure_mono hsub)
      · have hg_eq : g (witnessProcess (ω₁, ω₂) 1, y.1) = 0 := by
          dsimp only [g]
          exact Set.indicator_of_notMem (show (y.1, witnessProcess (ω₁, ω₂) 1) ∉
            {q : ℝ × PointConfig ℝ | q.1 ∈ q.2.pts} from hy) _
        rw [hg_eq]
        exact zero_le
    have hm_slice : MeasurableSet (({y.1} : Set ℝ) ×ˢ (Set.univ : Set ℝ≥0)) :=
      (measurableSet_singleton y.1).prod MeasurableSet.univ
    have hcamp : ∫⁻ ω₂, ω₂ ({y.1} ×ˢ Set.univ) ∂witnessRef₂.poissonLaw =
        witnessRef₂ ({y.1} ×ˢ Set.univ) := by
      have hlint := (isPoissonRandomMeasure_poissonLaw witnessRef₂).lintegral_lintegral_eq
        (measurable_one.indicator hm_slice)
      simpa only [id_eq, lintegral_indicator_one hm_slice] using hlint
    have hzero : witnessRef₂ ({y.1} ×ˢ Set.univ) = 0 := by
      rw [witnessRef₂_def, Measure.prod_prod, Real.volume_singleton, zero_mul]
    rw [hzero] at hcamp
    exact le_antisymm ((lintegral_mono_ae hle).trans_eq hcamp) zero_le
  filter_upwards [ae_all_iff.mpr hF_ae] with ω hω
  intro m₁ m₂ hne
  have hdisj : Disjoint (witnessProcess ω 0).pts (witnessProcess ω 1).pts := by
    rw [Set.disjoint_left]
    intro x hx₀ hx₁
    obtain ⟨k, hk⟩ := exists_nat_ge |x|
    have hxB : x ∈ Metric.closedBall (0 : ℝ) k := by simpa [Real.dist_eq] using hk
    have hle : g (witnessProcess ω 1, x) ≤ F k (witnessProcess ω 1, ω.1) :=
      le_tsum (fun y : ↑(ω.1.pts ∩ Metric.closedBall (0 : ℝ) k) ↦ g (witnessProcess ω 1, y.1))
        ⟨x, hx₀, hxB⟩
    have hg1 : g (witnessProcess ω 1, x) = 1 := by
      dsimp only [g]
      exact Set.indicator_of_mem (show (x, witnessProcess ω 1) ∈
        {q : ℝ × PointConfig ℝ | q.1 ∈ q.2.pts} from hx₁) _
    rw [hg1, hω k] at hle
    exact one_ne_zero (le_bot_iff.mp hle)
  rcases Fin.exists_fin_two.mp ⟨m₁, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨m₂, rfl⟩ with rfl | rfl
  · exact absurd rfl hne
  · exact hdisj
  · exact hdisj.symm
  · exact absurd rfl hne

private lemma measurable_lintegral_toMeasure_witness {C : ℝ × WitnessSpace → ℝ≥0∞}
    (hC : Measurable C) (m : Fin 2) :
    Measurable fun ω : WitnessSpace ↦ ∫⁻ t, C (t, ω) ∂(witnessProcess ω m).toMeasure := by
  have hwin (a b : ℝ) : Measurable fun ω : WitnessSpace ↦
      ∫⁻ t in Set.Ioc a b, C (t, ω) ∂(witnessProcess ω m).toMeasure := by
    have heq :
        (fun ω : WitnessSpace ↦ ∫⁻ t in Set.Ioc a b, C (t, ω) ∂(witnessProcess ω m).toMeasure) =
        (fun p : WitnessSpace × PointConfig ℝ ↦
          ∑' y : ↑(p.2.pts ∩ Set.Ioc a b), C (y.1, p.1)) ∘ fun ω ↦ (ω, witnessProcess ω m) := by
      ext ω
      simp only [Function.comp_apply]
      have hCw : Measurable (fun t : ℝ ↦ C (t, ω)) :=
        hC.comp (measurable_id.prodMk measurable_const)
      rw [← (witnessProcess ω m).toMeasure_window measurableSet_Ioc,
        ((witnessProcess ω m).window (Set.Ioc a b)).lintegral_toMeasure hCw]
      exact (Equiv.subtypeEquivRight (α := ℝ)
        (p := (· ∈ ((witnessProcess ω m).window (Set.Ioc a b)).pts))
        (q := (· ∈ (witnessProcess ω m).pts ∩ Set.Ioc a b))
        fun _ ↦ by simp).tsum_eq (fun y ↦ C (y.1, ω))
    rw [heq]
    exact (measurable_tsum_window_prod (Metric.isBounded_Ioc a b) measurableSet_Ioc
      (hC.comp measurable_swap)).comp (measurable_id.prodMk (measurable_witnessProcess m))
  have heq_sup (ω : WitnessSpace) :
      (∫⁻ t, C (t, ω) ∂(witnessProcess ω m).toMeasure) =
      ⨆ k : ℕ, ∫⁻ t in Set.Ioc (-(k + 1 : ℝ)) (k + 1 : ℝ), C (t, ω)
        ∂(witnessProcess ω m).toMeasure := by
    have hm_u (k : ℕ) : Measurable (fun t : ℝ ↦
        (Set.Ioc (-(k + 1 : ℝ)) (k + 1 : ℝ)).indicator (fun x ↦ C (x, ω)) t) :=
      (hC.comp (measurable_id.prodMk measurable_const)).indicator measurableSet_Ioc
    have hmono_u : Monotone (fun (k : ℕ) (t : ℝ) ↦
        (Set.Ioc (-(k + 1 : ℝ)) (k + 1 : ℝ)).indicator (fun x ↦ C (x, ω)) t) :=
      fun k₁ k₂ hk t ↦ Set.indicator_le_indicator_of_subset
        (Set.Ioc_subset_Ioc (by linarith [Nat.cast_le (α := ℝ).mpr hk])
          (by linarith [Nat.cast_le (α := ℝ).mpr hk]))
        (fun _ ↦ zero_le) _
    simp_rw [← lintegral_indicator measurableSet_Ioc]
    rw [← lintegral_iSup hm_u hmono_u]
    refine lintegral_congr fun t ↦ le_antisymm ?_
      (iSup_le fun _ ↦ Set.indicator_le_self _ _ _)
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt |t|
    have ht : t ∈ Set.Ioc (-(k₀ + 1 : ℝ)) (k₀ + 1 : ℝ) :=
      ⟨by linarith [neg_lt_of_abs_lt hk₀], by linarith [lt_of_abs_lt hk₀]⟩
    refine le_trans ?_ (le_iSup (fun k : ℕ ↦
      (Set.Ioc (-(k + 1 : ℝ)) (k + 1 : ℝ)).indicator (fun x ↦ C (x, ω)) t) k₀)
    rw [Set.indicator_of_mem ht]
  rw [funext heq_sup]
  exact Measurable.iSup fun k ↦ hwin (-(k + 1 : ℝ)) (k + 1 : ℝ)

private lemma hawkesIntensityENN_witnessProcess_zero (t : ℝ) (ω : WitnessSpace) :
    hawkesIntensityENN witnessMu witnessKernel witnessProcess 0 t ω = 1 := by
  rw [hawkesIntensityENN_def, witnessMu_apply, ENNReal.coe_one, Fin.sum_univ_two,
    witnessKernel_zero_zero, witnessKernel_zero_one]
  simp

private lemma hawkesIntensityENN_witnessProcess_one (t : ℝ) (ω : WitnessSpace) :
    hawkesIntensityENN witnessMu witnessKernel witnessProcess 1 t ω = thinIntensity ω.1 t := by
  rw [thinIntensity_def, hawkesIntensityENN_def, hawkesIntensityENN_def]
  congr 1
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  rcases Fin.exists_fin_two.mp ⟨m', rfl⟩ with rfl | rfl
  · rfl
  · simp [witnessKernel_one_one]

private lemma compensator_witnessProcess (m : Fin 2) {C : ℝ × WitnessSpace → ℝ≥0∞}
    (hC : Measurable[fullPredictableSigma witnessFiltration, inferInstance] C) :
    ∫⁻ ω, ∫⁻ t, C (t, ω) ∂(witnessProcess ω m).toMeasure ∂witnessProb =
      ∫⁻ ω, ∫⁻ t, C (t, ω) * hawkesIntensityENN witnessMu witnessKernel witnessProcess m t ω
        ∂volume ∂witnessProb := by
  let _ : SigmaFinite TauCeti.nnvolume := sigmaFinite_nnvolume
  have hC_prod : Measurable C := hC.mono (fullPredictableSigma_le_prod witnessFiltration) le_rfl
  rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
  · have h_lhs_m : Measurable fun ω : PointConfig ℝ × Measure (ℝ × ℝ≥0) ↦
        ∫⁻ t, C (t, ω) ∂(witnessProcess ω 0).toMeasure :=
      measurable_lintegral_toMeasure_witness hC_prod 0
    have hlhs : ∫⁻ ω, ∫⁻ t, C (t, ω) ∂(witnessProcess ω 0).toMeasure ∂witnessProb =
        ∫⁻ ω₂, ∫⁻ ω₁, ∑' x : ω₁.pts, C (x.1, (ω₁, ω₂))
          ∂poissonConfigMeasure 1 (volume : Measure ℝ) ∂witnessRef₂.poissonLaw := by
      rw [witnessProb_def, lintegral_prod_symm _ h_lhs_m.aemeasurable]
      refine lintegral_congr fun ω₂ ↦ lintegral_congr fun ω₁ ↦ ?_
      rw [witnessProcess_zero]
      exact ω₁.lintegral_toMeasure (hC_prod.comp (measurable_id.prodMk measurable_const))
    have hmecke_0 (ω₂ : Measure (ℝ × ℝ≥0)) :
        (∫⁻ ω₁, ∑' x : ω₁.pts, C (x.1, (ω₁, ω₂)) ∂poissonConfigMeasure 1 (volume : Measure ℝ)) =
          ∫⁻ t, ∫⁻ ω₁, C (t, (ω₁.insertPt t, ω₂))
            ∂poissonConfigMeasure 1 (volume : Measure ℝ) ∂volume := by
      let F : ℝ × PointConfig ℝ → ℝ≥0∞ := fun p ↦ C (p.1, (p.2, ω₂))
      have hF : Measurable F :=
        hC_prod.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
      have hm := lintegral_tsum_poissonConfigMeasure 1 (volume : Measure ℝ) hF
      simpa only [F, ENNReal.coe_one, one_mul] using hm
    have hae_ω₂ :
        (fun ω₂ : Measure (ℝ × ℝ≥0) ↦ ∫⁻ t, ∫⁻ ω₁, C (t, (ω₁.insertPt t, ω₂))
            ∂poissonConfigMeasure 1 (volume : Measure ℝ) ∂volume) =ᵐ[witnessRef₂.poissonLaw]
          fun ω₂ ↦ ∫⁻ t, ∫⁻ ω₁, C (t, (ω₁, ω₂))
            ∂poissonConfigMeasure 1 (volume : Measure ℝ) ∂volume := by
      filter_upwards [ae_goodSimple_poissonLaw] with ω₂ hgood
      refine lintegral_congr fun t ↦ lintegral_congr fun ω₁ ↦ ?_
      rw [predictable_eq_insertPt hC hgood t]
    have hm_rhs_pt : Measurable fun p : WitnessSpace × ℝ ↦ C (p.2, p.1) :=
      hC_prod.comp measurable_swap
    rw [hlhs]
    simp_rw [hmecke_0]
    rw [lintegral_congr_ae hae_ω₂]
    have hrhs_swap : (∫⁻ ω₂, ∫⁻ t, ∫⁻ ω₁, C (t, (ω₁, ω₂))
          ∂poissonConfigMeasure 1 (volume : Measure ℝ) ∂volume ∂witnessRef₂.poissonLaw) =
        ∫⁻ ω, ∫⁻ t, C (t, ω) ∂volume ∂witnessProb := by
      have hswap1 (ω₂ : Measure (ℝ × ℝ≥0)) :
          (∫⁻ t, ∫⁻ ω₁, C (t, (ω₁, ω₂)) ∂poissonConfigMeasure 1 (volume : Measure ℝ) ∂volume) =
            ∫⁻ ω₁, ∫⁻ t, C (t, (ω₁, ω₂)) ∂volume ∂poissonConfigMeasure 1 (volume : Measure ℝ) :=
        lintegral_lintegral_swap (f := fun t (ω₁ : PointConfig ℝ) ↦ C (t, (ω₁, ω₂)))
          (hC_prod.comp
            (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).aemeasurable
      simp_rw [hswap1]
      rw [witnessProb_def, lintegral_prod_symm
        (f := fun ω : PointConfig ℝ × Measure (ℝ × ℝ≥0) ↦ ∫⁻ t, C (t, ω) ∂volume)
        (Measurable.lintegral_prod_right' hm_rhs_pt).aemeasurable]
    rw [hrhs_swap]
    refine lintegral_congr fun ω ↦ lintegral_congr fun t ↦ ?_
    rw [hawkesIntensityENN_witnessProcess_zero, mul_one]
  · have h_lhs_m : Measurable fun ω : PointConfig ℝ × Measure (ℝ × ℝ≥0) ↦
        ∫⁻ t, C (t, ω) ∂(witnessProcess ω 1).toMeasure :=
      measurable_lintegral_toMeasure_witness hC_prod 1
    rw [witnessProb_def, lintegral_prod _ h_lhs_m.aemeasurable]
    have hinner (ω₁ : PointConfig ℝ) :
        (∫⁻ ω₂, ∫⁻ t, C (t, (ω₁, ω₂)) ∂(witnessProcess (ω₁, ω₂) 1).toMeasure
            ∂witnessRef₂.poissonLaw) =
          ∫⁻ ω₂, ∫⁻ t, C (t, (ω₁, ω₂)) * thinIntensity ω₁ t ∂volume
            ∂witnessRef₂.poissonLaw := by
      have hae_lhs :
          (fun ω₂ : Measure (ℝ × ℝ≥0) ↦
              ∫⁻ t, C (t, (ω₁, ω₂)) ∂(witnessProcess (ω₁, ω₂) 1).toMeasure)
            =ᵐ[witnessRef₂.poissonLaw]
            fun ω₂ ↦ ∫⁻ p, (thinRegion ω₁).indicator 1 p * C (p.1, (ω₁, ω₂)) ∂ω₂ := by
        filter_upwards [ae_goodSimple_poissonLaw] with ω₂ hgood
        rw [toMeasure_witnessProcess_one_eq_of_mem hgood, thinMeasure_of_mem hgood.1]
        have hCp : Measurable fun t : ℝ ↦ C (t, (ω₁, ω₂)) :=
          hC_prod.comp (measurable_id.prodMk measurable_const)
        rw [lintegral_map hCp measurable_fst, ← lintegral_indicator (measurableSet_thinRegion ω₁)]
        refine lintegral_congr fun p ↦ ?_
        by_cases hp : p ∈ thinRegion ω₁ <;> simp [hp]
      let g : (ℝ × ℝ≥0) × Measure (ℝ × ℝ≥0) → ℝ≥0∞ :=
        fun q ↦ (thinRegion ω₁).indicator 1 q.1 * C (q.1.1, (ω₁, q.2))
      have hg : Measurable g :=
        ((measurable_one.indicator (measurableSet_thinRegion ω₁)).comp measurable_fst).mul
          (hC_prod.comp ((measurable_fst.comp measurable_fst).prodMk
            (measurable_const.prodMk measurable_snd)))
      have hmecke := (isPoissonRandomMeasure_poissonLaw witnessRef₂).lintegral_mecke hg
      have hae_p (p : ℝ × ℝ≥0) :
          (fun ω₂ : Measure (ℝ × ℝ≥0) ↦ g (p, ω₂ + Measure.dirac p)) =ᵐ[witnessRef₂.poissonLaw]
            fun ω₂ ↦ g (p, ω₂) := by
        have hslice : witnessRef₂ ({p.1} ×ˢ Set.univ) = 0 := by
          rw [witnessRef₂_def, Measure.prod_prod, Real.volume_singleton, zero_mul]
        have hvoid := (isPoissonRandomMeasure_poissonLaw witnessRef₂).voidProb_eq
          ((measurableSet_singleton p.1).prod MeasurableSet.univ)
        rw [hslice, ENNReal.expNeg_zero, ENNReal.coe_one, Measure.voidProb_def] at hvoid
        have hae_zero : ∀ᵐ ω₂ ∂witnessRef₂.poissonLaw, ω₂ ({p.1} ×ˢ Set.univ) = 0 := by
          rw [ae_iff]
          exact (prob_compl_eq_zero_iff (measurableSet_eq_fun
            (Measure.measurable_coe ((measurableSet_singleton p.1).prod MeasurableSet.univ))
            measurable_const)).mpr hvoid
        filter_upwards [ae_goodSimple_poissonLaw, hae_zero] with ω₂ hgood hz0
        dsimp only [g]
        congr 1
        exact predictable_eq_add_dirac hC hgood p.1 hz0 p.2
      have hswap_mecke :
          (∫⁻ p, ∫⁻ ω₂, g (p, ω₂) ∂witnessRef₂.poissonLaw ∂witnessRef₂) =
            ∫⁻ ω₂, ∫⁻ p, g (p, ω₂) ∂witnessRef₂ ∂witnessRef₂.poissonLaw :=
        lintegral_lintegral_swap (f := fun p ω₂ ↦ g (p, ω₂)) hg.aemeasurable
      have hslice_int (ω₂ : Measure (ℝ × ℝ≥0)) :
          (∫⁻ p, g (p, ω₂) ∂witnessRef₂) =
            ∫⁻ t, C (t, (ω₁, ω₂)) * thinIntensity ω₁ t ∂volume := by
        have hg_p : Measurable fun p : ℝ × ℝ≥0 ↦ g (p, ω₂) :=
          hg.comp (measurable_id.prodMk measurable_const)
        rw [witnessRef₂_def, lintegral_prod _ hg_p.aemeasurable]
        refine lintegral_congr fun t ↦ ?_
        have hpt (z : ℝ≥0) : g ((t, z), ω₂) =
            {z' : ℝ≥0 | (z' : ℝ≥0∞) < thinIntensity ω₁ t}.indicator
              (fun _ ↦ C (t, (ω₁, ω₂))) z := by
          dsimp only [g]
          by_cases hz : (z : ℝ≥0∞) < thinIntensity ω₁ t
          · have h1 : (t, z) ∈ thinRegion ω₁ := hz
            have h2 : z ∈ {z' : ℝ≥0 | (z' : ℝ≥0∞) < thinIntensity ω₁ t} := hz
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, one_mul]
          · have h1 : (t, z) ∉ thinRegion ω₁ := hz
            have h2 : z ∉ {z' : ℝ≥0 | (z' : ℝ≥0∞) < thinIntensity ω₁ t} := hz
            rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, zero_mul]
        simp_rw [hpt]
        have hm_set : MeasurableSet {z' : ℝ≥0 | (z' : ℝ≥0∞) < thinIntensity ω₁ t} :=
          measurableSet_lt measurable_coe_nnreal_ennreal measurable_const
        rw [lintegral_indicator_const hm_set, nnvolume_setOf_coe_lt]
      calc
        (∫⁻ ω₂, ∫⁻ t, C (t, (ω₁, ω₂)) ∂(witnessProcess (ω₁, ω₂) 1).toMeasure
            ∂witnessRef₂.poissonLaw) =
          ∫⁻ ω₂, ∫⁻ p, g (p, ω₂) ∂ω₂ ∂witnessRef₂.poissonLaw :=
          lintegral_congr_ae hae_lhs
        _ = ∫⁻ p, ∫⁻ ω₂, g (p, ω₂ + Measure.dirac p) ∂witnessRef₂.poissonLaw ∂witnessRef₂ := by
          simpa only [g, id_eq] using hmecke
        _ = ∫⁻ p, ∫⁻ ω₂, g (p, ω₂) ∂witnessRef₂.poissonLaw ∂witnessRef₂ :=
          lintegral_congr fun p ↦ lintegral_congr_ae (hae_p p)
        _ = ∫⁻ ω₂, ∫⁻ p, g (p, ω₂) ∂witnessRef₂ ∂witnessRef₂.poissonLaw := hswap_mecke
        _ = ∫⁻ ω₂, ∫⁻ t, C (t, (ω₁, ω₂)) * thinIntensity ω₁ t ∂volume
            ∂witnessRef₂.poissonLaw :=
          lintegral_congr hslice_int
    simp_rw [hinner]
    rw [← lintegral_prod
        (f := fun ω : PointConfig ℝ × Measure (ℝ × ℝ≥0) ↦
          ∫⁻ t, C (t, ω) * thinIntensity ω.1 t ∂volume)
        ((Measurable.lintegral_prod_right'
          ((hC_prod.comp measurable_swap).mul
            (measurable_thinIntensity.comp
              ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).aemeasurable),
      ← witnessProb_def]
    refine lintegral_congr fun ω ↦ lintegral_congr fun t ↦ ?_
    rw [hawkesIntensityENN_witnessProcess_one t ω]

private lemma lintegral_witness_thinIntensity_Ioc (a b : ℝ) :
    ∫⁻ ω, ∫⁻ t, (Set.Ioc a b).indicator (fun s ↦ thinIntensity ω.1 s) t ∂volume ∂witnessProb =
      3 * ENNReal.ofReal (b - a) := by
  let _ : SigmaFinite TauCeti.nnvolume := sigmaFinite_nnvolume
  have hm_thin : Measurable fun p : WitnessSpace × ℝ ↦ thinIntensity p.1.1 p.2 :=
    measurable_thinIntensity.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hm_ind : Measurable fun p : WitnessSpace × ℝ ↦
      (Set.Ioc a b).indicator (fun s ↦ thinIntensity p.1.1 s) p.2 := by
    have hset : MeasurableSet (Set.univ ×ˢ Set.Ioc a b : Set (WitnessSpace × ℝ)) :=
      MeasurableSet.univ.prod measurableSet_Ioc
    convert hm_thin.indicator hset using 1
    ext ⟨ω, t⟩
    by_cases ht : t ∈ Set.Ioc a b <;> simp [ht]
  rw [lintegral_lintegral_swap hm_ind.aemeasurable]
  have hsec (t : ℝ) :
      (∫⁻ ω : WitnessSpace,
          (Set.Ioc a b).indicator (fun s ↦ thinIntensity ω.1 s) t ∂witnessProb) =
        (Set.Ioc a b).indicator (fun _ ↦ (3 : ℝ≥0∞)) t := by
    by_cases ht : t ∈ Set.Ioc a b
    · have hpt (ω : WitnessSpace) :
          (Set.Ioc a b).indicator (fun s ↦ thinIntensity ω.1 s) t =
            1 + 2 * ω.1.toMeasure (Set.Ioo (t - 1) t) := by
        rw [Set.indicator_of_mem ht, thinIntensity_eq]
      simp_rw [hpt]
      rw [Set.indicator_of_mem ht]
      have hm_meas : Measurable fun ω : WitnessSpace ↦ ω.1.toMeasure (Set.Ioo (t - 1) t) :=
        ((Measure.measurable_coe measurableSet_Ioo).comp
          PointConfig.measurable_toMeasure).comp measurable_fst
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ hm_meas]
      have hmean : ∫⁻ ω : WitnessSpace, ω.1.toMeasure (Set.Ioo (t - 1) t) ∂witnessProb = 1 := by
        rw [witnessProb_def, lintegral_prod _ hm_meas.aemeasurable]
        simp_rw [lintegral_const, measure_univ, mul_one]
        have hm_mean := (isPoissonRandomMeasure_toMeasure_poissonConfigMeasure
          (z := (1 : ℝ≥0)) (ν := (volume : Measure ℝ))).lintegral_lintegral_eq
          ((measurable_one : Measurable (1 : ℝ → ℝ≥0∞)).indicator
            (measurableSet_Ioo (a := t - 1) (b := t)))
        simp only [lintegral_indicator_one measurableSet_Ioo] at hm_mean
        rw [hm_mean, one_smul, Real.volume_Ioo]
        norm_num
      rw [hmean]
      norm_num
    · have hpt (ω : WitnessSpace) :
          (Set.Ioc a b).indicator (fun s ↦ thinIntensity ω.1 s) t = 0 :=
        Set.indicator_of_notMem ht _
      simp_rw [hpt, lintegral_zero, Set.indicator_of_notMem ht]
  simp_rw [hsec]
  rw [lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc]

/-- `witnessProcess` is a genuine multivariate linear Hawkes process on
`(WitnessSpace, witnessProb)` with filtration `witnessFiltration`, unit base rates `witnessMu`, and
nonzero interaction kernel `witnessKernel`. -/
theorem isHawkesProcess_witnessProcess :
    IsHawkesProcess witnessProb witnessFiltration witnessMu witnessKernel witnessProcess := by
  rw [isHawkesProcess_iff]
  refine ⟨inferInstance, measurable_witnessKernel, measurable_witnessProcess,
    isAdaptedPointProcess_witnessProcess, ae_pairwise_disjoint_witnessProcess, ?_, ?_⟩
  · intro m a b _
    let C : ℝ × WitnessSpace → ℝ≥0∞ := (Set.Ioc a b ×ˢ Set.univ).indicator 1
    have hCm : Measurable[fullPredictableSigma witnessFiltration, inferInstance] C := by
      let _ : MeasurableSpace (ℝ × WitnessSpace) := fullPredictableSigma witnessFiltration
      exact measurable_one.indicator
        (measurableSet_Ioc_prod_fullPredictableSigma a b
          (@MeasurableSet.univ _ (witnessFiltration.seq a)))
    have hcomp := compensator_witnessProcess m hCm
    have hlhs : ∫⁻ ω, (witnessProcess ω m).toMeasure (Set.Ioc a b) ∂witnessProb =
        ∫⁻ ω, ∫⁻ t, C (t, ω) ∂(witnessProcess ω m).toMeasure ∂witnessProb := by
      refine lintegral_congr fun ω ↦ ?_
      rw [← lintegral_indicator_one measurableSet_Ioc]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : t ∈ Set.Ioc a b <;> simp [C, ht]
    rw [hlhs, hcomp]
    have hle : ∀ (ω : WitnessSpace) (t : ℝ),
        C (t, ω) * hawkesIntensityENN witnessMu witnessKernel witnessProcess m t ω ≤
          (Set.Ioc a b).indicator (fun s ↦ thinIntensity ω.1 s) t := by
      intro ω t
      by_cases ht : t ∈ Set.Ioc a b
      · have htC : C (t, ω) = 1 :=
          Set.indicator_of_mem (show (t, ω) ∈ Set.Ioc a b ×ˢ Set.univ from ⟨ht, trivial⟩) _
        rw [htC, one_mul, Set.indicator_of_mem ht]
        rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
        · rw [hawkesIntensityENN_witnessProcess_zero, thinIntensity_eq]
          exact le_self_add
        · rw [hawkesIntensityENN_witnessProcess_one]
      · have htC : C (t, ω) = 0 :=
          Set.indicator_of_notMem (show (t, ω) ∉ Set.Ioc a b ×ˢ Set.univ from fun h ↦ ht h.1) _
        rw [htC, zero_mul, Set.indicator_of_notMem ht]
    have hbound :
        (∫⁻ ω, ∫⁻ t, (Set.Ioc a b).indicator (fun s ↦ thinIntensity ω.1 s) t
          ∂volume ∂witnessProb) < ⊤ := by
      rw [lintegral_witness_thinIntensity_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top
    exact (lintegral_mono fun ω ↦ lintegral_mono fun t ↦ hle ω t).trans_lt hbound
  · exact fun m C hC ↦ compensator_witnessProcess m hC

/-- Exact expected type-1 arrival count on `(a, b]`: `E[N^1((a, b])] = 3 * (b - a)` (strictly
exceeding the base rate `μ 1 = 1` due to nonzero feed-forward excitation from `m = 0`). -/
theorem lintegral_witnessProcess_one_Ioc (a b : ℝ) :
    ∫⁻ ω, (witnessProcess ω 1).toMeasure (Set.Ioc a b) ∂witnessProb =
      3 * ENNReal.ofReal (b - a) := by
  let C : ℝ × WitnessSpace → ℝ≥0∞ := (Set.Ioc a b ×ˢ Set.univ).indicator 1
  have hCm : Measurable[fullPredictableSigma witnessFiltration, inferInstance] C := by
    let _ : MeasurableSpace (ℝ × WitnessSpace) := fullPredictableSigma witnessFiltration
    exact measurable_one.indicator
      (measurableSet_Ioc_prod_fullPredictableSigma a b
        (@MeasurableSet.univ _ (witnessFiltration.seq a)))
  have hlhs : ∫⁻ ω, (witnessProcess ω 1).toMeasure (Set.Ioc a b) ∂witnessProb =
      ∫⁻ ω, ∫⁻ t, C (t, ω) ∂(witnessProcess ω 1).toMeasure ∂witnessProb := by
    refine lintegral_congr fun ω ↦ ?_
    rw [← lintegral_indicator_one measurableSet_Ioc]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Ioc a b <;> simp [C, ht]
  have heq_int :
      (∫⁻ ω, ∫⁻ t, C (t, ω) * hawkesIntensityENN witnessMu witnessKernel witnessProcess 1 t ω
          ∂volume ∂witnessProb) =
        ∫⁻ ω, ∫⁻ t, (Set.Ioc a b).indicator (fun s ↦ thinIntensity ω.1 s) t
          ∂volume ∂witnessProb := by
    refine lintegral_congr fun ω ↦ lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Ioc a b
    · have htC : C (t, ω) = 1 :=
        Set.indicator_of_mem (show (t, ω) ∈ Set.Ioc a b ×ˢ Set.univ from ⟨ht, trivial⟩) _
      rw [htC, one_mul, Set.indicator_of_mem ht, hawkesIntensityENN_witnessProcess_one]
    · have htC : C (t, ω) = 0 :=
        Set.indicator_of_notMem (show (t, ω) ∉ Set.Ioc a b ×ˢ Set.univ from fun h ↦ ht h.1) _
      rw [htC, zero_mul, Set.indicator_of_notMem ht]
  rw [hlhs, compensator_witnessProcess 1 hCm, heq_int, lintegral_witness_thinIntensity_Ioc]

end WitnessHawkesProperties

end Papers.arxiv_2505_15253
