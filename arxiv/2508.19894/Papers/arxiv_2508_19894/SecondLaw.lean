module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatsuaki Tsuruyama, "Kullback-Leibler
   Potential for Non-Ergodic Replication Dynamics:An Information-Theoretic Second Law",
   arXiv:2508.19894 (v2), https://arxiv.org/abs/2508.19894. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2508_19894.BlockMarkov
public import Papers.arxiv_2508_19894.LyapunovPotential

import PaperLib.InformationTheory.Entropy.Shannon
import PaperLib.Probability.MarkovChain.PositiveRecurrence
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.Kernel.ClosedClass.Invariance

/-!
# Equality Characterization and Information-Theoretic Second Law

Formalizes Proposition 1 (`\label{prop:Sn-basic}`), Theorem 3
(`\label{thm:second-law-min-expanded}`),
Remark 1 (`\label{rem:strictness-expanded}`), and the equality/drop characterizations
(`kldPotential_trajectory_succ_eq_iff`, `deltaV_eq_zero_iff`, originating from Remark 1
`\label{rem:equality}` and Corollary 1 `\label{cor:deltaV}` in `arXiv:2508.19894v1`) of
`arXiv:2508.19894v2` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.19894».exists_minimizer_of_kldPotential_ne_top`,
  `Papers.«arxiv-2508.19894».kldPotential_trajectory_succ_eq_iff`,
  `Papers.«arxiv-2508.19894».kldPotential_trajectory_succ_lt_iff`,
  `Papers.«arxiv-2508.19894».deltaV_eq_zero_iff`,
  `Papers.«arxiv-2508.19894».deltaVReal_eq_zero_iff`:
  repaired characterizations of equality in $V(p_{n+1}) \le V(p_n)$ and $\Delta V_n = 0$
  under finite potential $V(p_n) < \infty$.
* `Papers.«arxiv-2508.19894».rem_equality_counterexample`:
  4-state 2-block Markov chain disproving the unconstrained converse when $V(p_0) = \infty$.
* `Papers.«arxiv-2508.19894».stepDivergence`, `Papers.«arxiv-2508.19894».deltaV`,
  `Papers.«arxiv-2508.19894».stepProduction`, `Papers.«arxiv-2508.19894».cumProduction`,
  `Papers.«arxiv-2508.19894».sum_deltaV_eq_sub`,
  `Papers.«arxiv-2508.19894».cumProduction_eq_sum_stepDivergence_add_sub`,
  `Papers.«arxiv-2508.19894».stepProductionReal_nonneg`,
  `Papers.«arxiv-2508.19894».cumProductionReal_nonneg`,
  `Papers.«arxiv-2508.19894».physStepProduction_nonneg`,
  `Papers.«arxiv-2508.19894».physCumProduction_nonneg`,
  `Papers.«arxiv-2508.19894».deltaFreeEnergyInfo_nonneg`,
  `Papers.«arxiv-2508.19894».stepProduction_eq_zero_iff`,
  `Papers.«arxiv-2508.19894».stepProductionReal_pos_iff`:
  Proposition 1 (`\label{prop:Sn-basic}`), Theorem 3 (`\label{thm:second-law-min-expanded}`),
  cumulative telescoping, physical-unit bounds, and Remark 1 (`\label{rem:strictness-expanded}`).

## Source correspondence

* `arXiv:2508.19894v1` (`\label{rem:equality}`, `\label{cor:deltaV}`) and `iopjournal-template.tex`
  (v2), `\label{rem:strictness-expanded}`: repaired equality/drop equivalences under
  $V(p_n) < \infty$ plus counterexample for $V(p_0) = \infty$.
* `iopjournal-template.tex` (v2), "An information-theoretic second law" and Section 3
  (`\label{eq:defs-min-expanded}`, `\label{eq:Sn-def-expanded}`, `\label{prop:Sn-basic}`,
  `\label{eq:sum-Sn-expanded}`, `\label{thm:second-law-min-expanded}`,
  `\label{rem:strictness-expanded}`, `\label{eq:DeltaF-info}`):
  minimal second law, telescoping, physical units, and tightness conditions.
-/

@[expose] public section

namespace Papers.arxiv_2508_19894

open Filter MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped ENNReal NNReal BigOperators Topology

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hit ih =>
    rw [Finset.sum_insert hit, Finset.sum_insert hit, add_apply, ih]

section ClosedClassMinimizersAndEquality

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma finset_sum_eq_of_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ≥0∞}
    (hle : ∀ i ∈ s, f i ≤ g i) (heq : ∑ i ∈ s, f i = ∑ i ∈ s, g i)
    (hne : ∑ i ∈ s, g i ≠ ⊤) : ∀ i ∈ s, f i = g i := by
  classical
  intro i hi
  refine le_antisymm (hle i hi) ?_
  by_contra! hlt
  have hrest_le : ∑ j ∈ s.erase i, f j ≤ ∑ j ∈ s.erase i, g j :=
    Finset.sum_le_sum fun j hj ↦ hle j (Finset.mem_of_mem_erase hj)
  have hg_sum : g i + ∑ j ∈ s.erase i, g j = ∑ j ∈ s, g j := Finset.add_sum_erase s g hi
  have hf_sum : f i + ∑ j ∈ s.erase i, f j = ∑ j ∈ s, f j := Finset.add_sum_erase s f hi
  have hrest_ne : ∑ j ∈ s.erase i, f j ≠ ⊤ := by
    refine ne_top_of_le_ne_top hne (hrest_le.trans ?_)
    rw [← hg_sum]; exact le_add_self
  have hstrict : f i + ∑ j ∈ s.erase i, f j < g i + ∑ j ∈ s.erase i, g j :=
    ENNReal.add_lt_add_of_lt_of_le hrest_ne hlt hrest_le
  rw [hf_sum, hg_sum, heq] at hstrict
  exact lt_irrefl _ hstrict

private lemma invariant_apply_singleton_eq_zero_of_not_closed [Finite S] (κ : Kernel S S)
    [IsMarkovKernel κ] {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) {x : S}
    (hx : ¬ κ.IsClosedSet (κ.communicatingClass x)) : π {x} = 0 := by
  classical
  let : Fintype S := Fintype.ofFinite S
  obtain ⟨y, hxy, hy_closed⟩ := κ.exists_reaches_isClosedSet_communicatingClass x
  let C : Set S := κ.communicatingClass y
  have hx_not : x ∉ C := by
    intro hxC
    apply hx
    have hcomm : κ.communicatingClass x = C := by
      rw [Kernel.mem_communicatingClass_iff] at hxC
      dsimp only [C]; ext z; simp only [Kernel.mem_communicatingClass_iff]
      exact ⟨fun hxz ↦ hxC.trans hxz, fun hyz ↦ hxC.symm.trans hyz⟩
    rwa [hcomm]
  obtain ⟨n, hn⟩ := (Kernel.reaches_def x y).mp hxy
  have hnC : (κ ^ n) x C ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le hn (measure_mono (Set.singleton_subset_iff.mpr ?_)))
    rw [Kernel.mem_communicatingClass_iff]
    exact Kernel.Communicates.refl y
  have hpowC : ∀ z ∈ C, (κ ^ n) z C = 1 := fun z hz ↦
    (prob_compl_eq_zero_iff (κ.measurableSet_communicatingClass y)).mp
      (Kernel.pow_apply_compl_eq_zero κ (κ.measurableSet_communicatingClass y) hy_closed n hz)
  have hinv_n : π C = ((κ ^ n) ∘ₘ π) C := congrArg (fun ν : Measure S ↦ ν C) (hπ.pow_comp n).symm
  rw [Measure.bind_apply (κ.measurableSet_communicatingClass y) (κ ^ n).aemeasurable,
    lintegral_fintype] at hinv_n
  have hsum_split : (∑ z : S, (κ ^ n) z C * π {z}) =
      (∑ z ∈ Finset.univ.filter (fun z : S ↦ z ∈ C), (κ ^ n) z C * π {z}) +
      ((κ ^ n) x C * π {x} +
        ∑ z ∈ (Finset.univ.filter (fun z : S ↦ z ∈ C))ᶜ \ {x}, (κ ^ n) z C * π {z}) := by
    rw [← Finset.sum_add_sum_compl (Finset.univ.filter (fun z : S ↦ z ∈ C))]
    congr 1
    have hx_compl : x ∈ (Finset.univ.filter (fun z : S ↦ z ∈ C))ᶜ := by simp [hx_not]
    rw [← Finset.add_sum_erase _ _ hx_compl, Finset.erase_eq]
  have hC_sum : (∑ z ∈ Finset.univ.filter (fun z : S ↦ z ∈ C), (κ ^ n) z C * π {z}) = π C := by
    have h1 : ∀ z ∈ Finset.univ.filter (fun z : S ↦ z ∈ C), (κ ^ n) z C * π {z} = π {z} := by
      intro z hz
      rw [hpowC z (Finset.mem_filter.mp hz).2, one_mul]
    rw [Finset.sum_congr rfl h1, sum_measure_singleton]
    congr 1
    ext z; simp
  rw [hsum_split, hC_sum] at hinv_n
  have hinv_n' : π C + ((κ ^ n) x C * π {x} +
      ∑ z ∈ (Finset.univ.filter (fun z : S ↦ z ∈ C))ᶜ \ {x}, (κ ^ n) z C * π {z}) = π C + 0 := by
    rw [add_zero]; exact hinv_n.symm
  have hadd0 : (κ ^ n) x C * π {x} +
      ∑ z ∈ (Finset.univ.filter (fun z : S ↦ z ∈ C))ᶜ \ {x}, (κ ^ n) z C * π {z} = 0 :=
    (ENNReal.add_right_inj (measure_ne_top π C)).mp hinv_n'
  exact (mul_eq_zero.mp (add_eq_zero.mp hadd0).1).resolve_left hnC

omit [MeasurableSingletonClass S] in
private lemma klDiv_comap_subtype_eq {s : Set S} (hs : MeasurableSet s)
    (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ sᶜ = 0) (hν : ν sᶜ = 0) :
    klDiv (μ.comap (Subtype.val : s → S)) (ν.comap (Subtype.val : s → S)) = klDiv μ ν := by
  classical
  have hmap_μ : (μ.comap (Subtype.val : s → S)).map Subtype.val = μ := by
    rw [map_comap_subtype_coe hs, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)]
  have hmap_ν : (ν.comap (Subtype.val : s → S)).map Subtype.val = ν := by
    rw [map_comap_subtype_coe hs, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν)]
  have : IsFiniteMeasure (μ.comap (Subtype.val : s → S)) := inferInstance
  have : IsFiniteMeasure (ν.comap (Subtype.val : s → S)) := inferInstance
  refine le_antisymm ?_ ?_
  · rcases s.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · have hμ0 : μ = 0 := by simpa using hμ
      have hν0 : ν = 0 := by simpa using hν
      simp [hμ0, hν0]
    · let g : S → s := fun x ↦ if hx : x ∈ s then ⟨x, hx⟩ else ⟨y₀, hy₀⟩
      have hg_meas : Measurable g := by
        refine Measurable.subtype_mk ?_
        have heq : (fun x ↦ (g x).1) = s.piecewise id (fun _ ↦ y₀) := by
          ext x; by_cases hx : x ∈ s <;> simp [g, Set.piecewise, hx]
        exact heq ▸ Measurable.piecewise hs measurable_id measurable_const
      have hcomp_map : ∀ (ρ : Measure S), ρ sᶜ = 0 →
          ρ.map g = ρ.comap (Subtype.val : s → S) := by
        intro ρ hρ
        ext A hA
        rw [Measure.map_apply hg_meas hA,
          (MeasurableEmbedding.subtype_coe hs).comap_apply]
        have hdiff : ((g ⁻¹' A) \ (Subtype.val '' A)) ⊆ sᶜ := by
          rintro x ⟨hxA, hxnot⟩ hxs
          apply hxnot
          refine ⟨⟨x, hxs⟩, ?_, rfl⟩
          simpa [g, dite_eq_left hxs] using hxA
        have hsub : Subtype.val '' A ⊆ g ⁻¹' A := by
          rintro _ ⟨z, hz, rfl⟩
          simpa [g, dite_eq_left z.2] using hz
        rw [← measure_sdiff_add_inter (g ⁻¹' A) (hs.subtype_image hA),
          Set.inter_eq_right.mpr hsub, measure_mono_null hdiff hρ, zero_add]
      have h := klDiv_map_le μ ν hg_meas
      rwa [hcomp_map μ hμ, hcomp_map ν hν] at h
  · have h := klDiv_map_le (μ.comap (Subtype.val : s → S)) (ν.comap (Subtype.val : s → S))
      measurable_subtype_coe
    rwa [hmap_μ, hmap_ν] at h

private theorem exists_singleBlock_minimizer [Finite S] (κ : Kernel S S) [IsMarkovKernel κ]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (hfin : ∃ π₀ : Measure S, IsProbabilityMeasure π₀ ∧ κ.Invariant π₀ ∧ klDiv μ π₀ ≠ ⊤) :
    ∃ πstar : Measure S, IsProbabilityMeasure πstar ∧ κ.Invariant πstar ∧
      (∀ π : Measure S, IsProbabilityMeasure π → κ.Invariant π → klDiv μ πstar ≤ klDiv μ π) ∧
      (∀ π : Measure S, IsProbabilityMeasure π → κ.Invariant π →
        klDiv μ π ≤ klDiv μ πstar → π = πstar) ∧
      (∀ π : Measure S, IsProbabilityMeasure π → κ.Invariant π →
        klDiv (κ ∘ₘ μ) πstar ≤ klDiv (κ ∘ₘ μ) π) := by
  classical
  have : Countable S := Finite.to_countable
  obtain ⟨π₀, hπ₀_prob, hπ₀_inv, hπ₀_fin⟩ := hfin
  let R : Set S := {x : S | κ.IsClosedSet (κ.communicatingClass x)}
  have hR_meas : MeasurableSet R := (Set.to_countable R).measurableSet
  have hR_closed : κ.IsClosedSet R := by
    rw [Kernel.isClosedSet_def]
    intro x hx
    have hsub : κ.communicatingClass x ⊆ R := fun z hz ↦ by
      have hcomm : κ.communicatingClass z = κ.communicatingClass x := by
        rw [Kernel.mem_communicatingClass_iff] at hz
        ext w; simp only [Kernel.mem_communicatingClass_iff]
        exact ⟨fun hzw ↦ hz.trans hzw, fun hxw ↦ hz.symm.trans hxw⟩
      change κ.IsClosedSet (κ.communicatingClass z)
      rwa [hcomm]
    have hx_closed : κ.IsClosedSet (κ.communicatingClass x) := hx
    exact measure_mono_null (Set.compl_subset_compl.mpr hsub)
      ((Kernel.isClosedSet_def κ (κ.communicatingClass x)).mp hx_closed x
        ((Kernel.mem_communicatingClass_iff x x).mpr (Kernel.Communicates.refl x)))
  have hinv_null : ∀ (π : Measure S), IsFiniteMeasure π → κ.Invariant π → π Rᶜ = 0 := by
    intro π _ hπ_inv
    rw [measure_null_iff_singleton (Set.to_countable Rᶜ)]
    intro x hx
    exact invariant_apply_singleton_eq_zero_of_not_closed κ hπ_inv hx
  have hπ₀_null : π₀ Rᶜ = 0 := hinv_null π₀ inferInstance hπ₀_inv
  have hμ_null : μ Rᶜ = 0 := (klDiv_ne_top_iff.mp hπ₀_fin).1 hπ₀_null
  have hκμ_null : (κ ∘ₘ μ) Rᶜ = 0 := by
    rw [Measure.bind_apply hR_meas.compl κ.aemeasurable]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hμ_null
    intro hxR
    exact hx ((Kernel.isClosedSet_def κ R).mp hR_closed x hxR)
  have hR_ne : Nonempty R := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hRuniv : Rᶜ = Set.univ := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_univ, iff_true]
      exact fun hxR ↦ h.false ⟨x, hxR⟩
    rw [hRuniv, measure_univ] at hμ_null
    exact one_ne_zero hμ_null
  let κR : Kernel R R := κ.subtype hR_meas
  have : IsMarkovKernel κR := (Kernel.isMarkovKernel_subtype_iff_isClosedSet hR_meas).mpr hR_closed
  let J' : Type _ := {C : Set S // ∃ x ∈ R, C = κ.communicatingClass x}
  have : Finite J' := Subtype.finite
  let : Fintype J' := Fintype.ofFinite J'
  let blockR : R → J' := fun x ↦ ⟨κ.communicatingClass x.1, x.1, x.2, rfl⟩
  have hsurjR : Function.Surjective blockR := by
    rintro ⟨C, x, hxR, rfl⟩
    exact ⟨⟨x, hxR⟩, rfl⟩
  have hblockR_inv : IsBlockInvariant blockR κR := by
    intro C x hxC
    obtain ⟨y, hyR, hyC⟩ := C.2
    have hclosedC : κ.IsClosedSet C.1 := by rw [hyC]; exact hyR
    have hcomm : κ.communicatingClass x.1 = C.1 := Subtype.ext_iff.mp hxC
    rw [← prob_compl_eq_zero_iff (measurableSet_blockSet blockR C)]
    have hcompl_sub : Subtype.val '' (blockSet blockR C)ᶜ ⊆ C.1ᶜ := by
      rintro _ ⟨w, hw, rfl⟩ hwC
      apply hw
      apply Subtype.ext
      have hwC' : κ.Communicates x.1 w.1 := by
        rw [← Kernel.mem_communicatingClass_iff, hcomm]
        exact hwC
      rw [← hcomm]
      change κ.communicatingClass w.1 = κ.communicatingClass x.1
      ext u; simp only [Kernel.mem_communicatingClass_iff]
      exact ⟨fun hwu ↦ hwC'.trans hwu, fun hxu ↦ hwC'.symm.trans hxu⟩
    have hx_in_C : x.1 ∈ C.1 := by
      rw [← hcomm, Kernel.mem_communicatingClass_iff]; exact Kernel.Communicates.refl x.1
    rw [Kernel.subtype_apply']
    exact measure_mono_null hcompl_sub
      ((Kernel.isClosedSet_def κ C.1).mp hclosedC x.1 hx_in_C)
  have hIrrR : ∀ C : J', (blockKernel blockR κR C).IsIrreducible Measure.count := by
    intro C
    rw [Kernel.isIrreducible_count_iff_forall_reaches]
    rintro ⟨⟨x, hxR⟩, hxC⟩ ⟨⟨y, hyR⟩, hyC⟩
    have hx_eq : κ.communicatingClass x = C.1 := Subtype.ext_iff.mp hxC
    have hy_eq : κ.communicatingClass y = C.1 := Subtype.ext_iff.mp hyC
    have hy_in : y ∈ κ.communicatingClass x := by
      rw [hx_eq, ← hy_eq, Kernel.mem_communicatingClass_iff]
      exact Kernel.Communicates.refl y
    have hcomm : κ.Communicates x y := (Kernel.mem_communicatingClass_iff x y).mp hy_in
    have hκR_comm : κR.Communicates ⟨x, hxR⟩ ⟨y, hyR⟩ :=
      (Kernel.communicates_subtype_iff hR_meas hR_closed ⟨x, hxR⟩ ⟨y, hyR⟩).mpr hcomm
    have hclosed_C_R : κR.IsClosedSet (blockSet blockR C) :=
      (isBlockInvariant_iff_forall_isClosedSet blockR κR).mp hblockR_inv C
    exact (Kernel.reaches_subtype_iff (measurableSet_blockSet blockR C) hclosed_C_R
      ⟨⟨x, hxR⟩, hxC⟩ ⟨⟨y, hyR⟩, hyC⟩).mpr ((Kernel.communicates_def _ _).mp hκR_comm).1
  let νR : ∀ C : J', Measure (BlockState blockR C) := fun C ↦
    @uniqueBlockInvariant R J' _ _ _ blockR κR _ hblockR_inv C
      ⟨⟨(hsurjR C).choose, (hsurjR C).choose_spec⟩⟩ (hIrrR C)
  have hνR_mem : ∀ C : J', νR C ∈ blockInvariantSet blockR κR C := fun C ↦ by
    have : Nonempty (BlockState blockR C) := ⟨⟨(hsurjR C).choose, (hsurjR C).choose_spec⟩⟩
    have := hIrrR C
    exact uniqueBlockInvariant_mem blockR κR hblockR_inv C
  have : ∀ C : J', IsProbabilityMeasure (νR C) := fun C ↦ (hνR_mem C).1
  let μR : Measure R := μ.comap Subtype.val
  have hae_μ : ∀ᵐ x ∂μ, x ∈ Set.range (Subtype.val : R → S) := by
    simpa only [Subtype.range_coe] using (ae_iff.mpr hμ_null : ∀ᵐ x ∂μ, x ∈ R)
  have : IsProbabilityMeasure μR :=
    (MeasurableEmbedding.subtype_coe hR_meas).isProbabilityMeasure_comap hae_μ
  let πstarR : Measure R := ∑ C : J', blockMass blockR μR C • (νR C).map Subtype.val
  have hπstarR_mem : πstarR ∈ reachableSteadySet blockR κR μR := ⟨νR, hνR_mem, rfl⟩
  have : IsProbabilityMeasure πstarR :=
    isProbabilityMeasure_of_mem_reachableSteadySet hπstarR_mem
  have hπstarR_inv : κR.Invariant πstarR :=
    invariant_of_mem_reachableSteadySet hblockR_inv hπstarR_mem
  let πstar : Measure S := πstarR.map Subtype.val
  have : IsProbabilityMeasure πstar := inferInstance
  have hπstar_inv : κ.Invariant πstar :=
    (Kernel.invariant_subtype_iff κ hR_meas hR_closed πstarR).mp hπstarR_inv
  have hπstar_null : πstar Rᶜ = 0 := by
    rw [Measure.map_apply measurable_subtype_coe hR_meas.compl]; simp
  have hπstar_comap : πstar.comap Subtype.val = πstarR :=
    (MeasurableEmbedding.subtype_coe hR_meas).comap_map πstarR
  have hκμ_comap : (κ ∘ₘ μ).comap Subtype.val = κR ∘ₘ μR := by
    have hmap := Kernel.map_comp_subtype κ hR_meas hR_closed μR
    rw [map_comap_subtype_coe hR_meas, Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr hμ_null)] at hmap
    rw [← hmap]
    exact (MeasurableEmbedding.subtype_coe hR_meas).comap_map (κ.subtype hR_meas ∘ₘ μR)
  have hmin_decomp : ∀ (ρ : Measure S), IsProbabilityMeasure ρ → ρ Rᶜ = 0 →
      (∀ C : J', blockMass blockR (ρ.comap Subtype.val) C = blockMass blockR μR C) →
      ∀ π : Measure S, IsProbabilityMeasure π → κ.Invariant π →
        klDiv ρ πstar ≤ klDiv ρ π ∧
          (klDiv ρ π ≤ klDiv ρ πstar → klDiv ρ πstar ≠ ⊤ → π = πstar) := by
    intro ρ hρ_prob hρ_null hwρ π hπ_prob hπ_inv
    have hπ_null : π Rᶜ = 0 := hinv_null π inferInstance hπ_inv
    have hae_ρ : ∀ᵐ x ∂ρ, x ∈ Set.range (Subtype.val : R → S) := by
      simpa only [Subtype.range_coe] using (ae_iff.mpr hρ_null : ∀ᵐ x ∂ρ, x ∈ R)
    have hae_π : ∀ᵐ x ∂π, x ∈ Set.range (Subtype.val : R → S) := by
      simpa only [Subtype.range_coe] using (ae_iff.mpr hπ_null : ∀ᵐ x ∂π, x ∈ R)
    let ρR := ρ.comap (Subtype.val : R → S)
    let πR := π.comap (Subtype.val : R → S)
    have : IsProbabilityMeasure ρR :=
      (MeasurableEmbedding.subtype_coe hR_meas).isProbabilityMeasure_comap hae_ρ
    have : IsProbabilityMeasure πR :=
      (MeasurableEmbedding.subtype_coe hR_meas).isProbabilityMeasure_comap hae_π
    have hπR_inv : κR.Invariant πR :=
      (Kernel.invariant_comap_subtype_iff κ hR_meas hR_closed π hπ_null).mpr hπ_inv
    have hπR_eq : πR = ∑ C : J', blockMass blockR πR C • (νR C).map Subtype.val := by
      conv_lhs => rw [← sum_smul_condMeasure blockR πR]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      by_cases hC : blockMass blockR πR C = 0
      · rw [hC, zero_smul, zero_smul]
      · have hinvC : condBlockMeasure blockR πR C ∈ blockInvariantSet blockR κR C := by
          refine ⟨isProbabilityMeasure_condBlockMeasure blockR πR hC, ?_⟩
          have heq := condBlockMeasure_comp_eq blockR hblockR_inv πR hC
          rw [hπR_inv.def] at heq
          exact heq.symm
        have : Nonempty (BlockState blockR C) := ⟨⟨(hsurjR C).choose, (hsurjR C).choose_spec⟩⟩
        have := hIrrR C
        rw [condMeasure_def, eq_uniqueBlockInvariant blockR κR hblockR_inv C hinvC]
    rw [← klDiv_comap_subtype_eq hR_meas ρ πstar hρ_null hπstar_null,
      ← klDiv_comap_subtype_eq hR_meas ρ π hρ_null hπ_null, hπstar_comap]
    change klDiv ρR πstarR ≤ klDiv ρR πR ∧
      (klDiv ρR πR ≤ klDiv ρR πstarR → klDiv ρR πstarR ≠ ⊤ → π = πstar)
    rw [klDiv_eq_sum_of_mem_reachableSteadySet blockR hwρ νR]
    let S₀ := ∑ C : J', blockMass blockR μR C * klDiv (condBlockMeasure blockR ρR C) (νR C)
    by_cases hw_supp : ∀ C : J', (blockMass blockR πR C).toNNReal = 0 →
        blockMass blockR ρR C = 0
    · let w : J' → ℝ≥0 := fun C ↦ (blockMass blockR πR C).toNNReal
      have hw_coe : ∀ C : J', (w C : ℝ≥0∞) = blockMass blockR πR C := fun C ↦
        ENNReal.coe_toNNReal (blockMass_ne_top blockR πR C)
      have hw_sum : ∑ C : J', w C = 1 := by
        apply ENNReal.coe_injective
        rw [ENNReal.ofNNReal_finsetSum, ENNReal.coe_one]
        simp_rw [hw_coe, sum_blockMass_eq_one]
      let Rpos : Set R := {x : R | blockMass blockR πR (blockR x) ≠ 0}
      have hRpos_meas : MeasurableSet Rpos := (Set.to_countable Rpos).measurableSet
      have hπR_null : πR Rposᶜ = 0 := by
        rw [measure_null_iff_singleton (Set.to_countable Rposᶜ)]
        intro x hx
        exact measure_mono_null (Set.singleton_subset_iff.mpr rfl) (not_not.mp hx)
      have hρR_null : ρR Rposᶜ = 0 := by
        rw [measure_null_iff_singleton (Set.to_countable Rposᶜ)]
        intro x hx
        have h0 : (blockMass blockR πR (blockR x)).toNNReal = 0 := by
          rw [not_not.mp hx, ENNReal.toNNReal_zero]
        exact measure_mono_null (Set.singleton_subset_iff.mpr rfl) (hw_supp (blockR x) h0)
      let Jpos : Type _ := {C : J' // blockMass blockR πR C ≠ 0}
      let blockPos : Rpos → Jpos := fun x ↦ ⟨blockR x.1, x.2⟩
      let ρPos : Measure Rpos := ρR.comap Subtype.val
      let πPos : Measure Rpos := πR.comap Subtype.val
      have : IsProbabilityMeasure ρPos :=
        (MeasurableEmbedding.subtype_coe hRpos_meas).isProbabilityMeasure_comap
          (by simpa only [Subtype.range_coe] using (ae_iff.mpr hρR_null : ∀ᵐ x ∂ρR, x ∈ Rpos))
      have : IsProbabilityMeasure πPos :=
        (MeasurableEmbedding.subtype_coe hRpos_meas).isProbabilityMeasure_comap
          (by simpa only [Subtype.range_coe] using (ae_iff.mpr hπR_null : ∀ᵐ x ∂πR, x ∈ Rpos))
      have hmass_ρPos :
          ∀ Cpos : Jpos, blockMass blockPos ρPos Cpos = blockMass blockR ρR Cpos.1 := by
        intro Cpos
        rw [blockMass_apply,
          (MeasurableEmbedding.subtype_coe hRpos_meas).comap_apply, blockMass_apply]
        congr 1; ext z
        simp only [Set.mem_image, mem_blockSet_iff]
        refine ⟨?_, fun hz ↦ ⟨⟨z,
          (by change blockMass blockR πR (blockR z) ≠ 0; rw [hz]; exact Cpos.2)⟩,
          Subtype.ext hz, rfl⟩⟩
        · rintro ⟨x, hx, rfl⟩; exact congrArg Subtype.val hx
      let eC : ∀ Cpos : Jpos, BlockState blockPos Cpos ≃ BlockState blockR Cpos.1 := fun Cpos ↦
        { toFun := fun x ↦ ⟨x.1.1, congrArg Subtype.val x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, by
            change blockMass blockR πR (blockR x.1) ≠ 0; rw [x.2]; exact Cpos.2⟩, Subtype.ext x.2⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl }
      let νPos : ∀ Cpos : Jpos, Measure (BlockState blockPos Cpos) := fun Cpos ↦
        (νR Cpos.1).map (eC Cpos).symm
      have : ∀ Cpos : Jpos, IsProbabilityMeasure (νPos Cpos) := fun Cpos ↦
        ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
              Set.preimage_univ, measure_univ]⟩
      let wPos : Jpos → ℝ≥0 := fun Cpos ↦ w Cpos.1
      have hwPos_pos : ∀ Cpos : Jpos, 0 < wPos Cpos := fun Cpos ↦
        pos_iff_ne_zero.mpr fun h0 ↦ Cpos.2 (by
          rw [← hw_coe Cpos.1]; exact ENNReal.coe_eq_zero.mpr h0)
      have hsum_jpos : ∀ {M : Type} [AddCommMonoid M] (f : J' → M),
          (∀ C : J', blockMass blockR πR C = 0 → f C = 0) →
          ∑ Cpos : Jpos, f Cpos.1 = ∑ C : J', f C := by
        intro M _ f hf
        have hsub : ∑ Cpos : Jpos, f Cpos.1 =
            ∑ C ∈ Finset.univ.filter fun C : J' ↦ blockMass blockR πR C ≠ 0, f C :=
          (Finset.sum_subtype (Finset.univ.filter fun C : J' ↦ blockMass blockR πR C ≠ 0)
            (fun C ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f).symm
        rw [hsub]
        refine Finset.sum_subset (Finset.subset_univ _) fun C _ hC ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hC
        exact hf C hC
      have hwPos_sum : ∑ Cpos : Jpos, wPos Cpos = 1 := by
        rw [← hw_sum]
        exact hsum_jpos w fun C hC ↦ by
          rw [← ENNReal.coe_eq_zero, hw_coe, hC]
      have hπPos_eq : πPos = ∑ Cpos : Jpos, (wPos Cpos : ℝ≥0∞) • (νPos Cpos).map Subtype.val := by
        apply Measure.ext_iff_singleton.mpr; intro x
        rw [(MeasurableEmbedding.subtype_coe hRpos_meas).comap_apply, Set.image_singleton]
        conv_lhs => rw [hπR_eq]
        simp only [finset_sum_measure_apply, smul_apply, smul_eq_mul,
          Measure.map_apply measurable_subtype_coe (measurableSet_singleton _)]
        refine (hsum_jpos (fun C ↦ blockMass blockR πR C *
            νR C (Subtype.val ⁻¹' {x.1})) fun C hC ↦ by rw [hC, zero_mul]).symm.trans ?_
        refine Finset.sum_congr rfl fun Cpos _ ↦ ?_
        rw [hw_coe Cpos.1,
          Measure.map_apply (measurable_of_countable _)
            (measurable_of_countable _ (measurableSet_singleton x))]
        congr 2; ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
        exact Iff.rfl
      have hkl_blockPos : ∀ Cpos : Jpos,
          klDiv (condBlockMeasure blockPos ρPos Cpos) (νPos Cpos) =
            klDiv (condBlockMeasure blockR ρR Cpos.1) (νR Cpos.1) := by
        intro Cpos
        have hcond_eq : condBlockMeasure blockPos ρPos Cpos =
            (condBlockMeasure blockR ρR Cpos.1).map (eC Cpos).symm := by
          apply Measure.ext_iff_singleton.mpr; intro y
          by_cases h0 : blockMass blockR ρR Cpos.1 = 0
          · rw [condBlockMeasure_of_eq_zero blockPos ρPos (hmass_ρPos Cpos ▸ h0),
              condBlockMeasure_of_eq_zero blockR ρR h0, Measure.map_zero]
          · have h0Pos : blockMass blockPos ρPos Cpos ≠ 0 := hmass_ρPos Cpos ▸ h0
            rw [condBlockMeasure_apply_singleton blockPos ρPos h0Pos y, hmass_ρPos Cpos,
              Measure.map_apply (measurable_of_countable _) (measurableSet_singleton y),
              (MeasurableEmbedding.subtype_coe hRpos_meas).comap_apply, Set.image_singleton]
            have hpre : (eC Cpos).symm ⁻¹' {y} = {eC Cpos y} := by
              ext z; simp [Equiv.symm_apply_eq]
            rw [hpre, condBlockMeasure_apply_singleton blockR ρR h0 (eC Cpos y)]; rfl
        have : IsFiniteMeasure (condBlockMeasure blockR ρR Cpos.1) := inferInstance
        rw [hcond_eq]
        refine le_antisymm (klDiv_map_le _ _ (measurable_of_countable _)) ?_
        have hback := klDiv_map_le ((condBlockMeasure blockR ρR Cpos.1).map (eC Cpos).symm)
          ((νR Cpos.1).map (eC Cpos).symm) (measurable_of_countable (eC Cpos))
        rwa [Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
          Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
          Equiv.self_comp_symm, Measure.map_id, Measure.map_id] at hback
      have hdecompPos := klDiv_block_decomp blockPos ρPos wPos hwPos_pos hwPos_sum νPos
      rw [← hπPos_eq, klDiv_comap_subtype_eq hRpos_meas ρR πR hρR_null hπR_null] at hdecompPos
      have hsum1_eq : (∑ Cpos : Jpos, blockMass blockPos ρPos Cpos *
          klDiv (condBlockMeasure blockPos ρPos Cpos) (νPos Cpos)) = S₀ := by
        have hwρ' : ∀ Cpos : Jpos, blockMass blockR ρR Cpos.1 = blockMass blockR μR Cpos.1 :=
          fun Cpos ↦ hwρ Cpos.1
        simp_rw [hmass_ρPos, hkl_blockPos, hwρ']
        exact hsum_jpos (fun C ↦ blockMass blockR μR C *
            klDiv (condBlockMeasure blockR ρR C) (νR C)) fun C hC ↦ by
          have h0 : (blockMass blockR πR C).toNNReal = 0 := by rw [hC, ENNReal.toNNReal_zero]
          rw [← hwρ C, hw_supp C h0, zero_mul]
      have hsum2_eq : (∑ Cpos : Jpos, blockMassReal blockPos ρPos Cpos *
          Real.log (blockMassReal blockPos ρPos Cpos / (wPos Cpos : ℝ))) =
          ∑ C : J', blockMassReal blockR ρR C *
            Real.log (blockMassReal blockR ρR C / (w C : ℝ)) := by
        have hmr :
            ∀ Cpos : Jpos, blockMassReal blockPos ρPos Cpos = blockMassReal blockR ρR Cpos.1 :=
          fun Cpos ↦ by rw [blockMassReal_apply, hmass_ρPos Cpos, blockMassReal_apply]
        simp_rw [hmr]
        exact hsum_jpos (fun C ↦ blockMassReal blockR ρR C *
            Real.log (blockMassReal blockR ρR C / (w C : ℝ))) fun C hC ↦ by
          have h0 : (blockMass blockR πR C).toNNReal = 0 := by rw [hC, ENNReal.toNNReal_zero]
          have hr0 : blockMassReal blockR ρR C = 0 := by
            rw [blockMassReal_apply, hw_supp C h0, ENNReal.toReal_zero]
          rw [hr0, zero_mul]
      rw [hdecompPos, hsum1_eq, hsum2_eq]
      refine ⟨le_self_add, fun hle hS₀_fin ↦ ?_⟩
      have hcoarse_zero : ENNReal.ofReal (∑ C : J',
          blockMassReal blockR ρR C * Real.log (blockMassReal blockR ρR C / (w C : ℝ))) = 0 := by
        have hadd_le : S₀ + ENNReal.ofReal (∑ C : J',
            blockMassReal blockR ρR C * Real.log (blockMassReal blockR ρR C / (w C : ℝ))) ≤
            S₀ + 0 := by rw [add_zero]; exact hle
        exact le_antisymm (ENNReal.le_of_add_le_add_left hS₀_fin hadd_le) zero_le
      have hkl_nonpos : ∑ C : J',
          blockMassReal blockR ρR C * Real.log (blockMassReal blockR ρR C / (w C : ℝ)) ≤ 0 :=
        ENNReal.ofReal_eq_zero.mp hcoarse_zero
      have hw_eq : ∀ C : J', blockMass blockR πR C = blockMass blockR μR C := by
        have hterm_nn : ∀ C : J', 0 ≤ (w C : ℝ) *
            klFun (blockMassReal blockR ρR C / (w C : ℝ)) := fun C ↦
          mul_nonneg (w C).coe_nonneg (klFun_nonneg (div_nonneg (blockMassReal_nonneg _ _ _)
            (w C).coe_nonneg))
        have hsum_eq : ∑ C : J', (w C : ℝ) * klFun (blockMassReal blockR ρR C / (w C : ℝ)) =
            ∑ C : J',
              blockMassReal blockR ρR C * Real.log (blockMassReal blockR ρR C / (w C : ℝ)) := by
          have hsub : ∑ C : J', ((w C : ℝ) - blockMassReal blockR ρR C) = 0 := by
            rw [Finset.sum_sub_distrib, sum_blockMassReal_eq_one,
              (by exact_mod_cast hw_sum : ∑ C : J', (w C : ℝ) = 1), sub_self]
          calc ∑ C : J', (w C : ℝ) * klFun (blockMassReal blockR ρR C / (w C : ℝ))
              = ∑ C : J', (blockMassReal blockR ρR C *
                  Real.log (blockMassReal blockR ρR C / (w C : ℝ)) +
                  ((w C : ℝ) - blockMassReal blockR ρR C)) := by
                refine Finset.sum_congr rfl fun C _ ↦ ?_
                by_cases hC0 : (w C : ℝ) = 0
                · have hρ0 : blockMassReal blockR ρR C = 0 := by
                    rw [blockMassReal_apply, hw_supp C (NNReal.coe_eq_zero.mp hC0),
                      ENNReal.toReal_zero]
                  rw [hC0, hρ0, zero_mul, zero_div, Real.log_zero, mul_zero,
                    zero_add, sub_zero]
                · rw [klFun_apply]; field_simp [hC0]; ring
            _ = _ := by rw [Finset.sum_add_distrib, hsub, add_zero]
        have hsum0 : ∑ C : J', (w C : ℝ) * klFun (blockMassReal blockR ρR C / (w C : ℝ)) = 0 :=
          le_antisymm (hsum_eq.symm ▸ hkl_nonpos) (Finset.sum_nonneg fun C _ ↦ hterm_nn C)
        have hzero_each := (Finset.sum_eq_zero_iff_of_nonneg fun C _ ↦ hterm_nn C).mp hsum0
        intro C
        by_cases hC0 : w C = 0
        · have hρ0 := hw_supp C hC0
          rw [← hwρ C, hρ0, ← hw_coe C, hC0, ENNReal.coe_zero]
        · have hCpos : (0 : ℝ) < w C := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC0)
          have hkl0 : klFun (blockMassReal blockR ρR C / (w C : ℝ)) = 0 :=
            (mul_eq_zero.mp (hzero_each C (Finset.mem_univ C))).resolve_left hCpos.ne'
          have hdiv1 : blockMassReal blockR ρR C / (w C : ℝ) = 1 :=
            (klFun_eq_zero_iff (div_nonneg (blockMassReal_nonneg _ _ _) hCpos.le)).mp hkl0
          have hreal_eq : blockMassReal blockR ρR C = (w C : ℝ) :=
            (div_eq_one_iff_eq hCpos.ne').mp hdiv1
          rw [← hw_coe C, ← hwρ C, ← ofReal_blockMassReal blockR ρR C, hreal_eq]
          exact ENNReal.ofReal_coe_nnreal.symm
      have hπR_eq_star : πR = πstarR := by
        rw [hπR_eq]
        exact Finset.sum_congr rfl fun C _ ↦ by rw [hw_eq C]
      calc π = πR.map Subtype.val := by
              rw [map_comap_subtype_coe hR_meas, Measure.restrict_eq_self_of_ae_mem
                (ae_iff.mpr hπ_null)]
        _ = πstarR.map Subtype.val := by rw [hπR_eq_star]
    · push Not at hw_supp
      obtain ⟨C, hC0, hCρ⟩ := hw_supp
      have hπC0 : blockMass blockR πR C = 0 := by
        rw [← ENNReal.coe_toNNReal (blockMass_ne_top blockR πR C), hC0, ENNReal.coe_zero]
      have hnot_ac : ¬ ρR ≪ πR := fun hac ↦ hCρ (hac hπC0)
      rw [klDiv_of_not_ac hnot_ac]
      exact ⟨le_top, fun htop hne ↦ absurd (top_unique htop) hne⟩
  refine ⟨πstar, inferInstance, hπstar_inv,
    fun π hπ1 hπ2 ↦ (hmin_decomp μ inferInstance hμ_null (fun _ ↦ rfl) π hπ1 hπ2).1,
    fun π hπ1 hπ2 hle ↦ (hmin_decomp μ inferInstance hμ_null (fun _ ↦ rfl) π hπ1 hπ2).2 hle ?_,
    fun π hπ1 hπ2 ↦ (hmin_decomp (κ ∘ₘ μ) inferInstance hκμ_null (fun C ↦ by
      rw [hκμ_comap]; exact blockMass_comp_eq blockR hblockR_inv μR C) π hπ1 hπ2).1⟩
  have hle_star := (hmin_decomp μ inferInstance hμ_null (fun _ ↦ rfl) π₀ hπ₀_prob hπ₀_inv).1
  exact ne_top_of_le_ne_top hπ₀_fin hle_star

end ClosedClassMinimizersAndEquality

section RemarkOneAndCorollaryOne

variable {X J : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Whenever $V(p) < \infty$ (with all blocks nonempty, $T$ block-invariant, and
$w_j(p) = w_j(p_0)$), there exists a minimizer $\pi^\star \in \Pi(p_0)$ of
$D_{\mathrm{KL}}(p \| \cdot)$ that simultaneously minimizes $D_{\mathrm{KL}}(Tp \| \cdot)$ over
$\Pi(p_0)$. Moreover, any other minimizer for $p$ also minimizes $D_{\mathrm{KL}}(Tp \| \cdot)$. -/
theorem exists_minimizer_of_kldPotential_ne_top [Finite X] [Fintype J] (block : X → J)
    (hsurj : Function.Surjective block) {T : Kernel X X} [IsMarkovKernel T]
    (hT : IsBlockInvariant block T) {p₀ p : Measure X} [IsProbabilityMeasure p₀]
    [IsProbabilityMeasure p] (hw : ∀ j, blockMass block p j = blockMass block p₀ j)
    (hfin : kldPotential block T p₀ p ≠ ⊤) :
    ∃ πstar ∈ reachableSteadySet block T p₀,
      klDiv p πstar = kldPotential block T p₀ p ∧
      klDiv (T ∘ₘ p) πstar = kldPotential block T p₀ (T ∘ₘ p) ∧
      (∀ νj : ∀ j : J, Measure (BlockState block j),
        (∀ j, νj j ∈ blockInvariantSet block T j) →
        klDiv p (∑ j : J, blockMass block p₀ j • (νj j).map Subtype.val) =
          kldPotential block T p₀ p →
        klDiv (T ∘ₘ p) (∑ j : J, blockMass block p₀ j • (νj j).map Subtype.val) =
          kldPotential block T p₀ (T ∘ₘ p)) := by
  have : Countable X := Finite.to_countable
  have hmin_j : ∀ j : J, ∃ πj : Measure (BlockState block j),
      πj ∈ blockInvariantSet block T j ∧
      (blockMass block p₀ j ≠ 0 →
        (∀ ν ∈ blockInvariantSet block T j,
          klDiv (condBlockMeasure block p j) πj ≤ klDiv (condBlockMeasure block p j) ν) ∧
        (∀ ν ∈ blockInvariantSet block T j,
          klDiv (condBlockMeasure block p j) ν ≤ klDiv (condBlockMeasure block p j) πj →
          ν = πj) ∧
        (∀ ν ∈ blockInvariantSet block T j,
          klDiv (blockKernel block T j ∘ₘ condBlockMeasure block p j) πj ≤
            klDiv (blockKernel block T j ∘ₘ condBlockMeasure block p j) ν)) := by
    intro j
    by_cases hj0 : blockMass block p₀ j = 0
    · have : Nonempty (BlockState block j) := ⟨⟨(hsurj j).choose, (hsurj j).choose_spec⟩⟩
      obtain ⟨πj, hπj⟩ := blockInvariantSet_nonempty block T hT j
      exact ⟨πj, hπj, fun h ↦ absurd hj0 h⟩
    · have hj : blockMass block p j ≠ 0 := by rwa [hw j]
      have hfin_j : ∃ πj₀ : Measure (BlockState block j),
          IsProbabilityMeasure πj₀ ∧ (blockKernel block T j).Invariant πj₀ ∧
          klDiv (condBlockMeasure block p j) πj₀ ≠ ⊤ := by
        by_contra! hall
        have htop_all : ∀ π ∈ reachableSteadySet block T p₀, klDiv p π = ⊤ := by
          rintro π ⟨πj, hmem, rfl⟩
          have : ∀ i, IsProbabilityMeasure (πj i) := fun i ↦ (hmem i).1
          rw [klDiv_eq_sum_of_mem_reachableSteadySet block hw πj]
          have hterm := hall (πj j) (hmem j).1 (hmem j).2
          exact top_unique ((by rw [hterm, ENNReal.mul_top hj0] :
            blockMass block p₀ j * klDiv (condBlockMeasure block p j) (πj j) = ⊤) ▸
            Finset.single_le_sum (f := fun i ↦ blockMass block p₀ i *
              klDiv (condBlockMeasure block p i) (πj i)) (fun _ _ ↦ zero_le) (Finset.mem_univ j))
        have hVtop : kldPotential block T p₀ p = ⊤ := by
          rw [kldPotential_def]
          exact top_unique (le_iInf₂ fun π hπ ↦ (htop_all π hπ).ge)
        exact hfin hVtop
      have := isProbabilityMeasure_condBlockMeasure block p hj
      have := isMarkovKernel_blockKernel block T hT j
      obtain ⟨πj, hprob, hinv, hmin1, huniq, hmin2⟩ :=
        exists_singleBlock_minimizer (blockKernel block T j) (condBlockMeasure block p j) hfin_j
      exact ⟨πj, ⟨hprob, hinv⟩, fun _ ↦ ⟨fun ν hν ↦ hmin1 ν hν.1 hν.2,
        fun ν hν hle ↦ huniq ν hν.1 hν.2 hle, fun ν hν ↦ hmin2 ν hν.1 hν.2⟩⟩
  choose πj hπj_mem hπj_min using hmin_j
  let πstar : Measure X := ∑ j : J, blockMass block p₀ j • (πj j).map Subtype.val
  have hπstar_mem : πstar ∈ reachableSteadySet block T p₀ := ⟨πj, hπj_mem, rfl⟩
  have : ∀ j, IsProbabilityMeasure (πj j) := fun j ↦ (hπj_mem j).1
  have hw_comp : ∀ j, blockMass block (T ∘ₘ p) j = blockMass block p₀ j := fun j ↦
    (blockMass_comp_eq block hT p j).trans (hw j)
  have hmin_p : klDiv p πstar = kldPotential block T p₀ p := by
    refine le_antisymm (le_iInf₂ ?_) (kldPotential_le block T p₀ p hπstar_mem)
    rintro π ⟨νj, hν_mem, rfl⟩
    have : ∀ j, IsProbabilityMeasure (νj j) := fun j ↦ (hν_mem j).1
    rw [klDiv_eq_sum_of_mem_reachableSteadySet block hw πj,
      klDiv_eq_sum_of_mem_reachableSteadySet block hw νj]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj0 : blockMass block p₀ j = 0
    · rw [hj0, zero_mul, zero_mul]
    · exact mul_le_mul' le_rfl ((hπj_min j hj0).1 (νj j) (hν_mem j))
  have hmin_Tp : klDiv (T ∘ₘ p) πstar = kldPotential block T p₀ (T ∘ₘ p) := by
    refine le_antisymm (le_iInf₂ ?_) (kldPotential_le block T p₀ (T ∘ₘ p) hπstar_mem)
    rintro π ⟨νj, hν_mem, rfl⟩
    have : ∀ j, IsProbabilityMeasure (νj j) := fun j ↦ (hν_mem j).1
    rw [klDiv_eq_sum_of_mem_reachableSteadySet block hw_comp πj,
      klDiv_eq_sum_of_mem_reachableSteadySet block hw_comp νj]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj0 : blockMass block p₀ j = 0
    · rw [hj0, zero_mul, zero_mul]
    · have hj : blockMass block p j ≠ 0 := by rwa [hw j]
      rw [condBlockMeasure_comp_eq block hT p hj]
      exact mul_le_mul' le_rfl ((hπj_min j hj0).2.2 (νj j) (hν_mem j))
  refine ⟨πstar, hπstar_mem, hmin_p, hmin_Tp, fun νj hν_mem hν_min ↦ ?_⟩
  have : ∀ j, IsProbabilityMeasure (νj j) := fun j ↦ (hν_mem j).1
  have hkl_eq : klDiv p (∑ j : J, blockMass block p₀ j • (νj j).map Subtype.val) =
      klDiv p πstar := hν_min.trans hmin_p.symm
  rw [klDiv_eq_sum_of_mem_reachableSteadySet block hw νj,
    klDiv_eq_sum_of_mem_reachableSteadySet block hw πj] at hkl_eq
  have hle_j : ∀ j ∈ (Finset.univ : Finset J),
      blockMass block p₀ j * klDiv (condBlockMeasure block p j) (πj j) ≤
      blockMass block p₀ j * klDiv (condBlockMeasure block p j) (νj j) := fun j _ ↦ by
    by_cases hj0 : blockMass block p₀ j = 0
    · rw [hj0, zero_mul, zero_mul]
    · exact mul_le_mul' le_rfl ((hπj_min j hj0).1 (νj j) (hν_mem j))
  have hsum_ne : (∑ j : J, blockMass block p₀ j *
      klDiv (condBlockMeasure block p j) (νj j)) ≠ ⊤ := by
    rw [← klDiv_eq_sum_of_mem_reachableSteadySet block hw νj, hν_min]; exact hfin
  have hterm_eq := finset_sum_eq_of_le Finset.univ hle_j hkl_eq.symm hsum_ne
  rw [← hmin_Tp, klDiv_eq_sum_of_mem_reachableSteadySet block hw_comp νj,
    klDiv_eq_sum_of_mem_reachableSteadySet block hw_comp πj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj0 : blockMass block p₀ j = 0
  · rw [hj0, zero_mul, zero_mul]
  · have hmul := hterm_eq j (Finset.mem_univ j)
    have hmul_inv := congrArg (fun z : ℝ≥0∞ ↦ (blockMass block p₀ j)⁻¹ * z) hmul
    rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hj0 (blockMass_ne_top block p₀ j),
      one_mul, one_mul] at hmul_inv
    rw [(hπj_min j hj0).2.1 (νj j) (hν_mem j) hmul_inv.symm.le]

/-- When $V(p_n) < \infty$ and all blocks are nonempty, $V(p_{n+1}) = V(p_n)$ holds if and only
if there exists a minimizer $\pi^\star = \sum_j w_j(p_0)\pi_j^\star \in \Pi(p_0)$ of
$D_{\mathrm{KL}}(p_n \| \cdot)$ for which data processing is tight on every block:
$D_{\mathrm{KL}}(T_j p_n^{(j)} \| \pi_j^\star) = D_{\mathrm{KL}}(p_n^{(j)} \| \pi_j^\star)$
for all $j$. -/
theorem kldPotential_trajectory_succ_eq_iff [Finite X] [Fintype J] (block : X → J)
    (hsurj : Function.Surjective block) {T : Kernel X X} [IsMarkovKernel T]
    (hT : IsBlockInvariant block T) (p₀ : Measure X) [IsProbabilityMeasure p₀] (n : ℕ)
    (hfin : kldPotential block T p₀ (trajectory T p₀ n) ≠ ⊤) :
    kldPotential block T p₀ (trajectory T p₀ (n + 1)) =
        kldPotential block T p₀ (trajectory T p₀ n) ↔
      ∃ πj : ∀ j : J, Measure (BlockState block j),
        (∀ j, πj j ∈ blockInvariantSet block T j) ∧
        klDiv (trajectory T p₀ n) (∑ j : J, blockMass block p₀ j • (πj j).map Subtype.val) =
          kldPotential block T p₀ (trajectory T p₀ n) ∧
        ∀ j : J,
          klDiv (blockKernel block T j ∘ₘ condBlockMeasure block (trajectory T p₀ n) j) (πj j) =
            klDiv (condBlockMeasure block (trajectory T p₀ n) j) (πj j) := by
  have : Countable X := Finite.to_countable
  set pₙ := trajectory T p₀ n
  have hw_n : ∀ j, blockMass block pₙ j = blockMass block p₀ j :=
    blockMass_trajectory_eq block hT p₀ n
  have hw_succ : ∀ j, blockMass block (T ∘ₘ pₙ) j = blockMass block p₀ j := fun j ↦
    (blockMass_comp_eq block hT pₙ j).trans (hw_n j)
  obtain ⟨πstar, ⟨πj₀, hmem₀, rfl⟩, hmin_n₀, hmin_succ₀, huniq_min⟩ :=
    exists_minimizer_of_kldPotential_ne_top block hsurj hT hw_n hfin
  constructor
  · intro heq
    refine ⟨πj₀, hmem₀, hmin_n₀, fun j ↦ ?_⟩
    have : ∀ i, IsProbabilityMeasure (πj₀ i) := fun i ↦ (hmem₀ i).1
    by_cases hj0 : blockMass block p₀ j = 0
    · have hp_zero : condBlockMeasure block pₙ j = 0 := condBlockMeasure_of_eq_zero block pₙ (by
        rw [hw_n j]; exact hj0)
      rw [hp_zero]
      have hT0 : blockKernel block T j ∘ₘ (0 : Measure (BlockState block j)) = 0 := by simp
      rw [hT0]
    · have hj : blockMass block pₙ j ≠ 0 := by rwa [hw_n j]
      have := isProbabilityMeasure_condBlockMeasure block pₙ hj
      have hkl_eq : klDiv (T ∘ₘ pₙ) (∑ i : J, blockMass block p₀ i • (πj₀ i).map Subtype.val) =
          klDiv pₙ (∑ i : J, blockMass block p₀ i • (πj₀ i).map Subtype.val) := by
        rw [trajectory_succ] at heq
        rw [hmin_succ₀, heq, hmin_n₀]
      rw [klDiv_eq_sum_of_mem_reachableSteadySet block hw_succ πj₀,
        klDiv_eq_sum_of_mem_reachableSteadySet block hw_n πj₀] at hkl_eq
      have hle_i : ∀ i ∈ (Finset.univ : Finset J),
          blockMass block p₀ i * klDiv (condBlockMeasure block (T ∘ₘ pₙ) i) (πj₀ i) ≤
          blockMass block p₀ i * klDiv (condBlockMeasure block pₙ i) (πj₀ i) := fun i _ ↦ by
        by_cases hi0 : blockMass block p₀ i = 0
        · rw [hi0, zero_mul, zero_mul]
        · have hi : blockMass block pₙ i ≠ 0 := by rwa [hw_n i]
          have := isProbabilityMeasure_condBlockMeasure block pₙ hi
          rw [condBlockMeasure_comp_eq block hT pₙ hi]
          exact mul_le_mul' le_rfl (klDiv_blockKernel_comp_le block hT i _ _ (hmem₀ i))
      have hsum_ne_top : (∑ i : J, blockMass block p₀ i *
          klDiv (condBlockMeasure block pₙ i) (πj₀ i)) ≠ ⊤ := by
        rw [← klDiv_eq_sum_of_mem_reachableSteadySet block hw_n πj₀, hmin_n₀]
        exact hfin
      have hterm_eq :=
        finset_sum_eq_of_le Finset.univ hle_i hkl_eq hsum_ne_top j (Finset.mem_univ j)
      have hmul_eq : blockMass block p₀ j *
          klDiv (blockKernel block T j ∘ₘ condBlockMeasure block pₙ j) (πj₀ j) =
          blockMass block p₀ j * klDiv (condBlockMeasure block pₙ j) (πj₀ j) := by
        rwa [condBlockMeasure_comp_eq block hT pₙ hj] at hterm_eq
      have hmul_inv := congrArg (fun z : ℝ≥0∞ ↦ (blockMass block p₀ j)⁻¹ * z) hmul_eq
      rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hj0 (blockMass_ne_top block p₀ j),
        one_mul, one_mul] at hmul_inv
  · rintro ⟨πj, hmem, hmin_n, htight⟩
    have : ∀ j, IsProbabilityMeasure (πj j) := fun j ↦ (hmem j).1
    have hmin_succ := huniq_min πj hmem hmin_n
    rw [trajectory_succ, ← hmin_succ, ← hmin_n,
      klDiv_eq_sum_of_mem_reachableSteadySet block hw_succ πj,
      klDiv_eq_sum_of_mem_reachableSteadySet block hw_n πj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj0 : blockMass block p₀ j = 0
    · rw [hj0, zero_mul, zero_mul]
    · have hj : blockMass block pₙ j ≠ 0 := by rwa [hw_n j]
      rw [condBlockMeasure_comp_eq block hT pₙ hj, htight j]

/-- Strict decrease equivalence under finite potential: when $V(p_n) < \infty$ and all blocks are
nonempty, $V(p_{n+1}) < V(p_n)$ if and only if no minimizer of $D_{\mathrm{KL}}(p_n \| \cdot)$
achieves equality in every blockwise DPI inequality. -/
theorem kldPotential_trajectory_succ_lt_iff [Finite X] [Fintype J] (block : X → J)
    (hsurj : Function.Surjective block) {T : Kernel X X} [IsMarkovKernel T]
    (hT : IsBlockInvariant block T) (p₀ : Measure X) [IsProbabilityMeasure p₀] (n : ℕ)
    (hfin : kldPotential block T p₀ (trajectory T p₀ n) ≠ ⊤) :
    kldPotential block T p₀ (trajectory T p₀ (n + 1)) <
        kldPotential block T p₀ (trajectory T p₀ n) ↔
      ¬ ∃ πj : ∀ j : J, Measure (BlockState block j),
        (∀ j, πj j ∈ blockInvariantSet block T j) ∧
        klDiv (trajectory T p₀ n) (∑ j : J, blockMass block p₀ j • (πj j).map Subtype.val) =
          kldPotential block T p₀ (trajectory T p₀ n) ∧
        ∀ j : J,
          klDiv (blockKernel block T j ∘ₘ condBlockMeasure block (trajectory T p₀ n) j) (πj j) =
            klDiv (condBlockMeasure block (trajectory T p₀ n) j) (πj j) := by
  rw [← kldPotential_trajectory_succ_eq_iff block hsurj hT p₀ n hfin, lt_iff_le_and_ne]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨kldPotential_trajectory_succ_le block hT p₀ n, h⟩⟩

private lemma blockKernel_comp_dirac_eq_dirac [Countable X]
    (block : X → J) (T : Kernel X X)
    (j : J) (x y : BlockState block j) (hdet : T x.1 = Measure.dirac y.1) :
    blockKernel block T j ∘ₘ Measure.dirac x = Measure.dirac y := by
  apply Measure.ext_iff_singleton.mpr
  intro z
  rw [Measure.bind_apply (measurableSet_singleton z) (blockKernel block T j).aemeasurable,
    lintegral_dirac, blockKernel_apply_singleton, hdet,
    Measure.dirac_apply' _ (measurableSet_singleton z.1),
    Measure.dirac_apply' _ (measurableSet_singleton z)]
  by_cases hzy : z = y
  · subst hzy; simp
  · have hzy' : z.1 ≠ y.1 := fun h ↦ hzy (Subtype.ext h)
    rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hzy')),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hzy))]

/-- 4-state 2-block Markov chain counterexample showing that the finiteness hypothesis
$V(p_n) < \infty$ in `kldPotential_trajectory_succ_eq_iff` cannot be omitted when $V(p_0) = \infty$:
on block 0 (`{0, 1, 2}`) with transitions $0 \to 1 \to 1$, $2 \to 2$ and block 1 (`{3}`) with
$3 \to 3$, starting from $p_0 = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_3$ (with strictly
positive block masses $w_j(p_0) = \frac{1}{2} > 0$), we have
$V(p_0) = \infty$ and $V(p_1) = 0$ (strict decrease), yet
$\pi^\star = \frac{1}{2}\delta_2 + \frac{1}{2}\delta_3 \in \Pi(p_0)$ attains the infimum
$V(p_0) = \infty$ and satisfies blockwise data-processing equality
$D_{\mathrm{KL}}(T_j p_0^{(j)} \| \pi_j^\star) = D_{\mathrm{KL}}(p_0^{(j)} \| \pi_j^\star)$
for every block $j$. -/
theorem rem_equality_counterexample :
    ∃ (block : Fin 4 → Fin 2) (T : Kernel (Fin 4) (Fin 4)) (_ : IsMarkovKernel T)
      (p₀ : Measure (Fin 4)) (_ : IsProbabilityMeasure p₀),
      Function.Surjective block ∧ IsBlockInvariant block T ∧
      (∀ j : Fin 2, 0 < blockMass block p₀ j) ∧
      kldPotential block T p₀ (trajectory T p₀ 1) < kldPotential block T p₀ (trajectory T p₀ 0) ∧
      ∃ πj : ∀ j : Fin 2, Measure (BlockState block j),
        (∀ j, πj j ∈ blockInvariantSet block T j) ∧
        klDiv p₀ (∑ j : Fin 2, blockMass block p₀ j • (πj j).map Subtype.val) =
          kldPotential block T p₀ p₀ ∧
        ∀ j : Fin 2,
          klDiv (blockKernel block T j ∘ₘ condBlockMeasure block p₀ j) (πj j) =
            klDiv (condBlockMeasure block p₀ j) (πj j) := by
  let block : Fin 4 → Fin 2 := fun i ↦ if i.val < 3 then 0 else 1
  let mat : Matrix (Fin 4) (Fin 4) ℝ≥0 := Matrix.of fun i j : Fin 4 ↦
    if i = 0 then (if j = 1 then 1 else 0)
    else if i = j then 1 else 0
  have hmat_row : ∀ i : Fin 4, ∑ j : Fin 4, mat i j = 1 := fun i ↦ by
    rw [Fin.sum_univ_four]
    fin_cases i <;> simp [mat]
  let M : Matrix.rowStochastic ℝ≥0 (Fin 4) := ⟨mat, Matrix.mem_rowStochastic.mpr
    ⟨fun _ _ ↦ NNReal.coe_nonneg _, funext fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
      exact hmat_row i⟩⟩
  let T : Kernel (Fin 4) (Fin 4) := Matrix.rowStochastic.toKernel M
  have hT_dirac : ∀ i j : Fin 4, mat i j = 1 → T i = Measure.dirac j := by
    intro i j hij
    apply Measure.ext_iff_singleton.mpr
    intro y
    change (Matrix.rowStochastic.toKernel M i) {y} = Measure.dirac j {y}
    rw [Matrix.rowStochastic.toKernel_apply_singleton,
      Measure.dirac_apply' _ (measurableSet_singleton y)]
    fin_cases i <;> fin_cases j <;> fin_cases y <;> simp_all [M, mat]
  let p₀ : Measure (Fin 4) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 3
  have hp₀_prob : IsProbabilityMeasure p₀ := ⟨by simp [p₀, ENNReal.inv_two_add_inv_two]⟩
  have hsurj : Function.Surjective block := by
    intro j; fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
  have hT_inv : IsBlockInvariant block T := by
    rw [isBlockInvariant_toKernel_iff]
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [M, mat, block]
  have hblock0 : blockMass block p₀ 0 = 1 / 2 := by
    have h0 : (0 : Fin 4) ∈ blockSet block 0 := rfl
    have h3 : (3 : Fin 4) ∉ blockSet block 0 := by rw [mem_blockSet_iff]; decide
    simp [p₀, blockMass_apply, h0, h3]
  have hblock1 : blockMass block p₀ 1 = 1 / 2 := by
    have h0 : (0 : Fin 4) ∉ blockSet block 1 := by rw [mem_blockSet_iff]; decide
    have h3 : (3 : Fin 4) ∈ blockSet block 1 := rfl
    simp [p₀, blockMass_apply, h0, h3]
  have hV0 : kldPotential block T p₀ p₀ = ⊤ := by
    rw [kldPotential_def]
    refine top_unique (le_iInf₂ fun π hπ ↦ ?_)
    obtain ⟨πj, hmem, rfl⟩ := hπ
    have hinv0 := (hmem 0).2
    have hπj0_sing : (πj 0) {⟨0, rfl⟩} = 0 := by
      have hbind := congrArg (fun ν : Measure (BlockState block 0) ↦ ν {⟨0, rfl⟩}) hinv0.def
      rw [Measure.bind_apply (measurableSet_singleton _) (blockKernel block T 0).aemeasurable,
        lintegral_fintype] at hbind
      have hrow0 : ∀ x : BlockState block 0, blockKernel block T 0 x {⟨0, rfl⟩} = 0 := by
        rintro ⟨x, hx⟩
        rw [blockKernel_apply_singleton]
        change (Matrix.rowStochastic.toKernel M x) {(0 : Fin 4)} = 0
        rw [Matrix.rowStochastic.toKernel_apply_singleton]
        fin_cases x <;> simp_all [M, mat, block]
      simp_rw [hrow0, zero_mul, Finset.sum_const_zero] at hbind
      exact hbind.symm
    have hπ0 : (∑ j : Fin 2, blockMass block p₀ j • (πj j).map Subtype.val) {(0 : Fin 4)} = 0 := by
      rw [Fin.sum_univ_two, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.map_apply measurable_subtype_coe (measurableSet_singleton _),
        Measure.map_apply measurable_subtype_coe (measurableSet_singleton _)]
      have hpre0 : (Subtype.val : BlockState block 0 → Fin 4) ⁻¹' {0} = {⟨0, rfl⟩} := by
        ext x; simp [Subtype.ext_iff]
      have hpre1 : (Subtype.val : BlockState block 1 → Fin 4) ⁻¹' {0} = ∅ := by
        ext ⟨x, hx⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        intro hx0; subst hx0; exact (by decide : block 0 ≠ 1) hx
      rw [hpre0, hpre1, hπj0_sing, measure_empty, mul_zero, mul_zero, add_zero]
    have hp0_pos : p₀ {(0 : Fin 4)} ≠ 0 := by simp [p₀]
    exact (klDiv_of_not_ac fun hac ↦ hp0_pos (hac hπ0)).ge
  have hp1_eq : trajectory T p₀ 1 =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 3 := by
    apply Measure.ext_iff_singleton.mpr; intro y
    rw [trajectory_def, pow_one, Measure.bind_apply (measurableSet_singleton y) T.aemeasurable,
      lintegral_fintype, Fin.sum_univ_four]
    simp [p₀, hT_dirac 0 1 (by simp [mat]), hT_dirac 3 3 (by simp [mat]), mul_comm]
  have hmem_p1 : trajectory T p₀ 1 ∈ reachableSteadySet block T p₀ := by
    let πj1 : ∀ j : Fin 2, Measure (BlockState block j) := fun j ↦ match j with
      | 0 => Measure.dirac ⟨1, rfl⟩
      | 1 => Measure.dirac ⟨3, rfl⟩
    refine ⟨πj1, fun j ↦ ?_, ?_⟩
    · fin_cases j
      · exact ⟨inferInstance, blockKernel_comp_dirac_eq_dirac block T 0 ⟨1, rfl⟩ ⟨1, rfl⟩
          (hT_dirac 1 1 (by simp [mat]))⟩
      · exact ⟨inferInstance, blockKernel_comp_dirac_eq_dirac block T 1 ⟨3, rfl⟩ ⟨3, rfl⟩
          (hT_dirac 3 3 (by simp [mat]))⟩
    · rw [hp1_eq, Fin.sum_univ_two, hblock0, hblock1]
      simp [πj1, Measure.map_dirac (a := _)]
  have hV1 : kldPotential block T p₀ (trajectory T p₀ 1) = 0 := by
    have hle0 : kldPotential block T p₀ (trajectory T p₀ 1) ≤ 0 := by
      simpa [klDiv_self] using kldPotential_le block T p₀ (trajectory T p₀ 1) hmem_p1
    exact le_antisymm hle0 zero_le
  let πj_star : ∀ j : Fin 2, Measure (BlockState block j) := fun j ↦ match j with
    | 0 => Measure.dirac ⟨2, rfl⟩
    | 1 => Measure.dirac ⟨3, rfl⟩
  have hπj_star_mem : ∀ j : Fin 2, πj_star j ∈ blockInvariantSet block T j := fun j ↦ by
    fin_cases j
    · exact ⟨inferInstance, blockKernel_comp_dirac_eq_dirac block T 0 ⟨2, rfl⟩ ⟨2, rfl⟩
        (hT_dirac 2 2 (by simp [mat]))⟩
    · exact ⟨inferInstance, blockKernel_comp_dirac_eq_dirac block T 1 ⟨3, rfl⟩ ⟨3, rfl⟩
        (hT_dirac 3 3 (by simp [mat]))⟩
  have hcond0 : condBlockMeasure block p₀ 0 = Measure.dirac ⟨0, rfl⟩ := by
    apply Measure.ext_iff_singleton.mpr
    rintro ⟨y, hy⟩
    rw [condBlockMeasure_apply_singleton block p₀ (by rw [hblock0]; norm_num), hblock0]
    fin_cases y
    · simp [p₀, block, ENNReal.div_self]
    · simp [p₀, block]
    · simp [p₀, block]
    · exact absurd hy (by decide)
  have hcond1 : condBlockMeasure block p₀ 1 = Measure.dirac ⟨3, rfl⟩ := by
    apply Measure.ext_iff_singleton.mpr
    rintro ⟨y, hy⟩
    rw [condBlockMeasure_apply_singleton block p₀ (by rw [hblock1]; norm_num), hblock1]
    fin_cases y <;> first | exact absurd hy (by decide) | simp [p₀, block, ENNReal.div_self]
  have hTcond0 : blockKernel block T 0 ∘ₘ condBlockMeasure block p₀ 0 = Measure.dirac ⟨1, rfl⟩ := by
    rw [hcond0]
    exact blockKernel_comp_dirac_eq_dirac block T 0 ⟨0, rfl⟩ ⟨1, rfl⟩
      (hT_dirac 0 1 (by simp [mat]))
  have hTcond1 : blockKernel block T 1 ∘ₘ condBlockMeasure block p₀ 1 = Measure.dirac ⟨3, rfl⟩ := by
    rw [hcond1]
    exact blockKernel_comp_dirac_eq_dirac block T 1 ⟨3, rfl⟩ ⟨3, rfl⟩
      (hT_dirac 3 3 (by simp [mat]))
  have hnot_ac_star : ¬ p₀ ≪ ∑ j : Fin 2, blockMass block p₀ j • (πj_star j).map Subtype.val := by
    intro hac
    have h0 : (∑ j : Fin 2,
        blockMass block p₀ j • (πj_star j).map Subtype.val) {(0 : Fin 4)} = 0 := by
      simp [πj_star, Measure.map_dirac (a := _)]
    have hp0 := hac h0
    simp [p₀] at hp0
  refine ⟨block, T, inferInstance, p₀, hp₀_prob, hsurj, hT_inv,
    fun j ↦ by
      fin_cases j
      · change 0 < blockMass block p₀ 0; rw [hblock0]; norm_num
      · change 0 < blockMass block p₀ 1; rw [hblock1]; norm_num,
    ?_, πj_star, hπj_star_mem, ?_, ?_⟩
  · rw [trajectory_zero, hV0, hV1]; exact ENNReal.zero_lt_top
  · rw [klDiv_of_not_ac hnot_ac_star, hV0]
  · intro j; fin_cases j
    · change klDiv (blockKernel block T 0 ∘ₘ condBlockMeasure block p₀ 0) (πj_star 0) =
        klDiv (condBlockMeasure block p₀ 0) (πj_star 0)
      rw [hTcond0, hcond0]
      have h1 : ¬ (Measure.dirac (⟨1, rfl⟩ : BlockState block 0)) ≪ πj_star 0 := by
        intro hac
        have h0 := hac (by simp [πj_star, Subtype.ext_iff] : πj_star 0 {⟨1, rfl⟩} = 0)
        simp at h0
      have h2 : ¬ (Measure.dirac (⟨0, rfl⟩ : BlockState block 0)) ≪ πj_star 0 := by
        intro hac
        have h0 := hac (by simp [πj_star, Subtype.ext_iff] : πj_star 0 {⟨0, rfl⟩} = 0)
        simp at h0
      rw [klDiv_of_not_ac h1, klDiv_of_not_ac h2]
    · change klDiv (blockKernel block T 1 ∘ₘ condBlockMeasure block p₀ 1) (πj_star 1) =
        klDiv (condBlockMeasure block p₀ 1) (πj_star 1)
      rw [hTcond1, hcond1]

end RemarkOneAndCorollaryOne

section MinimalSecondLaw

variable {X J : Type*} [MeasurableSpace X]

/-- One-step divergence $D_n := D_{\mathrm{KL}}(p_n \| p_{n+1})$ in `ℝ≥0∞`. -/
noncomputable def stepDivergence (T : Kernel X X) (p₀ : Measure X) (n : ℕ) : ℝ≥0∞ :=
  klDiv (trajectory T p₀ n) (trajectory T p₀ (n + 1))

lemma stepDivergence_def (T : Kernel X X) (p₀ : Measure X) (n : ℕ) :
    stepDivergence T p₀ n = klDiv (trajectory T p₀ n) (trajectory T p₀ (n + 1)) := rfl

/-- Real-valued one-step divergence $D_n.\mathrm{toReal} \in \mathbb{R}$. -/
noncomputable def stepDivergenceReal (T : Kernel X X) (p₀ : Measure X) (n : ℕ) : ℝ :=
  (stepDivergence T p₀ n).toReal

lemma stepDivergenceReal_def (T : Kernel X X) (p₀ : Measure X) (n : ℕ) :
    stepDivergenceReal T p₀ n = (stepDivergence T p₀ n).toReal := rfl

variable [MeasurableSingletonClass X]

/-- Per-step potential drop $\Delta V_n := V(p_n) - V(p_{n+1})$ in `ℝ≥0∞`. -/
noncomputable def deltaV [Countable X] [Fintype J] (block : X → J) (T : Kernel X X)
    (p₀ : Measure X) (n : ℕ) : ℝ≥0∞ :=
  kldPotential block T p₀ (trajectory T p₀ n) -
    kldPotential block T p₀ (trajectory T p₀ (n + 1))

lemma deltaV_def [Countable X] [Fintype J] (block : X → J) (T : Kernel X X) (p₀ : Measure X)
    (n : ℕ) :
    deltaV block T p₀ n =
      kldPotential block T p₀ (trajectory T p₀ n) -
        kldPotential block T p₀ (trajectory T p₀ (n + 1)) := rfl

/-- Real-valued per-step potential drop $\Delta V_n := V(p_n).\mathrm{toReal} -
V(p_{n+1}).\mathrm{toReal}$ in $\mathbb{R}$. -/
noncomputable def deltaVReal [Countable X] [Fintype J] (block : X → J) (T : Kernel X X)
    (p₀ : Measure X) (n : ℕ) : ℝ :=
  (kldPotential block T p₀ (trajectory T p₀ n)).toReal -
    (kldPotential block T p₀ (trajectory T p₀ (n + 1))).toReal

lemma deltaVReal_def [Countable X] [Fintype J] (block : X → J) (T : Kernel X X)
    (p₀ : Measure X) (n : ℕ) :
    deltaVReal block T p₀ n =
      (kldPotential block T p₀ (trajectory T p₀ n)).toReal -
        (kldPotential block T p₀ (trajectory T p₀ (n + 1))).toReal := rfl

/-- When $V(p_n) < \infty$ and all blocks are nonempty, $\Delta V_n = 0$ in `ℝ≥0∞` iff the
blockwise data-processing equality condition holds. -/
theorem deltaV_eq_zero_iff [Finite X] [Fintype J] (block : X → J)
    (hsurj : Function.Surjective block) {T : Kernel X X} [IsMarkovKernel T]
    (hT : IsBlockInvariant block T) (p₀ : Measure X) [IsProbabilityMeasure p₀] (n : ℕ)
    (hfin : kldPotential block T p₀ (trajectory T p₀ n) ≠ ⊤) :
    deltaV block T p₀ n = 0 ↔
      ∃ πj : ∀ j : J, Measure (BlockState block j),
        (∀ j, πj j ∈ blockInvariantSet block T j) ∧
        klDiv (trajectory T p₀ n) (∑ j : J, blockMass block p₀ j • (πj j).map Subtype.val) =
          kldPotential block T p₀ (trajectory T p₀ n) ∧
        ∀ j : J,
          klDiv (blockKernel block T j ∘ₘ condBlockMeasure block (trajectory T p₀ n) j) (πj j) =
            klDiv (condBlockMeasure block (trajectory T p₀ n) j) (πj j) := by
  have : Countable X := Finite.to_countable
  have hle := kldPotential_trajectory_succ_le block hT p₀ n
  rw [deltaV_def, tsub_eq_zero_iff_le]
  have heq_iff : kldPotential block T p₀ (trajectory T p₀ n) ≤
      kldPotential block T p₀ (trajectory T p₀ (n + 1)) ↔
      kldPotential block T p₀ (trajectory T p₀ (n + 1)) =
        kldPotential block T p₀ (trajectory T p₀ n) :=
    ⟨fun h ↦ le_antisymm hle h, fun h ↦ h.ge⟩
  rw [heq_iff]
  exact kldPotential_trajectory_succ_eq_iff block hsurj hT p₀ n hfin

/-- Real-valued nonnegativity of $\Delta V_n$ when $V(p_n) < \infty$. -/
theorem deltaVReal_nonneg [Finite X] [Fintype J] (block : X → J) {T : Kernel X X}
    [IsMarkovKernel T] (hT : IsBlockInvariant block T) (p₀ : Measure X)
    [IsProbabilityMeasure p₀] {n : ℕ}
    (hfin : kldPotential block T p₀ (trajectory T p₀ n) ≠ ⊤) :
    0 ≤ deltaVReal block T p₀ n :=
  sub_nonneg.mpr (toReal_kldPotential_trajectory_succ_le block hT p₀ hfin)

/-- When $V(p_n) < \infty$ and all blocks are nonempty, real-valued $\Delta V_n = 0$ iff the
blockwise data-processing equality condition holds. -/
theorem deltaVReal_eq_zero_iff [Finite X] [Fintype J] (block : X → J)
    (hsurj : Function.Surjective block) {T : Kernel X X} [IsMarkovKernel T]
    (hT : IsBlockInvariant block T) (p₀ : Measure X) [IsProbabilityMeasure p₀] (n : ℕ)
    (hfin : kldPotential block T p₀ (trajectory T p₀ n) ≠ ⊤) :
    deltaVReal block T p₀ n = 0 ↔
      ∃ πj : ∀ j : J, Measure (BlockState block j),
        (∀ j, πj j ∈ blockInvariantSet block T j) ∧
        klDiv (trajectory T p₀ n) (∑ j : J, blockMass block p₀ j • (πj j).map Subtype.val) =
          kldPotential block T p₀ (trajectory T p₀ n) ∧
        ∀ j : J,
          klDiv (blockKernel block T j ∘ₘ condBlockMeasure block (trajectory T p₀ n) j) (πj j) =
            klDiv (condBlockMeasure block (trajectory T p₀ n) j) (πj j) := by
  have hle := kldPotential_trajectory_succ_le block hT p₀ n
  have hfin_succ : kldPotential block T p₀ (trajectory T p₀ (n + 1)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin hle
  rw [deltaVReal_def, sub_eq_zero,
    ENNReal.toReal_eq_toReal_iff' hfin hfin_succ, eq_comm]
  exact kldPotential_trajectory_succ_eq_iff block hsurj hT p₀ n hfin

/-- Per-step dimensionless production $\mathcal{S}_n := D_n + \Delta V_n$ in `ℝ≥0∞`. -/
noncomputable def stepProduction [Countable X] [Fintype J] (block : X → J) (T : Kernel X X)
    (p₀ : Measure X) (n : ℕ) : ℝ≥0∞ :=
  stepDivergence T p₀ n + deltaV block T p₀ n

lemma stepProduction_def [Countable X] [Fintype J] (block : X → J) (T : Kernel X X)
    (p₀ : Measure X) (n : ℕ) :
    stepProduction block T p₀ n = stepDivergence T p₀ n + deltaV block T p₀ n := rfl

/-- Real-valued per-step dimensionless production $\mathcal{S}_n \in \mathbb{R}$. -/
noncomputable def stepProductionReal [Countable X] [Fintype J] (block : X → J) (T : Kernel X X)
    (p₀ : Measure X) (n : ℕ) : ℝ :=
  stepDivergenceReal T p₀ n + deltaVReal block T p₀ n

lemma stepProductionReal_def [Countable X] [Fintype J] (block : X → J) (T : Kernel X X)
    (p₀ : Measure X) (n : ℕ) :
    stepProductionReal block T p₀ n = stepDivergenceReal T p₀ n + deltaVReal block T p₀ n := rfl

/-- Cumulative dimensionless production $\mathcal{S}^{[0:N)} := \sum_{n=0}^{N-1} \mathcal{S}_n$
in `ℝ≥0∞`. -/
noncomputable def cumProduction [Countable X] [Fintype J] (block : X → J) (T : Kernel X X)
    (p₀ : Measure X) (N : ℕ) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range N, stepProduction block T p₀ n

lemma cumProduction_def [Countable X] [Fintype J] (block : X → J) (T : Kernel X X)
    (p₀ : Measure X) (N : ℕ) :
    cumProduction block T p₀ N = ∑ n ∈ Finset.range N, stepProduction block T p₀ n := rfl

/-- Real-valued cumulative dimensionless production $\mathcal{S}^{[0:N)} \in \mathbb{R}$. -/
noncomputable def cumProductionReal [Countable X] [Fintype J] (block : X → J) (T : Kernel X X)
    (p₀ : Measure X) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, stepProductionReal block T p₀ n

lemma cumProductionReal_def [Countable X] [Fintype J] (block : X → J) (T : Kernel X X)
    (p₀ : Measure X) (N : ℕ) :
    cumProductionReal block T p₀ N = ∑ n ∈ Finset.range N, stepProductionReal block T p₀ n := rfl

/-- Telescoping identity for $\Delta V_n$ in `ℝ≥0∞`: along any antitone trajectory potential,
$\sum_{n=0}^{N-1} \Delta V_n = V(p_0) - V(p_N)$. -/
theorem sum_deltaV_eq_sub [Finite X] [Fintype J] (block : X → J) {T : Kernel X X}
    [IsMarkovKernel T] (hT : IsBlockInvariant block T) (p₀ : Measure X)
    [IsProbabilityMeasure p₀] (N : ℕ) :
    ∑ n ∈ Finset.range N, deltaV block T p₀ n =
      kldPotential block T p₀ (trajectory T p₀ 0) -
        kldPotential block T p₀ (trajectory T p₀ N) := by
  have : Countable X := Finite.to_countable
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, deltaV_def]
    have h0N : kldPotential block T p₀ (trajectory T p₀ N) ≤
        kldPotential block T p₀ (trajectory T p₀ 0) :=
      kldPotential_trajectory_antitone block hT p₀ (Nat.zero_le N)
    have hN1 : kldPotential block T p₀ (trajectory T p₀ (N + 1)) ≤
        kldPotential block T p₀ (trajectory T p₀ N) :=
      kldPotential_trajectory_succ_le block hT p₀ N
    by_cases hN_top : kldPotential block T p₀ (trajectory T p₀ N) = ⊤
    · have h0_top : kldPotential block T p₀ (trajectory T p₀ 0) = ⊤ := top_unique (hN_top ▸ h0N)
      rw [hN_top, h0_top, tsub_self, zero_add]
    · exact tsub_add_tsub_cancel h0N hN1

/-- Cumulative production telescoping identity in `ℝ≥0∞`:
$\mathcal{S}^{[0:N)} = \sum_{n=0}^{N-1} D_n + (V(p_0) - V(p_N))$. -/
theorem cumProduction_eq_sum_stepDivergence_add_sub [Finite X] [Fintype J] (block : X → J)
    {T : Kernel X X} [IsMarkovKernel T] (hT : IsBlockInvariant block T) (p₀ : Measure X)
    [IsProbabilityMeasure p₀] (N : ℕ) :
    cumProduction block T p₀ N =
      (∑ n ∈ Finset.range N, stepDivergence T p₀ n) +
        (kldPotential block T p₀ p₀ - kldPotential block T p₀ (trajectory T p₀ N)) := by
  have : Countable X := Finite.to_countable
  rw [cumProduction_def]
  simp_rw [stepProduction_def, Finset.sum_add_distrib]
  rw [sum_deltaV_eq_sub block hT p₀ N, trajectory_zero]

/-- When $D_n < \infty$ and $V(p_n) < \infty$, `stepProductionReal` coincides with
`(stepProduction block T p₀ n).toReal`. -/
theorem toReal_stepProduction_eq [Finite X] [Fintype J] (block : X → J) {T : Kernel X X}
    [IsMarkovKernel T] (hT : IsBlockInvariant block T) (p₀ : Measure X)
    [IsProbabilityMeasure p₀] {n : ℕ}
    (hfinV : kldPotential block T p₀ (trajectory T p₀ n) ≠ ⊤)
    (hfinD : stepDivergence T p₀ n ≠ ⊤) :
    (stepProduction block T p₀ n).toReal = stepProductionReal block T p₀ n := by
  have : Countable X := Finite.to_countable
  have hle := kldPotential_trajectory_succ_le block hT p₀ n
  have hfinV_succ : kldPotential block T p₀ (trajectory T p₀ (n + 1)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinV hle
  have hfin_dV : deltaV block T p₀ n ≠ ⊤ :=
    ne_top_of_le_ne_top hfinV tsub_le_self
  rw [stepProduction_def, ENNReal.toReal_add hfinD hfin_dV, deltaV_def,
    ENNReal.toReal_sub_of_le hle hfinV, stepProductionReal_def, stepDivergenceReal_def,
    deltaVReal_def]

/-- Real-valued cumulative production telescoping identity when $V(p_0) < \infty$ and each step
divergence $D_n < \infty$ (`0 ≤ n < N`): `cumProductionReal` equals `(cumProduction ...).toReal`
and expands as $\sum_{n=0}^{N-1} D_n + V(p_0) - V(p_N)$. -/
theorem cumProductionReal_eq_sum_stepDivergenceReal_add_sub [Finite X] [Fintype J]
    (block : X → J) {T : Kernel X X} [IsMarkovKernel T] (hT : IsBlockInvariant block T)
    (p₀ : Measure X) [IsProbabilityMeasure p₀]
    (hfinV : kldPotential block T p₀ p₀ ≠ ⊤) {N : ℕ}
    (hfinD : ∀ n < N, stepDivergence T p₀ n ≠ ⊤) :
    cumProductionReal block T p₀ N =
      (∑ n ∈ Finset.range N, stepDivergenceReal T p₀ n) +
        ((kldPotential block T p₀ p₀).toReal -
          (kldPotential block T p₀ (trajectory T p₀ N)).toReal) ∧
    (cumProduction block T p₀ N).toReal = cumProductionReal block T p₀ N := by
  have : Countable X := Finite.to_countable
  refine ⟨?_, ?_⟩
  · rw [cumProductionReal_def]
    simp_rw [stepProductionReal_def, Finset.sum_add_distrib, stepDivergenceReal_def,
      deltaVReal_def]
    congr 1
    clear hfinD
    induction N with
    | zero => simp [trajectory_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  · have hfin_step : ∀ n ∈ Finset.range N, stepProduction block T p₀ n ≠ ⊤ := by
      intro n hn
      have hle : kldPotential block T p₀ (trajectory T p₀ n) ≤ kldPotential block T p₀ p₀ := by
        simpa [trajectory_zero] using kldPotential_trajectory_antitone block hT p₀ (Nat.zero_le n)
      exact ENNReal.add_ne_top.mpr ⟨hfinD n (Finset.mem_range.mp hn),
        ne_top_of_le_ne_top (ne_top_of_le_ne_top hfinV hle) tsub_le_self⟩
    rw [cumProduction_def, ENNReal.toReal_sum hfin_step, cumProductionReal_def]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hle : kldPotential block T p₀ (trajectory T p₀ n) ≤ kldPotential block T p₀ p₀ := by
      simpa [trajectory_zero] using kldPotential_trajectory_antitone block hT p₀ (Nat.zero_le n)
    exact toReal_stepProduction_eq block hT p₀ (ne_top_of_le_ne_top hfinV hle)
      (hfinD n (Finset.mem_range.mp hn))

/-- Per-step nonnegativity in `ℝ≥0∞`: $\mathcal{S}_n \ge 0$. -/
theorem stepProduction_nonneg [Countable X] [Fintype J] (block : X → J) (T : Kernel X X)
    (p₀ : Measure X) (n : ℕ) : 0 ≤ stepProduction block T p₀ n := zero_le

/-- Real-valued per-step second law: $\mathcal{S}_n \ge 0$ when $V(p_n) < \infty$ and
$D_n < \infty$. -/
theorem stepProductionReal_nonneg [Finite X] [Fintype J] (block : X → J) {T : Kernel X X}
    [IsMarkovKernel T] (hT : IsBlockInvariant block T) (p₀ : Measure X)
    [IsProbabilityMeasure p₀] {n : ℕ}
    (hfin : kldPotential block T p₀ (trajectory T p₀ n) ≠ ⊤)
    (hfinD : stepDivergence T p₀ n ≠ ⊤) :
    0 ≤ stepProductionReal block T p₀ n := by
  rw [← toReal_stepProduction_eq block hT p₀ hfin hfinD]
  exact ENNReal.toReal_nonneg

/-- Real-valued cumulative second law: $\mathcal{S}^{[0:N)} \ge 0$ when $V(p_0) < \infty$ and
each $D_n < \infty$ (`0 ≤ n < N`). -/
theorem cumProductionReal_nonneg [Finite X] [Fintype J] (block : X → J) {T : Kernel X X}
    [IsMarkovKernel T] (hT : IsBlockInvariant block T) (p₀ : Measure X)
    [IsProbabilityMeasure p₀] (hfin : kldPotential block T p₀ p₀ ≠ ⊤) {N : ℕ}
    (hfinD : ∀ n < N, stepDivergence T p₀ n ≠ ⊤) :
    0 ≤ cumProductionReal block T p₀ N := by
  rw [cumProductionReal_def]
  refine Finset.sum_nonneg fun n hn ↦ ?_
  have hle : kldPotential block T p₀ (trajectory T p₀ n) ≤ kldPotential block T p₀ p₀ := by
    simpa [trajectory_zero] using kldPotential_trajectory_antitone block hT p₀ (Nat.zero_le n)
  exact stepProductionReal_nonneg block hT p₀ (ne_top_of_le_ne_top hfin hle)
    (hfinD n (Finset.mem_range.mp hn))

/-- Per-step production in physical units:
$\sigma_{\mathrm{rep}}^{(n)} := k_{\mathrm{B}} T\,\mathcal{S}_n$. -/
noncomputable def physStepProduction [Countable X] [Fintype J] (kBT : ℝ) (block : X → J)
    (T : Kernel X X) (p₀ : Measure X) (n : ℕ) : ℝ :=
  kBT * stepProductionReal block T p₀ n

/-- Cumulative production in physical units:
$\Sigma_{\mathrm{rep}}^{(N)} := k_{\mathrm{B}} T\,\mathcal{S}^{[0:N)}$. -/
noncomputable def physCumProduction [Countable X] [Fintype J] (kBT : ℝ) (block : X → J)
    (T : Kernel X X) (p₀ : Measure X) (N : ℕ) : ℝ :=
  kBT * cumProductionReal block T p₀ N

/-- Informational free-energy drop in physical units:
$\Delta F_{\mathrm{info}}^{(n)} := k_{\mathrm{B}} T\,\Delta V_n$. -/
noncomputable def deltaFreeEnergyInfo [Countable X] [Fintype J] (kBT : ℝ) (block : X → J)
    (T : Kernel X X) (p₀ : Measure X) (n : ℕ) : ℝ :=
  kBT * deltaVReal block T p₀ n

/-- Nonnegativity of $\sigma_{\mathrm{rep}}^{(n)}$ when $k_{\mathrm{B}} T \ge 0$,
$V(p_n) < \infty$, and $D_n < \infty$. -/
theorem physStepProduction_nonneg [Finite X] [Fintype J] {kBT : ℝ} (hkBT : 0 ≤ kBT)
    (block : X → J) {T : Kernel X X} [IsMarkovKernel T] (hT : IsBlockInvariant block T)
    (p₀ : Measure X) [IsProbabilityMeasure p₀] {n : ℕ}
    (hfin : kldPotential block T p₀ (trajectory T p₀ n) ≠ ⊤)
    (hfinD : stepDivergence T p₀ n ≠ ⊤) :
    0 ≤ physStepProduction kBT block T p₀ n :=
  mul_nonneg hkBT (stepProductionReal_nonneg block hT p₀ hfin hfinD)

/-- Nonnegativity of $\Sigma_{\mathrm{rep}}^{(N)}$ when $k_{\mathrm{B}} T \ge 0$,
$V(p_0) < \infty$, and each $D_n < \infty$ (`0 ≤ n < N`). -/
theorem physCumProduction_nonneg [Finite X] [Fintype J] {kBT : ℝ} (hkBT : 0 ≤ kBT)
    (block : X → J) {T : Kernel X X} [IsMarkovKernel T] (hT : IsBlockInvariant block T)
    (p₀ : Measure X) [IsProbabilityMeasure p₀] (hfin : kldPotential block T p₀ p₀ ≠ ⊤) {N : ℕ}
    (hfinD : ∀ n < N, stepDivergence T p₀ n ≠ ⊤) :
    0 ≤ physCumProduction kBT block T p₀ N :=
  mul_nonneg hkBT (cumProductionReal_nonneg block hT p₀ hfin hfinD)

/-- Nonnegativity of $\Delta F_{\mathrm{info}}^{(n)}$ when $k_{\mathrm{B}} T \ge 0$ and
$V(p_n) < \infty$. -/
theorem deltaFreeEnergyInfo_nonneg [Finite X] [Fintype J] {kBT : ℝ} (hkBT : 0 ≤ kBT)
    (block : X → J) {T : Kernel X X} [IsMarkovKernel T] (hT : IsBlockInvariant block T)
    (p₀ : Measure X) [IsProbabilityMeasure p₀] {n : ℕ}
    (hfin : kldPotential block T p₀ (trajectory T p₀ n) ≠ ⊤) :
    0 ≤ deltaFreeEnergyInfo kBT block T p₀ n :=
  mul_nonneg hkBT (deltaVReal_nonneg block hT p₀ hfin)

/-- In `ℝ≥0∞`, $\mathcal{S}_n = 0$ if and only if both $D_n = 0$ and $\Delta V_n = 0$. -/
theorem stepProduction_eq_zero_iff [Countable X] [Fintype J] (block : X → J) (T : Kernel X X)
    (p₀ : Measure X) (n : ℕ) :
    stepProduction block T p₀ n = 0 ↔
      stepDivergence T p₀ n = 0 ∧ deltaV block T p₀ n = 0 := by
  rw [stepProduction_def, add_eq_zero]

/-- In `ℝ≥0∞`, $\mathcal{S}_n > 0$ iff $D_n \neq 0$ or $\Delta V_n \neq 0$. -/
theorem stepProduction_pos_iff [Countable X] [Fintype J] (block : X → J) (T : Kernel X X)
    (p₀ : Measure X) (n : ℕ) :
    0 < stepProduction block T p₀ n ↔
      stepDivergence T p₀ n ≠ 0 ∨ deltaV block T p₀ n ≠ 0 := by
  rw [pos_iff_ne_zero, ne_eq, stepProduction_eq_zero_iff, not_and_or]

/-- Moreover, $\mathcal{S}_n = 0$ implies $p_n = p_{n+1}$ (stationarity at step $n$) and
$V(p_{n+1}) = V(p_n)$. -/
theorem stepProduction_eq_zero_iff_stationary [Finite X] [Fintype J] (block : X → J)
    {T : Kernel X X} [IsMarkovKernel T] (p₀ : Measure X) [IsProbabilityMeasure p₀] (n : ℕ) :
    stepProduction block T p₀ n = 0 ↔
      stepDivergence T p₀ n = 0 ∧
      kldPotential block T p₀ (trajectory T p₀ (n + 1)) =
        kldPotential block T p₀ (trajectory T p₀ n) := by
  have : Countable X := Finite.to_countable
  rw [stepProduction_eq_zero_iff]
  constructor
  · rintro ⟨hD, _⟩
    refine ⟨hD, ?_⟩
    have hstat : trajectory T p₀ n = trajectory T p₀ (n + 1) := by
      have : IsProbabilityMeasure (trajectory T p₀ n) := inferInstance
      have : IsProbabilityMeasure (trajectory T p₀ (n + 1)) := inferInstance
      exact klDiv_eq_zero_iff.mp hD
    rw [← hstat]
  · rintro ⟨hD, heq⟩
    exact ⟨hD, by rw [deltaV_def, heq, tsub_self]⟩

/-- Real-valued equality characterization when $V(p_n) < \infty$ and $D_n < \infty$:
$\mathcal{S}_n.\mathrm{toReal} = 0$ iff $D_n = 0$ and $\Delta V_n = 0$. -/
theorem stepProductionReal_eq_zero_iff [Finite X] [Fintype J] (block : X → J) {T : Kernel X X}
    [IsMarkovKernel T] (hT : IsBlockInvariant block T) (p₀ : Measure X)
    [IsProbabilityMeasure p₀] {n : ℕ}
    (hfinV : kldPotential block T p₀ (trajectory T p₀ n) ≠ ⊤)
    (hfinD : stepDivergence T p₀ n ≠ ⊤) :
    stepProductionReal block T p₀ n = 0 ↔
      stepDivergence T p₀ n = 0 ∧ deltaVReal block T p₀ n = 0 := by
  rw [stepProductionReal_def, stepDivergenceReal_def,
    add_eq_zero_iff_of_nonneg ENNReal.toReal_nonneg (deltaVReal_nonneg block hT p₀ hfinV),
    ENNReal.toReal_eq_zero_iff, or_iff_left hfinD]

/-- Real-valued strictness characterization when $V(p_n) < \infty$ and $D_n < \infty$:
$\mathcal{S}_n.\mathrm{toReal} > 0$ iff $D_n \neq 0$ or $\Delta V_n.\mathrm{toReal} \neq 0$. -/
theorem stepProductionReal_pos_iff [Finite X] [Fintype J] (block : X → J) {T : Kernel X X}
    [IsMarkovKernel T] (hT : IsBlockInvariant block T) (p₀ : Measure X)
    [IsProbabilityMeasure p₀] {n : ℕ}
    (hfinV : kldPotential block T p₀ (trajectory T p₀ n) ≠ ⊤)
    (hfinD : stepDivergence T p₀ n ≠ ⊤) :
    0 < stepProductionReal block T p₀ n ↔
      stepDivergence T p₀ n ≠ 0 ∨ deltaVReal block T p₀ n ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (stepProductionReal_nonneg block hT p₀ hfinV hfinD),
    ne_comm, ne_eq, stepProductionReal_eq_zero_iff block hT p₀ hfinV hfinD, not_and_or]

end MinimalSecondLaw

end Papers.arxiv_2508_19894
