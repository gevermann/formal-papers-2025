module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter W. Glynn and Zeyu Zheng, "A Regeneration-based a Posteriori Error Bound for a Markov Chain
Stationary Distribution Truncation Algorithm", arXiv:2505.03157v1,
https://arxiv.org/abs/2505.03157v1. Original paper copyright (c) 2025 Peter W. Glynn and Zeyu Zheng,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2505_03157.ExcursionTimes

/-!
# Single-Excursion Bounds, Geometric Tail Decay, and Theorem 1

Formalizes the single-excursion bounds `(18)` (`\eqref{eq216}`), Strong Markov excursion bounds
`(19)` (`\eqref{eq217}`), geometric tail contraction `(20)`–`(21)` (`\eqref{eq218}`,
`\eqref{eq219}`), and Theorem 1 (`\label{thm1}`, `thm1_cycle_cost_upper_bound`,
`thm1_cycle_time_upper_bound`) from Section 2 (`lines 391–451`) of
`main.tex` (`arXiv:2505.03157`).

## Main declarations

* `Papers.«arxiv-2505.03157».eq216_single_excursion_bound`,
  `Papers.«arxiv-2505.03157».single_excursion_bound_self`: single-excursion bounds `(18)` from
  `x ∈ A \ {z}` and from `z` (including the direct exterior-exit term `h₁(z)`).
* `Papers.«arxiv-2505.03157».eq217_excursion_i_bound`: Strong Markov excursion bound `(19)`.
* `Papers.«arxiv-2505.03157».truncDelta_le_one`,
  `Papers.«arxiv-2505.03157».eq218_tail_contraction_of_pos`,
  `Papers.«arxiv-2505.03157».eq218_tail_contraction`,
  `Papers.«arxiv-2505.03157».eq219_tail_geom_bound`: tail contraction `(20)` and `(21)`.
* `Papers.«arxiv-2505.03157».thm1_cycle_cost_upper_bound`,
  `Papers.«arxiv-2505.03157».thm1_cycle_cost_upper_bound_of_ext_zero`,
  `Papers.«arxiv-2505.03157».thm1_cycle_time_upper_bound`,
  `Papers.«arxiv-2505.03157».thm1_cycle_time_upper_bound_of_ext_zero`: Theorem 1 cycle upper
  bounds and exact unadjusted specializations when `h₁(z) = 0` or `h₂(z) = 0`.

## Source correspondence

* Section 2 (`lines 391–451`), equations `(18)`–`(21)` (`\eqref{eq216}`–`\eqref{eq219}`), and
  Theorem 1 (`\label{thm1}`) of `main.tex` (`arXiv:2505.03157`).

## Formalization notes

* In `lines 442–449` (`\label{thm1}`), the direct exterior-exit contribution from `z` into `Aᶜ`
  (`h₁(z)` and `h₂(z)`) is omitted when `P(z, Aᶜ) > 0`. `thm1_cycle_cost_upper_bound` and
  `thm1_cycle_time_upper_bound` prove the universally valid bounds `kappaUpper` and
  `kappaUpperTime`, and `thm1_cycle_cost_upper_bound_of_ext_zero` /
  `thm1_cycle_time_upper_bound_of_ext_zero` recover the paper's exact displayed formulas whenever
  `h₁(z) = 0` or `h₂(z) = 0`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Set
open TauCeti.Probability
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2505_03157

section MainBounds

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
variable (κ : Kernel S S) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]

private lemma measurableSet_piLE_lt_min {z : S} {A : Set S} (hA : MeasurableSet A) (j : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) j]
      {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)} := by
  have h1 : MeasurableSet[Filtration.piLE j] {ω | returnTime z ω ≤ (j : WithTop ℕ)} := by
    simpa only [Nat.cast_withTop] using isStoppingTime_returnTime z j
  have h2 : MeasurableSet[Filtration.piLE j] {ω | exitTime A ω ≤ (j : WithTop ℕ)} := by
    simpa only [Nat.cast_withTop] using isStoppingTime_exitTime hA j
  have heq : {ω : ℕ → S | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)} =
      {ω | returnTime z ω ≤ (j : WithTop ℕ)}ᶜ ∩ {ω | exitTime A ω ≤ (j : WithTop ℕ)}ᶜ := by
    ext ω; simp [lt_min_iff]
  rw [heq]
  exact h1.compl.inter h2.compl

private lemma setLIntegral_eval_succ_of_piLE {x : S} (j : ℕ)
    {B : Set (ℕ → S)} (hB : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) j] B)
    {C : Set S} (hC : MeasurableSet C) (g : S → ℝ≥0∞) :
    ∫⁻ ω in B ∩ (fun ω : ℕ → S ↦ ω (j + 1)) ⁻¹' C, g (ω (j + 1))
        ∂markovChainLaw (Measure.dirac x) κ =
      ∫⁻ ω in B, κ.transitionOp (C.indicator g) (ω j)
        ∂markovChainLaw (Measure.dirac x) κ := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hBm : MeasurableSet B := (Filtration.piLE (X := fun _ : ℕ ↦ S)).le j _ hB
  have hBC : MeasurableSet (B ∩ (fun ω : ℕ → S ↦ ω (j + 1)) ⁻¹' C) :=
    hBm.inter (hC.preimage (measurable_pi_apply (j + 1)))
  rw [setLIntegral_eq_tsum_subtype (· ∈ C) hBC (j + 1) g (Set.to_countable _)
    (ae_of_all _ fun _ hω ↦ hω.2)]
  have hmeas_y : ∀ y : {s : S // s ∈ C}, Measurable fun ω : ℕ → S ↦ κ (ω j) {y.1} := fun y ↦
    (Kernel.measurable_coe κ (measurableSet_singleton y.1)).comp (measurable_pi_apply j)
  have hterm : ∀ y : {s : S // s ∈ C},
      markovChainLaw (Measure.dirac x) κ
          {ω | ω ∈ B ∩ (fun ω : ℕ → S ↦ ω (j + 1)) ⁻¹' C ∧ ω (j + 1) = y.1} * g y.1 =
        ∫⁻ ω in B, κ (ω j) {y.1} * g y.1 ∂markovChainLaw (Measure.dirac x) κ := fun y ↦ by
    have hset : {ω : ℕ → S | ω ∈ B ∩ (fun ω : ℕ → S ↦ ω (j + 1)) ⁻¹' C ∧ ω (j + 1) = y.1} =
        B ∩ (fun ω : ℕ → S ↦ ω (j + 1)) ⁻¹' {y.1} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ y.2⟩, h2⟩⟩
    rw [hset,
      Measure.markovChainLaw_inter_preimage_eval_succ _ κ j hB (measurableSet_singleton y.1),
      ← lintegral_mul_const (g y.1) (hmeas_y y)]
  simp_rw [hterm]
  have _ : Countable {s : S // s ∈ C} := (Set.to_countable C).to_subtype
  rw [← lintegral_tsum fun y : {s : S // s ∈ C} ↦ ((hmeas_y y).mul_const (g y.1)).aemeasurable]
  refine setLIntegral_congr_fun hBm fun ω _ ↦ ?_
  rw [Kernel.transitionOp_apply, lintegral_countable',
    tsum_subtype C (fun s ↦ κ (ω j) {s} * g s)]
  refine tsum_congr fun s ↦ ?_
  by_cases hs : s ∈ C
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, mul_comm]
  · simp [hs]

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space satisfying `IsLyapunovAdmissible`, the single-excursion expected cost from
`x : TruncInterior z A` is bounded by
`ENNReal.ofReal (truncInvMulVec κ z hadm.finite_trunc (fun y ↦ r y.1 + h₁ y.1) x)`. -/
theorem eq216_single_excursion_bound {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂) (x : TruncInterior z A) :
    ∫⁻ ω, excursionCostSum A K z r 0 ω ∂markovChainLaw (Measure.dirac x.1) κ ≤
      ENNReal.ofReal
        (truncInvMulVec κ z hadm.finite_trunc (fun y ↦ r y.1 + h₁ y.1) x) := by
  classical
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  let _ := truncFintype z hadm.finite_trunc
  have hA : MeasurableSet A := hadm.finite_trunc.countable.measurableSet
  have hK : MeasurableSet K := hadm.finite_core.countable.measurableSet
  let Fhit : (ℕ → S) → ℝ≥0∞ := fun η ↦
    ∑' k : ℕ, if (k : WithTop ℕ) < hitTime K η then ENNReal.ofReal (r (η k)) else 0
  have hFhit_meas : Measurable Fhit := Measurable.tsum fun k ↦
    Measurable.ite (measurableSet_lt measurable_const (measurable_hitTime hK))
      ((measurable_of_countable fun s ↦ ENNReal.ofReal (r s)).comp (measurable_pi_apply k))
      measurable_const
  let B : ℕ → Set (ℕ → S) := fun j ↦
    {ω | (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)}
  let E : ℕ → Set (ℕ → S) := fun j ↦ B j ∩ (fun ω : ℕ → S ↦ ω (j + 1)) ⁻¹' Aᶜ
  let part1 : (ℕ → S) → ℝ≥0∞ := fun ω ↦
    ∑' j : ℕ, (B j).indicator
      (fun ω ↦ if _ : ω j ∈ A \ {z} then ENNReal.ofReal (r (ω j)) else 0) ω
  let part2 : (ℕ → S) → ℝ≥0∞ := fun ω ↦
    ∑' j : ℕ, (E j).indicator (fun ω ↦ Fhit ((shift S)^[j + 1] ω)) ω
  have hpart1_meas : Measurable part1 := Measurable.tsum fun j ↦
    ((measurable_of_countable fun s : S ↦
      if _ : s ∈ A \ {z} then ENNReal.ofReal (r s) else 0).comp (measurable_pi_apply j)).indicator
        (measurableSet_lt_min_returnTime_exitTime z hA j)
  have hEm : ∀ j, MeasurableSet (E j) := fun j ↦
    (measurableSet_lt_min_returnTime_exitTime z hA j).inter
      (hA.compl.preimage (measurable_pi_apply (j + 1)))
  have hsplit : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x.1) κ,
      excursionCostSum A K z r 0 ω ≤ part1 ω + part2 ω := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x.1] with ω hω₀
    have hsplit_sum : excursionCostSum A K z r 0 ω =
        (∑' k : ℕ, if (k : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)
          then ENNReal.ofReal (r (ω k)) else 0) +
        (∑' k : ℕ, if exitTime A ω ≤ (k : WithTop ℕ) ∧
            (k : WithTop ℕ) < min (excursionReturn A K 1 ω) (returnTime z ω)
          then ENNReal.ofReal (r (ω k)) else 0) := by
      rw [excursionCostSum_def, ← tsum_add]
      refine tsum_congr fun k ↦ ?_
      have h0le : excursionReturn A K 0 ω ≤ (k : WithTop ℕ) := bot_le
      have hle_min : min (returnTime z ω) (exitTime A ω) ≤
          min (excursionReturn A K 1 ω) (returnTime z ω) :=
        le_min ((min_le_right _ _).trans (excursionExit_succ_le_excursionReturn_succ A K 0 ω))
          (min_le_left _ _)
      by_cases hk1 : (k : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)
      · have hnot : ¬ (exitTime A ω ≤ (k : WithTop ℕ) ∧
            (k : WithTop ℕ) < min (excursionReturn A K 1 ω) (returnTime z ω)) :=
          fun h ↦ not_lt.mpr h.1 (lt_of_lt_of_le hk1 (min_le_right _ _))
        rw [ite_eq_left ⟨h0le, lt_of_lt_of_le hk1 hle_min⟩, ite_eq_left hk1,
          ite_eq_right hnot, add_zero]
      · rw [ite_eq_right hk1]
        simp only [zero_add]
        by_cases hk2 : (k : WithTop ℕ) < min (excursionReturn A K 1 ω) (returnTime z ω)
        · have hk_tau : (k : WithTop ℕ) < returnTime z ω :=
            lt_of_lt_of_le hk2 (min_le_right _ _)
          have hk_T : exitTime A ω ≤ (k : WithTop ℕ) := by
            by_contra hlt
            exact hk1 (lt_min hk_tau (not_le.mp hlt))
          rw [ite_eq_left ⟨h0le, hk2⟩, ite_eq_left ⟨hk_T, hk2⟩]
        · rw [ite_eq_right fun h ↦ hk2 h.2, ite_eq_right fun h ↦ hk2 h.2]
    rw [hsplit_sum]
    refine add_le_add ?_ ?_
    · refine tsum_le_tsum fun k ↦ ?_
      by_cases hk : (k : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)
      · have hmem : ω k ∈ A \ {z} := by
          rcases k with _ | k
          · exact hω₀ ▸ x.2
          · rw [lt_min_returnTime_exitTime_iff] at hk
            exact ⟨hk.1 (k + 1) le_rfl, hk.2 (k + 1) ⟨by omega, le_rfl⟩⟩
        rw [ite_eq_left hk, Set.indicator_of_mem hk, dite_eq_left hmem]
      · rw [ite_eq_right hk, Set.indicator_of_notMem hk]
    · by_cases hT : exitTime A ω < returnTime z ω
      · have hTne : exitTime A ω ≠ ⊤ := ne_top_of_lt hT
        obtain ⟨m, hm⟩ := withTop_ne_top_iff_exists_natCast.mp hTne
        have hm0 : m ≠ 0 := fun h0 ↦
          apply_mem_compl_of_exitTime_eq (hm.trans (by simp [h0])) (hω₀ ▸ x.2.1)
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hjE : ω ∈ E j := by
          refine ⟨lt_min (lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self j)) (hm ▸ hT))
            (hm ▸ Nat.cast_lt.mpr (Nat.lt_succ_self j)),
            apply_mem_compl_of_exitTime_eq (Nat.cast_withTop (j + 1) ▸ hm)⟩
        have hΓ1 : excursionReturn A K 1 ω =
            ((j + 1 : ℕ) : WithTop ℕ) + hitTime K ((shift S)^[j + 1] ω) := by
          rw [excursionReturn_one, hittingStrictAfter_of_eq_coe K _ hm,
            hittingAfter_succ_eq_add_shift]
          congr 1
          exact hittingAfter_one_eq_hitTime fun hKmem ↦
            hjE.2 (hadm.core_subset (by simpa [shift_iterate_apply] using hKmem))
        refine le_trans ?_ (Summable.le_tsum CompleteLattice.summable j fun _ _ ↦ zero_le)
        rw [Set.indicator_of_mem hjE]
        have hle_shift : (∑' k : ℕ, if exitTime A ω ≤ (k : WithTop ℕ) ∧
              (k : WithTop ℕ) < min (excursionReturn A K 1 ω) (returnTime z ω)
            then ENNReal.ofReal (r (ω k)) else 0) ≤
            ∑' k : ℕ, if ((j + 1 : ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ) ∧
              (k : WithTop ℕ) < ((j + 1 : ℕ) : WithTop ℕ) + hitTime K ((shift S)^[j + 1] ω)
            then ENNReal.ofReal (r (ω k)) else 0 := by
          refine tsum_le_tsum fun k ↦ ?_
          by_cases hk : exitTime A ω ≤ (k : WithTop ℕ) ∧
              (k : WithTop ℕ) < min (excursionReturn A K 1 ω) (returnTime z ω)
          · have hk' : ((j + 1 : ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ) ∧
                (k : WithTop ℕ) < ((j + 1 : ℕ) : WithTop ℕ) + hitTime K ((shift S)^[j + 1] ω) :=
              ⟨hm ▸ hk.1, hΓ1 ▸ lt_of_lt_of_le hk.2 (min_le_left _ _)⟩
            rw [ite_eq_left hk, ite_eq_left hk']
          · rw [ite_eq_right hk]; exact zero_le
        refine hle_shift.trans (le_of_eq ?_)
        dsimp only [Fhit]
        refine tsum_eq_tsum_of_ne_zero_bij (fun ⟨t, _⟩ ↦ (j + 1) + t)
          (fun _ _ h ↦ Subtype.ext (Nat.add_left_cancel h)) ?_ ?_
        · intro k hk
          simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hk
          obtain ⟨⟨hge, hlt⟩, hne⟩ := hk
          have hge' : j + 1 ≤ k := Nat.cast_le.mp hge
          have hsub : ((k - (j + 1) : ℕ) : WithTop ℕ) < hitTime K ((shift S)^[j + 1] ω) := by
            rcases eq_or_ne (hitTime K ((shift S)^[j + 1] ω)) ⊤ with htop | hne'
            · rw [htop, Nat.cast_withTop]; exact WithTop.coe_lt_top _
            · obtain ⟨d, hd⟩ := withTop_ne_top_iff_exists_natCast.mp hne'
              rw [hd, ← Nat.cast_add, Nat.cast_lt] at hlt
              rw [hd, Nat.cast_lt]; omega
          refine ⟨⟨k - (j + 1), ?_⟩, by simp [Nat.add_sub_of_le hge']⟩
          simp only [Function.mem_support, ne_eq, ite_eq_left hsub, shift_iterate_apply,
            Nat.add_comm (k - (j + 1)) (j + 1), Nat.add_sub_of_le hge']
          exact hne
        · intro ⟨t, ht⟩
          simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at ht
          have hlt' : (((j + 1) + t : ℕ) : WithTop ℕ) <
              ((j + 1 : ℕ) : WithTop ℕ) + hitTime K ((shift S)^[j + 1] ω) := by
            rcases eq_or_ne (hitTime K ((shift S)^[j + 1] ω)) ⊤ with htop | hne'
            · rw [htop, WithTop.add_top, Nat.cast_withTop]; exact WithTop.coe_lt_top _
            · obtain ⟨d, hd⟩ := withTop_ne_top_iff_exists_natCast.mp hne'
              have ht1 := ht.1
              rw [hd, Nat.cast_lt] at ht1
              rw [hd, ← Nat.cast_add, Nat.cast_lt]; omega
          rw [ite_eq_left ⟨Nat.cast_le.mpr (Nat.le_add_right _ _), hlt'⟩,
            ite_eq_left ht.1, shift_iterate_apply, Nat.add_comm t (j + 1)]
      · have hzero : (∑' k : ℕ, if exitTime A ω ≤ (k : WithTop ℕ) ∧
            (k : WithTop ℕ) < min (excursionReturn A K 1 ω) (returnTime z ω)
            then ENNReal.ofReal (r (ω k)) else 0) = 0 :=
          tsum_eq_zero_iff.mpr fun k ↦
            ite_eq_right fun ⟨hge, hlt⟩ ↦
              hT (lt_of_le_of_lt hge (lt_of_lt_of_le hlt (min_le_right _ _)))
        rw [hzero]; exact zero_le
  have hint1 : ∫⁻ ω, part1 ω ∂markovChainLaw (Measure.dirac x.1) κ =
      ENNReal.ofReal (truncInvMulVec κ z hadm.finite_trunc (truncRestrict z A r) x) :=
    (truncInvMulVec_eq_lintegral κ z hadm.finite_trunc (fun y ↦ hadm.nonneg_cost y.1) x).symm
  have hint2 : ∫⁻ ω, part2 ω ∂markovChainLaw (Measure.dirac x.1) κ ≤
      ENNReal.ofReal (truncInvMulVec κ z hadm.finite_trunc (truncRestrict z A h₁) x) := by
    dsimp only [part2]
    have hmeas_p2 : ∀ j : ℕ,
        Measurable fun ω : ℕ → S ↦ (E j).indicator (fun ω ↦ Fhit ((shift S)^[j + 1] ω)) ω :=
      fun j ↦ (hFhit_meas.comp (measurable_shift_iterate (j + 1))).indicator (hEm j)
    rw [lintegral_tsum fun j ↦ (hmeas_p2 j).aemeasurable]
    have hle_j : ∀ j : ℕ,
        ∫⁻ ω, (E j).indicator (fun ω ↦ Fhit ((shift S)^[j + 1] ω)) ω
            ∂markovChainLaw (Measure.dirac x.1) κ ≤
          ∫⁻ ω, (B j).indicator (fun ω ↦
            if _ : ω j ∈ A \ {z} then ENNReal.ofReal (h₁ (ω j)) else 0) ω
              ∂markovChainLaw (Measure.dirac x.1) κ := fun j ↦ by
      have hEj_pi : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) (j + 1)] (E j) :=
        ((Filtration.piLE (X := fun _ : ℕ ↦ S)).mono (Nat.le_succ j) _
          (measurableSet_piLE_lt_min hA j)).inter ((Filtration.adapted_piLE (j + 1)) hA.compl)
      rw [lintegral_indicator (hEm j), setLIntegral_shift_iterate κ (j + 1) hEj_pi hFhit_meas]
      calc ∫⁻ ω in E j, (∫⁻ η, Fhit η ∂markovChainLaw (Measure.dirac (ω (j + 1))) κ)
              ∂markovChainLaw (Measure.dirac x.1) κ
          ≤ ∫⁻ ω in E j, ENNReal.ofReal (g₁ (ω (j + 1))) ∂markovChainLaw (Measure.dirac x.1) κ :=
            setLIntegral_mono' (hEm j) fun ω _ ↦ eq213_lyapunov_cost_bound κ hadm (ω (j + 1))
        _ = ∫⁻ ω in B j, κ.transitionOp (Aᶜ.indicator fun y ↦ ENNReal.ofReal (g₁ y)) (ω j)
              ∂markovChainLaw (Measure.dirac x.1) κ :=
            setLIntegral_eval_succ_of_piLE κ j (measurableSet_piLE_lt_min hA j) hA.compl
              (fun y ↦ ENNReal.ofReal (g₁ y))
        _ ≤ ∫⁻ ω in B j, (if _ : ω j ∈ A \ {z} then ENNReal.ofReal (h₁ (ω j)) else 0)
              ∂markovChainLaw (Measure.dirac x.1) κ := by
            refine setLIntegral_mono_ae' (measurableSet_lt_min_returnTime_exitTime z hA j) ?_
            filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x.1] with ω hω₀ hBj
            have hmem : ω j ∈ A \ {z} := by
              rcases j with _ | j
              · exact hω₀ ▸ x.2
              · dsimp only [B, Set.mem_ofPred_eq] at hBj
                rw [lt_min_returnTime_exitTime_iff] at hBj
                exact ⟨hBj.1 (j + 1) le_rfl, hBj.2 (j + 1) ⟨by omega, le_rfl⟩⟩
            rw [dite_eq_left hmem,
              transitionOp_indicator_ofReal κ hadm.nonneg_lyap₁ (hadm.summable_ext₁ _ hmem.1)]
            exact ENNReal.ofReal_le_ofReal (hadm.ext₁ _ hmem.1)
        _ = ∫⁻ ω, (B j).indicator (fun ω ↦
              if _ : ω j ∈ A \ {z} then ENNReal.ofReal (h₁ (ω j)) else 0) ω
                ∂markovChainLaw (Measure.dirac x.1) κ :=
            (lintegral_indicator (measurableSet_lt_min_returnTime_exitTime z hA j) _).symm
    refine (tsum_le_tsum hle_j).trans (le_of_eq ?_)
    have hmeas_b : ∀ j : ℕ, Measurable fun ω : ℕ → S ↦
        (B j).indicator (fun ω ↦ if _ : ω j ∈ A \ {z} then ENNReal.ofReal (h₁ (ω j)) else 0) ω :=
      fun j ↦ ((measurable_of_countable fun s : S ↦
        if _ : s ∈ A \ {z} then ENNReal.ofReal (h₁ s) else 0).comp
          (measurable_pi_apply j)).indicator (measurableSet_lt_min_returnTime_exitTime z hA j)
    rw [← lintegral_tsum fun j ↦ (hmeas_b j).aemeasurable]
    exact (truncInvMulVec_eq_lintegral κ z hadm.finite_trunc (fun y ↦ hadm.nonneg_ext₁ y.1) x).symm
  have hnn_r : 0 ≤ truncInvMulVec κ z hadm.finite_trunc (truncRestrict z A r) x :=
    truncInvMulVec_nonneg κ z hadm.finite_trunc (truncInv_nonneg κ z hadm.finite_trunc)
      (fun y ↦ hadm.nonneg_cost y.1) x
  have hnn_h : 0 ≤ truncInvMulVec κ z hadm.finite_trunc (truncRestrict z A h₁) x :=
    truncInvMulVec_nonneg κ z hadm.finite_trunc (truncInv_nonneg κ z hadm.finite_trunc)
      (fun y ↦ hadm.nonneg_ext₁ y.1) x
  calc ∫⁻ ω, excursionCostSum A K z r 0 ω ∂markovChainLaw (Measure.dirac x.1) κ
      ≤ ∫⁻ ω, (part1 ω + part2 ω) ∂markovChainLaw (Measure.dirac x.1) κ :=
        lintegral_mono_ae hsplit
    _ = ∫⁻ ω, part1 ω ∂markovChainLaw (Measure.dirac x.1) κ +
          ∫⁻ ω, part2 ω ∂markovChainLaw (Measure.dirac x.1) κ :=
        lintegral_add_left hpart1_meas _
    _ ≤ ENNReal.ofReal (truncInvMulVec κ z hadm.finite_trunc (truncRestrict z A r) x) +
          ENNReal.ofReal (truncInvMulVec κ z hadm.finite_trunc (truncRestrict z A h₁) x) :=
        add_le_add (le_of_eq hint1) hint2
    _ = ENNReal.ofReal (truncInvMulVec κ z hadm.finite_trunc (fun y ↦ r y.1 + h₁ y.1) x) := by
        rw [← ENNReal.ofReal_add hnn_r hnn_h, ← truncInvMulVec_add]; rfl

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space satisfying `IsLyapunovAdmissible`, the single-excursion expected cost started from the
regeneration state `z` is bounded by
`ENNReal.ofReal (r z + h₁ z + truncNuInvMul κ z hadm.finite_trunc (fun y ↦ r y.1 + h₁ y.1))`,
including the direct exterior-exit contribution `h₁(z)`. -/
theorem single_excursion_bound_self {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂) :
    ∫⁻ ω, excursionCostSum A K z r 0 ω ∂markovChainLaw (Measure.dirac z) κ ≤
      ENNReal.ofReal (r z + h₁ z +
        truncNuInvMul κ z hadm.finite_trunc (fun y ↦ r y.1 + h₁ y.1)) := by
  classical
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  let _ := truncFintype z hadm.finite_trunc
  have hA : MeasurableSet A := hadm.finite_trunc.countable.measurableSet
  have hK : MeasurableSet K := hadm.finite_core.countable.measurableSet
  have hzA : z ∈ A := hadm.mem_trunc
  let Fexc : (ℕ → S) → ℝ≥0∞ := excursionCostSum A K z r 0
  let Fhit : (ℕ → S) → ℝ≥0∞ := fun η ↦
    ∑' k : ℕ, if (k : WithTop ℕ) < hitTime K η then ENNReal.ofReal (r (η k)) else 0
  have hFexc_meas : Measurable Fexc := measurable_excursionCostSum hA hK z r 0
  have hFhit_meas : Measurable Fhit := Measurable.tsum fun k ↦
    Measurable.ite (measurableSet_lt measurable_const (measurable_hitTime hK))
      ((measurable_of_countable fun s ↦ ENNReal.ofReal (r s)).comp (measurable_pi_apply k))
      measurable_const
  let E_int : Set (ℕ → S) := (fun ω : ℕ → S ↦ ω 1) ⁻¹' (A \ {z})
  let E_ext : Set (ℕ → S) := (fun ω : ℕ → S ↦ ω 1) ⁻¹' Aᶜ
  have hEint_pi : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) 1] E_int :=
    (Filtration.adapted_piLE 1) (hA.diff (measurableSet_singleton z))
  have hEext_pi : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) 1] E_ext :=
    (Filtration.adapted_piLE 1) hA.compl
  have hEint_m : MeasurableSet E_int := (Filtration.piLE (X := fun _ : ℕ ↦ S)).le 1 _ hEint_pi
  have hEext_m : MeasurableSet E_ext := (Filtration.piLE (X := fun _ : ℕ ↦ S)).le 1 _ hEext_pi
  have hsplit : ∀ᵐ ω ∂markovChainLaw (Measure.dirac z) κ,
      excursionCostSum A K z r 0 ω ≤
        ENNReal.ofReal (r z) +
          E_int.indicator (fun ω ↦ Fexc ((shift S)^[1] ω)) ω +
          E_ext.indicator (fun ω ↦ Fhit ((shift S)^[1] ω)) ω := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ z] with ω hω₀
    rw [excursionCostSum_def, tsum_eq_zero_add' CompleteLattice.summable]
    have h0lt : ((0 : ℕ) : WithTop ℕ) < min (excursionReturn A K 1 ω) (returnTime z ω) :=
      lt_min (lt_of_lt_of_le (Nat.cast_lt.mpr zero_lt_one) (coe_le_excursionReturn A K 1 ω))
        (lt_of_lt_of_le (Nat.cast_lt.mpr zero_lt_one) (one_le_returnTime z ω))
    rw [ite_eq_left ⟨bot_le, h0lt⟩, hω₀, add_assoc]
    refine add_le_add_right ?_ _
    by_cases h1z : ω 1 = z
    · have htau1 : returnTime z ω = (1 : WithTop ℕ) :=
        le_antisymm (by
          change hittingAfter (fun k ω ↦ ω k) {z} 1 ω ≤ ((1 : ℕ) : WithTop ℕ)
          rw [Nat.cast_withTop, hittingAfter_le_iff]
          exact ⟨1, ⟨le_rfl, le_rfl⟩, h1z⟩) (one_le_returnTime z ω)
      have hzero : (∑' k : ℕ, if excursionReturn A K 0 ω ≤ ((k + 1 : ℕ) : WithTop ℕ) ∧
          ((k + 1 : ℕ) : WithTop ℕ) < min (excursionReturn A K 1 ω) (returnTime z ω)
          then ENNReal.ofReal (r (ω (k + 1))) else 0) = 0 :=
        tsum_eq_zero_iff.mpr fun k ↦
          ite_eq_right fun ⟨_, hlt⟩ ↦ by
            have hlt1 : ((k + 1 : ℕ) : WithTop ℕ) < ((1 : ℕ) : WithTop ℕ) := by
              simpa only [Nat.cast_one, ← htau1] using lt_of_lt_of_le hlt (min_le_right _ _)
            have := Nat.cast_lt.mp hlt1
            omega
      rw [hzero]; exact zero_le
    · by_cases h1A : ω 1 ∈ A
      · have hmem : ω ∈ E_int := ⟨h1A, h1z⟩
        have hnot : ω ∉ E_ext := fun h ↦ h h1A
        rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, add_zero]
        have hΓ1 : excursionReturn A K 1 ω =
            (1 : WithTop ℕ) + excursionReturn A K 1 ((shift S)^[1] ω) :=
          excursionReturn_one_eq_one_add_shift (hω₀ ▸ hzA) h1A
        have htau : returnTime z ω = (1 : WithTop ℕ) + returnTime z ((shift S)^[1] ω) := by
          simpa only [Nat.cast_one] using returnTime_eq_add_shift (m := 1)
            ((lt_returnTime_iff z 1 ω).mpr fun k ⟨hk1, hk2⟩ ↦ by
              have : k = 1 := by omega
              rwa [this])
        dsimp only [Fexc]
        rw [excursionCostSum_def]
        refine le_of_eq (tsum_congr fun k ↦ ?_)
        have h1d_eq : ∀ d : ℕ, (1 : WithTop ℕ) + (d : WithTop ℕ) = ((1 + d : ℕ) : WithTop ℕ) :=
          fun d ↦ by rw [Nat.cast_add, Nat.cast_one]
        have hiff : ((k + 1 : ℕ) : WithTop ℕ) <
            min (excursionReturn A K 1 ω) (returnTime z ω) ↔
            (k : WithTop ℕ) <
              min (excursionReturn A K 1 ((shift S)^[1] ω)) (returnTime z ((shift S)^[1] ω)) := by
          rw [hΓ1, htau, lt_min_iff, lt_min_iff]
          constructor <;> rintro ⟨ha, hb⟩ <;> refine ⟨?_, ?_⟩
          · rcases eq_or_ne (excursionReturn A K 1 ((shift S)^[1] ω)) ⊤ with htop | hne
            · rw [htop, Nat.cast_withTop]; exact WithTop.coe_lt_top _
            · obtain ⟨d, hd⟩ := withTop_ne_top_iff_exists_natCast.mp hne
              rw [hd, h1d_eq d, Nat.cast_lt] at ha
              rw [hd, Nat.cast_lt]; omega
          · rcases eq_or_ne (returnTime z ((shift S)^[1] ω)) ⊤ with htop | hne
            · rw [htop, Nat.cast_withTop]; exact WithTop.coe_lt_top _
            · obtain ⟨d, hd⟩ := withTop_ne_top_iff_exists_natCast.mp hne
              rw [hd, h1d_eq d, Nat.cast_lt] at hb
              rw [hd, Nat.cast_lt]; omega
          · rcases eq_or_ne (excursionReturn A K 1 ((shift S)^[1] ω)) ⊤ with htop | hne
            · rw [htop, WithTop.add_top, Nat.cast_withTop]; exact WithTop.coe_lt_top _
            · obtain ⟨d, hd⟩ := withTop_ne_top_iff_exists_natCast.mp hne
              rw [hd, Nat.cast_lt] at ha
              rw [hd, h1d_eq d, Nat.cast_lt]; omega
          · rcases eq_or_ne (returnTime z ((shift S)^[1] ω)) ⊤ with htop | hne
            · rw [htop, WithTop.add_top, Nat.cast_withTop]; exact WithTop.coe_lt_top _
            · obtain ⟨d, hd⟩ := withTop_ne_top_iff_exists_natCast.mp hne
              rw [hd, Nat.cast_lt] at hb
              rw [hd, h1d_eq d, Nat.cast_lt]; omega
        by_cases hk : (k : WithTop ℕ) <
            min (excursionReturn A K 1 ((shift S)^[1] ω)) (returnTime z ((shift S)^[1] ω))
        · rw [ite_eq_left ⟨bot_le, hiff.mpr hk⟩, ite_eq_left ⟨bot_le, hk⟩, shift_iterate_apply]
        · rw [ite_eq_right fun h ↦ hk (hiff.mp h.2), ite_eq_right fun h ↦ hk h.2]
      · have hmem : ω ∈ E_ext := h1A
        have hnot : ω ∉ E_int := fun h ↦ h1A h.1
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem]
        simp only [zero_add]
        have hT1 : exitTime A ω = ((1 : ℕ) : WithTop ℕ) := by
          refine le_antisymm ?_ ?_
          · rw [exitTime_def, Nat.cast_withTop, hittingAfter_le_iff]
            exact ⟨1, ⟨Nat.zero_le _, le_rfl⟩, h1A⟩
          · have h0 : ((0 : ℕ) : WithTop ℕ) < exitTime A ω :=
              (lt_exitTime_iff A 0 ω).mpr fun k hk ↦ by
                rw [Nat.le_zero.mp hk, hω₀]; exact hzA
            rcases eq_or_ne (exitTime A ω) ⊤ with htop | hne
            · rw [htop]; exact le_top
            · obtain ⟨m, hm⟩ := withTop_ne_top_iff_exists_natCast.mp hne
              rw [hm, Nat.cast_lt] at h0
              rw [hm, Nat.cast_le]; omega
        have hΓ1 : excursionReturn A K 1 ω =
            ((1 : ℕ) : WithTop ℕ) + hitTime K ((shift S)^[1] ω) := by
          rw [excursionReturn_one, hittingStrictAfter_of_eq_coe K _ hT1,
            hittingAfter_succ_eq_add_shift]
          congr 1
          exact hittingAfter_one_eq_hitTime fun hKmem ↦ h1A (hadm.core_subset hKmem)
        dsimp only [Fhit]
        refine tsum_le_tsum fun k ↦ ?_
        by_cases hk : (k : WithTop ℕ) < hitTime K ((shift S)^[1] ω)
        · rw [ite_eq_left hk, shift_iterate_apply]
          split_ifs
          · exact le_rfl
          · exact zero_le
        · rw [ite_eq_right hk]
          refine le_of_eq (ite_eq_right fun ⟨_, hlt⟩ ↦ hk ?_)
          have hlt' := lt_of_lt_of_le hlt (min_le_left _ _)
          rw [hΓ1] at hlt'
          rcases eq_or_ne (hitTime K ((shift S)^[1] ω)) ⊤ with htop | hne
          · rw [htop, Nat.cast_withTop]; exact WithTop.coe_lt_top _
          · obtain ⟨d, hd⟩ := withTop_ne_top_iff_exists_natCast.mp hne
            rw [hd, ← Nat.cast_add, Nat.cast_lt] at hlt'
            rw [hd, Nat.cast_lt]; omega
  have hint_int : ∫⁻ ω, E_int.indicator (fun ω ↦ Fexc ((shift S)^[1] ω)) ω
        ∂markovChainLaw (Measure.dirac z) κ ≤
      ENNReal.ofReal (truncNuInvMul κ z hadm.finite_trunc (fun y ↦ r y.1 + h₁ y.1)) := by
    rw [lintegral_indicator hEint_m, setLIntegral_shift_iterate κ 1 hEint_pi hFexc_meas]
    let g_int : S → ℝ≥0∞ := fun s ↦
      if h : s ∈ A \ {z} then
        ENNReal.ofReal (truncInvMulVec κ z hadm.finite_trunc (fun y ↦ r y.1 + h₁ y.1) ⟨s, h⟩)
      else 0
    have hle : ∫⁻ ω in E_int, (∫⁻ η, Fexc η ∂markovChainLaw (Measure.dirac (ω 1)) κ)
          ∂markovChainLaw (Measure.dirac z) κ ≤
        ∫⁻ ω in E_int, g_int (ω 1) ∂markovChainLaw (Measure.dirac z) κ :=
      setLIntegral_mono' hEint_m fun ω hω ↦ by
        have hω' : ω 1 ∈ A \ {z} := hω
        dsimp only [g_int]
        rw [dite_eq_left hω']
        exact eq216_single_excursion_bound κ hadm ⟨ω 1, hω'⟩
    refine hle.trans (le_of_eq ?_)
    have hpi0 : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) 0] Set.univ := MeasurableSet.univ
    have hset : Set.univ ∩ (fun ω : ℕ → S ↦ ω (0 + 1)) ⁻¹' (A \ {z}) = E_int := Set.univ_inter _
    rw [← hset]
    change ∫⁻ ω in Set.univ ∩ (fun ω : ℕ → S ↦ ω (0 + 1)) ⁻¹' (A \ {z}), g_int (ω (0 + 1))
        ∂markovChainLaw (Measure.dirac z) κ = _
    rw [setLIntegral_eval_succ_of_piLE κ 0 hpi0 (hA.diff (measurableSet_singleton z)) g_int,
      Measure.restrict_univ,
      lintegral_congr_ae (by
        filter_upwards [markovChainLaw_dirac_ae_apply_zero κ z] with ω hω₀; rw [hω₀]),
      MeasureTheory.lintegral_const, measure_univ, mul_one, Kernel.transitionOp_apply,
      lintegral_countable', truncNuInvMul_def]
    conv_rhs => rw [tsum_fintype]
    rw [ENNReal.ofReal_sum_of_nonneg]
    · have htsum : ∑' y : TruncInterior z A, g_int y.1 * κ z {y.1} =
          ∑ y : TruncInterior z A,
            ENNReal.ofReal (truncNu κ z A y *
              truncInvMulVec κ z hadm.finite_trunc (fun w ↦ r w.1 + h₁ w.1) y) := by
        rw [tsum_fintype]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hnn : 0 ≤ truncNu κ z A y := truncNu_apply κ z A y ▸ transProb_nonneg κ z y.1
        rw [ENNReal.ofReal_mul hnn, truncNu_apply, ofReal_transProb, mul_comm]
        dsimp only [g_int]
        rw [dite_eq_left y.2]
      rw [← htsum, tsum_subtype (A \ {z}) (fun s ↦ g_int s * κ z {s})]
      refine tsum_congr fun s ↦ ?_
      by_cases hs : s ∈ A \ {z}
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
      · simp [hs]
    · intro y _
      exact mul_nonneg (truncNu_apply κ z A y ▸ transProb_nonneg κ z y.1)
        (truncInvMulVec_nonneg κ z hadm.finite_trunc (truncInv_nonneg κ z hadm.finite_trunc)
          (fun w ↦ add_nonneg (hadm.nonneg_cost w.1) (hadm.nonneg_ext₁ w.1)) y)
  have hint_ext : ∫⁻ ω, E_ext.indicator (fun ω ↦ Fhit ((shift S)^[1] ω)) ω
        ∂markovChainLaw (Measure.dirac z) κ ≤ ENNReal.ofReal (h₁ z) := by
    rw [lintegral_indicator hEext_m, setLIntegral_shift_iterate κ 1 hEext_pi hFhit_meas]
    have hle : ∫⁻ ω in E_ext, (∫⁻ η, Fhit η ∂markovChainLaw (Measure.dirac (ω 1)) κ)
          ∂markovChainLaw (Measure.dirac z) κ ≤
        ∫⁻ ω in E_ext, ENNReal.ofReal (g₁ (ω 1)) ∂markovChainLaw (Measure.dirac z) κ :=
      setLIntegral_mono' hEext_m fun ω _ ↦ eq213_lyapunov_cost_bound κ hadm (ω 1)
    refine hle.trans ?_
    have hpi0 : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) 0] Set.univ := MeasurableSet.univ
    have hset : Set.univ ∩ (fun ω : ℕ → S ↦ ω (0 + 1)) ⁻¹' Aᶜ = E_ext := Set.univ_inter _
    rw [← hset]
    change ∫⁻ ω in Set.univ ∩ (fun ω : ℕ → S ↦ ω (0 + 1)) ⁻¹' Aᶜ, ENNReal.ofReal (g₁ (ω (0 + 1)))
        ∂markovChainLaw (Measure.dirac z) κ ≤ _
    rw [setLIntegral_eval_succ_of_piLE κ 0 hpi0 hA.compl (fun s ↦ ENNReal.ofReal (g₁ s)),
      Measure.restrict_univ,
      lintegral_congr_ae (by
        filter_upwards [markovChainLaw_dirac_ae_apply_zero κ z] with ω hω₀; rw [hω₀]),
      MeasureTheory.lintegral_const, measure_univ, mul_one,
      transitionOp_indicator_ofReal κ hadm.nonneg_lyap₁ (hadm.summable_ext₁ z hzA)]
    exact ENNReal.ofReal_le_ofReal (hadm.ext₁ z hzA)
  have hnn_nu : 0 ≤ truncNuInvMul κ z hadm.finite_trunc (fun y ↦ r y.1 + h₁ y.1) :=
    truncNuInvMul_nonneg κ z hadm.finite_trunc (truncInv_nonneg κ z hadm.finite_trunc)
      (fun y ↦ add_nonneg (hadm.nonneg_cost y.1) (hadm.nonneg_ext₁ y.1))
  have hm1 : Measurable (E_int.indicator fun ω ↦ Fexc ((shift S)^[1] ω)) :=
    (hFexc_meas.comp (measurable_shift_iterate 1)).indicator hEint_m
  have hadd_eq : ∫⁻ ω, (ENNReal.ofReal (r z) +
        E_int.indicator (fun ω ↦ Fexc ((shift S)^[1] ω)) ω +
        E_ext.indicator (fun ω ↦ Fhit ((shift S)^[1] ω)) ω)
          ∂markovChainLaw (Measure.dirac z) κ =
      ENNReal.ofReal (r z) +
        ∫⁻ ω, E_int.indicator (fun ω ↦ Fexc ((shift S)^[1] ω)) ω
          ∂markovChainLaw (Measure.dirac z) κ +
        ∫⁻ ω, E_ext.indicator (fun ω ↦ Fhit ((shift S)^[1] ω)) ω
          ∂markovChainLaw (Measure.dirac z) κ := by
    rw [lintegral_add_left (f := fun ω ↦ ENNReal.ofReal (r z) +
          E_int.indicator (fun ω ↦ Fexc ((shift S)^[1] ω)) ω)
        (measurable_const.add hm1),
      lintegral_add_left (f := fun _ ↦ ENNReal.ofReal (r z)) measurable_const,
      MeasureTheory.lintegral_const, measure_univ, mul_one]
  calc ∫⁻ ω, excursionCostSum A K z r 0 ω ∂markovChainLaw (Measure.dirac z) κ
      ≤ ∫⁻ ω, (ENNReal.ofReal (r z) +
          E_int.indicator (fun ω ↦ Fexc ((shift S)^[1] ω)) ω +
          E_ext.indicator (fun ω ↦ Fhit ((shift S)^[1] ω)) ω)
            ∂markovChainLaw (Measure.dirac z) κ := lintegral_mono_ae hsplit
    _ = ENNReal.ofReal (r z) +
          ∫⁻ ω, E_int.indicator (fun ω ↦ Fexc ((shift S)^[1] ω)) ω
            ∂markovChainLaw (Measure.dirac z) κ +
          ∫⁻ ω, E_ext.indicator (fun ω ↦ Fhit ((shift S)^[1] ω)) ω
            ∂markovChainLaw (Measure.dirac z) κ := hadd_eq
    _ ≤ ENNReal.ofReal (r z) +
          ENNReal.ofReal (truncNuInvMul κ z hadm.finite_trunc (fun y ↦ r y.1 + h₁ y.1)) +
          ENNReal.ofReal (h₁ z) :=
        add_le_add (add_le_add_right hint_int _) hint_ext
    _ = ENNReal.ofReal (r z + h₁ z +
          truncNuInvMul κ z hadm.finite_trunc (fun y ↦ r y.1 + h₁ y.1)) := by
        rw [← ENNReal.ofReal_add (hadm.nonneg_cost z) hnn_nu,
          ← ENNReal.ofReal_add (add_nonneg (hadm.nonneg_cost z) hnn_nu) (hadm.nonneg_ext₁ z)]
        congr 1; ring

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space satisfying `IsLyapunovAdmissible`, any initial state `x : S`, and any `i : ℕ`, the
expected cost of excursion `i + 1` before returning to `z` is bounded by
`ENNReal.ofReal (kPrimeNorm z A K (truncInvMulVec κ z hadm.finite_trunc (fun y ↦ r y.1 + h₁ y.1)))`
times `markovChainLaw (Measure.dirac x) κ {ω | excursionReturn A K (i + 1) ω < returnTime z ω}`. -/
theorem eq217_excursion_i_bound {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂) (x : S) (i : ℕ) :
    ∫⁻ ω, (if excursionReturn A K (i + 1) ω < returnTime z ω then
        excursionCostSum A K z r (i + 1) ω else 0) ∂markovChainLaw (Measure.dirac x) κ ≤
      ENNReal.ofReal
        (kPrimeNorm z A K
          (truncInvMulVec κ z hadm.finite_trunc (fun y ↦ r y.1 + h₁ y.1))) *
      markovChainLaw (Measure.dirac x) κ
        {ω | excursionReturn A K (i + 1) ω < returnTime z ω} := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hA : MeasurableSet A := hadm.finite_trunc.countable.measurableSet
  have hK : MeasurableSet K := hadm.finite_core.countable.measurableSet
  let σ := excursionReturn A K (i + 1)
  have hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) σ :=
    isStoppingTime_excursionReturn hA hK (i + 1)
  let E : Set (ℕ → S) := {ω | σ ω < returnTime z ω}
  have hE_σ : MeasurableSet[hσ.measurableSpace] E :=
    measurableSet_lt_of_isStoppingTime hσ (isStoppingTime_returnTime z)
  have hEm : MeasurableSet E := hσ.measurableSpace_le _ hE_σ
  have hE_sub : E ∩ {ω | σ ω ≠ ⊤} = E :=
    Set.inter_eq_left.mpr fun ω hω ↦ ne_top_of_lt hω
  let Fexc : (ℕ → S) → ℝ≥0∞ := excursionCostSum A K z r 0
  have hFexc_meas : Measurable Fexc := measurable_excursionCostSum hA hK z r 0
  have hshift_eq : ∀ ω ∈ E,
      excursionCostSum A K z r (i + 1) ω =
        Fexc (stoppedValue (fun n ↦ (shift S)^[n]) σ ω) := fun ω hω ↦ by
    obtain ⟨m, hm⟩ := withTop_ne_top_iff_exists_natCast.mp (show σ ω ≠ ⊤ from ne_top_of_lt hω)
    rw [stoppedValue_of_eq (Nat.cast_withTop m ▸ hm)]
    have hm' : excursionReturn A K (i + 1) ω = (m : WithTop ℕ) := hm
    have hΓ2 := excursionReturn_succ_succ_eq_add_shift hadm.core_subset i hm'
    have hlt_tau : (m : WithTop ℕ) < returnTime z ω :=
      hm ▸ (show σ ω < returnTime z ω from hω)
    have htau := returnTime_eq_add_shift hlt_tau
    simp only [excursionCostSum_def, Fexc]
    refine tsum_eq_tsum_of_ne_zero_bij (fun ⟨t, _⟩ ↦ m + t)
      (fun _ _ h ↦ Subtype.ext (Nat.add_left_cancel h)) ?_ ?_
    · intro k hk
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hk
      obtain ⟨⟨hge, hlt⟩, hne⟩ := hk
      have hge' : m ≤ k := Nat.cast_le.mp (hm' ▸ hge)
      have hlt' : ((k - m : ℕ) : WithTop ℕ) <
          min (excursionReturn A K 1 ((shift S)^[m] ω)) (returnTime z ((shift S)^[m] ω)) := by
        rw [hΓ2, htau, lt_min_iff] at hlt
        rw [lt_min_iff]
        constructor
        · rcases eq_or_ne (excursionReturn A K 1 ((shift S)^[m] ω)) ⊤ with htop | hne'
          · rw [htop, Nat.cast_withTop]; exact WithTop.coe_lt_top _
          · obtain ⟨d, hd⟩ := withTop_ne_top_iff_exists_natCast.mp hne'
            have h1 := hlt.1; rw [hd, ← Nat.cast_add, Nat.cast_lt] at h1
            rw [hd, Nat.cast_lt]; omega
        · rcases eq_or_ne (returnTime z ((shift S)^[m] ω)) ⊤ with htop | hne'
          · rw [htop, Nat.cast_withTop]; exact WithTop.coe_lt_top _
          · obtain ⟨d, hd⟩ := withTop_ne_top_iff_exists_natCast.mp hne'
            have h2 := hlt.2; rw [hd, ← Nat.cast_add, Nat.cast_lt] at h2
            rw [hd, Nat.cast_lt]; omega
      have hcond : excursionReturn A K 0 ((shift S)^[m] ω) ≤ ((k - m : ℕ) : WithTop ℕ) ∧
          ((k - m : ℕ) : WithTop ℕ) <
            min (excursionReturn A K (0 + 1) ((shift S)^[m] ω))
              (returnTime z ((shift S)^[m] ω)) :=
        ⟨bot_le, hlt'⟩
      refine ⟨⟨k - m, ?_⟩, by simp [Nat.add_sub_of_le hge']⟩
      simp only [Function.mem_support, ne_eq, ite_eq_left hcond, shift_iterate_apply,
        Nat.add_comm (k - m) m, Nat.add_sub_of_le hge']
      exact hne
    · intro ⟨t, ht⟩
      dsimp only
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at ht
      have hge_mt : excursionReturn A K (i + 1) ω ≤ ((m + t : ℕ) : WithTop ℕ) := by
        rw [hm']; exact Nat.cast_le.mpr (Nat.le_add_right m t)
      have hlt' : ((m + t : ℕ) : WithTop ℕ) <
          min (excursionReturn A K (i + 2) ω) (returnTime z ω) := by
        rw [hΓ2, htau, lt_min_iff]
        have ht1 := lt_of_lt_of_le ht.1.2 (min_le_left _ _)
        have ht2 := lt_of_lt_of_le ht.1.2 (min_le_right _ _)
        constructor
        · rcases eq_or_ne (excursionReturn A K 1 ((shift S)^[m] ω)) ⊤ with htop | hne'
          · rw [htop, WithTop.add_top, Nat.cast_withTop]; exact WithTop.coe_lt_top _
          · obtain ⟨d, hd⟩ := withTop_ne_top_iff_exists_natCast.mp hne'
            rw [hd, Nat.cast_lt] at ht1; rw [hd, ← Nat.cast_add, Nat.cast_lt]; omega
        · rcases eq_or_ne (returnTime z ((shift S)^[m] ω)) ⊤ with htop | hne'
          · rw [htop, WithTop.add_top, Nat.cast_withTop]; exact WithTop.coe_lt_top _
          · obtain ⟨d, hd⟩ := withTop_ne_top_iff_exists_natCast.mp hne'
            rw [hd, Nat.cast_lt] at ht2; rw [hd, ← Nat.cast_add, Nat.cast_lt]; omega
      rw [ite_eq_left ⟨hge_mt, hlt'⟩, ite_eq_left ht.1, shift_iterate_apply, Nat.add_comm t m]
  calc ∫⁻ ω, (if σ ω < returnTime z ω then excursionCostSum A K z r (i + 1) ω else 0)
        ∂markovChainLaw (Measure.dirac x) κ
      = ∫⁻ ω in E, excursionCostSum A K z r (i + 1) ω ∂markovChainLaw (Measure.dirac x) κ := by
        rw [← lintegral_indicator hEm]
        exact lintegral_congr fun ω ↦ by
          by_cases h : σ ω < returnTime z ω <;> simp [E, h]
    _ = ∫⁻ ω in E ∩ {ω | σ ω ≠ ⊤}, Fexc (stoppedValue (fun n ↦ (shift S)^[n]) σ ω)
          ∂markovChainLaw (Measure.dirac x) κ := by
        rw [hE_sub]; exact setLIntegral_congr_fun hEm hshift_eq
    _ = ∫⁻ ω in E ∩ {ω | σ ω ≠ ⊤},
          (∫⁻ η, Fexc η ∂markovChainLaw (Measure.dirac (stoppedValue (fun n ω ↦ ω n) σ ω)) κ)
            ∂markovChainLaw (Measure.dirac x) κ :=
        setLIntegral_stoppedValue_shift_iterate κ hσ hE_σ hFexc_meas
    _ ≤ ∫⁻ _ in E, ENNReal.ofReal
          (kPrimeNorm z A K
            (truncInvMulVec κ z hadm.finite_trunc (fun y ↦ r y.1 + h₁ y.1)))
          ∂markovChainLaw (Measure.dirac x) κ := by
        rw [hE_sub]
        refine setLIntegral_mono' hEm fun ω hω ↦ ?_
        obtain ⟨m, hm⟩ := withTop_ne_top_iff_exists_natCast.mp (show σ ω ≠ ⊤ from ne_top_of_lt hω)
        have hmemK : ω m ∈ K \ {z} :=
          apply_mem_core_diff_of_excursionReturn_succ_lt hm hω
        have hmemA : ω m ∈ A \ {z} := ⟨hadm.core_subset hmemK.1, hmemK.2⟩
        rw [stoppedValue_of_eq (Nat.cast_withTop m ▸ hm)]
        refine (eq216_single_excursion_bound κ hadm ⟨ω m, hmemA⟩).trans ?_
        exact ENNReal.ofReal_le_ofReal
          ((le_abs_self _).trans
            (abs_le_kPrimeNorm z hadm.finite_trunc _ (x := ⟨ω m, hmemA⟩) hmemK.1))
    _ = ENNReal.ofReal
          (kPrimeNorm z A K
            (truncInvMulVec κ z hadm.finite_trunc (fun y ↦ r y.1 + h₁ y.1))) *
        markovChainLaw (Measure.dirac x) κ E := by
        rw [MeasureTheory.setLIntegral_const]

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A`, `truncDelta κ z hA K ≤ 1`. -/
theorem truncDelta_le_one {z : S} {A K : Set S} (hA : A.Finite) :
    truncDelta κ z hA K ≤ 1 := by
  by_cases hne : {x : TruncInterior z A | x.1 ∈ K}.Nonempty
  · obtain ⟨x, hx⟩ := hne
    exact (truncDelta_le κ z hA hx).trans (truncInvMulVec_ret_le_one κ hA x)
  · rw [truncDelta_eq_one_of_empty κ z hA hne]

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space, finite `A` with `z ∈ A`, `K ⊆ A`, any initial state `x : S`, and `i : ℕ`,
`P_x(Γ_{i+2} < τ(z)) ≤ ENNReal.ofReal (1 - truncDelta κ z hA K) * P_x(Γ_{i+1} < τ(z))`. -/
theorem eq218_tail_contraction_of_pos {z : S} {A K : Set S} (hA : A.Finite) (hzA : z ∈ A)
    (hKA : K ⊆ A) (x : S) (i : ℕ) :
    markovChainLaw (Measure.dirac x) κ
        {ω | excursionReturn A K (i + 2) ω < returnTime z ω} ≤
      ENNReal.ofReal (1 - truncDelta κ z hA K) *
        markovChainLaw (Measure.dirac x) κ
          {ω | excursionReturn A K (i + 1) ω < returnTime z ω} := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hAm : MeasurableSet A := hA.countable.measurableSet
  have hKm : MeasurableSet K := (hA.subset hKA).countable.measurableSet
  let σ := excursionReturn A K (i + 1)
  have hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) σ :=
    isStoppingTime_excursionReturn hAm hKm (i + 1)
  let E : Set (ℕ → S) := {ω | σ ω < returnTime z ω}
  have hE_σ : MeasurableSet[hσ.measurableSpace] E :=
    measurableSet_lt_of_isStoppingTime hσ (isStoppingTime_returnTime z)
  have hEm : MeasurableSet E := hσ.measurableSpace_le _ hE_σ
  let B : Set (ℕ → S) := {η | exitTime A η < returnTime z η}
  have hBm : MeasurableSet B := measurableSet_lt (measurable_exitTime hAm) (measurable_returnTime z)
  have hsub : {ω : ℕ → S | excursionReturn A K (i + 2) ω < returnTime z ω} ⊆
      E ∩ {ω | σ ω ≠ ⊤} ∩ stoppedValue (fun n ↦ (shift S)^[n]) σ ⁻¹' B := by
    intro ω hω
    have hlt1 : σ ω < returnTime z ω := lt_of_le_of_lt (excursionReturn_le_succ A K (i + 1) ω) hω
    have hne : σ ω ≠ ⊤ := ne_top_of_lt hlt1
    obtain ⟨m, hm⟩ := withTop_ne_top_iff_exists_natCast.mp hne
    refine ⟨⟨hlt1, hne⟩, ?_⟩
    simp only [Set.mem_preimage, B, Set.mem_ofPred_eq,
      stoppedValue_of_eq (Nat.cast_withTop m ▸ hm)]
    have hT : excursionExit A K (i + 2) ω < returnTime z ω :=
      lt_of_le_of_lt (excursionExit_succ_le_excursionReturn_succ A K (i + 1) ω) hω
    rw [excursionExit_succ_succ_eq_add_shift hKA i hm,
      returnTime_eq_add_shift (hm ▸ hlt1)] at hT
    rcases eq_or_ne (exitTime A ((shift S)^[m] ω)) ⊤ with htop1 | hne1
    · rw [htop1, WithTop.add_top] at hT; exact absurd hT (not_lt_of_ge le_top)
    · obtain ⟨a, ha⟩ := withTop_ne_top_iff_exists_natCast.mp hne1
      rcases eq_or_ne (returnTime z ((shift S)^[m] ω)) ⊤ with htop2 | hne2
      · rw [htop2, ha, Nat.cast_withTop]; exact WithTop.coe_lt_top _
      · obtain ⟨b, hb⟩ := withTop_ne_top_iff_exists_natCast.mp hne2
        rw [ha, hb, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_lt] at hT
        rw [ha, hb, Nat.cast_lt]; omega
  calc markovChainLaw (Measure.dirac x) κ
        {ω | excursionReturn A K (i + 2) ω < returnTime z ω}
      ≤ markovChainLaw (Measure.dirac x) κ
          (E ∩ {ω | σ ω ≠ ⊤} ∩ stoppedValue (fun n ↦ (shift S)^[n]) σ ⁻¹' B) :=
        measure_mono hsub
    _ = ∫⁻ ω in E ∩ {ω | σ ω ≠ ⊤},
          markovChainLaw (Measure.dirac (stoppedValue (fun n ω ↦ ω n) σ ω)) κ B
            ∂markovChainLaw (Measure.dirac x) κ :=
        Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate _ κ hσ hE_σ hBm
    _ ≤ ∫⁻ _ in E, ENNReal.ofReal (1 - truncDelta κ z hA K)
          ∂markovChainLaw (Measure.dirac x) κ := by
        rw [Set.inter_eq_left.mpr fun ω hω ↦ ne_top_of_lt hω]
        refine setLIntegral_mono' hEm fun ω hω ↦ ?_
        obtain ⟨m, hm⟩ := withTop_ne_top_iff_exists_natCast.mp (show σ ω ≠ ⊤ from ne_top_of_lt hω)
        have hmemK := apply_mem_core_diff_of_excursionReturn_succ_lt hm hω
        have hmemA : ω m ∈ A \ {z} := ⟨hKA hmemK.1, hmemK.2⟩
        rw [stoppedValue_of_eq (Nat.cast_withTop m ▸ hm),
          prob_exitTime_lt_returnTime_of_mem_diff κ hA hzA ⟨ω m, hmemA⟩]
        exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (truncDelta_le κ z hA hmemK.1) 1)
    _ = ENNReal.ofReal (1 - truncDelta κ z hA K) *
          markovChainLaw (Measure.dirac x) κ E := by
        rw [MeasureTheory.setLIntegral_const]

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space, finite `A` with `z ∈ A`, `K ⊆ A`, `x ∈ K \ {z}`, and `i : ℕ`,
`P_x(Γ_{i+1} < τ(z)) ≤ ENNReal.ofReal (1 - truncDelta κ z hA K) * P_x(Γ_i < τ(z))`. -/
theorem eq218_tail_contraction {z : S} {A K : Set S} (hA : A.Finite) (hzA : z ∈ A)
    (hKA : K ⊆ A) {x : S} (hx : x ∈ K \ {z}) (i : ℕ) :
    markovChainLaw (Measure.dirac x) κ
        {ω | excursionReturn A K (i + 1) ω < returnTime z ω} ≤
      ENNReal.ofReal (1 - truncDelta κ z hA K) *
        markovChainLaw (Measure.dirac x) κ
          {ω | excursionReturn A K i ω < returnTime z ω} := by
  cases i with
  | zero =>
    have huniv : {ω : ℕ → S | excursionReturn A K 0 ω < returnTime z ω} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, excursionReturn_zero]
      exact lt_of_lt_of_le (Nat.cast_lt.mpr zero_lt_one) (one_le_returnTime z ω)
    rw [huniv, measure_univ, mul_one]
    have hsub : {ω : ℕ → S | excursionReturn A K 1 ω < returnTime z ω} ⊆
        {ω : ℕ → S | exitTime A ω < returnTime z ω} := fun ω hω ↦
      lt_of_le_of_lt (excursionExit_succ_le_excursionReturn_succ A K 0 ω) hω
    have hmemA : x ∈ A \ {z} := ⟨hKA hx.1, hx.2⟩
    exact (measure_mono hsub).trans <| by
      rw [prob_exitTime_lt_returnTime_of_mem_diff κ hA hzA ⟨x, hmemA⟩]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (truncDelta_le κ z hA hx.1) 1)
  | succ i => exact eq218_tail_contraction_of_pos κ hA hzA hKA x i

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space, finite `A` with `z ∈ A`, `K ⊆ A`, and `i : ℕ`, geometric tail bound
`P_z(Γ_{i+1} < τ(z)) ≤ ENNReal.ofReal ((1 - truncBeta κ z hA) * (1 - truncDelta κ z hA K) ^ i)`.
-/
theorem eq219_tail_geom_bound {z : S} {A K : Set S} (hA : A.Finite) (hzA : z ∈ A)
    (hKA : K ⊆ A) (i : ℕ) :
    markovChainLaw (Measure.dirac z) κ
        {ω | excursionReturn A K (i + 1) ω < returnTime z ω} ≤
      ENNReal.ofReal ((1 - truncBeta κ z hA) * (1 - truncDelta κ z hA K) ^ i) := by
  induction i with
  | zero =>
    rw [pow_zero, mul_one, ← prob_exitTime_lt_returnTime_self κ hA hzA]
    exact measure_mono fun ω hω ↦
      lt_of_le_of_lt (excursionExit_succ_le_excursionReturn_succ A K 0 ω) hω
  | succ i ih =>
    have h1d : 0 ≤ 1 - truncDelta κ z hA K := sub_nonneg.mpr (truncDelta_le_one κ hA)
    calc markovChainLaw (Measure.dirac z) κ
          {ω | excursionReturn A K (i + 2) ω < returnTime z ω}
        ≤ ENNReal.ofReal (1 - truncDelta κ z hA K) *
            markovChainLaw (Measure.dirac z) κ
              {ω | excursionReturn A K (i + 1) ω < returnTime z ω} :=
          eq218_tail_contraction_of_pos κ hA hzA hKA z i
      _ ≤ ENNReal.ofReal (1 - truncDelta κ z hA K) *
            ENNReal.ofReal ((1 - truncBeta κ z hA) * (1 - truncDelta κ z hA K) ^ i) :=
          mul_le_mul_right ih _
      _ = ENNReal.ofReal ((1 - truncBeta κ z hA) * (1 - truncDelta κ z hA K) ^ (i + 1)) := by
          rw [← ENNReal.ofReal_mul h1d]; congr 1; ring

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space satisfying `IsLyapunovAdmissible` and `0 < truncDelta κ z hadm.finite_trunc K`, the
expected cycle cost from `z` is bounded by
`ENNReal.ofReal (kappaUpper κ z hadm.finite_trunc K r h₁)`. -/
theorem thm1_cycle_cost_upper_bound {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂)
    (hδ : 0 < truncDelta κ z hadm.finite_trunc K) :
    ∫⁻ ω, cycleCostSum z r ω ∂markovChainLaw (Measure.dirac z) κ ≤
      ENNReal.ofReal (kappaUpper κ z hadm.finite_trunc K r h₁) := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hA : MeasurableSet A := hadm.finite_trunc.countable.measurableSet
  have hK : MeasurableSet K := hadm.finite_core.countable.measurableSet
  have hzA : z ∈ A := hadm.mem_trunc
  have hmeas_i : ∀ i : ℕ, Measurable fun ω : ℕ → S ↦
      if excursionReturn A K i ω < returnTime z ω then excursionCostSum A K z r i ω else 0 :=
    fun i ↦ Measurable.ite
      (measurableSet_lt (isStoppingTime_excursionReturn hA hK i).measurable'
        (measurable_returnTime z))
      (measurable_excursionCostSum hA hK z r i) measurable_const
  simp_rw [eq215_cycle_decomposition A K z r]
  rw [lintegral_tsum fun i ↦ (hmeas_i i).aemeasurable, tsum_eq_zero_add' CompleteLattice.summable]
  have h0_eq : ∫⁻ ω, (if excursionReturn A K 0 ω < returnTime z ω then
        excursionCostSum A K z r 0 ω else 0) ∂markovChainLaw (Measure.dirac z) κ =
      ∫⁻ ω, excursionCostSum A K z r 0 ω ∂markovChainLaw (Measure.dirac z) κ :=
    lintegral_congr fun ω ↦ ite_eq_left <|
      lt_of_lt_of_le (Nat.cast_lt.mpr zero_lt_one) (one_le_returnTime z ω)
  let M := kPrimeNorm z A K (truncInvMulVec κ z hadm.finite_trunc fun y ↦ r y.1 + h₁ y.1)
  have hM : 0 ≤ M := kPrimeNorm_nonneg z A K _
  have h1b : 0 ≤ 1 - truncBeta κ z hadm.finite_trunc :=
    sub_nonneg.mpr (truncBeta_le_one κ z hadm.finite_trunc)
  have h1d_nn : 0 ≤ 1 - truncDelta κ z hadm.finite_trunc K :=
    sub_nonneg.mpr (truncDelta_le_one κ hadm.finite_trunc)
  have h1d_lt : 1 - truncDelta κ z hadm.finite_trunc K < 1 := by linarith
  have htail : ∑' i : ℕ, ∫⁻ ω, (if excursionReturn A K (i + 1) ω < returnTime z ω then
        excursionCostSum A K z r (i + 1) ω else 0) ∂markovChainLaw (Measure.dirac z) κ ≤
      ENNReal.ofReal
        (((1 - truncBeta κ z hadm.finite_trunc) / truncDelta κ z hadm.finite_trunc K) * M) := by
    calc ∑' i : ℕ, ∫⁻ ω, (if excursionReturn A K (i + 1) ω < returnTime z ω then
            excursionCostSum A K z r (i + 1) ω else 0) ∂markovChainLaw (Measure.dirac z) κ
        ≤ ∑' i : ℕ, ENNReal.ofReal M *
            ENNReal.ofReal ((1 - truncBeta κ z hadm.finite_trunc) *
              (1 - truncDelta κ z hadm.finite_trunc K) ^ i) :=
          tsum_le_tsum fun i ↦
            (eq217_excursion_i_bound κ hadm z i).trans
              (mul_le_mul_right
                (eq219_tail_geom_bound κ hadm.finite_trunc hzA hadm.core_subset i) _)
      _ = ∑' i : ℕ, ENNReal.ofReal (M * ((1 - truncBeta κ z hadm.finite_trunc) *
            (1 - truncDelta κ z hadm.finite_trunc K) ^ i)) :=
          tsum_congr fun i ↦ (ENNReal.ofReal_mul hM).symm
      _ = ENNReal.ofReal (∑' i : ℕ, M * ((1 - truncBeta κ z hadm.finite_trunc) *
            (1 - truncDelta κ z hadm.finite_trunc K) ^ i)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg]
          · exact fun i ↦ mul_nonneg hM (mul_nonneg h1b (pow_nonneg h1d_nn i))
          · exact ((summable_geometric_of_lt_one h1d_nn h1d_lt).mul_left _).mul_left M
      _ = ENNReal.ofReal
            (((1 - truncBeta κ z hadm.finite_trunc) / truncDelta κ z hadm.finite_trunc K) * M) := by
          congr 1
          rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one h1d_nn h1d_lt]
          have hsub : 1 - (1 - truncDelta κ z hadm.finite_trunc K) =
              truncDelta κ z hadm.finite_trunc K := by ring
          rw [hsub]; ring
  have hnn0 : 0 ≤ r z + h₁ z +
      truncNuInvMul κ z hadm.finite_trunc (fun y ↦ r y.1 + h₁ y.1) :=
    add_nonneg (add_nonneg (hadm.nonneg_cost z) (hadm.nonneg_ext₁ z))
      (truncNuInvMul_nonneg κ z hadm.finite_trunc (truncInv_nonneg κ z hadm.finite_trunc)
        (fun y ↦ add_nonneg (hadm.nonneg_cost y.1) (hadm.nonneg_ext₁ y.1)))
  have hnn_tail : 0 ≤
      ((1 - truncBeta κ z hadm.finite_trunc) / truncDelta κ z hadm.finite_trunc K) * M :=
    mul_nonneg (div_nonneg h1b hδ.le) hM
  rw [h0_eq]
  calc ∫⁻ ω, excursionCostSum A K z r 0 ω ∂markovChainLaw (Measure.dirac z) κ +
        ∑' i : ℕ, ∫⁻ ω, (if excursionReturn A K (i + 1) ω < returnTime z ω then
          excursionCostSum A K z r (i + 1) ω else 0) ∂markovChainLaw (Measure.dirac z) κ
      ≤ ENNReal.ofReal (r z + h₁ z +
          truncNuInvMul κ z hadm.finite_trunc (fun y ↦ r y.1 + h₁ y.1)) +
        ENNReal.ofReal
          (((1 - truncBeta κ z hadm.finite_trunc) / truncDelta κ z hadm.finite_trunc K) * M) :=
        add_le_add (single_excursion_bound_self κ hadm) htail
    _ = ENNReal.ofReal (kappaUpper κ z hadm.finite_trunc K r h₁) := by
        rw [← ENNReal.ofReal_add hnn0 hnn_tail, kappaUpper_def, kappaLower_def, kappaDelta₁_def]
        have hadd : truncNuInvMul κ z hadm.finite_trunc (fun y ↦ r y.1 + h₁ y.1) =
            truncNuInvMul κ z hadm.finite_trunc (truncRestrict z A r) +
              truncNuInvMul κ z hadm.finite_trunc (truncRestrict z A h₁) :=
          truncNuInvMul_add κ z hadm.finite_trunc (truncRestrict z A r) (truncRestrict z A h₁)
        congr 1; dsimp only [M]; rw [hadd]; ring

/-- Expanded cycle-cost upper bound from `thm1_cycle_cost_upper_bound` for a
`Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]` space
satisfying `IsLyapunovAdmissible` and `0 < truncDelta κ z hadm.finite_trunc K` when `h₁ z = 0`.
-/
theorem thm1_cycle_cost_upper_bound_of_ext_zero {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂)
    (hδ : 0 < truncDelta κ z hadm.finite_trunc K) (hh₁z : h₁ z = 0) :
    ∫⁻ ω, cycleCostSum z r ω ∂markovChainLaw (Measure.dirac z) κ ≤
      ENNReal.ofReal (r z + truncNuInvMul κ z hadm.finite_trunc (fun y ↦ r y.1 + h₁ y.1) +
        ((1 - truncBeta κ z hadm.finite_trunc) / truncDelta κ z hadm.finite_trunc K) *
          kPrimeNorm z A K
            (truncInvMulVec κ z hadm.finite_trunc fun y ↦ r y.1 + h₁ y.1)) := by
  refine (thm1_cycle_cost_upper_bound κ hadm hδ).trans (le_of_eq ?_)
  congr 1
  have hadd : truncNuInvMul κ z hadm.finite_trunc (fun y ↦ r y.1 + h₁ y.1) =
      truncNuInvMul κ z hadm.finite_trunc (truncRestrict z A r) +
        truncNuInvMul κ z hadm.finite_trunc (truncRestrict z A h₁) :=
    truncNuInvMul_add κ z hadm.finite_trunc (truncRestrict z A r) (truncRestrict z A h₁)
  rw [kappaUpper_def, kappaLower_def, kappaDelta₁_def, hh₁z, hadd]; ring

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space satisfying `IsLyapunovAdmissible` and `0 < truncDelta κ z hadm.finite_trunc K`,
`κ.meanReturnTime z ≤ ENNReal.ofReal (kappaUpperTime κ z hadm.finite_trunc K h₂)`. -/
theorem thm1_cycle_time_upper_bound {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂)
    (hδ : 0 < truncDelta κ z hadm.finite_trunc K) :
    κ.meanReturnTime z ≤ ENNReal.ofReal (kappaUpperTime κ z hadm.finite_trunc K h₂) := by
  let hadm_unit : IsLyapunovAdmissible κ z A K (fun _ ↦ (1 : ℝ)) g₂ g₂ h₂ h₂ :=
    { hadm with
      nonneg_cost := fun _ ↦ zero_le_one
      nonneg_lyap₁ := hadm.nonneg_lyap₂
      nonneg_ext₁ := hadm.nonneg_ext₂
      summable_drift₁ := hadm.summable_drift₂
      drift₁ := hadm.drift₂
      summable_ext₁ := hadm.summable_ext₂
      ext₁ := hadm.ext₂ }
  have h := thm1_cycle_cost_upper_bound κ hadm_unit hδ
  refine (le_of_eq ?_).trans h
  rw [Kernel.meanReturnTime_def]
  refine lintegral_congr fun ω ↦ ?_
  rw [cycleCostSum_def, returnTime_def, enat_toENNReal_eq_tsum_ite]
  simp only [ENNReal.ofReal_one]

/-- Expanded mean-return-time upper bound from `thm1_cycle_time_upper_bound` for a
`Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]` space
satisfying `IsLyapunovAdmissible` and `0 < truncDelta κ z hadm.finite_trunc K` when `h₂ z = 0`.
-/
theorem thm1_cycle_time_upper_bound_of_ext_zero {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂)
    (hδ : 0 < truncDelta κ z hadm.finite_trunc K) (hh₂z : h₂ z = 0) :
    κ.meanReturnTime z ≤
      ENNReal.ofReal (1 + truncNuInvMul κ z hadm.finite_trunc (fun y ↦ 1 + h₂ y.1) +
        ((1 - truncBeta κ z hadm.finite_trunc) / truncDelta κ z hadm.finite_trunc K) *
          kPrimeNorm z A K
            (truncInvMulVec κ z hadm.finite_trunc fun y ↦ 1 + h₂ y.1)) := by
  refine (thm1_cycle_time_upper_bound κ hadm hδ).trans (le_of_eq ?_)
  congr 1
  have hadd : truncNuInvMul κ z hadm.finite_trunc (fun y ↦ 1 + h₂ y.1) =
      truncNuInvMul κ z hadm.finite_trunc (fun _ ↦ 1) +
        truncNuInvMul κ z hadm.finite_trunc (truncRestrict z A h₂) :=
    truncNuInvMul_add κ z hadm.finite_trunc (fun _ ↦ 1) (truncRestrict z A h₂)
  rw [kappaUpperTime_def, kappaLowerTime_eq_truncDenom, truncDenom_def, kappaDelta₂_def, hh₂z,
    hadd]; ring

end MainBounds

end Papers.arxiv_2505_03157
