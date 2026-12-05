module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, J B Krishnashree,
   Girija Limaye, Meghana Nasre, "Stability Notions for Hospital Residents with Sizes",
   arXiv:2506.03638, https://arxiv.org/abs/2506.03638. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03638.Algorithm
public import Papers.arxiv_2506_03638.OccStableHardness
public import Papers.arxiv_2506_03638.StableHardness
import Mathlib.Tactic.IntervalCases

/-!
# Joint Non-Vacuity and Non-Triviality Witnesses

This module constructs concrete, non-degenerate witnesses demonstrating that every decision
language and main theorem in the formalization of `arXiv:2506.03638` is jointly inhabited on
intended-domain instances (with multiple agents, multiple hospitals, non-unit sizes `s(a) > 1`,
and mixed strict/tied preference lists).

## Main definitions

* `Papers.arxiv_2506_03638.csmtiYesInstance`: concrete valid 3-man, 3-woman `(3,3)-COM-SMTI`
  YES-instance containing both strict and tied men.

## Main results

* `Papers.arxiv_2506_03638.csmtiYesInstance_mem`, `csmtiLanguage_nontrivial`.
* `Papers.arxiv_2506_03638.boundedAgentPerfectOccStableHRS_nontrivial`,
  `boundedMaxOccStableHRS_nontrivial`, `nonUnitDegOneStableHRS_nontrivial`.
* `Papers.arxiv_2506_03638.theorem_gen_master_list_nonvacuous`,
  `Papers.arxiv_2506_03638.theorem_occ_stable_nonvacuous`.
-/

public section

namespace Papers.arxiv_2506_03638

open Cslib.Algorithms.Lean.StableMatching

/-- Concrete valid 3-man, 3-woman `(3,3)-COM-SMTI` instance mixing a strict man
(`m₀ : w₀ ≻ w₁ ≻ w₂`) and two tied men (`m₁ : (w₀, w₁)`, `m₂ : (w₁, w₂)`), admitting the
complete stable matching `mᵢ ↦ wᵢ`. -/
@[expose] def csmtiYesInstance : RawCSMTI where
  num := 3
  manPref := [.strict 0 1 2, .tied 0 1, .tied 1 2]
  womanPref := [[0, 1], [1, 0, 2], [2, 0]]

/-- `csmtiYesInstance` is a valid `(3,3)-COM-SMTI` instance. -/
theorem csmtiYesInstance_isValid : csmtiYesInstance.IsValid := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro m hm
    change m < 3 at hm
    interval_cases m <;> simp [csmtiYesInstance]
  · intro w hw
    change w < 3 at hw
    interval_cases w <;> decide
  · intro m hm w hw
    change m < 3 at hm
    change w < 3 at hw
    interval_cases m <;> interval_cases w <;> decide

/-- `csmtiYesInstance` admits the identity complete stable matching (`mᵢ ↦ wᵢ`) and therefore
belongs to `CSMTILanguage`. -/
theorem csmtiYesInstance_mem : csmtiYesInstance ∈ CSMTILanguage := by
  rw [mem_csmtiLanguage_iff]
  refine ⟨csmtiYesInstance_isValid, id, Function.bijective_id, ?_, ?_⟩
  · intro m
    fin_cases m <;> decide
  · intro m w _ hpref _ _ _
    fin_cases m
    · simp only [csmtiYesInstance, id_eq, List.getD_cons_zero, ManPref.strictPrefers_strict_iff,
        List.idxOf_cons_self] at hpref
      exact Nat.not_lt_zero _ hpref.2.2
    · simp only [csmtiYesInstance, List.getD_cons_succ, List.getD_cons_zero,
        ManPref.strictPrefers_tied] at hpref
    · simp only [csmtiYesInstance, List.getD_cons_succ, List.getD_cons_zero,
        ManPref.strictPrefers_tied] at hpref

/-- `CSMTILanguage` is non-trivial: it contains both a valid YES-instance (`csmtiYesInstance`)
and a valid NO-instance (`csmtiNoInstance`). -/
theorem csmtiLanguage_nontrivial :
    (∃ I, I ∈ CSMTILanguage) ∧ (∃ I, I ∉ CSMTILanguage) :=
  ⟨⟨csmtiYesInstance, csmtiYesInstance_mem⟩, ⟨csmtiNoInstance, csmtiNoInstance_not_mem⟩⟩

/-- `BoundedAgentPerfectOccStableHRS` is non-trivial, with a non-degenerate YES-instance
produced by the Section 3 reduction on `csmtiYesInstance` and NO-instance `occNoInstance`. -/
theorem boundedAgentPerfectOccStableHRS_nontrivial :
    (∃ x, x ∈ BoundedAgentPerfectOccStableHRS) ∧
    (∃ x, x ∉ BoundedAgentPerfectOccStableHRS) :=
  ⟨⟨csmtiToOccHRS csmtiYesInstance,
      (csmtiToOccHRS_mem_iff csmtiYesInstance).1 csmtiYesInstance_mem⟩,
   ⟨occNoInstance, occNoInstance_not_mem⟩⟩

/-- `BoundedMaxOccStableHRS` is non-trivial (inhabited by the reduced YES-instance at full
total size, and excluding `(occNoInstance, 4)`). -/
theorem boundedMaxOccStableHRS_nontrivial :
    (∃ p, p ∈ BoundedMaxOccStableHRS) ∧ (∃ p, p ∉ BoundedMaxOccStableHRS) := by
  constructor
  · have hmem := (csmtiToOccHRS_mem_iff csmtiYesInstance).1 csmtiYesInstance_mem
    rw [mem_boundedAgentPerfectOccStableHRS_iff] at hmem
    obtain ⟨hx, hb, M, hM, hperf⟩ := hmem
    refine ⟨(csmtiToOccHRS csmtiYesInstance,
        ∑ a : Fin (csmtiToOccHRS csmtiYesInstance).numAgents,
          ((csmtiToOccHRS csmtiYesInstance).toHRSInstance hx).agentSize a), ?_⟩
    rw [mem_boundedMaxOccStableHRS_iff]
    refine ⟨hx, hb, M, hM, ?_⟩
    exact le_of_eq ((HRSInstance.isAgentPerfect_iff_totalOccupancy_eq _ M).1 hperf).symm
  · refine ⟨(occNoInstance, 4), ?_⟩
    rw [mem_boundedMaxOccStableHRS_iff]
    rintro ⟨hx, hb, M, hM, hge⟩
    dsimp only at hge
    have hperf : HRSInstance.IsAgentPerfect M := by
      rw [HRSInstance.isAgentPerfect_iff_totalOccupancy_eq (occNoInstance.toHRSInstance hx)]
      have hsum : ∑ a : Fin occNoInstance.numAgents,
          (occNoInstance.toHRSInstance hx).agentSize a = 4 :=
        occNoInstance_sum_agentSize hx
      have hle := (occNoInstance.toHRSInstance hx).totalOccupancy_le_sum_agentSize M
      omega
    exact occNoInstance_not_mem
      ((mem_boundedAgentPerfectOccStableHRS_iff occNoInstance).2 ⟨hx, hb, M, hM, hperf⟩)

/-- `NonUnitDegOneStableHRS` is non-trivial, with a non-degenerate YES-instance produced by the
Section 4 reduction on `csmtiYesInstance` and NO-instance `stableNoInstance` (`fig1Instance`). -/
theorem nonUnitDegOneStableHRS_nontrivial :
    (∃ x, x ∈ NonUnitDegOneStableHRS) ∧ (∃ x, x ∉ NonUnitDegOneStableHRS) :=
  ⟨⟨csmtiToStableHRS csmtiYesInstance,
      (csmtiToStableHRS_mem_iff csmtiYesInstance).1 csmtiYesInstance_mem⟩,
   ⟨stableNoInstance, stableNoInstance_not_mem⟩⟩

/-- Non-vacuity witness for **Theorem 1** (`theorem_gen_master_list`): Figure 2 (`fig2Instance`,
5 agents with sizes `[1, 1, 2, 1, 1]` and 3 hospitals) satisfies
`IsGeneralizedMasterList fig2Partition`, yielding a stable matching within `numEdges` rejections. -/
theorem theorem_gen_master_list_nonvacuous :
    fig2Instance.IsGeneralizedMasterList fig2Partition ∧
    (∃ M, fig2Instance.IsStable M) ∧
    algo1TotalRejections fig2Instance fig2Partition ≤ fig2Instance.numEdges := by
  have h1 := theorem_gen_master_list fig2Instance fig2Partition fig2_isGeneralizedMasterList
  exact ⟨fig2_isGeneralizedMasterList, ⟨algo1 fig2Instance fig2Partition, h1.1⟩, h1.2⟩

/-- Non-vacuity witness for **Theorems 3 and 5** (`theorem_occ_stable_existence`,
`theorem_occ_stable_approx`): Figure 1 (`fig1Instance`, 3 agents with sizes `[1, 1, 2]` and 2
hospitals with capacities `[1, 2]`) admits no stable matching, yet `occStableMatching fig1Instance`
is occupancy-stable, has strictly positive total occupancy, and achieves the 3-approximation
guarantee against `fig1OccStableMatching`. -/
theorem theorem_occ_stable_nonvacuous :
    (¬ ∃ M, fig1Instance.IsStable M) ∧
    fig1Instance.IsOccupancyStable (occStableMatching fig1Instance) ∧
    0 < fig1Instance.totalOccupancy (occStableMatching fig1Instance) ∧
    fig1Instance.totalOccupancy fig1OccStableMatching ≤
      3 * fig1Instance.totalOccupancy (occStableMatching fig1Instance) := by
  refine ⟨fig1_not_exists_isStable, (theorem_occ_stable_existence fig1Instance).1, ?_,
    (theorem_occ_stable_approx fig1Instance).2.2 fig1OccStableMatching fig1_occStable.1⟩
  have hnot_empty : ¬ fig1Instance.IsStable (HRSInstance.emptyMatching (m := 3) (n := 2)) :=
    fun h => fig1_not_exists_isStable ⟨_, h⟩
  have hempty_match : fig1Instance.IsMatching (HRSInstance.emptyMatching (m := 3) (n := 2)) :=
    fig1Instance.isMatching_emptyMatching
  have hbp : ∃ a h, fig1Instance.IsBlockingPair (HRSInstance.emptyMatching (m := 3) (n := 2)) a h :=
    by
      by_contra hno
      push Not at hno
      exact hnot_empty ⟨hempty_match, hno⟩
  obtain ⟨a, h, hacc, _, _, X, hXsub, _, hcap⟩ := hbp
  have hXe : X = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    have hmem := hXsub hx
    rw [HRSInstance.residents_emptyMatching] at hmem
    exact Finset.notMem_empty x hmem
  have hocc0 : fig1Instance.occupancy (HRSInstance.emptyMatching (m := 3) (n := 2)) h = 0 :=
    fig1Instance.occupancy_emptyMatching h
  rw [hXe, Finset.sum_empty, hocc0] at hcap
  let M1 : HRSMatching 3 2 := ⟨fun x => if x = a then some h else none⟩
  have hM1 : fig1Instance.IsMatching M1 := by
    refine ⟨?_, ?_⟩
    · intro x h' hx
      by_cases hxa : x = a
      · subst hxa; simp only [M1, ↓reduceIte, Option.some.injEq] at hx; subst hx; exact hacc
      · simp [M1, hxa] at hx
    · intro h'
      by_cases hh : h' = h
      · subst hh
        have hres : M1.residents h' = {a} := by
          ext x; simp only [ManyToOneMatching.mem_residents, Finset.mem_singleton, M1]
          by_cases hxa : x = a <;> simp [hxa]
        rw [fig1Instance.occupancy_of_residents_singleton hres]; omega
      · have hres : M1.residents h' = ∅ := by
          ext x; simp only [ManyToOneMatching.mem_residents, Finset.notMem_empty, iff_false, M1]
          by_cases hxa : x = a <;> simp [hxa, Ne.symm hh]
        rw [fig1Instance.occupancy_of_residents_empty hres]; exact Nat.zero_le _
  have hM1_occ : fig1Instance.totalOccupancy M1 = fig1Instance.agentSize a := by
    rw [HRSInstance.totalOccupancy_eq_sum_matched]
    have hmatched : M1.matchedResidents = {a} := by
      ext x
      simp only [ManyToOneMatching.mem_matchedResidents, Finset.mem_singleton, M1]
      by_cases hxa : x = a <;> simp [hxa]
    rw [hmatched, Finset.sum_singleton]
  have hpos := fig1Instance.agentSize_pos a
  have happrox := (theorem_occ_stable_approx fig1Instance).2.2 M1 hM1
  omega

end Papers.arxiv_2506_03638
