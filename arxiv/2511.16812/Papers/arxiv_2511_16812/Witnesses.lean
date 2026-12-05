module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Marc van Kreveld,
   Wouter Meulemans, Arjen Simons, "Minimizing Vertical Length in Linked Bar Charts",
   arXiv:2511.16812, https://arxiv.org/abs/2511.16812. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16812.ForestDL
public import Papers.arxiv_2511_16812.ForestPlusDL
public import Papers.arxiv_2511_16812.StrongNPHard
public import Papers.arxiv_2511_16812.TreewidthFPT

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Witnesses

Constructs concrete, non-degenerate intended-domain objects witnessing the joint satisfiability of
every main theorem's hypotheses in `arXiv:2511.16812` (zero degenerate `0`/`∅`/`Fin 0`/`Fin 1`
cases):

1. `witnessNoDLChart` (`n = 4`, `m = 3`, `dependentGraph = ⊥`): inhabits Lemma 2
   (`computeLRSets`, `augmentChart`) and Lemma 3 (`solveNoDL`).
2. `witnessSingleMaxChart` (`n = 4`, `m = 3`, heights `[1, 3, 3, 1]`): unimodal with a genuine
   adjacent dependent link `{1, 2}`, inhabiting Observation 1 (`obs:singlemax`) and Theorem 1
   (`thm:forestDL`).
3. `witnessSingleMinChart` (`n = 5`, `m = 5`, heights `[14, 8, 5, 8, 14]`): V-shaped with both
   ADLs `{1, 2}`, `{2, 3}` and NADL `{1, 3}` forming a triangle in `dependentGraph` while
   `nadlGraph` is acyclic; jointly inhabits Lemma 1 (`obs:noDLcross`), Observation 2
   (`obs:singlemin`), Theorem 2 (`lem:forestplusDL`), Lemma 4 (`lem:generalCaseEntryReadTime`),
   Lemma 5, Lemma 6, and Theorem 3 (`thm:generalCaseFPT`).
4. `witnessThreeDM` (`size = 2`): concrete positive `ThreeDM` instance mapping to
   `ThreePartitionStrict`.
5. `witnessFig8` (`S = [9, 9, 9, 11, 11, 11, 12, 12, 15]`, Figure 8 of `arXiv:2511.16812`) and
   `witnessNoZero3P` (`[9, 9, 9, 10, 10, 13]`): concrete positive and negative witnesses for
   `ThreePartitionStrict`, `MultiUnlinkedZeroLength`, and `MultiUnlinkedVerticalLengthDecision`.
-/

public section

open scoped NNReal
open SimpleGraph

namespace Papers.arxiv_2511_16812

/-! ### 1. Witness 1: No Dependent Links (`n = 4, m = 3`) for Lemmas 2 and 3 -/

/-- A 4-bar chart with edges `{0, 2}`, `{0, 3}`, `{1, 3}` (unit weights) and tall interior bars
(`vWeight = [1, 10, 10, 1]`, heights `[3, 11, 11, 3]`): every link spans a tall intermediate bar
and is therefore independent (`dependentGraph = ⊥`). -/
abbrev witnessNoDLChart : LinkedBarChart 4 where
  graph :=
    { Adj := fun u v =>
        (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
        (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
      symm := ⟨by
        intro u v h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
      loopless := ⟨by
        intro u h
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
          ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩ }
  vWeight := fun i => match i.val with | 0 => 1 | 1 => 10 | 2 => 10 | _ => 1
  eWeight := fun _ _ => 1
  eWeight_symm := fun _ _ => rfl

/-- Adjacency-list input for `witnessNoDLChart` (Lemma 2). -/
def witnessNoDLAdjInput : witnessNoDLChart.AdjListInput where
  adjList := fun i => match i.val with | 0 => [3, 2] | 1 => [3] | 2 => [0] | _ => [0, 1]
  nodup := by
    intro v; fin_cases v <;> decide
  mem_iff := by
    intro v u; fin_cases v <;> fin_cases u <;> decide

private lemma prefixSumL_len_zero {n : ℕ} (G : LinkedBarChart n) [DecidableRel G.graph.Adj]
    (j : Fin n) (h : G.leftNeighbors j = []) : G.prefixSumL j (G.leftNeighbors j).length = 0 := by
  rw [h, List.length_nil, G.prefixSumL_zero]

private lemma prefixSumR_len_zero {n : ℕ} (G : LinkedBarChart n) [DecidableRel G.graph.Adj]
    (j : Fin n) (h : G.rightNeighbors j = []) : G.prefixSumR j (G.rightNeighbors j).length = 0 := by
  rw [h, List.length_nil, G.prefixSumR_zero]

private lemma prefixSumL_len_one {n : ℕ} (G : LinkedBarChart n) [DecidableRel G.graph.Adj]
    (j a : Fin n) (h : G.leftNeighbors j = [a]) :
    G.prefixSumL j (G.leftNeighbors j).length = (G.eWeight j a : ℝ) := by
  have hlen : (G.leftNeighbors j).length = 1 := by rw [h]; rfl
  have h0 : (G.leftNeighbors j)[0]'(by omega) = a := by simp [h]
  rw [hlen]
  have hs := G.prefixSumL_succ j ⟨0, by omega⟩
  rw [G.prefixSumL_zero, zero_add] at hs
  simpa [h0] using hs

private lemma prefixSumR_len_one {n : ℕ} (G : LinkedBarChart n) [DecidableRel G.graph.Adj]
    (j a : Fin n) (h : G.rightNeighbors j = [a]) :
    G.prefixSumR j (G.rightNeighbors j).length = (G.eWeight j a : ℝ) := by
  have hlen : (G.rightNeighbors j).length = 1 := by rw [h]; rfl
  have h0 : (G.rightNeighbors j)[0]'(by omega) = a := by simp [h]
  rw [hlen]
  have hs := G.prefixSumR_succ j ⟨0, by omega⟩
  rw [G.prefixSumR_zero, zero_add] at hs
  simpa [h0] using hs

private lemma prefixSumL_len_two {n : ℕ} (G : LinkedBarChart n) [DecidableRel G.graph.Adj]
    (j a b : Fin n) (h : G.leftNeighbors j = [a, b]) :
    G.prefixSumL j (G.leftNeighbors j).length = (G.eWeight j a : ℝ) + (G.eWeight j b : ℝ) := by
  have hlen : (G.leftNeighbors j).length = 2 := by rw [h]; rfl
  have h0 : (G.leftNeighbors j)[0]'(by omega) = a := by simp [h]
  have h1 : (G.leftNeighbors j)[1]'(by omega) = b := by simp [h]
  rw [hlen]
  have hs1 := G.prefixSumL_succ j ⟨1, by omega⟩
  have hs0 := G.prefixSumL_succ j ⟨0, by omega⟩
  rw [G.prefixSumL_zero, zero_add] at hs0
  rw [hs1, hs0]
  simp [h0, h1]

private lemma prefixSumR_len_two {n : ℕ} (G : LinkedBarChart n) [DecidableRel G.graph.Adj]
    (j a b : Fin n) (h : G.rightNeighbors j = [a, b]) :
    G.prefixSumR j (G.rightNeighbors j).length = (G.eWeight j a : ℝ) + (G.eWeight j b : ℝ) := by
  have hlen : (G.rightNeighbors j).length = 2 := by rw [h]; rfl
  have h0 : (G.rightNeighbors j)[0]'(by omega) = a := by simp [h]
  have h1 : (G.rightNeighbors j)[1]'(by omega) = b := by simp [h]
  rw [hlen]
  have hs1 := G.prefixSumR_succ j ⟨1, by omega⟩
  have hs0 := G.prefixSumR_succ j ⟨0, by omega⟩
  rw [G.prefixSumR_zero, zero_add] at hs0
  rw [hs1, hs0]
  simp [h0, h1]

/-- `witnessNoDLChart` has `3` edges (`1 ≤ numEdges`), zero dependent links, and simultaneously
satisfies the hypotheses of Lemma 2 and Lemma 3. -/
theorem witnessNoDLChart_spec :
    1 ≤ witnessNoDLChart.numEdges ∧
    witnessNoDLChart.dependentGraph = ⊥ ∧
    witnessNoDLChart.solveNoDL.ret = witnessNoDLChart.minVerticalLength ∧
    witnessNoDLChart.solveNoDL.time ≤ 70 * (4 * witnessNoDLChart.numEdges) ∧
    (∀ j, (LinkedBarChart.computeLRSets witnessNoDLAdjInput).ret.1 j =
        witnessNoDLChart.leftNeighbors j ∧
      (LinkedBarChart.computeLRSets witnessNoDLAdjInput).ret.2 j =
        witnessNoDLChart.rightNeighbors j) ∧
    (LinkedBarChart.computeLRSets witnessNoDLAdjInput).time ≤
      4 + 3 * witnessNoDLChart.numEdges := by
  have hm : 1 ≤ witnessNoDLChart.numEdges := by
    rw [LinkedBarChart.numEdges_eq_card_edgeFinset]
    exact Finset.card_pos.2 ⟨s(0, 2), by simp⟩
  have hL0 : witnessNoDLChart.leftNeighbors 0 = [] := by
    rw [LinkedBarChart.leftNeighbors_eq_filter]; decide
  have hR0 : witnessNoDLChart.rightNeighbors 0 = [2, 3] := by
    rw [LinkedBarChart.rightNeighbors_eq_filter]; decide
  have hL1 : witnessNoDLChart.leftNeighbors 1 = [] := by
    rw [LinkedBarChart.leftNeighbors_eq_filter]; decide
  have hR1 : witnessNoDLChart.rightNeighbors 1 = [3] := by
    rw [LinkedBarChart.rightNeighbors_eq_filter]; decide
  have hL2 : witnessNoDLChart.leftNeighbors 2 = [0] := by
    rw [LinkedBarChart.leftNeighbors_eq_filter]; decide
  have hR2 : witnessNoDLChart.rightNeighbors 2 = [] := by
    rw [LinkedBarChart.rightNeighbors_eq_filter]; decide
  have hL3 : witnessNoDLChart.leftNeighbors 3 = [1, 0] := by
    rw [LinkedBarChart.leftNeighbors_eq_filter]; decide
  have hR3 : witnessNoDLChart.rightNeighbors 3 = [] := by
    rw [LinkedBarChart.rightNeighbors_eq_filter]; decide
  have hh0 : witnessNoDLChart.barHeight 0 = 3 := by
    rw [LinkedBarChart.barHeight_eq_vWeight_add_prefixSums,
      prefixSumL_len_zero _ 0 hL0, prefixSumR_len_two _ 0 2 3 hR0]
    norm_num
  have hh1 : witnessNoDLChart.barHeight 1 = 11 := by
    rw [LinkedBarChart.barHeight_eq_vWeight_add_prefixSums,
      prefixSumL_len_zero _ 1 hL1, prefixSumR_len_one _ 1 3 hR1]
    norm_num
  have hh2 : witnessNoDLChart.barHeight 2 = 11 := by
    rw [LinkedBarChart.barHeight_eq_vWeight_add_prefixSums,
      prefixSumL_len_one _ 2 0 hL2, prefixSumR_len_zero _ 2 hR2]
    norm_num
  have hh3 : witnessNoDLChart.barHeight 3 = 3 := by
    rw [LinkedBarChart.barHeight_eq_vWeight_add_prefixSums,
      prefixSumL_len_two _ 3 1 0 hL3, prefixSumR_len_zero _ 3 hR3]
    norm_num
  have hnodep : witnessNoDLChart.dependentGraph = ⊥ := by
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hdep
    have hadj : witnessNoDLChart.graph.Adj u v := witnessNoDLChart.dependentGraph_le hdep
    have hind : ∀ a b : Fin 4, (hab : a < b) → (ha : witnessNoDLChart.graph.Adj a b) →
        witnessNoDLChart.IsIndependentLink a b hab ha := by
      intro a b hab ha
      rw [LinkedBarChart.isIndependentLink_iff]
      fin_cases a <;> fin_cases b <;> simp at hab ha
      · left
        refine ⟨1, by decide, by decide, Or.inl ?_⟩
        refine le_trans (witnessNoDLChart.hiR_le_barHeight _ _) ?_
        change witnessNoDLChart.barHeight 0 ≤ witnessNoDLChart.barHeight 1
        linarith
      · left
        refine ⟨1, by decide, by decide, Or.inl ?_⟩
        refine le_trans (witnessNoDLChart.hiR_le_barHeight _ _) ?_
        change witnessNoDLChart.barHeight 0 ≤ witnessNoDLChart.barHeight 1
        linarith
      · left
        refine ⟨2, by decide, by decide, Or.inr ?_⟩
        refine le_trans (witnessNoDLChart.hiL_le_barHeight _ _) ?_
        change witnessNoDLChart.barHeight 3 ≤ witnessNoDLChart.barHeight 2
        linarith
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact ((witnessNoDLChart.dependentGraph_adj_iff_not_indep hlt).1 hdep).2
        (hind u v hlt hadj)
    · exact witnessNoDLChart.graph.loopless.irrefl u hadj
    · exact ((witnessNoDLChart.dependentGraph_adj_iff_not_indep hgt).1 hdep.symm).2
        (hind v u hgt hadj.symm)
  exact ⟨hm, hnodep, witnessNoDLChart.solveNoDL_correct hnodep,
    witnessNoDLChart.solveNoDL_time_le hm,
    fun j => witnessNoDLChart.computeLRSets_correct witnessNoDLAdjInput j,
    witnessNoDLChart.computeLRSets_time_le witnessNoDLAdjInput⟩

/-! ### 2. Witness 2: Single Local Maximum with Genuine ADL (`n = 4, m = 3`) -/

/-- A 4-bar path `0 - 1 - 2 - 3` with vertex weights `[0, 1, 1, 0]` and unit edge weights:
bar heights are `[1, 3, 3, 1]` (single local maximum) and `{1, 2}` is a genuine adjacent
dependent link. -/
abbrev witnessSingleMaxChart : LinkedBarChart 4 where
  graph :=
    { Adj := fun u v =>
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
      symm := ⟨by
        intro u v h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
      loopless := ⟨by
        intro u h
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
          ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩ }
  vWeight := fun i => match i.val with | 1 => 1 | 2 => 1 | _ => 0
  eWeight := fun _ _ => 1
  eWeight_symm := fun _ _ => rfl

/-- `witnessSingleMaxChart` satisfies `SingleLocalMax`, has `1 ≤ numEdges`, contains a genuine
dependent link `{1, 2}`, and jointly inhabits Observation 1 and Theorem 1. -/
theorem witnessSingleMaxChart_spec :
    witnessSingleMaxChart.SingleLocalMax ∧
    1 ≤ witnessSingleMaxChart.numEdges ∧
    witnessSingleMaxChart.dependentGraph.Adj 1 2 ∧
    witnessSingleMaxChart.dependentGraph.IsAcyclic ∧
    witnessSingleMaxChart.maxDepDegree ≤ 2 ∧
    witnessSingleMaxChart.solveForestDL.ret = witnessSingleMaxChart.minVerticalLength ∧
    witnessSingleMaxChart.solveForestDL.time ≤ 180 * (4 * witnessSingleMaxChart.numEdges) := by
  have hL0 : witnessSingleMaxChart.leftNeighbors 0 = [] := by
    rw [LinkedBarChart.leftNeighbors_eq_filter]; decide
  have hR0 : witnessSingleMaxChart.rightNeighbors 0 = [1] := by
    rw [LinkedBarChart.rightNeighbors_eq_filter]; decide
  have hL1 : witnessSingleMaxChart.leftNeighbors 1 = [0] := by
    rw [LinkedBarChart.leftNeighbors_eq_filter]; decide
  have hR1 : witnessSingleMaxChart.rightNeighbors 1 = [2] := by
    rw [LinkedBarChart.rightNeighbors_eq_filter]; decide
  have hL2 : witnessSingleMaxChart.leftNeighbors 2 = [1] := by
    rw [LinkedBarChart.leftNeighbors_eq_filter]; decide
  have hR2 : witnessSingleMaxChart.rightNeighbors 2 = [3] := by
    rw [LinkedBarChart.rightNeighbors_eq_filter]; decide
  have hL3 : witnessSingleMaxChart.leftNeighbors 3 = [2] := by
    rw [LinkedBarChart.leftNeighbors_eq_filter]; decide
  have hR3 : witnessSingleMaxChart.rightNeighbors 3 = [] := by
    rw [LinkedBarChart.rightNeighbors_eq_filter]; decide
  have hh0 : witnessSingleMaxChart.barHeight 0 = 1 := by
    rw [LinkedBarChart.barHeight_eq_vWeight_add_prefixSums,
      prefixSumL_len_zero _ 0 hL0, prefixSumR_len_one _ 0 1 hR0]
    norm_num
  have hh1 : witnessSingleMaxChart.barHeight 1 = 3 := by
    rw [LinkedBarChart.barHeight_eq_vWeight_add_prefixSums,
      prefixSumL_len_one _ 1 0 hL1, prefixSumR_len_one _ 1 2 hR1]
    norm_num
  have hh2 : witnessSingleMaxChart.barHeight 2 = 3 := by
    rw [LinkedBarChart.barHeight_eq_vWeight_add_prefixSums,
      prefixSumL_len_one _ 2 1 hL2, prefixSumR_len_one _ 2 3 hR2]
    norm_num
  have hh3 : witnessSingleMaxChart.barHeight 3 = 1 := by
    rw [LinkedBarChart.barHeight_eq_vWeight_add_prefixSums,
      prefixSumL_len_one _ 3 2 hL3, prefixSumR_len_zero _ 3 hR3]
    norm_num
  have hh : ∀ i : Fin 4, witnessSingleMaxChart.barHeight i =
      match i.val with | 0 => 1 | 1 => 3 | 2 => 3 | _ => 1 := fun i =>
    match i with
    | ⟨0, _⟩ => hh0
    | ⟨1, _⟩ => hh1
    | ⟨2, _⟩ => hh2
    | ⟨3, _⟩ => hh3
  have hmax : witnessSingleMaxChart.SingleLocalMax := by
    refine ⟨1, fun i j hij hjm => ?_, fun i j hmi hij => ?_⟩
    · rw [hh i, hh j]
      fin_cases i <;> fin_cases j <;> simp at hij hjm ⊢
    · rw [hh i, hh j]
      fin_cases i <;> fin_cases j <;> simp at hmi hij ⊢
  have hm : 1 ≤ witnessSingleMaxChart.numEdges := by
    rw [LinkedBarChart.numEdges_eq_card_edgeFinset]
    exact Finset.card_pos.2 ⟨s(1, 2), by simp⟩
  have hdep12 : witnessSingleMaxChart.dependentGraph.Adj 1 2 := by
    have hlt : (1 : Fin 4) < 2 := by decide
    have hadj : witnessSingleMaxChart.graph.Adj 1 2 := by simp
    rw [witnessSingleMaxChart.dependentGraph_adj_iff_not_indep hlt]
    refine ⟨hadj, fun hind => ?_⟩
    rw [LinkedBarChart.isIndependentLink_iff] at hind
    set q := witnessSingleMaxChart.rightIdx 1 2 hlt hadj
    set p := witnessSingleMaxChart.leftIdx 1 2 hlt hadj
    have hq0 : q.val = 0 := by
      have hlen : (witnessSingleMaxChart.rightNeighbors 1).length = 1 := by rw [hR1]; rfl
      have := q.isLt; omega
    have hp0 : p.val = 0 := by
      have hlen : (witnessSingleMaxChart.leftNeighbors 2).length = 1 := by rw [hL2]; rfl
      have := p.isLt; omega
    have hprR1 : witnessSingleMaxChart.prefixSumR 1 q.val = 0 := by
      rw [hq0, witnessSingleMaxChart.prefixSumR_zero]
    have hprL2 : witnessSingleMaxChart.prefixSumL 2 p.val = 0 := by
      rw [hp0, witnessSingleMaxChart.prefixSumL_zero]
    have hloR : witnessSingleMaxChart.loR 1 q ≤ 3 / 2 := by
      refine (witnessSingleMaxChart.loR_le_blockCenterR 1 q 0).trans ?_
      rw [LinkedBarChart.blockCenterR_eq, hprR1, witnessSingleMaxChart.prefixSumL_zero]
      norm_num
    have hhiR : 5 / 2 ≤ witnessSingleMaxChart.hiR 1 q := by
      refine le_trans ?_ (witnessSingleMaxChart.blockCenterR_le_hiR 1 q le_rfl)
      rw [LinkedBarChart.blockCenterR_eq, hprR1, prefixSumL_len_one _ 1 0 hL1]
      norm_num
    have hloL : witnessSingleMaxChart.loL 2 p ≤ 3 / 2 := by
      refine (witnessSingleMaxChart.loL_le_blockCenterL 2 p 0).trans ?_
      rw [LinkedBarChart.blockCenterL_eq, hprL2, witnessSingleMaxChart.prefixSumR_zero]
      norm_num
    have hhiL : 5 / 2 ≤ witnessSingleMaxChart.hiL 2 p := by
      refine le_trans ?_ (witnessSingleMaxChart.blockCenterL_le_hiL 2 p le_rfl)
      rw [LinkedBarChart.blockCenterL_eq, hprL2, prefixSumR_len_one _ 2 3 hR2]
      norm_num
    rcases hind with ⟨x, hx1, hx2, _⟩ | (h | h) | (h | h)
    · fin_cases x <;> simp at hx1 hx2
    · linarith
    · linarith
    · linarith
    · linarith
  have hpaths := witnessSingleMaxChart.dependentGraph_isPaths_of_singleLocalMax hmax
  exact ⟨hmax, hm, hdep12, hpaths.1, hpaths.2,
    witnessSingleMaxChart.solveForestDL_correct hpaths.1,
    witnessSingleMaxChart.solveForestDL_time_le hpaths.1 hm⟩

/-! ### 3. Witness 3: V-Shaped Chart with Cyclic DLs and Acyclic NADLs (`n = 5, m = 5`) -/

/-- A 5-bar V-shaped chart with edges `{0,1}, {1,2}, {2,3}, {3,4}, {1,3}` (all weight `2`) and
vertex weights `[12, 2, 1, 2, 12]`: bar heights are `[14, 8, 5, 8, 14]` (`SingleLocalMin` at `2`),
while `{1, 2}`, `{2, 3}` are ADLs and `{1, 3}` is an NADL (forming a triangle in
`dependentGraph`). -/
abbrev witnessSingleMinChart : LinkedBarChart 5 where
  graph :=
    { Adj := fun u v =>
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
        (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
      symm := ⟨by
        intro u v h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
      loopless := ⟨by
        intro u h
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
          ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
          ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩ }
  vWeight := fun i => match i.val with | 0 => 12 | 1 => 2 | 2 => 1 | 3 => 2 | _ => 12
  eWeight := fun _ _ => 2
  eWeight_symm := fun _ _ => rfl

/-- `witnessSingleMinChart` satisfies `SingleLocalMin`, has a dependent triangle `1 - 2 - 3`
(both ADLs and an NADL, so `¬ dependentGraph.IsAcyclic` and `1 ≤ maxDepDegree`), has acyclic
`nadlGraph`, and jointly inhabits Lemma 1, Observation 2, Theorem 2, Lemma 4, and Theorem 3. -/
theorem witnessSingleMinChart_spec :
    witnessSingleMinChart.SingleLocalMin ∧
    1 ≤ witnessSingleMinChart.numEdges ∧
    witnessSingleMinChart.nadlGraph.Adj 1 3 ∧
    witnessSingleMinChart.adlGraph.Adj 1 2 ∧
    witnessSingleMinChart.adlGraph.Adj 2 3 ∧
    ¬ witnessSingleMinChart.dependentGraph.IsAcyclic ∧
    witnessSingleMinChart.nadlGraph.IsAcyclic ∧
    IsPlaneOnePageEmbedding witnessSingleMinChart.dependentGraph ∧
    witnessSingleMinChart.dependentGraph.IsOuterplanar ∧
    1 ≤ witnessSingleMinChart.maxDepDegree ∧
    witnessSingleMinChart.solveForestPlusDL.ret = witnessSingleMinChart.minVerticalLength ∧
    witnessSingleMinChart.solveForestPlusDL.time ≤ 640 * (5 ^ 4 * witnessSingleMinChart.numEdges) ∧
    witnessSingleMinChart.solveGeneralFPT.ret = witnessSingleMinChart.minVerticalLength ∧
    witnessSingleMinChart.solveGeneralFPT.time ≤
      7 * min (5 ^ 2) (5 + witnessSingleMinChart.numEdges * (Nat.clog 2 5 + 1)) +
      535 * (witnessSingleMinChart.maxDegree ^ (3 * witnessSingleMinChart.maxDepDegree) *
        witnessSingleMinChart.maxDepDegree * 5) := by
  have hL0 : witnessSingleMinChart.leftNeighbors 0 = [] := by
    rw [LinkedBarChart.leftNeighbors_eq_filter]; decide
  have hR0 : witnessSingleMinChart.rightNeighbors 0 = [1] := by
    rw [LinkedBarChart.rightNeighbors_eq_filter]; decide
  have hL1 : witnessSingleMinChart.leftNeighbors 1 = [0] := by
    rw [LinkedBarChart.leftNeighbors_eq_filter]; decide
  have hR1 : witnessSingleMinChart.rightNeighbors 1 = [2, 3] := by
    rw [LinkedBarChart.rightNeighbors_eq_filter]; decide
  have hL2 : witnessSingleMinChart.leftNeighbors 2 = [1] := by
    rw [LinkedBarChart.leftNeighbors_eq_filter]; decide
  have hR2 : witnessSingleMinChart.rightNeighbors 2 = [3] := by
    rw [LinkedBarChart.rightNeighbors_eq_filter]; decide
  have hL3 : witnessSingleMinChart.leftNeighbors 3 = [2, 1] := by
    rw [LinkedBarChart.leftNeighbors_eq_filter]; decide
  have hR3 : witnessSingleMinChart.rightNeighbors 3 = [4] := by
    rw [LinkedBarChart.rightNeighbors_eq_filter]; decide
  have hL4 : witnessSingleMinChart.leftNeighbors 4 = [3] := by
    rw [LinkedBarChart.leftNeighbors_eq_filter]; decide
  have hR4 : witnessSingleMinChart.rightNeighbors 4 = [] := by
    rw [LinkedBarChart.rightNeighbors_eq_filter]; decide
  have hh0 : witnessSingleMinChart.barHeight 0 = 14 := by
    rw [LinkedBarChart.barHeight_eq_vWeight_add_prefixSums,
      prefixSumL_len_zero _ 0 hL0, prefixSumR_len_one _ 0 1 hR0]
    norm_num
  have hh1 : witnessSingleMinChart.barHeight 1 = 8 := by
    rw [LinkedBarChart.barHeight_eq_vWeight_add_prefixSums,
      prefixSumL_len_one _ 1 0 hL1, prefixSumR_len_two _ 1 2 3 hR1]
    norm_num
  have hh2 : witnessSingleMinChart.barHeight 2 = 5 := by
    rw [LinkedBarChart.barHeight_eq_vWeight_add_prefixSums,
      prefixSumL_len_one _ 2 1 hL2, prefixSumR_len_one _ 2 3 hR2]
    norm_num
  have hh3 : witnessSingleMinChart.barHeight 3 = 8 := by
    rw [LinkedBarChart.barHeight_eq_vWeight_add_prefixSums,
      prefixSumL_len_two _ 3 2 1 hL3, prefixSumR_len_one _ 3 4 hR3]
    norm_num
  have hh4 : witnessSingleMinChart.barHeight 4 = 14 := by
    rw [LinkedBarChart.barHeight_eq_vWeight_add_prefixSums,
      prefixSumL_len_one _ 4 3 hL4, prefixSumR_len_zero _ 4 hR4]
    norm_num
  have hh : ∀ i : Fin 5, witnessSingleMinChart.barHeight i =
      match i.val with | 0 => 14 | 1 => 8 | 2 => 5 | 3 => 8 | _ => 14 := fun i =>
    match i with
    | ⟨0, _⟩ => hh0
    | ⟨1, _⟩ => hh1
    | ⟨2, _⟩ => hh2
    | ⟨3, _⟩ => hh3
    | ⟨4, _⟩ => hh4
  have hmin : witnessSingleMinChart.SingleLocalMin := by
    refine ⟨2, fun i j hij hjm => ?_, fun i j hmi hij => ?_⟩
    · rw [hh i, hh j]
      fin_cases i <;> fin_cases j <;> simp at hij hjm ⊢ <;> norm_num
    · rw [hh i, hh j]
      fin_cases i <;> fin_cases j <;> simp at hmi hij ⊢ <;> norm_num
  have hm : 1 ≤ witnessSingleMinChart.numEdges := by
    rw [LinkedBarChart.numEdges_eq_card_edgeFinset]
    exact Finset.card_pos.2 ⟨s(1, 3), by simp⟩
  have hprefR1_1 : witnessSingleMinChart.prefixSumR 1 1 = 2 := by
    have hlen : (witnessSingleMinChart.rightNeighbors 1).length = 2 := by rw [hR1]; rfl
    have hs := witnessSingleMinChart.prefixSumR_succ 1 ⟨0, by omega⟩
    rw [witnessSingleMinChart.prefixSumR_zero, zero_add] at hs
    simpa using hs
  have hprefL3_1 : witnessSingleMinChart.prefixSumL 3 1 = 2 := by
    have hlen : (witnessSingleMinChart.leftNeighbors 3).length = 2 := by rw [hL3]; rfl
    have hs := witnessSingleMinChart.prefixSumL_succ 3 ⟨0, by omega⟩
    rw [witnessSingleMinChart.prefixSumL_zero, zero_add] at hs
    simpa using hs
  have hdep13 : witnessSingleMinChart.dependentGraph.Adj 1 3 := by
    have hlt : (1 : Fin 5) < 3 := by decide
    have hadj : witnessSingleMinChart.graph.Adj 1 3 := by simp
    rw [witnessSingleMinChart.dependentGraph_adj_iff_not_indep hlt]
    refine ⟨hadj, fun hind => ?_⟩
    rw [LinkedBarChart.isIndependentLink_iff] at hind
    set q := witnessSingleMinChart.rightIdx 1 3 hlt hadj
    set p := witnessSingleMinChart.leftIdx 1 3 hlt hadj
    have hq1 : q.val = 1 := by
      have hg := witnessSingleMinChart.getElem_rightIdx 1 3 hlt hadj
      have hlen : (witnessSingleMinChart.rightNeighbors 1).length = 2 := by rw [hR1]; rfl
      have hlt' := q.isLt
      have hcases : q.val = 0 ∨ q.val = 1 := by omega
      rcases hcases with h0 | h1
      · have : (witnessSingleMinChart.rightNeighbors 1)[q.val] = 2 := by simp [h0, hR1]
        rw [this] at hg; exact absurd hg (by decide)
      · exact h1
    have hp1 : p.val = 1 := by
      have hg := witnessSingleMinChart.getElem_leftIdx 1 3 hlt hadj
      have hlen : (witnessSingleMinChart.leftNeighbors 3).length = 2 := by rw [hL3]; rfl
      have hlt' := p.isLt
      have hcases : p.val = 0 ∨ p.val = 1 := by omega
      rcases hcases with h0 | h1
      · have : (witnessSingleMinChart.leftNeighbors 3)[p.val] = 2 := by simp [h0, hL3]
        rw [this] at hg; exact absurd hg (by decide)
      · exact h1
    have hprR1 : witnessSingleMinChart.prefixSumR 1 q.val = 2 := by rw [hq1, hprefR1_1]
    have hprL3 : witnessSingleMinChart.prefixSumL 3 p.val = 2 := by rw [hp1, hprefL3_1]
    have hloR : witnessSingleMinChart.loR 1 q ≤ 5 := by
      refine (witnessSingleMinChart.loR_le_blockCenterR 1 q 0).trans ?_
      rw [LinkedBarChart.blockCenterR_eq, hprR1, witnessSingleMinChart.prefixSumL_zero]
      norm_num
    have hhiR : 7 ≤ witnessSingleMinChart.hiR 1 q := by
      refine le_trans ?_ (witnessSingleMinChart.blockCenterR_le_hiR 1 q le_rfl)
      rw [LinkedBarChart.blockCenterR_eq, hprR1, prefixSumL_len_one _ 1 0 hL1]
      norm_num
    have hloL : witnessSingleMinChart.loL 3 p ≤ 5 := by
      refine (witnessSingleMinChart.loL_le_blockCenterL 3 p 0).trans ?_
      rw [LinkedBarChart.blockCenterL_eq, hprL3, witnessSingleMinChart.prefixSumR_zero]
      norm_num
    have hhiL : 7 ≤ witnessSingleMinChart.hiL 3 p := by
      refine le_trans ?_ (witnessSingleMinChart.blockCenterL_le_hiL 3 p le_rfl)
      rw [LinkedBarChart.blockCenterL_eq, hprL3, prefixSumR_len_one _ 3 4 hR3]
      norm_num
    rcases hind with ⟨x, hx1, hx2, hxle⟩ | (h | h) | (h | h)
    · rw [hh x] at hxle
      fin_cases x <;> simp at hx1 hx2
      change witnessSingleMinChart.hiR 1 q ≤ 5 ∨ witnessSingleMinChart.hiL 3 p ≤ 5 at hxle
      rcases hxle with h | h <;> linarith
    · linarith
    · linarith
    · linarith
    · linarith
  have hdep12 : witnessSingleMinChart.dependentGraph.Adj 1 2 := by
    have hlt : (1 : Fin 5) < 2 := by decide
    have hadj : witnessSingleMinChart.graph.Adj 1 2 := by simp
    rw [witnessSingleMinChart.dependentGraph_adj_iff_not_indep hlt]
    refine ⟨hadj, fun hind => ?_⟩
    rw [LinkedBarChart.isIndependentLink_iff] at hind
    set q := witnessSingleMinChart.rightIdx 1 2 hlt hadj
    set p := witnessSingleMinChart.leftIdx 1 2 hlt hadj
    have hq0 : q.val = 0 := by
      have hg := witnessSingleMinChart.getElem_rightIdx 1 2 hlt hadj
      have hlen : (witnessSingleMinChart.rightNeighbors 1).length = 2 := by rw [hR1]; rfl
      have hlt' := q.isLt
      have hcases : q.val = 0 ∨ q.val = 1 := by omega
      rcases hcases with h0 | h1
      · exact h0
      · have : (witnessSingleMinChart.rightNeighbors 1)[q.val] = 3 := by simp [h1, hR1]
        rw [this] at hg; exact absurd hg (by decide)
    have hp0 : p.val = 0 := by
      have hlen : (witnessSingleMinChart.leftNeighbors 2).length = 1 := by rw [hL2]; rfl
      have := p.isLt; omega
    have hprR1 : witnessSingleMinChart.prefixSumR 1 q.val = 0 := by
      rw [hq0, witnessSingleMinChart.prefixSumR_zero]
    have hprL2 : witnessSingleMinChart.prefixSumL 2 p.val = 0 := by
      rw [hp0, witnessSingleMinChart.prefixSumL_zero]
    have hloR : witnessSingleMinChart.loR 1 q ≤ 3 := by
      refine (witnessSingleMinChart.loR_le_blockCenterR 1 q 0).trans ?_
      rw [LinkedBarChart.blockCenterR_eq, hprR1, witnessSingleMinChart.prefixSumL_zero]
      norm_num
    have hhiR : 5 ≤ witnessSingleMinChart.hiR 1 q := by
      refine le_trans ?_ (witnessSingleMinChart.blockCenterR_le_hiR 1 q le_rfl)
      rw [LinkedBarChart.blockCenterR_eq, hprR1, prefixSumL_len_one _ 1 0 hL1]
      norm_num
    have hloL : witnessSingleMinChart.loL 2 p ≤ 2 := by
      refine (witnessSingleMinChart.loL_le_blockCenterL 2 p 0).trans ?_
      rw [LinkedBarChart.blockCenterL_eq, hprL2, witnessSingleMinChart.prefixSumR_zero]
      norm_num
    have hhiL : 4 ≤ witnessSingleMinChart.hiL 2 p := by
      refine le_trans ?_ (witnessSingleMinChart.blockCenterL_le_hiL 2 p le_rfl)
      rw [LinkedBarChart.blockCenterL_eq, hprL2, prefixSumR_len_one _ 2 3 hR2]
      norm_num
    rcases hind with ⟨x, hx1, hx2, _⟩ | (h | h) | (h | h)
    · fin_cases x <;> simp at hx1 hx2
    · linarith
    · linarith
    · linarith
    · linarith
  have hdep23 : witnessSingleMinChart.dependentGraph.Adj 2 3 := by
    have hlt : (2 : Fin 5) < 3 := by decide
    have hadj : witnessSingleMinChart.graph.Adj 2 3 := by simp
    rw [witnessSingleMinChart.dependentGraph_adj_iff_not_indep hlt]
    refine ⟨hadj, fun hind => ?_⟩
    rw [LinkedBarChart.isIndependentLink_iff] at hind
    set q := witnessSingleMinChart.rightIdx 2 3 hlt hadj
    set p := witnessSingleMinChart.leftIdx 2 3 hlt hadj
    have hq0 : q.val = 0 := by
      have hlen : (witnessSingleMinChart.rightNeighbors 2).length = 1 := by rw [hR2]; rfl
      have := q.isLt; omega
    have hp0 : p.val = 0 := by
      have hg := witnessSingleMinChart.getElem_leftIdx 2 3 hlt hadj
      have hlen : (witnessSingleMinChart.leftNeighbors 3).length = 2 := by rw [hL3]; rfl
      have hlt' := p.isLt
      have hcases : p.val = 0 ∨ p.val = 1 := by omega
      rcases hcases with h0 | h1
      · exact h0
      · have : (witnessSingleMinChart.leftNeighbors 3)[p.val] = 1 := by simp [h1, hL3]
        rw [this] at hg; exact absurd hg (by decide)
    have hprR2 : witnessSingleMinChart.prefixSumR 2 q.val = 0 := by
      rw [hq0, witnessSingleMinChart.prefixSumR_zero]
    have hprL3 : witnessSingleMinChart.prefixSumL 3 p.val = 0 := by
      rw [hp0, witnessSingleMinChart.prefixSumL_zero]
    have hloR : witnessSingleMinChart.loR 2 q ≤ 2 := by
      refine (witnessSingleMinChart.loR_le_blockCenterR 2 q 0).trans ?_
      rw [LinkedBarChart.blockCenterR_eq, hprR2, witnessSingleMinChart.prefixSumL_zero]
      norm_num
    have hhiR : 4 ≤ witnessSingleMinChart.hiR 2 q := by
      refine le_trans ?_ (witnessSingleMinChart.blockCenterR_le_hiR 2 q le_rfl)
      rw [LinkedBarChart.blockCenterR_eq, hprR2, prefixSumL_len_one _ 2 1 hL2]
      norm_num
    have hloL : witnessSingleMinChart.loL 3 p ≤ 3 := by
      refine (witnessSingleMinChart.loL_le_blockCenterL 3 p 0).trans ?_
      rw [LinkedBarChart.blockCenterL_eq, hprL3, witnessSingleMinChart.prefixSumR_zero]
      norm_num
    have hhiL : 5 ≤ witnessSingleMinChart.hiL 3 p := by
      refine le_trans ?_ (witnessSingleMinChart.blockCenterL_le_hiL 3 p le_rfl)
      rw [LinkedBarChart.blockCenterL_eq, hprL3, prefixSumR_len_one _ 3 4 hR3]
      norm_num
    rcases hind with ⟨x, hx1, hx2, _⟩ | (h | h) | (h | h)
    · fin_cases x <;> simp at hx1 hx2
    · linarith
    · linarith
    · linarith
    · linarith
  have hnadl13 : witnessSingleMinChart.nadlGraph.Adj 1 3 :=
    witnessSingleMinChart.nadlGraph_adj_iff.2 ⟨hdep13, by decide⟩
  have hadl12 : witnessSingleMinChart.adlGraph.Adj 1 2 :=
    witnessSingleMinChart.adlGraph_adj_iff.2 ⟨hdep12, Or.inl rfl⟩
  have hadl23 : witnessSingleMinChart.adlGraph.Adj 2 3 :=
    witnessSingleMinChart.adlGraph_adj_iff.2 ⟨hdep23, Or.inl rfl⟩
  have hnot_acyc : ¬ witnessSingleMinChart.dependentGraph.IsAcyclic := by
    intro hacyc
    let cyc : witnessSingleMinChart.dependentGraph.Walk 1 1 :=
      .cons hdep12 (.cons hdep23 (.cons hdep13.symm .nil))
    have hcyc : cyc.IsCycle :=
      { edges_nodup := by simp [cyc]
        ne_nil := by simp [cyc]
        support_nodup := by simp [cyc] }
    exact hacyc cyc hcyc
  have hnadl_ac := witnessSingleMinChart.nadlGraph_isAcyclic_of_singleLocalMin hmin
  have hδ : 1 ≤ witnessSingleMinChart.maxDepDegree := by
    have h1 : 1 ≤ witnessSingleMinChart.depDegree 1 := by
      rw [LinkedBarChart.depDegree_eq_card_filter]
      exact Finset.card_pos.2 ⟨3, by simp [hdep13]⟩
    exact h1.trans (witnessSingleMinChart.depDegree_le_maxDepDegree 1)
  exact ⟨hmin, hm, hnadl13, hadl12, hadl23, hnot_acyc, hnadl_ac,
    witnessSingleMinChart.dependentGraph_isPlaneOnePageEmbedding,
    witnessSingleMinChart.dependentGraph_isOuterplanar,
    hδ,
    witnessSingleMinChart.solveForestPlusDL_correct hnadl_ac,
    witnessSingleMinChart.solveForestPlusDL_time_le hnadl_ac hm,
    witnessSingleMinChart.solveGeneralFPT_correct,
    witnessSingleMinChart.solveGeneralFPT_time_le hδ⟩

/-! ### 4. Witness 4: Concrete `ThreeDM` Instance (`size = 2`) -/

/-- A concrete non-trivial 3-Dimensional Matching instance of size `2` with a redundant triple. -/
@[expose] def witnessThreeDM : ThreeDMInstance :=
  ⟨2, [(0, 0, 0), (1, 1, 1), (0, 1, 0)]⟩

/-- `witnessThreeDM` belongs to `ThreeDM`, and its image under `threeDMToThreePartition` belongs to
`ThreePartitionStrict`. -/
theorem witnessThreeDM_spec :
    witnessThreeDM ∈ ThreeDM ∧
    threeDMToThreePartition witnessThreeDM ∈ ThreePartitionStrict := by
  have hmem : witnessThreeDM ∈ ThreeDM := by
    refine ⟨?_, [(0, 0, 0), (1, 1, 1)], ?_, ?_, ?_, ?_⟩
    · intro t ht
      simp only [witnessThreeDM, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> decide
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> decide
    · simp [witnessThreeDM, List.range_succ]
    · simp [witnessThreeDM, List.range_succ]
    · simp [witnessThreeDM, List.range_succ]
  exact ⟨hmem, (threeDMToThreePartition_mem_iff witnessThreeDM).2 hmem⟩

/-! ### 5. Witness 5: Figure 8 of `arXiv:2511.16812` & Negative 3-Partition Witness -/

/-- Exact multiset `S = {9, 9, 9, 11, 11, 11, 12, 12, 15}` (`k = 3`, `T = 33`) from Figure 8 of
`arXiv:2511.16812`. -/
@[expose] def witnessFig8 : List ℕ := [9, 9, 9, 11, 11, 11, 12, 12, 15]

/-- A syntactically valid strict 3-Partition no-instance (`k = 2`, `T = 30`, all entries in
`(7.5, 15)`, yet `13` cannot combine with any two entries to sum to `30`). -/
@[expose] def witnessNoZero3P : List ℕ := [9, 9, 9, 10, 10, 13]

/-- Figure 8 (`witnessFig8`) is a positive witness for `ThreePartitionStrict`,
`MultiUnlinkedZeroLength`, and `MultiUnlinkedVerticalLengthDecision`, while `witnessNoZero3P` is a
non-trivial negative witness (confirming both decision languages are neither empty nor universal).
-/
theorem witnessFig8_and_neg_spec :
    witnessFig8 ∈ ThreePartitionStrict ∧
    threePartitionToChart witnessFig8 ∈ MultiUnlinkedZeroLength ∧
    (threePartitionToChart witnessFig8, 0) ∈ MultiUnlinkedVerticalLengthDecision ∧
    witnessNoZero3P ∉ ThreePartitionStrict ∧
    threePartitionToChart witnessNoZero3P ∉ MultiUnlinkedZeroLength := by
  have hpos3P : witnessFig8 ∈ ThreePartitionStrict := by
    refine ⟨3, 33, by omega, by rfl, by rfl, ?_,
      [[9, 9, 15], [11, 11, 11], [9, 12, 12]], ?_, ?_⟩
    · intro s hs
      simp only [witnessFig8, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · rw [List.perm_iff_count]
      intro a
      by_cases h9 : a = 9
      · subst h9; decide
      · by_cases h11 : a = 11
        · subst h11; decide
        · by_cases h12 : a = 12
          · subst h12; decide
          · by_cases h15 : a = 15
            · subst h15; decide
            · simp [witnessFig8, List.count_cons, beq_false_of_ne (Ne.symm h9),
                beq_false_of_ne (Ne.symm h11), beq_false_of_ne (Ne.symm h12),
                beq_false_of_ne (Ne.symm h15)]
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> decide
  have hposChart : threePartitionToChart witnessFig8 ∈ MultiUnlinkedZeroLength :=
    (threePartitionToChart_mem_iff witnessFig8).2 hpos3P
  have hposDec : (threePartitionToChart witnessFig8, 0) ∈ MultiUnlinkedVerticalLengthDecision := by
    obtain ⟨hwf, st, hval, h0⟩ := hposChart
    exact ⟨hwf, st, hval, by simp [h0]⟩
  have hneg3P : witnessNoZero3P ∉ ThreePartitionStrict := by
    rintro ⟨k, T, hk, hlen, hsum, _, gs, hperm, hgs⟩
    have hk2 : k = 2 := by simp [witnessNoZero3P] at hlen; omega
    have hT30 : T = 30 := by simp [witnessNoZero3P, hk2] at hsum; omega
    have h13_mem : 13 ∈ gs.flatten := by
      rw [hperm.mem_iff]
      simp [witnessNoZero3P]
    obtain ⟨g, hg, h13g⟩ := List.mem_flatten.1 h13_mem
    obtain ⟨hg3, hgsum⟩ := hgs g hg
    have hg_all : ∀ x ∈ g, 9 ≤ x := by
      intro x hx
      have hx_mem : x ∈ witnessNoZero3P := by
        rw [← hperm.mem_iff]
        exact List.mem_flatten.2 ⟨g, hg, hx⟩
      simp only [witnessNoZero3P, List.mem_cons, List.not_mem_nil, or_false] at hx_mem
      rcases hx_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    match g, hg3 with
    | [a, b, c], _ =>
      have ha := hg_all a (by simp)
      have hb := hg_all b (by simp)
      have hc := hg_all c (by simp)
      simp only [List.sum_cons, List.sum_nil, add_zero] at hgsum
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h13g
      rcases h13g with rfl | rfl | rfl <;> omega
  have hnegChart : threePartitionToChart witnessNoZero3P ∉ MultiUnlinkedZeroLength := fun h =>
    hneg3P ((threePartitionToChart_mem_iff witnessNoZero3P).1 h)
  exact ⟨hpos3P, hposChart, hposDec, hneg3P, hnegChart⟩

end Papers.arxiv_2511_16812
