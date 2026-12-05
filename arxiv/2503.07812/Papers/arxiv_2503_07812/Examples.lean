module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Lienkamp, Mike Hewitt, Axel
   Parmentier, Maximilian Schiffer, "Operational route planning under uncertainty for Demand
   Adaptive Systems", arXiv:2503.07812, https://arxiv.org/abs/2503.07812. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07812.Defs
public import Papers.arxiv_2503_07812.Routing
public import Papers.arxiv_2503_07812.DynamicMDP
public import Papers.arxiv_2503_07812.Decomposition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity Witnesses and Source Discrepancy Counterexamples

Constructs a non-degenerate two-segment DAS network (`n = 2`, three compulsory stops `0, 1, 2`,
optional stop sets `F_0 = {3, 4}` and `F_1 = {5}`, positive arc costs and travel times, tight
time windows) and three passenger requests obeying all standing hypotheses of Section 3.1.

## Main declarations

- `Papers.arxiv_2503_07812.exampleNet` and `Papers.arxiv_2503_07812.exampleReqs`:
  Concrete two-segment DAS network and requests satisfying all standing assumptions.
- `Papers.arxiv_2503_07812.example_directPath_feasible`,
  `Papers.arxiv_2503_07812.example_r0_feasible`,
  `Papers.arxiv_2503_07812.example_r1_infeasible`:
  Non-vacuity witnesses demonstrating both feasible and infeasible subproblems on `exampleNet`.
- `Papers.arxiv_2503_07812.example_decomp_nonvacuous`:
  Joint non-vacuity witness for Theorem 1 and the exact scenario decomposition (Equation 7)
  over three scenarios with `Optimization.uniformWeights (Fin 3)`.
- `Papers.arxiv_2503_07812.subtour_omission_counterexample`:
  Counterexample (Erratum 1) showing that omitting the subtour elimination constraint in
  compiled Problem (8) (`contents/methodology.tex:147`) violates Equation (7)
  (`contents/methodology.tex:112`) and Problem (8)–Problem (1) equivalence
  (`contents/methodology.tex:169`) on `exampleNet` (`7 < 105`).
- `Papers.arxiv_2503_07812.consensus_threshold_counterexample`:
  Counterexample (Erratum 2) showing that the literal threshold `|Ω| / 2` in Equation (9)
  (`contents/methodology.tex:187`) rejects even unanimously approved requests for `|Ω| = 3`
  under probability weights `Optimization.uniformWeights (Fin 3)`, whereas the normalized
  threshold `1 / 2` accepts.
-/

namespace Papers.arxiv_2503_07812

open scoped BigOperators

public section

/-! ### 1. Concrete Two-Segment DAS Network (`Fin 6`, `n = 2`) -/

/-- Segment `0` digraph on `Fin 6`: compulsory `0 → 1`, detour `0 → 3 → 1`, and optional
2-cycle `3 ↔ 4`. -/
private abbrev seg0Adj (u v : Fin 6) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)

/-- Segment `1` digraph on `Fin 6`: compulsory `1 → 2` and detour `1 → 5 → 2`. -/
private abbrev seg1Adj (u v : Fin 6) : Prop :=
  (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 2)

/-- Positive arc cost/duration function on `Fin 6`: `4` on `(0, 3)` and `(3, 1)`, `1` elsewhere. -/
private def exampleWeight (u v : Fin 6) : ℝ :=
  if (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then 4 else 1

/-- Non-degenerate two-segment DAS network on `Fin 6` with compulsory stops `0, 1, 2`, optional
stops `F_0 = {3, 4}` and `F_1 = {5}`, time windows `[0, 0]`, `[0, 5]`, `[0, 10]`, and positive
arc costs and travel times. -/
def exampleNet : DASNetwork (Fin 6) 2 where
  compStop := ⟨fun k => Fin.castLE (by omega) k, fun a b h => by
    ext
    simpa [Fin.castLE] using congrArg Fin.val h⟩
  earliest := fun _ => 0
  latest := fun k => match k.val with
    | 0 => 0
    | 1 => 5
    | _ => 10
  timeWindow_le := by
    intro k
    fin_cases k <;> norm_num
  optStops := fun h => if h.val = 0 then {3, 4} else {5}
  optStops_pairwise_disjoint := by
    intro h₁ h₂ hne
    fin_cases h₁ <;> fin_cases h₂
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  optStops_disjoint_comp := by
    intro h k
    fin_cases h <;> fin_cases k <;> decide
  segGraph := fun h => if h.val = 0 then ⟨seg0Adj⟩ else ⟨seg1Adj⟩
  segGraph_loopless := by
    intro h
    rw [Digraph.isLoopless_iff]
    intro v
    fin_cases h <;> fin_cases v <;> simp [seg0Adj, seg1Adj]
  segGraph_adj_src := by
    intro h u v hadj
    fin_cases h
    · rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  segGraph_adj_dst := by
    intro h u v hadj
    fin_cases h
    · rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  cost := exampleWeight
  travelTime := exampleWeight
  cost_pos := by
    intro h u v _
    unfold exampleWeight
    split_ifs <;> norm_num
  travelTime_pos := by
    intro h u v _
    unfold exampleWeight
    split_ifs <;> norm_num

private lemma mem_exampleNet_allNodes (v : Fin 6) : v ∈ exampleNet.allNodes := by
  rw [DASNetwork.mem_allNodes_iff]
  fin_cases v
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inl ⟨2, rfl⟩
  · exact Or.inr ⟨0, by decide⟩
  · exact Or.inr ⟨0, by decide⟩
  · exact Or.inr ⟨1, by decide⟩

/-- Three concrete passenger requests on `exampleNet`:
- `0`: `{0} → {5}` with utility `10` (feasible detour in segment `1`),
- `1`: `{3} → {5}` with utility `100` (obeys optional segment precedence `0 < 1`, infeasible under
  subtour elimination, but spuriously served by the `3 ↔ 4` subtour if (1g) is omitted),
- `2`: `{0} → {2}` with utility `5` (always served by the compulsory backbone). -/
def exampleReqs : Fin 3 → DASRequest exampleNet
  | ⟨0, _⟩ =>
    { originStops := {0}
      destStops := {5}
      originStops_subset := fun v _ => mem_exampleNet_allNodes v
      destStops_subset := fun v _ => mem_exampleNet_allNodes v
      utility := 10
      utility_pos := by norm_num
      optional_precedence := by
        intro h₁ _ v₁ _ hv₁ hopt₁ _ _
        simp only [Finset.mem_singleton] at hv₁
        subst hv₁
        fin_cases h₁ <;> simp [exampleNet] at hopt₁ }
  | ⟨1, _⟩ =>
    { originStops := {3}
      destStops := {5}
      originStops_subset := fun v _ => mem_exampleNet_allNodes v
      destStops_subset := fun v _ => mem_exampleNet_allNodes v
      utility := 100
      utility_pos := by norm_num
      optional_precedence := by
        intro h₁ h₂ v₁ v₂ hv₁ hopt₁ hv₂ hopt₂
        simp only [Finset.mem_singleton] at hv₁ hv₂
        subst hv₁; subst hv₂
        fin_cases h₁ <;> fin_cases h₂
        · simp [exampleNet] at hopt₂
        · decide
        · simp [exampleNet] at hopt₁
        · simp [exampleNet] at hopt₁ }
  | ⟨2, _⟩ =>
    { originStops := {0}
      destStops := {2}
      originStops_subset := fun v _ => mem_exampleNet_allNodes v
      destStops_subset := fun v _ => mem_exampleNet_allNodes v
      utility := 5
      utility_pos := by norm_num
      optional_precedence := by
        intro h₁ _ v₁ _ hv₁ hopt₁ _ _
        simp only [Finset.mem_singleton] at hv₁
        subst hv₁
        fin_cases h₁ <;> simp [exampleNet] at hopt₁ }

/-! ### 2. Explicit Neighbor / Arc Simplifications on `exampleNet` -/

private lemma exampleNet_seg0_adj (u v : Fin 6) :
    (exampleNet.segGraph 0).Adj u v ↔ seg0Adj u v := Iff.rfl

private lemma exampleNet_seg1_adj (u v : Fin 6) :
    (exampleNet.segGraph 1).Adj u v ↔ seg1Adj u v := Iff.rfl

private lemma exampleNet_graph_adj (u v : Fin 6) :
    exampleNet.graph.Adj u v ↔ seg0Adj u v ∨ seg1Adj u v := by
  rw [DASNetwork.graph_adj_iff]
  constructor
  · rintro ⟨h, hadj⟩
    fin_cases h
    · exact Or.inl hadj
    · exact Or.inr hadj
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

private lemma exampleNet_segArcs0 :
    exampleNet.segArcs 0 = {(0, 1), (0, 3), (3, 1), (3, 4), (4, 3)} := by
  ext ⟨u, v⟩
  rw [DASNetwork.mem_segArcs_iff, exampleNet_seg0_adj]
  fin_cases u <;> fin_cases v <;> decide

private lemma exampleNet_segArcs1 :
    exampleNet.segArcs 1 = {(1, 2), (1, 5), (5, 2)} := by
  ext ⟨u, v⟩
  rw [DASNetwork.mem_segArcs_iff, exampleNet_seg1_adj]
  fin_cases u <;> fin_cases v <;> decide

private lemma exampleNet_arcs :
    exampleNet.arcs =
      {(0, 1), (0, 3), (3, 1), (3, 4), (4, 3), (1, 2), (1, 5), (5, 2)} := by
  ext ⟨u, v⟩
  rw [DASNetwork.mem_arcs_iff, exampleNet_graph_adj]
  fin_cases u <;> fin_cases v <;> decide

private lemma exampleNet_out0 : exampleNet.outNeighbors 0 = {1, 3} := by
  ext v; rw [DASNetwork.mem_outNeighbors_iff, exampleNet_graph_adj]; fin_cases v <;> decide

private lemma exampleNet_out1 : exampleNet.outNeighbors 1 = {2, 5} := by
  ext v; rw [DASNetwork.mem_outNeighbors_iff, exampleNet_graph_adj]; fin_cases v <;> decide

private lemma exampleNet_out2 : exampleNet.outNeighbors 2 = ∅ := by
  ext v; rw [DASNetwork.mem_outNeighbors_iff, exampleNet_graph_adj]; fin_cases v <;> decide

private lemma exampleNet_out3 : exampleNet.outNeighbors 3 = {1, 4} := by
  ext v; rw [DASNetwork.mem_outNeighbors_iff, exampleNet_graph_adj]; fin_cases v <;> decide

private lemma exampleNet_out4 : exampleNet.outNeighbors 4 = {3} := by
  ext v; rw [DASNetwork.mem_outNeighbors_iff, exampleNet_graph_adj]; fin_cases v <;> decide

private lemma exampleNet_out5 : exampleNet.outNeighbors 5 = {2} := by
  ext v; rw [DASNetwork.mem_outNeighbors_iff, exampleNet_graph_adj]; fin_cases v <;> decide

private lemma exampleNet_in0 : exampleNet.inNeighbors 0 = ∅ := by
  ext v; rw [DASNetwork.mem_inNeighbors_iff, exampleNet_graph_adj]; fin_cases v <;> decide

private lemma exampleNet_in1 : exampleNet.inNeighbors 1 = {0, 3} := by
  ext v; rw [DASNetwork.mem_inNeighbors_iff, exampleNet_graph_adj]; fin_cases v <;> decide

private lemma exampleNet_in2 : exampleNet.inNeighbors 2 = {1, 5} := by
  ext v; rw [DASNetwork.mem_inNeighbors_iff, exampleNet_graph_adj]; fin_cases v <;> decide

private lemma exampleNet_in3 : exampleNet.inNeighbors 3 = {0, 4} := by
  ext v; rw [DASNetwork.mem_inNeighbors_iff, exampleNet_graph_adj]; fin_cases v <;> decide

private lemma exampleNet_in4 : exampleNet.inNeighbors 4 = {3} := by
  ext v; rw [DASNetwork.mem_inNeighbors_iff, exampleNet_graph_adj]; fin_cases v <;> decide

private lemma exampleNet_in5 : exampleNet.inNeighbors 5 = {1} := by
  ext v; rw [DASNetwork.mem_inNeighbors_iff, exampleNet_graph_adj]; fin_cases v <;> decide

private lemma exampleNet_flowDemand (i : Fin 6) :
    exampleNet.flowDemand i = if i = 0 then 1 else if i = 2 then -1 else 0 := by
  fin_cases i
  · exact exampleNet.flowDemand_first
  · exact exampleNet.flowDemand_other (by decide) (by decide)
  · exact exampleNet.flowDemand_last
  · exact exampleNet.flowDemand_other (by decide) (by decide)
  · exact exampleNet.flowDemand_other (by decide) (by decide)
  · exact exampleNet.flowDemand_other (by decide) (by decide)

/-! ### 3. Concrete Routes and Non-Vacuity Witnesses -/

/-- Feasible detour route `0 → 1 → 5 → 2` serving request `0` (`{0} → {5}`) with cost `3`. -/
private def detourRouteX (u v : Fin 6) : ℝ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 2) then 1 else 0

/-- Spurious route `0 → 1 → 5 → 2` plus disconnected 2-cycle `3 ↔ 4`, feasible without (1g). -/
private def subtourRouteX (u v : Fin 6) : ℝ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
  then 1 else 0

private lemma detourRoute_feasible :
    RouteFeasible exampleNet detourRouteX
      (fun k => match k.val with | 0 => 0 | 1 => 1 | _ => 3) := by
  rw [routeFeasible_iff, isBinaryArcVar_iff, flowConservation_iff, compulsoryTimes_iff,
    subtourElim_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e _
    unfold detourRouteX
    split_ifs <;> simp
  · intro i _
    rw [exampleNet_flowDemand]
    fin_cases i
    · change ∑ j ∈ exampleNet.outNeighbors 0, detourRouteX 0 j -
          ∑ j ∈ exampleNet.inNeighbors 0, detourRouteX j 0 = _
      rw [exampleNet_out0, exampleNet_in0]; norm_num [detourRouteX]
    · change ∑ j ∈ exampleNet.outNeighbors 1, detourRouteX 1 j -
          ∑ j ∈ exampleNet.inNeighbors 1, detourRouteX j 1 = _
      rw [exampleNet_out1, exampleNet_in1]; norm_num [detourRouteX]
    · change ∑ j ∈ exampleNet.outNeighbors 2, detourRouteX 2 j -
          ∑ j ∈ exampleNet.inNeighbors 2, detourRouteX j 2 = _
      rw [exampleNet_out2, exampleNet_in2]; norm_num [detourRouteX]
    · change ∑ j ∈ exampleNet.outNeighbors 3, detourRouteX 3 j -
          ∑ j ∈ exampleNet.inNeighbors 3, detourRouteX j 3 = _
      rw [exampleNet_out3, exampleNet_in3]; norm_num [detourRouteX]
    · change ∑ j ∈ exampleNet.outNeighbors 4, detourRouteX 4 j -
          ∑ j ∈ exampleNet.inNeighbors 4, detourRouteX j 4 = _
      rw [exampleNet_out4, exampleNet_in4]; norm_num [detourRouteX]
    · change ∑ j ∈ exampleNet.outNeighbors 5, detourRouteX 5 j -
          ∑ j ∈ exampleNet.inNeighbors 5, detourRouteX j 5 = _
      rw [exampleNet_out5, exampleNet_in5]; norm_num [detourRouteX]
  · refine ⟨?_, ?_⟩
    · intro h
      fin_cases h
      · change (0 : ℝ) + segDuration exampleNet detourRouteX 0 ≤ 1
        rw [segDuration_def, exampleNet_segArcs0]
        norm_num [exampleNet, exampleWeight, detourRouteX]
      · change (1 : ℝ) + segDuration exampleNet detourRouteX 1 ≤ 3
        rw [segDuration_def, exampleNet_segArcs1]
        norm_num [exampleNet, exampleWeight, detourRouteX]
    · intro k
      fin_cases k <;> norm_num [exampleNet]
  · intro h Q hQ hcard
    have hsum_le :
        ∑ e ∈ exampleNet.segArcsIn h Q, detourRouteX e.1 e.2 ≤
          ∑ e ∈ exampleNet.segArcs h, detourRouteX e.1 e.2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro e he
        exact (exampleNet.mem_segArcs_iff h e).mpr ((exampleNet.mem_segArcsIn_iff h Q e).mp he).1
      · intro e _ _
        unfold detourRouteX; split_ifs <;> norm_num
    fin_cases h
    · change ∑ e ∈ exampleNet.segArcsIn 0 Q, detourRouteX e.1 e.2 ≤ (Q.card : ℝ) - 1
      change ∑ e ∈ exampleNet.segArcsIn 0 Q, detourRouteX e.1 e.2 ≤
        ∑ e ∈ exampleNet.segArcs 0, detourRouteX e.1 e.2 at hsum_le
      have hseg0 : ∑ e ∈ exampleNet.segArcs 0, detourRouteX e.1 e.2 = 1 := by
        rw [exampleNet_segArcs0]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num [detourRouteX]
      have hcardR : (2 : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hcard
      linarith
    · change ∑ e ∈ exampleNet.segArcsIn 1 Q, detourRouteX e.1 e.2 ≤ (Q.card : ℝ) - 1
      change ∑ e ∈ exampleNet.segArcsIn 1 Q, detourRouteX e.1 e.2 ≤
        ∑ e ∈ exampleNet.segArcs 1, detourRouteX e.1 e.2 at hsum_le
      by_cases hQ2 : Q.card = 2
      · have h15 :
            (1, 5) ∈ exampleNet.segArcsIn 1 Q → (5, 2) ∈ exampleNet.segArcsIn 1 Q → False := by
          intro h1 h2
          rw [DASNetwork.mem_segArcsIn_iff] at h1 h2
          have hsub : ({1, 5, 2} : Finset (Fin 6)) ⊆ Q := by
            intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl
            · exact h1.2.1
            · exact h1.2.2
            · exact h2.2.2
          have hle : 3 ≤ Q.card := by
            calc 3 = ({1, 5, 2} : Finset (Fin 6)).card := by decide
            _ ≤ Q.card := Finset.card_le_card hsub
          omega
        have hsub :
            ∑ e ∈ exampleNet.segArcsIn 1 Q, detourRouteX e.1 e.2 ≤ 1 := by
          have hle_sub : exampleNet.segArcsIn 1 Q ⊆ exampleNet.segArcs 1 := by
            intro e he
            exact (exampleNet.mem_segArcs_iff 1 e).mpr
              ((exampleNet.mem_segArcsIn_iff 1 Q e).mp he).1
          have hsplit :
              ∑ e ∈ exampleNet.segArcsIn 1 Q, detourRouteX e.1 e.2 =
                ∑ e ∈ exampleNet.segArcs 1,
                  if e ∈ exampleNet.segArcsIn 1 Q then detourRouteX e.1 e.2 else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext e
            simp only [Finset.mem_filter]
            exact ⟨fun he => ⟨hle_sub he, he⟩, fun h => h.2⟩
          rw [hsplit, exampleNet_segArcs1]
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          have h12val : detourRouteX 1 2 = 0 := by norm_num [detourRouteX]
          have h15val : detourRouteX 1 5 = 1 := by norm_num [detourRouteX]
          have h52val : detourRouteX 5 2 = 1 := by norm_num [detourRouteX]
          rw [h12val, h15val, h52val]
          by_cases ha : (1, 5) ∈ exampleNet.segArcsIn 1 Q
          · have hb : (5, 2) ∉ exampleNet.segArcsIn 1 Q := fun hb => h15 ha hb
            simp [ha, hb]
          · by_cases hb : (5, 2) ∈ exampleNet.segArcsIn 1 Q <;> simp [ha, hb]
        rw [hQ2]; norm_num; linarith
      · have hseg1 : ∑ e ∈ exampleNet.segArcs 1, detourRouteX e.1 e.2 = 2 := by
          rw [exampleNet_segArcs1]
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          norm_num [detourRouteX]
        have hcard3 : 3 ≤ Q.card := by omega
        have hcardR : (3 : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hcard3
        linarith

/-- Serving no requests is feasible on `exampleNet` via the direct compulsory path `0 → 1 → 2`. -/
theorem example_directPath_feasible :
    IsFeasibleReqSet exampleNet exampleReqs (∅ : Finset (Fin 3)) := by
  rw [isFeasibleReqSet_empty_iff]
  refine ⟨directPathArcs exampleNet, exists_routeFeasible_directPath (N := exampleNet) ?_ ?_⟩
  · intro h
    fin_cases h
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · refine ⟨fun k => match k.val with | 0 => 0 | 1 => 1 | _ => 2, ?_⟩
    rw [compulsoryTimes_iff]
    refine ⟨?_, ?_⟩
    · intro h
      rw [segDuration_directPathArcs]
      · fin_cases h <;> norm_num [exampleNet, exampleWeight, Fin.castLE]
      · fin_cases h
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
    · intro k
      fin_cases k <;> norm_num [exampleNet]

/-- Request `0` (`{0} → {5}`) is feasible on `exampleNet` via the detour `0 → 1 → 5 → 2`. -/
theorem example_r0_feasible :
    IsFeasibleReqSet exampleNet exampleReqs ({0} : Finset (Fin 3)) := by
  rw [isFeasibleReqSet_iff]
  refine ⟨detourRouteX, fun k => match k.val with | 0 => 0 | 1 => 1 | _ => 3, ?_⟩
  rw [routeServesSet_iff]
  refine ⟨detourRoute_feasible, ?_⟩
  intro r hr
  simp only [Finset.mem_singleton] at hr
  subst hr
  constructor
  · rw [originFlow_def]
    change 1 ≤ ∑ i ∈ ({0} : Finset (Fin 6)), ∑ j ∈ exampleNet.outNeighbors i, detourRouteX i j
    rw [Finset.sum_singleton, exampleNet_out0]
    norm_num [detourRouteX]
  · rw [destFlow_def]
    change 1 ≤ ∑ j ∈ ({5} : Finset (Fin 6)), ∑ i ∈ exampleNet.inNeighbors j, detourRouteX i j
    rw [Finset.sum_singleton, exampleNet_in5]
    norm_num [detourRouteX]

/-- On any feasible route of `exampleNet` (respecting subtour elimination), all arcs touching
optional stops `{3, 4}` must carry zero flow, so `originFlow` for request `1` is `0`. -/
private lemma exampleNet_originFlow_r1_eq_zero {x : Fin 6 → Fin 6 → ℝ} {t : Fin 3 → ℝ}
    (hroute : RouteFeasible exampleNet x t) :
    originFlow exampleNet (exampleReqs 1) x = 0 := by
  rw [routeFeasible_iff, isBinaryArcVar_iff, flowConservation_iff, compulsoryTimes_iff,
    subtourElim_iff] at hroute
  rcases hroute with ⟨hbin, hflow, htimes, hsub⟩
  have h03_bin : x 0 3 = 0 ∨ x 0 3 = 1 :=
    hbin (0, 3) (by rw [exampleNet_arcs]; decide)
  have h31_bin : x 3 1 = 0 ∨ x 3 1 = 1 :=
    hbin (3, 1) (by rw [exampleNet_arcs]; decide)
  have h34_bin : x 3 4 = 0 ∨ x 3 4 = 1 :=
    hbin (3, 4) (by rw [exampleNet_arcs]; decide)
  have h43_bin : x 4 3 = 0 ∨ x 4 3 = 1 :=
    hbin (4, 3) (by rw [exampleNet_arcs]; decide)
  have h01_bin : x 0 1 = 0 ∨ x 0 1 = 1 :=
    hbin (0, 1) (by rw [exampleNet_arcs]; decide)
  -- Flow conservation at vertex 4 gives x 4 3 = x 3 4.
  have hflow4 : x 4 3 = x 3 4 := by
    have h4 := hflow 4 (mem_exampleNet_allNodes 4)
    rw [exampleNet_out4, exampleNet_in4, exampleNet_flowDemand] at h4
    norm_num at h4
    linarith
  -- Flow conservation at vertex 3 gives x 3 1 + x 3 4 = x 0 3 + x 4 3, hence x 3 1 = x 0 3.
  have hflow3 : x 3 1 = x 0 3 := by
    have h3 := hflow 3 (mem_exampleNet_allNodes 3)
    rw [exampleNet_out3, exampleNet_in3, exampleNet_flowDemand] at h3
    norm_num at h3
    linarith
  -- Subtour elimination on Q = {3, 4} ⊆ segNodes 0 gives x 3 4 + x 4 3 ≤ 1.
  have hsub34 : x 3 4 + x 4 3 ≤ 1 := by
    have hQsub : ({3, 4} : Finset (Fin 6)) ⊆ exampleNet.segNodes 0 := by
      intro v hv
      rw [DASNetwork.mem_segNodes_iff]
      exact Or.inl hv
    have hQcard : 2 ≤ ({3, 4} : Finset (Fin 6)).card := by decide
    have hs := hsub 0 {3, 4} hQsub hQcard
    have hIn : exampleNet.segArcsIn 0 {3, 4} = {(3, 4), (4, 3)} := by
      ext ⟨u, v⟩
      rw [DASNetwork.mem_segArcsIn_iff, exampleNet_seg0_adj]
      fin_cases u <;> fin_cases v <;> decide
    rw [hIn] at hs
    have hc : (({3, 4} : Finset (Fin 6)).card : ℝ) = 2 := by norm_num
    rw [hc] at hs
    norm_num at hs
    linarith
  have hx34 : x 3 4 = 0 := by
    rcases h34_bin with h0 | h1
    · exact h0
    · linarith
  -- Time window at compulsory stop 1 (latest 1 = 5) forbids x 0 3 = x 3 1 = 1 (duration ≥ 8).
  have hx03 : x 0 3 = 0 := by
    rcases h03_bin with h0 | h1
    · exact h0
    · have hseg : segDuration exampleNet x 0 =
          1 * x 0 1 + 4 * x 0 3 + 4 * x 3 1 + 1 * x 3 4 + 1 * x 4 3 := by
        rw [segDuration_def, exampleNet_segArcs0]
        norm_num [exampleNet, exampleWeight]
        ring
      have hdur : t 0 + segDuration exampleNet x 0 ≤ t 1 := htimes.1 0
      have ht0 : 0 ≤ t 0 := (htimes.2 0).1
      have ht1 : t 1 ≤ 5 := (htimes.2 1).2
      have hx01_nn : 0 ≤ x 0 1 := by rcases h01_bin with h | h <;> linarith
      linarith
  have hx31 : x 3 1 = 0 := by linarith
  rw [originFlow_def]
  change ∑ i ∈ ({3} : Finset (Fin 6)), ∑ j ∈ exampleNet.outNeighbors i, x i j = 0
  rw [Finset.sum_singleton, exampleNet_out3]
  norm_num [hx31, hx34]

/-- Request `1` (`{3} → {5}`) is infeasible on `exampleNet` under subtour elimination, providing
a non-vacuous witness of the infeasible regime of Theorem 1. -/
theorem example_r1_infeasible :
    ¬ IsFeasibleReqSet exampleNet exampleReqs ({1} : Finset (Fin 3)) := by
  rw [isFeasibleReqSet_iff]
  rintro ⟨x, t, hserve⟩
  rw [routeServesSet_iff] at hserve
  have h1 := (hserve.2 1 (Finset.mem_singleton_self 1)).1
  have h0 := exampleNet_originFlow_r1_eq_zero hserve.1
  linarith

/-- Joint non-vacuity witness for Theorem 1 (both feasible and infeasible cases) and the exact
scenario decomposition (Equation 7) on `exampleNet` with three scenarios and uniform probability
weights `Optimization.uniformWeights (Fin 3)`. -/
theorem example_decomp_nonvacuous :
    let reqScen : Fin 3 → Finset (Fin 3) := fun σ =>
      match σ.val with
      | 0 => {0, 1}
      | 1 => {0, 2}
      | _ => {0, 1, 2}
    Optimization.IsProbWeights (Optimization.uniformWeights (Fin 3)) ∧
    (∃ x y t, SubproblemFeasible exampleNet exampleReqs ∅ 0 true (reqScen 0) x y t) ∧
    (¬ ∃ x y t, SubproblemFeasible exampleNet exampleReqs ∅ 1 true ({0, 1, 2} : Finset (Fin 3))
      x y t) ∧
    sampleApproxOptVal exampleNet exampleReqs ∅ 0 reqScen (Optimization.uniformWeights (Fin 3)) =
      max
        (weightedWithBotSum (Optimization.uniformWeights (Fin 3))
          (fun σ => subproblemOptVal exampleNet exampleReqs ∅ 0 false (reqScen σ)))
        (weightedWithBotSum (Optimization.uniformWeights (Fin 3))
          (fun σ => subproblemOptVal exampleNet exampleReqs ∅ 0 true (reqScen σ))) := by
  intro reqScen
  have hp : Optimization.IsProbWeights (Optimization.uniformWeights (Fin 3)) :=
    Optimization.isProbWeights_uniformWeights (Fin 3)
  refine ⟨hp, ?_, ?_, ?_⟩
  · rw [feasible_subproblem_true_iff (Finset.empty_subset _) (by decide)]
    exact (isFeasibleReqSet_iff _ _ _).mp example_r0_feasible
  · intro h
    rw [feasible_subproblem_true_iff (Finset.empty_subset _) (by decide)] at h
    exact example_r1_infeasible ((isFeasibleReqSet_iff _ _ _).mpr h)
  · exact sampleApproxOptVal_eq_decomp hp

/-! ### 4. Erratum 1 Counterexample: Subtour Omission in Compiled Problem (8) -/

/-- Under subtour elimination, every feasible solution of Problem (1) on `{0, 1}` over `exampleNet`
has profit at most `7`. -/
private lemma exampleNet_fullInfo_le_seven {x : Fin 6 → Fin 6 → ℝ} {y : Fin 3 → ℝ} {t : Fin 3 → ℝ}
    (hfeas : FullInfoFeasible exampleNet exampleReqs ({0, 1} : Finset (Fin 3)) x y t) :
    fullInfoObjective exampleNet exampleReqs ({0, 1} : Finset (Fin 3)) x y ≤ 7 := by
  rw [fullInfoFeasible_iff] at hfeas
  rcases hfeas with ⟨hroute, hbiny, hserv⟩
  have hroute' := (routeFeasible_iff _ _ _).mp hroute
  have hbinx := hroute'.1
  have hflow := hroute'.2.1
  rw [isBinaryReqVar_iff] at hbiny
  rw [requestService_iff] at hserv
  have horig1 : originFlow exampleNet (exampleReqs 1) x = 0 :=
    exampleNet_originFlow_r1_eq_zero hroute
  have hy1_le : y 1 ≤ 0 := by linarith [(hserv 1 (by decide)).1]
  have hy1_bin : y 1 = 0 ∨ y 1 = 1 := hbiny 1 (by decide)
  have hy1 : y 1 = 0 := by rcases hy1_bin with h | h <;> linarith
  have hy0_bin : y 0 = 0 ∨ y 0 = 1 := hbiny 0 (by decide)
  have hcost_seg :
      routeCost exampleNet x =
        (∑ e ∈ exampleNet.segArcs 0, exampleNet.cost e.1 e.2 * x e.1 e.2) +
        (∑ e ∈ exampleNet.segArcs 1, exampleNet.cost e.1 e.2 * x e.1 e.2) := by
    rw [routeCost_eq_sum_seg, Fin.sum_univ_two]
  have hseg0_ge : 1 ≤ ∑ e ∈ exampleNet.segArcs 0, exampleNet.cost e.1 e.2 * x e.1 e.2 := by
    obtain ⟨u, v, huv, hx1⟩ := exists_active_arc_in_seg hbinx hflow (0 : Fin 2)
    have hsingle :
        exampleNet.cost u v * x u v ≤
          ∑ e ∈ exampleNet.segArcs 0, exampleNet.cost e.1 e.2 * x e.1 e.2 :=
      Finset.single_le_sum
        (fun e he => mul_nonneg (le_of_lt (exampleNet.cost_pos 0 e.1 e.2
          ((exampleNet.mem_segArcs_iff 0 e).mp he)))
          (hbinx.nonneg ((exampleNet.graph_adj_iff e.1 e.2).mpr ⟨0,
            (exampleNet.mem_segArcs_iff 0 e).mp he⟩)))
        huv
    have hcge : 1 ≤ exampleNet.cost u v := by
      change 1 ≤ exampleWeight u v; unfold exampleWeight; split_ifs <;> norm_num
    rw [hx1, mul_one] at hsingle
    linarith
  have hseg1_nonneg : 0 ≤ ∑ e ∈ exampleNet.segArcs 1, exampleNet.cost e.1 e.2 * x e.1 e.2 :=
    Finset.sum_nonneg fun e he =>
      mul_nonneg (le_of_lt (exampleNet.cost_pos 1 e.1 e.2
        ((exampleNet.mem_segArcs_iff 1 e).mp he)))
        (hbinx.nonneg ((exampleNet.graph_adj_iff e.1 e.2).mpr ⟨1,
          (exampleNet.mem_segArcs_iff 1 e).mp he⟩))
  rw [fullInfoObjective_def, hcost_seg]
  have hsumy : ∑ r ∈ ({0, 1} : Finset (Fin 3)), (exampleReqs r).utility * y r = 10 * y 0 := by
    norm_num [exampleReqs, hy1]
  rw [hsumy]
  rcases hy0_bin with hy0 | hy0
  · rw [hy0]; linarith
  · have hdest0 : 1 ≤ destFlow exampleNet (exampleReqs 0) x := by
      have h := (hserv 0 (by decide)).2; linarith
    have hx15 : x 1 5 = 1 := by
      rw [destFlow_def] at hdest0
      change 1 ≤ ∑ j ∈ ({5} : Finset (Fin 6)), ∑ i ∈ exampleNet.inNeighbors j, x i j at hdest0
      rw [Finset.sum_singleton, exampleNet_in5, Finset.sum_singleton] at hdest0
      rcases (isBinaryArcVar_iff _ _).mp hbinx (1, 5) (by rw [exampleNet_arcs]; decide) with
        h0 | h1 <;> linarith
    have hx52 : x 5 2 = 1 := by
      have h5 := (flowConservation_iff _ _).mp hflow 5 (mem_exampleNet_allNodes 5)
      rw [exampleNet_out5, exampleNet_in5, exampleNet_flowDemand] at h5
      norm_num [hx15] at h5
      linarith
    have hx12_nn : 0 ≤ x 1 2 :=
      hbinx.nonneg ((exampleNet_graph_adj 1 2).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hseg1_ge : 2 ≤ ∑ e ∈ exampleNet.segArcs 1, exampleNet.cost e.1 e.2 * x e.1 e.2 := by
      rw [exampleNet_segArcs1]
      norm_num [exampleNet, exampleWeight, hx15, hx52]
      linarith
    rw [hy0]; linarith

/-- Without subtour elimination (literal compiled Problem 8, `contents/methodology.tex:147`),
the route `0 → 1 → 5 → 2` plus disconnected 2-cycle `3 ↔ 4` is feasible and serves both
requests `0` and `1` with profit `105`. -/
private lemma subtourRoute_compiled_feasible :
    SubproblemFeasibleCompiled exampleNet exampleReqs ∅ 0 true ({0, 1} : Finset (Fin 3))
      subtourRouteX (fun _ => 1) (fun k => match k.val with | 0 => 0 | 1 => 3 | _ => 5) ∧
    fullInfoObjective exampleNet exampleReqs ({0, 1} : Finset (Fin 3)) subtourRouteX (fun _ => 1) =
      105 := by
  constructor
  · rw [subproblemFeasibleCompiled_iff, routeFeasibleNoSubtour_iff, isBinaryArcVar_iff,
      flowConservation_iff, compulsoryTimes_iff, isBinaryReqVar_iff, requestService_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro e _
      unfold subtourRouteX; split_ifs <;> simp
    · intro i _
      rw [exampleNet_flowDemand]
      fin_cases i
      · change ∑ j ∈ exampleNet.outNeighbors 0, subtourRouteX 0 j -
            ∑ j ∈ exampleNet.inNeighbors 0, subtourRouteX j 0 = _
        rw [exampleNet_out0, exampleNet_in0]; norm_num [subtourRouteX]
      · change ∑ j ∈ exampleNet.outNeighbors 1, subtourRouteX 1 j -
            ∑ j ∈ exampleNet.inNeighbors 1, subtourRouteX j 1 = _
        rw [exampleNet_out1, exampleNet_in1]; norm_num [subtourRouteX]
      · change ∑ j ∈ exampleNet.outNeighbors 2, subtourRouteX 2 j -
            ∑ j ∈ exampleNet.inNeighbors 2, subtourRouteX j 2 = _
        rw [exampleNet_out2, exampleNet_in2]; norm_num [subtourRouteX]
      · change ∑ j ∈ exampleNet.outNeighbors 3, subtourRouteX 3 j -
            ∑ j ∈ exampleNet.inNeighbors 3, subtourRouteX j 3 = _
        rw [exampleNet_out3, exampleNet_in3]; norm_num [subtourRouteX]
      · change ∑ j ∈ exampleNet.outNeighbors 4, subtourRouteX 4 j -
            ∑ j ∈ exampleNet.inNeighbors 4, subtourRouteX j 4 = _
        rw [exampleNet_out4, exampleNet_in4]; norm_num [subtourRouteX]
      · change ∑ j ∈ exampleNet.outNeighbors 5, subtourRouteX 5 j -
            ∑ j ∈ exampleNet.inNeighbors 5, subtourRouteX j 5 = _
        rw [exampleNet_out5, exampleNet_in5]; norm_num [subtourRouteX]
    · refine ⟨?_, ?_⟩
      · intro h
        fin_cases h
        · change (0 : ℝ) + segDuration exampleNet subtourRouteX 0 ≤ 3
          rw [segDuration_def, exampleNet_segArcs0]
          norm_num [exampleNet, exampleWeight, subtourRouteX]
        · change (3 : ℝ) + segDuration exampleNet subtourRouteX 1 ≤ 5
          rw [segDuration_def, exampleNet_segArcs1]
          norm_num [exampleNet, exampleWeight, subtourRouteX]
      · intro k
        fin_cases k <;> norm_num [exampleNet]
    · intro r _; exact Or.inr rfl
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · constructor
        · rw [originFlow_def]
          change 1 ≤ ∑ i ∈ ({0} : Finset (Fin 6)),
            ∑ j ∈ exampleNet.outNeighbors i, subtourRouteX i j
          rw [Finset.sum_singleton, exampleNet_out0]; norm_num [subtourRouteX]
        · rw [destFlow_def]
          change 1 ≤ ∑ j ∈ ({5} : Finset (Fin 6)),
            ∑ i ∈ exampleNet.inNeighbors j, subtourRouteX i j
          rw [Finset.sum_singleton, exampleNet_in5]; norm_num [subtourRouteX]
      · constructor
        · rw [originFlow_def]
          change 1 ≤ ∑ i ∈ ({3} : Finset (Fin 6)),
            ∑ j ∈ exampleNet.outNeighbors i, subtourRouteX i j
          rw [Finset.sum_singleton, exampleNet_out3]; norm_num [subtourRouteX]
        · rw [destFlow_def]
          change 1 ≤ ∑ j ∈ ({5} : Finset (Fin 6)),
            ∑ i ∈ exampleNet.inNeighbors j, subtourRouteX i j
          rw [Finset.sum_singleton, exampleNet_in5]; norm_num [subtourRouteX]
    · intro r hr; exact absurd hr (Finset.notMem_empty r)
    · simp
  · rw [fullInfoObjective_def, routeCost_def, exampleNet_arcs]
    norm_num [exampleReqs, exampleNet, exampleWeight, subtourRouteX]

/-- **Erratum 1 counterexample (`contents/methodology.tex:112, 147, 169`)**:
On the genuine two-segment network `exampleNet` with scenario `{0, 1}`, omitting the subtour
elimination constraint (1g) in compiled Problem (8) yields a strictly larger subproblem value
(`≥ 105`) than Problem (6) (`= 7`), refuting Equation (7) and Problem (8)–Problem (1) equivalence
unless subtour elimination is restored in Problem (8). -/
theorem subtour_omission_counterexample :
    let reqScen : Unit → Finset (Fin 3) := fun _ => {0, 1}
    let p : Unit → ℝ := Optimization.uniformWeights Unit
    Optimization.IsProbWeights p ∧
    sampleApproxOptVal exampleNet exampleReqs ∅ 0 reqScen p ≤ (7 : WithBot ℝ) ∧
    (105 : WithBot ℝ) ≤
      max
        (weightedWithBotSum p
          (fun σ => subproblemOptValCompiled exampleNet exampleReqs ∅ 0 false (reqScen σ)))
        (weightedWithBotSum p
          (fun σ => subproblemOptValCompiled exampleNet exampleReqs ∅ 0 true (reqScen σ))) ∧
    sampleApproxOptVal exampleNet exampleReqs ∅ 0 reqScen p <
      max
        (weightedWithBotSum p
          (fun σ => subproblemOptValCompiled exampleNet exampleReqs ∅ 0 false (reqScen σ)))
        (weightedWithBotSum p
          (fun σ => subproblemOptValCompiled exampleNet exampleReqs ∅ 0 true (reqScen σ))) := by
  intro reqScen p
  have hp : Optimization.IsProbWeights p := Optimization.isProbWeights_uniformWeights Unit
  have hle7 : sampleApproxOptVal exampleNet exampleReqs ∅ 0 reqScen p ≤ (7 : WithBot ℝ) := by
    rw [sampleApproxOptVal_eq_decomp hp]
    refine max_le ?_ ?_
    · by_cases hf0 : ∃ x y t, SubproblemFeasible exampleNet exampleReqs ∅ 0 false (reqScen ()) x y t
      · obtain ⟨x, y, t, hP, hval, _⟩ := exists_subproblem_optimal hf0
        have hsum :
            weightedWithBotSum p
              (fun σ => subproblemOptVal exampleNet exampleReqs ∅ 0 false (reqScen σ)) =
              ((∑ σ : Unit, p σ * fullInfoObjective exampleNet exampleReqs (reqScen σ) x y : ℝ) :
                WithBot ℝ) :=
          weightedWithBotSum_eq_sum p _ _ (fun _ => hval)
        rw [hsum]
        apply WithBot.coe_le_coe.mpr
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, p,
          Optimization.uniformWeights_apply, Fintype.card_unique, Nat.cast_one, inv_one, one_mul]
        exact exampleNet_fullInfo_le_seven ((subproblemFeasible_iff _ _ _ _ _ _ _ _ _).mp hP).1
      · have hbot :
            subproblemOptVal exampleNet exampleReqs ∅ 0 false (reqScen ()) = ⊥ :=
          subproblemOptVal_eq_bot_iff.mpr hf0
        have hwbot :
            weightedWithBotSum p
              (fun σ => subproblemOptVal exampleNet exampleReqs ∅ 0 false (reqScen σ)) = ⊥ :=
          (weightedWithBotSum_eq_bot_iff p _).mpr ⟨(), hbot⟩
        rw [hwbot]
        exact bot_le
    · by_cases hf1 : ∃ x y t, SubproblemFeasible exampleNet exampleReqs ∅ 0 true (reqScen ()) x y t
      · obtain ⟨x, y, t, hP, hval, _⟩ := exists_subproblem_optimal hf1
        have hsum :
            weightedWithBotSum p
              (fun σ => subproblemOptVal exampleNet exampleReqs ∅ 0 true (reqScen σ)) =
              ((∑ σ : Unit, p σ * fullInfoObjective exampleNet exampleReqs (reqScen σ) x y : ℝ) :
                WithBot ℝ) :=
          weightedWithBotSum_eq_sum p _ _ (fun _ => hval)
        rw [hsum]
        apply WithBot.coe_le_coe.mpr
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, p,
          Optimization.uniformWeights_apply, Fintype.card_unique, Nat.cast_one, inv_one, one_mul]
        exact exampleNet_fullInfo_le_seven ((subproblemFeasible_iff _ _ _ _ _ _ _ _ _).mp hP).1
      · have hbot :
            subproblemOptVal exampleNet exampleReqs ∅ 0 true (reqScen ()) = ⊥ :=
          subproblemOptVal_eq_bot_iff.mpr hf1
        have hwbot :
            weightedWithBotSum p
              (fun σ => subproblemOptVal exampleNet exampleReqs ∅ 0 true (reqScen σ)) = ⊥ :=
          (weightedWithBotSum_eq_bot_iff p _).mpr ⟨(), hbot⟩
        rw [hwbot]
        exact bot_le
  have hge105 :
      (105 : WithBot ℝ) ≤
        max
          (weightedWithBotSum p
            (fun σ => subproblemOptValCompiled exampleNet exampleReqs ∅ 0 false (reqScen σ)))
          (weightedWithBotSum p
            (fun σ => subproblemOptValCompiled exampleNet exampleReqs ∅ 0 true (reqScen σ))) := by
    refine le_trans ?_ (le_max_right _ _)
    obtain ⟨hcomp, hobj⟩ := subtourRoute_compiled_feasible
    have hfeas : ∃ x y t, SubproblemFeasibleCompiled exampleNet exampleReqs ∅ 0 true (reqScen ())
        x y t := ⟨_, _, _, hcomp⟩
    obtain ⟨xOpt, yOpt, tOpt, _, hval, hmax⟩ := exists_subproblemCompiled_optimal hfeas
    have hsum :
        weightedWithBotSum p
          (fun σ => subproblemOptValCompiled exampleNet exampleReqs ∅ 0 true (reqScen σ)) =
          ((∑ σ : Unit, p σ * fullInfoObjective exampleNet exampleReqs (reqScen σ) xOpt yOpt : ℝ) :
            WithBot ℝ) :=
      weightedWithBotSum_eq_sum p _ _ (fun _ => hval)
    rw [hsum]
    apply WithBot.coe_le_coe.mpr
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, p,
      Optimization.uniformWeights_apply, Fintype.card_unique, Nat.cast_one, inv_one, one_mul]
    have hle := hmax _ _ _ hcomp
    have h105 : (105 : ℝ) ≤ fullInfoObjective exampleNet exampleReqs (reqScen ()) xOpt yOpt := by
      linarith
    exact h105
  have hlt : (7 : WithBot ℝ) < (105 : WithBot ℝ) := WithBot.coe_lt_coe.mpr (by norm_num)
  exact ⟨hp, hle7, hge105, lt_of_le_of_lt hle7 (lt_of_lt_of_le hlt hge105)⟩

/-! ### 5. Erratum 2 Counterexample: Consensus Threshold `|Ω| / 2` in Equation (9) -/

/-- **Erratum 2 counterexample (`contents/methodology.tex:185-190`)**:
Under probability weights `Optimization.uniformWeights (Fin 3)` (summing to `1`), even when every
scenario votes `1` (`votes = fun _ => true`), the literal threshold `|Ω| / 2 = 3 / 2` in Equation
(9) yields rejection (`false`), whereas the normalized majority threshold `1 / 2` yields
acceptance (`true`). -/
theorem consensus_threshold_counterexample :
    let p : Fin 3 → ℝ := Optimization.uniformWeights (Fin 3)
    Optimization.IsProbWeights p ∧
    consensusDecisionLiteral p (fun _ => true) = false ∧
    consensusDecision p (fun _ => true) = true := by
  have hp : Optimization.IsProbWeights (Optimization.uniformWeights (Fin 3)) :=
    Optimization.isProbWeights_uniformWeights (Fin 3)
  refine ⟨hp, ?_, ?_⟩
  · exact consensusDecisionLiteral_eq_false_of_card_ge_three hp (fun _ => true) (by decide)
  · exact consensusDecision_of_all_true hp

end

end Papers.arxiv_2503_07812
