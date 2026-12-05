module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjan Bellamkonda, Laksh Bharani,
   Harivatsan Selvam, "AbsInf: A Lightweight Object to Represent float('inf') in Dijkstra's
   Algorithm", arXiv:2504.04302, https://arxiv.org/abs/2504.04302. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Dijkstra.ListInstance
public import Papers.arxiv_2504_04302.AbsInf
public import Papers.arxiv_2504_04302.Binary64AndStats
public import Papers.arxiv_2504_04302.Dijkstra

import Mathlib.Tactic.NormNum

/-!
# Appendix A.1 Synthetic Benchmark Graphs, Counterexample Witness, and Joint Non-Vacuity

This module encodes representative synthetic benchmark graphs verbatim from Appendix A.1
(`main.tex:339-442`) of `arXiv:2504.04302` as `Cslib.Algorithms.Dijkstra.ListInstance` values and
proves:

1. **Concrete Counterexample to the Literal Listing (`main.tex:183, 199`)**: on `Linear_Chain_1`
   (`main.tex:343`), the literal printed code `dijkstraAbsLiteral` returns `absInf` for vertices
   `B`, `C`, and `D`, whereas the true shortest-path distances (and repaired `dijkstraAbs`) are
   `2`, `5`, and `6`.
2. **Exact Shortest-Path Verifications**: repaired `dijkstraAbs` computes exact shortest paths
   across `Linear_Chain_1`, `Sparse_Tree_1`, `Dense_Graph_1` (relaxation shortcut `A → D → C = 2`),
   `Disconnected_Graph_1` (genuine unreachable vertices yielding `absInf`), `Cycle_Graph_1`
   (directed cycle), `Worst_Case_Tie_1` (equal-distance ties), and `Real_World_Like_1`
   (`Home → Supermarket → Work = 7 < 8`).
3. **Concrete Comparison & Coercion-Elimination Witnesses**: `dijkstraRunCoercions .absInf = 0`
   versus strictly positive `float('inf')` coercions on the paper's benchmark graphs.
4. **Joint Non-Vacuity Witnesses**: non-degenerate simultaneous inhabitation of all theorem
   hypotheses across `AbsInf`, `Dijkstra`, and `Binary64AndStats`.

## Main definitions

* `Papers.arxiv_2504_04302.linearChain1`, `sparseTree1`, `denseGraph1`, `disconnectedGraph1`,
  `cycleGraph1`, `worstCaseTie1`, `realWorldLike1`: verbatim Appendix A.1 graphs.

## Main results

* `Papers.arxiv_2504_04302.literal_dijkstraAbs_fails_linearChain1`: concrete disproof of the
  literal inverted relaxation check at `main.tex:183, 199` on `Linear_Chain_1`.
* `Papers.arxiv_2504_04302.dijkstraAbs_linearChain1`, `dijkstraAbs_denseGraph1`,
  `dijkstraAbs_disconnectedGraph1`, `dijkstraAbs_cycleGraph1`, `dijkstraAbs_worstCaseTie1`,
  `dijkstraAbs_realWorldLike1`: exact verified outputs on Appendix A.1 graphs.
* `Papers.arxiv_2504_04302.nonvacuity_joint_absInf_dijkstra_welch`: joint non-degenerate
  non-vacuity witness across the paper's main theorems.
-/

public section

namespace Papers.arxiv_2504_04302

open Cslib.Algorithms.Dijkstra

/-! ### Appendix A.1 Synthetic Test Graphs (`main.tex:341-442`) -/

/-- `Linear_Chain_1` (`main.tex:343`): `A=0 --2--> B=1 --3--> C=2 --1--> D=3`. -/
def linearChain1 : ListInstance where
  n := 4
  adj
    | ⟨0, _⟩ => [(⟨1, by decide⟩, 2)]
    | ⟨1, _⟩ => [(⟨2, by decide⟩, 3)]
    | ⟨2, _⟩ => [(⟨3, by decide⟩, 1)]
    | ⟨3, _⟩ => []
  source := ⟨0, by decide⟩

/-- `Sparse_Tree_1` (`main.tex:348-349`): `A=0 → {B=1: 1, C=2: 2}`, `B → {D=3: 4}`,
`C → {E=4: 3}`. -/
def sparseTree1 : ListInstance where
  n := 5
  adj
    | ⟨0, _⟩ => [(⟨1, by decide⟩, 1), (⟨2, by decide⟩, 2)]
    | ⟨1, _⟩ => [(⟨3, by decide⟩, 4)]
    | ⟨2, _⟩ => [(⟨4, by decide⟩, 3)]
    | ⟨3, _⟩ => []
    | ⟨4, _⟩ => []
  source := ⟨0, by decide⟩

/-- `Dense_Graph_1` (`main.tex:354-359`): 4-vertex complete symmetric weighted graph where
`A → D → C` (`1 + 1 = 2`) improves on direct edge `A → C` (`5`). -/
def denseGraph1 : ListInstance where
  n := 4
  adj
    | ⟨0, _⟩ => [(⟨1, by decide⟩, 2), (⟨2, by decide⟩, 5), (⟨3, by decide⟩, 1)]
    | ⟨1, _⟩ => [(⟨0, by decide⟩, 2), (⟨2, by decide⟩, 3), (⟨3, by decide⟩, 2)]
    | ⟨2, _⟩ => [(⟨0, by decide⟩, 5), (⟨1, by decide⟩, 3), (⟨3, by decide⟩, 1)]
    | ⟨3, _⟩ => [(⟨0, by decide⟩, 1), (⟨1, by decide⟩, 2), (⟨2, by decide⟩, 1)]
  source := ⟨0, by decide⟩

/-- `Disconnected_Graph_1` (`main.tex:375-376`): component `{A=0, B=1, C=2}` disconnected from
`{X=3, Y=4}`. -/
def disconnectedGraph1 : ListInstance where
  n := 5
  adj
    | ⟨0, _⟩ => [(⟨1, by decide⟩, 3)]
    | ⟨1, _⟩ => [(⟨2, by decide⟩, 4)]
    | ⟨2, _⟩ => []
    | ⟨3, _⟩ => [(⟨4, by decide⟩, 1)]
    | ⟨4, _⟩ => []
  source := ⟨0, by decide⟩

/-- `Cycle_Graph_1` (`main.tex:381`): directed 3-cycle `A=0 --1--> B=1 --2--> C=2 --3--> A=0`. -/
def cycleGraph1 : ListInstance where
  n := 3
  adj
    | ⟨0, _⟩ => [(⟨1, by decide⟩, 1)]
    | ⟨1, _⟩ => [(⟨2, by decide⟩, 2)]
    | ⟨2, _⟩ => [(⟨0, by decide⟩, 3)]
  source := ⟨0, by decide⟩

/-- `Worst_Case_Tie_1` (`main.tex:415-420`): diamond with equal-weight paths
`A → B → D` and `A → C → D` (both cost `2`). -/
def worstCaseTie1 : ListInstance where
  n := 4
  adj
    | ⟨0, _⟩ => [(⟨1, by decide⟩, 1), (⟨2, by decide⟩, 1)]
    | ⟨1, _⟩ => [(⟨3, by decide⟩, 1)]
    | ⟨2, _⟩ => [(⟨3, by decide⟩, 1)]
    | ⟨3, _⟩ => []
  source := ⟨0, by decide⟩

/-- `Real_World_Like_1` (`main.tex:429-434`): `Home=0 → {Gas=1: 2, Super=2: 5}`,
`Gas → {Work=3: 6}`, `Super → {Work=3: 2}` (`Home → Super → Work = 7 < 8`). -/
def realWorldLike1 : ListInstance where
  n := 4
  adj
    | ⟨0, _⟩ => [(⟨1, by decide⟩, 2), (⟨2, by decide⟩, 5)]
    | ⟨1, _⟩ => [(⟨3, by decide⟩, 6)]
    | ⟨2, _⟩ => [(⟨3, by decide⟩, 2)]
    | ⟨3, _⟩ => []
  source := ⟨0, by decide⟩

/-! ### Exact Verified Outputs & Literal-Listing Counterexample -/

/-- Exact shortest-path output of repaired `dijkstraAbs` on `Linear_Chain_1` (`main.tex:343`). -/
theorem dijkstraAbs_linearChain1 :
    dijkstraAbs linearChain1.adj linearChain1.source ⟨0, by decide⟩ = .finite 0 ∧
    dijkstraAbs linearChain1.adj linearChain1.source ⟨1, by decide⟩ = .finite 2 ∧
    dijkstraAbs linearChain1.adj linearChain1.source ⟨2, by decide⟩ = .finite 5 ∧
    dijkstraAbs linearChain1.adj linearChain1.source ⟨3, by decide⟩ = .finite 6 := by
  simp [dijkstraAbs_eq_fuel, linearChain1, List.finRange_succ, List.finRange_zero]

/-- **Concrete Counterexample to the Literal Printed Code (`main.tex:183, 199`)**:
On `Linear_Chain_1` (`main.tex:343`), the literal printed code `dijkstraAbsLiteral` returns
`absInf` for `B` (`⟨1, _⟩`), whereas the true shortest-path distance is `2` (and repaired
`dijkstraAbs` returns `finite 2`). -/
theorem literal_dijkstraAbs_fails_linearChain1 :
    dijkstraAbsLiteral linearChain1.adj linearChain1.source ⟨1, by decide⟩ = .absInf ∧
    linearChain1.dist linearChain1.source ⟨1, by decide⟩ = 2 ∧
    toWithTop (dijkstraAbsLiteral linearChain1.adj linearChain1.source ⟨1, by decide⟩) ≠
      linearChain1.dist linearChain1.source ⟨1, by decide⟩ := by
  have hlit : dijkstraAbsLiteral linearChain1.adj linearChain1.source ⟨1, by decide⟩ = .absInf :=
    dijkstraAbsLiteral_eq_absInf_of_ne_source linearChain1.adj (by decide)
  have hdist : linearChain1.dist linearChain1.source ⟨1, by decide⟩ = 2 :=
    (dijkstraAbs_eq_finite_iff linearChain1 ⟨1, by decide⟩ 2).mp dijkstraAbs_linearChain1.2.1
  refine ⟨hlit, hdist, ?_⟩
  rw [hlit, hdist, toWithTop_absInf]
  exact ENat.top_ne_natCast 2

/-- Exact shortest-path output of `dijkstraAbs` on `Sparse_Tree_1` (`main.tex:348-349`). -/
theorem dijkstraAbs_sparseTree1 :
    dijkstraAbs sparseTree1.adj sparseTree1.source ⟨0, by decide⟩ = .finite 0 ∧
    dijkstraAbs sparseTree1.adj sparseTree1.source ⟨1, by decide⟩ = .finite 1 ∧
    dijkstraAbs sparseTree1.adj sparseTree1.source ⟨2, by decide⟩ = .finite 2 ∧
    dijkstraAbs sparseTree1.adj sparseTree1.source ⟨3, by decide⟩ = .finite 5 ∧
    dijkstraAbs sparseTree1.adj sparseTree1.source ⟨4, by decide⟩ = .finite 5 := by
  simp [dijkstraAbs_eq_fuel, sparseTree1, List.finRange_succ, List.finRange_zero]

/-- Exact shortest-path output of `dijkstraAbs` on `Dense_Graph_1` (`main.tex:354-359`),
confirming the two-hop shortcut `A → D → C` of weight `2 < 5`. -/
theorem dijkstraAbs_denseGraph1 :
    dijkstraAbs denseGraph1.adj denseGraph1.source ⟨0, by decide⟩ = .finite 0 ∧
    dijkstraAbs denseGraph1.adj denseGraph1.source ⟨1, by decide⟩ = .finite 2 ∧
    dijkstraAbs denseGraph1.adj denseGraph1.source ⟨2, by decide⟩ = .finite 2 ∧
    dijkstraAbs denseGraph1.adj denseGraph1.source ⟨3, by decide⟩ = .finite 1 := by
  simp [dijkstraAbs_eq_fuel, denseGraph1, List.finRange_succ, List.finRange_zero]

/-- Exact shortest-path output of `dijkstraAbs` on `Disconnected_Graph_1` (`main.tex:375-376`),
confirming finite distances on `{A, B, C}` and `absInf` on unreachable `{X, Y}`. -/
theorem dijkstraAbs_disconnectedGraph1 :
    dijkstraAbs disconnectedGraph1.adj disconnectedGraph1.source ⟨0, by decide⟩ = .finite 0 ∧
    dijkstraAbs disconnectedGraph1.adj disconnectedGraph1.source ⟨1, by decide⟩ = .finite 3 ∧
    dijkstraAbs disconnectedGraph1.adj disconnectedGraph1.source ⟨2, by decide⟩ = .finite 7 ∧
    dijkstraAbs disconnectedGraph1.adj disconnectedGraph1.source ⟨3, by decide⟩ = .absInf ∧
    dijkstraAbs disconnectedGraph1.adj disconnectedGraph1.source ⟨4, by decide⟩ = .absInf := by
  simp [dijkstraAbs_eq_fuel, disconnectedGraph1, List.finRange_succ, List.finRange_zero]

/-- Exact shortest-path output of `dijkstraAbs` on `Cycle_Graph_1` (`main.tex:381`). -/
theorem dijkstraAbs_cycleGraph1 :
    dijkstraAbs cycleGraph1.adj cycleGraph1.source ⟨0, by decide⟩ = .finite 0 ∧
    dijkstraAbs cycleGraph1.adj cycleGraph1.source ⟨1, by decide⟩ = .finite 1 ∧
    dijkstraAbs cycleGraph1.adj cycleGraph1.source ⟨2, by decide⟩ = .finite 3 := by
  simp [dijkstraAbs_eq_fuel, cycleGraph1, List.finRange_succ, List.finRange_zero]

/-- Exact shortest-path output of `dijkstraAbs` on `Worst_Case_Tie_1` (`main.tex:415-420`). -/
theorem dijkstraAbs_worstCaseTie1 :
    dijkstraAbs worstCaseTie1.adj worstCaseTie1.source ⟨0, by decide⟩ = .finite 0 ∧
    dijkstraAbs worstCaseTie1.adj worstCaseTie1.source ⟨1, by decide⟩ = .finite 1 ∧
    dijkstraAbs worstCaseTie1.adj worstCaseTie1.source ⟨2, by decide⟩ = .finite 1 ∧
    dijkstraAbs worstCaseTie1.adj worstCaseTie1.source ⟨3, by decide⟩ = .finite 2 := by
  simp [dijkstraAbs_eq_fuel, worstCaseTie1, List.finRange_succ, List.finRange_zero]

/-- Exact shortest-path output of `dijkstraAbs` on `Real_World_Like_1` (`main.tex:429-434`),
confirming the relaxation update of `Work` from `8` (`Home → Gas → Work`) down to `7`
(`Home → Supermarket → Work`). -/
theorem dijkstraAbs_realWorldLike1 :
    dijkstraAbs realWorldLike1.adj realWorldLike1.source ⟨0, by decide⟩ = .finite 0 ∧
    dijkstraAbs realWorldLike1.adj realWorldLike1.source ⟨1, by decide⟩ = .finite 2 ∧
    dijkstraAbs realWorldLike1.adj realWorldLike1.source ⟨2, by decide⟩ = .finite 5 ∧
    dijkstraAbs realWorldLike1.adj realWorldLike1.source ⟨3, by decide⟩ = .finite 7 := by
  simp [dijkstraAbs_eq_fuel, realWorldLike1, List.finRange_succ, List.finRange_zero]

/-- Concrete coercion-elimination witness on `Disconnected_Graph_1`: `AbsInf` incurs `0` float
coercions while `float('inf')` incurs strictly positive coercions. -/
theorem coercions_disconnectedGraph1 :
    dijkstraRunCoercions .absInf disconnectedGraph1.adj disconnectedGraph1.source = 0 ∧
    0 < dijkstraRunCoercions .floatInf disconnectedGraph1.adj disconnectedGraph1.source :=
  ⟨dijkstraRunCoercions_absInf _ _,
   dijkstraRunCoercions_floatInf_pos (by decide : 2 ≤ disconnectedGraph1.n) _ _⟩

/-- **Joint Non-Vacuity Witness**: simultaneously inhabits the hypotheses of all main theorems on
non-degenerate intended-domain objects:
* a 5-vertex disconnected weighted graph (`disconnectedGraph1`) with both reachable finite
  distances and unreachable `absInf` vertices, plus non-degenerate `K, V` bounds for
  `dijkstraAbs_eq_cslib_dijkstra_client`,
* a non-degenerate `IsValidAbsInfLtCmp` comparison handler (`isValidAbsInfLtCmp_paper`),
* non-degenerate IEEE-754 `Binary64` values (`posOne < posInf`) matching `pyLt`, and
* non-degenerate unequal-variance Welch's $t$-test parameters (`n₁ = n₂ = 40`, `μ₁ < μ₂`,
  `s₁² ≠ s₂²`) satisfying `welchTStat < 0` and `39 ≤ welchDF ≤ 78`. -/
theorem nonvacuity_joint_absInf_dijkstra_welch :
    (∃ G : ListInstance, 2 ≤ G.n ∧
      (∃ u, G.dist G.source u ≠ ⊤ ∧ u ≠ G.source) ∧
      (∃ w, G.dist G.source w = ⊤) ∧
      G.n * G.maxWeight ≤ 20 ∧ G.n * G.maxWeight < 21) ∧
    (∃ cmp : RichCmpOp → AbsInfVal ℕ → RichCmpRes, IsValidAbsInfLtCmp cmp) ∧
    (Binary64.ieeeLt Binary64.posOne Binary64.posInf = true ∧
      Binary64.toAbsInfVal Binary64.posOne = some (.finite 1) ∧
      Binary64.toAbsInfVal Binary64.posInf = some .absInf) ∧
    (welchTStat (1727 / 10000) (1976 / 10000) (1 / 100) (4 / 100) 40 40 < 0 ∧
      39 ≤ welchDF (1 / 100) (4 / 100) 40 40 ∧
      welchDF (1 / 100) (4 / 100) 40 40 ≤ 78) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨disconnectedGraph1, by decide, ?_, ?_, by decide, by decide⟩
    · refine ⟨⟨2, by decide⟩, ?_, by decide⟩
      have h2 := (dijkstraAbs_eq_finite_iff disconnectedGraph1 ⟨2, by decide⟩ 7).mp
        dijkstraAbs_disconnectedGraph1.2.2.1
      rw [h2]
      exact ENat.natCast_ne_top 7
    · exact ⟨⟨3, by decide⟩, (dijkstraAbs_eq_absInf_iff disconnectedGraph1 ⟨3, by decide⟩).mp
        dijkstraAbs_disconnectedGraph1.2.2.2.1⟩
  · exact ⟨fun o _ ↦ absInfRichCompare o, isValidAbsInfLtCmp_paper⟩
  · refine ⟨Binary64.ieeeLt_posInf_of_isFinite Binary64.isFinite_posOne, ?_,
      Binary64.toAbsInfVal_posInf⟩
    rw [Binary64.toAbsInfVal_of_isFinite Binary64.isFinite_posOne, Binary64.toReal_posOne]
  · have ht : welchTStat (1727 / 10000) (1976 / 10000) (1 / 100) (4 / 100) 40 40 < 0 :=
      (welchTStat_neg_iff (by decide) (by decide) (by norm_num) (by norm_num)
        (Or.inl (by norm_num))).mpr (by norm_num)
    have hdf := paper_welch_df_bounds (s₁Sq := 1 / 100) (s₂Sq := 4 / 100)
      (by norm_num) (by norm_num) (Or.inl (by norm_num))
    exact ⟨ht, hdf.1, hdf.2⟩

end Papers.arxiv_2504_04302

end
