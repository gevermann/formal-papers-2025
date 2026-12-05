module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Chandra
   Chekuri, Shubhang Kulkarni, "Hypergraph Splitting-Off via Element-Connectivity Preserving
   Reductions", arXiv:2508.18637, https://arxiv.org/abs/2508.18637. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18637.Mader
public import Papers.arxiv_2508_18637.MainTheorem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Non-Degenerate Intended-Domain Witnesses for `arXiv:2508.18637`

This module provides concrete, non-degenerate finite witnesses instantiating the joint hypotheses
of the headline theorems of Chandrasekaran–Chekuri–Kulkarni (`arXiv:2508.18637`):
- **Theorem 1.1 (`mader_splitting_off`)**: a 4-vertex, 7-edge loopless multigraph with parallel
  edges, `deg(0) = 4`, and no cut edge incident to `0`.
- **Lemma 1.1, Theorem 1.2, Remark 1.1, Lemma 1.2**: a 5-vertex graph (`K_{3,2}` plus a
  non-terminal edge between `3` and `4`) with 3 terminals `{0, 1, 2}` and pairwise
  element-connectivity `2`.
- **Lemma 1.3 and Theorem 1.3 (`exists_complete_h_splitting_off`)**: a 4-vertex, 4-hyperedge
  non-uniform hypergraph (three rank-3 hyperedges incident to `s = 0` and one rank-2 hyperedge on
  `{1, 2}`) with `λ_H(1, 2) = 3`.

## Main results

- `Papers.arxiv_2508_18637.mader_splitting_off_witness`: joint-hypothesis witness for
  Theorem 1.1.
- `Papers.arxiv_2508_18637.elemConn_witness_paths_and_flow`: joint-hypothesis witness for
  Lemma 1.1.
- `Papers.arxiv_2508_18637.chekuri_korula_reduction_witness`: joint-hypothesis witness for
  Theorem 1.2.
- `Papers.arxiv_2508_18637.deletions_later_witness`: joint-hypothesis witness for Lemma 1.2
  and Remark 1.1.
- `Papers.arxiv_2508_18637.complete_h_splitting_off_witness`: joint-hypothesis witness for
  Lemma 1.3 and Theorem 1.3.

## References

- K. Chandrasekaran, C. Chekuri, S. Kulkarni, *Hypergraph Splitting-Off via
  Element-Connectivity Preserving Reductions*, arXiv:2508.18637 (2025).
-/

public section

namespace Papers.arxiv_2508_18637

open Combinatorics Finset SimpleGraph

section MaderWitness

/-- Concrete 4-vertex, 7-edge loopless multigraph with two parallel edges between `0` and `1`,
single edges `(0, 2)` and `(0, 3)` (so `deg(0) = 4`), and a triangle `(1, 2), (2, 3), (3, 1)`. -/
def maderWitnessGraph : Multigraph (Fin 4) (Fin 7) where
  ends
    | 0 => s(0, 1)
    | 1 => s(0, 1)
    | 2 => s(0, 2)
    | 3 => s(0, 3)
    | 4 => s(1, 2)
    | 5 => s(2, 3)
    | 6 => s(3, 1)

private lemma maderWitnessGraph_isLoopless : maderWitnessGraph.IsLoopless := by
  rw [Multigraph.isLoopless_iff_edgeMultiplicity_self_eq_zero]
  intro v
  rw [Multigraph.edgeMultiplicity_eq_zero_iff]
  intro e
  fin_cases v <;> fin_cases e <;> decide

private lemma maderWitnessGraph_deg_zero : maderWitnessGraph.vertexDegree 0 = 4 := by
  rw [Multigraph.vertexDegree_eq_card_nonloop_add_two_mul_card_loop]
  decide

private lemma maderWitnessGraph_no_cut_zero :
    ∀ e : Fin 7, (0 : Fin 4) ∈ maderWitnessGraph.ends e → ¬ IsMgCutEdge maderWitnessGraph e := by
  intro e he hcut
  obtain ⟨S, hS⟩ := (isMgCutEdge_iff_exists_mgCutEdges_eq_singleton maderWitnessGraph e).1 hcut
  have hmem : e ∈ mgCutEdges maderWitnessGraph S := hS ▸ Finset.mem_singleton_self e
  have hcross : ∀ e' : Fin 7, e' ∈ mgCutEdges maderWitnessGraph S → e' = e := fun e' he' ↦
    Finset.mem_singleton.1 (hS ▸ he')
  have hlink_cross : ∀ (e' : Fin 7) (u v : Fin 4), maderWitnessGraph.ends e' = s(u, v) →
      ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) → e' ∈ mgCutEdges maderWitnessGraph S := by
    intro e' u v hl hsep
    have hlink : maderWitnessGraph.IsLink e' u v := (Multigraph.isLink_iff _).2 hl
    rcases hsep with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact mem_mgCutEdges_iff.2 ⟨u, hu, v, hv, hlink⟩
    · exact mem_mgCutEdges_iff.2 ⟨v, hv, u, hu, hlink.symm⟩
  fin_cases e
  · -- `e = 0` (`s(0, 1)`): parallel edge `1` also crosses `S`.
    obtain ⟨u, hu, v, hv, hl⟩ := mem_mgCutEdges_iff.1 hmem
    have hends := (Multigraph.isLink_iff _).1 hl
    have hl1 : maderWitnessGraph.IsLink 1 u v := (Multigraph.isLink_iff _).2 hends
    have h1 : (1 : Fin 7) ∈ mgCutEdges maderWitnessGraph S :=
      mem_mgCutEdges_iff.2 ⟨u, hu, v, hv, hl1⟩
    exact absurd (hcross 1 h1) (by decide)
  · -- `e = 1` (`s(0, 1)`): parallel edge `0` also crosses `S`.
    obtain ⟨u, hu, v, hv, hl⟩ := mem_mgCutEdges_iff.1 hmem
    have hends := (Multigraph.isLink_iff _).1 hl
    have hl0 : maderWitnessGraph.IsLink 0 u v := (Multigraph.isLink_iff _).2 hends
    have h0 : (0 : Fin 7) ∈ mgCutEdges maderWitnessGraph S :=
      mem_mgCutEdges_iff.2 ⟨u, hu, v, hv, hl0⟩
    exact absurd (hcross 0 h0) (by decide)
  · -- `e = 2` (`s(0, 2)`): either edge `0` (`0–1`) or edge `4` (`1–2`) also crosses `S`.
    obtain ⟨u, hu, v, hv, hl⟩ := mem_mgCutEdges_iff.1 hmem
    have h02 : ((0 : Fin 4) ∈ S ∧ (2 : Fin 4) ∉ S) ∨ ((2 : Fin 4) ∈ S ∧ (0 : Fin 4) ∉ S) := by
      have hl' := (Multigraph.isLink_iff _).1 hl
      dsimp [maderWitnessGraph] at hl'
      rcases Sym2.eq_iff.1 hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hv⟩
    by_cases h1S : (1 : Fin 4) ∈ S
    · rcases h02 with ⟨_, h2not⟩ | ⟨h2S, h0not⟩
      · have h4 : (4 : Fin 7) ∈ mgCutEdges maderWitnessGraph S :=
          hlink_cross 4 1 2 rfl (Or.inl ⟨h1S, h2not⟩)
        exact absurd (hcross 4 h4) (by decide)
      · have h0 : (0 : Fin 7) ∈ mgCutEdges maderWitnessGraph S :=
          hlink_cross 0 0 1 rfl (Or.inr ⟨h1S, h0not⟩)
        exact absurd (hcross 0 h0) (by decide)
    · rcases h02 with ⟨h0S, _⟩ | ⟨h2S, _⟩
      · have h0 : (0 : Fin 7) ∈ mgCutEdges maderWitnessGraph S :=
          hlink_cross 0 0 1 rfl (Or.inl ⟨h0S, h1S⟩)
        exact absurd (hcross 0 h0) (by decide)
      · have h4 : (4 : Fin 7) ∈ mgCutEdges maderWitnessGraph S :=
          hlink_cross 4 1 2 rfl (Or.inr ⟨h2S, h1S⟩)
        exact absurd (hcross 4 h4) (by decide)
  · -- `e = 3` (`s(0, 3)`): either edge `0` (`0–1`) or edge `6` (`3–1`) also crosses `S`.
    obtain ⟨u, hu, v, hv, hl⟩ := mem_mgCutEdges_iff.1 hmem
    have h03 : ((0 : Fin 4) ∈ S ∧ (3 : Fin 4) ∉ S) ∨ ((3 : Fin 4) ∈ S ∧ (0 : Fin 4) ∉ S) := by
      have hl' := (Multigraph.isLink_iff _).1 hl
      dsimp [maderWitnessGraph] at hl'
      rcases Sym2.eq_iff.1 hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hv⟩
    by_cases h1S : (1 : Fin 4) ∈ S
    · rcases h03 with ⟨_, h3not⟩ | ⟨h3S, h0not⟩
      · have h6 : (6 : Fin 7) ∈ mgCutEdges maderWitnessGraph S :=
          hlink_cross 6 3 1 rfl (Or.inr ⟨h1S, h3not⟩)
        exact absurd (hcross 6 h6) (by decide)
      · have h0 : (0 : Fin 7) ∈ mgCutEdges maderWitnessGraph S :=
          hlink_cross 0 0 1 rfl (Or.inr ⟨h1S, h0not⟩)
        exact absurd (hcross 0 h0) (by decide)
    · rcases h03 with ⟨h0S, _⟩ | ⟨h3S, _⟩
      · have h0 : (0 : Fin 7) ∈ mgCutEdges maderWitnessGraph S :=
          hlink_cross 0 0 1 rfl (Or.inl ⟨h0S, h1S⟩)
        exact absurd (hcross 0 h0) (by decide)
      · have h6 : (6 : Fin 7) ∈ mgCutEdges maderWitnessGraph S :=
          hlink_cross 6 3 1 rfl (Or.inl ⟨h3S, h1S⟩)
        exact absurd (hcross 6 h6) (by decide)
  · simp [maderWitnessGraph] at he
  · simp [maderWitnessGraph] at he
  · simp [maderWitnessGraph] at he

/-- Joint-hypothesis non-degenerate witness for **Theorem 1.1 (`mader_splitting_off`)** on a
4-vertex, 7-edge loopless multigraph with parallel edges and `deg(0) = 4`. -/
theorem mader_splitting_off_witness :
    ∃ (e₁ e₂ : Fin 7) (u v : Fin 4), e₁ ≠ e₂ ∧
      maderWitnessGraph.IsLink e₁ 0 u ∧ maderWitnessGraph.IsLink e₂ 0 v ∧
      ∀ x y : Fin 4, x ≠ 0 → y ≠ 0 → x ≠ y →
        mgLocalEdgeConn (splitOffMultigraph maderWitnessGraph e₁ e₂ u v) x y =
          mgLocalEdgeConn maderWitnessGraph x y :=
  mader_splitting_off maderWitnessGraph 0 maderWitnessGraph_isLoopless
    (by rw [maderWitnessGraph_deg_zero]; decide)
    (by rw [maderWitnessGraph_deg_zero]; decide)
    maderWitnessGraph_no_cut_zero

end MaderWitness

section ElementConnectivityWitness

/-- Concrete 5-vertex simple graph on `Fin 5` formed by `K_{3,2}` between terminals
`{0, 1, 2}` and non-terminals `{3, 4}` together with the non-terminal edge `(3, 4)`. -/
def elemConnWitnessGraph : SimpleGraph (Fin 5) where
  Adj u v := (u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun x h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega⟩

/-- The terminal set `T = {0, 1, 2}` in `elemConnWitnessGraph`. -/
def elemConnWitnessTerminals : Finset (Fin 5) := {0, 1, 2}

private lemma elemConnWitnessGraph_elemConn_eq_two {u v : Fin 5}
    (hu : u ∈ elemConnWitnessTerminals) (hv : v ∈ elemConnWitnessTerminals) (huv : u ≠ v) :
    elemConn elemConnWitnessGraph elemConnWitnessTerminals u v = 2 := by
  have hu3 : u.val < 3 := by
    simp only [elemConnWitnessTerminals, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> decide
  have hv3 : v.val < 3 := by
    simp only [elemConnWitnessTerminals, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> decide
  refine le_antisymm ?_ ?_
  · -- Upper bound: deleting non-terminals `{3, 4}` disconnects `u` and `v`.
    have hcut : IsElemCut elemConnWitnessGraph elemConnWitnessTerminals u v {3, 4} ∅ := by
      refine ⟨by decide, by simp, fun p ↦ Or.inl ?_⟩
      cases p with
      | nil => exact absurd rfl huv
      | @cons _ w _ hadj rest =>
        have hw : w = 3 ∨ w = 4 := by
          rcases hadj with ⟨_, hw3⟩ | ⟨hu3', _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · fin_cases w <;> simp_all
          · omega
          · omega
          · omega
        refine ⟨w, List.mem_cons_of_mem _ rest.start_mem_support, ?_⟩
        rcases hw with rfl | rfl <;> decide
    have hle := elemConn_le_of_isElemCut hcut
    simpa using hle
  · -- Lower bound: two element-disjoint paths `u – 3 – v` and `u – 4 – v`.
    have hu3_adj : elemConnWitnessGraph.Adj u 3 := Or.inl ⟨hu3, by decide⟩
    have h3v_adj : elemConnWitnessGraph.Adj 3 v := Or.inr (Or.inl ⟨by decide, hv3⟩)
    have hu4_adj : elemConnWitnessGraph.Adj u 4 := Or.inl ⟨hu3, by decide⟩
    have h4v_adj : elemConnWitnessGraph.Adj 4 v := Or.inr (Or.inl ⟨by decide, hv3⟩)
    let p0 : elemConnWitnessGraph.Walk u v :=
      SimpleGraph.Walk.cons hu3_adj (SimpleGraph.Walk.cons h3v_adj .nil)
    let p1 : elemConnWitnessGraph.Walk u v :=
      SimpleGraph.Walk.cons hu4_adj (SimpleGraph.Walk.cons h4v_adj .nil)
    have hp0_path : p0.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have hu_ne3 : u ≠ 3 := fun h ↦ by omega
      have hv_ne3 : v ≠ 3 := fun h ↦ by omega
      simp [p0, hu_ne3, hv_ne3.symm, huv]
    have hp1_path : p1.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have hu_ne4 : u ≠ 4 := fun h ↦ by omega
      have hv_ne4 : v ≠ 4 := fun h ↦ by omega
      simp [p1, hu_ne4, hv_ne4.symm, huv]
    have hdisj : ElemDisjointWalks elemConnWitnessGraph elemConnWitnessTerminals p0 p1 := by
      refine ⟨fun x hx0 hx1 ↦ ?_, fun e he0 he1 ↦ ?_⟩
      · simp only [p0, p1, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hx0 hx1
        rcases hx0 with rfl | rfl | rfl
        · exact hu
        · rcases hx1 with h | h | h
          · exact absurd h.symm (fun h' ↦ by omega)
          · exact absurd h (by decide)
          · exact absurd h.symm (fun h' ↦ by omega)
        · exact hv
      · simp only [p0, p1, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false] at he0 he1
        rcases he0 with rfl | rfl <;> rcases he1 with h | h
        · rcases Sym2.eq_iff.1 h with ⟨_, h34⟩ | ⟨h3u, _⟩
          · exact absurd h34 (by decide)
          · omega
        · rcases Sym2.eq_iff.1 h with ⟨h4u, _⟩ | ⟨_, h34⟩
          · omega
          · exact absurd h34 (by decide)
        · rcases Sym2.eq_iff.1 h with ⟨h3u, _⟩ | ⟨_, hvu⟩
          · omega
          · exact absurd hvu.symm huv
        · rcases Sym2.eq_iff.1 h with ⟨h34, _⟩ | ⟨_, h4v⟩
          · exact absurd h34 (by decide)
          · omega
    have hhas : HasElemDisjointPaths elemConnWitnessGraph elemConnWitnessTerminals u v 2 := by
      refine ⟨fun i ↦ if i.val = 0 then p0 else p1, fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · fin_cases i
        · exact hp0_path
        · exact hp1_path
      · fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hdisj
        · exact ⟨fun x hx1 hx0 ↦ hdisj.1 x hx0 hx1, hdisj.2.symm⟩
        · exact absurd rfl hij
    exact (hasElemDisjointPaths_iff_le_elemConn elemConnWitnessGraph elemConnWitnessTerminals
      hu hv huv 2).1 hhas

/-- Joint-hypothesis non-degenerate witness for **Lemma 1.1 (`lem:elem-basic`)**:
`elemConn = 2` matches both 2 pairwise element-disjoint paths and a mixed-capacity flow of
value `2`. -/
theorem elemConn_witness_paths_and_flow :
    HasElemDisjointPaths elemConnWitnessGraph elemConnWitnessTerminals 0 1 2 ∧
      ∃ (_ : ∀ x y : Fin 5, Fintype (SimpleDirHom elemConnWitnessGraph x y)),
        ∃ f : TauCeti.Flow (1 : TauCeti.Assignment (SimpleDirHom elemConnWitnessGraph) ℤ) 0 1,
          f.RespectsVertexCapacity
            (elemVertexCap elemConnWitnessGraph elemConnWitnessTerminals) ∧ f.val = 2 := by
  classical
  have h0 : (0 : Fin 5) ∈ elemConnWitnessTerminals := by decide
  have h1 : (1 : Fin 5) ∈ elemConnWitnessTerminals := by decide
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  have hconn := elemConnWitnessGraph_elemConn_eq_two h0 h1 h01
  refine ⟨(hasElemDisjointPaths_iff_le_elemConn elemConnWitnessGraph elemConnWitnessTerminals
      h0 h1 h01 2).2 (by rw [hconn]), inferInstance, ?_⟩
  obtain ⟨⟨f, hfCap, hfVal⟩, _⟩ :=
    elemConn_eq_max_mixedFlow elemConnWitnessGraph elemConnWitnessTerminals h0 h1 h01
  exact ⟨f, hfCap, by rw [hfVal, hconn]; rfl⟩

/-- Joint-hypothesis non-degenerate witness for **Theorem 1.2 (`chekuri_korula_reduction`)**
applied to the non-terminal edge `(3, 4)` of `elemConnWitnessGraph`. -/
theorem chekuri_korula_reduction_witness :
    (∀ u ∈ elemConnWitnessTerminals, ∀ v ∈ elemConnWitnessTerminals, u ≠ v →
      elemConn (deleteSingleEdge elemConnWitnessGraph 3 4) elemConnWitnessTerminals u v =
        elemConn elemConnWitnessGraph elemConnWitnessTerminals u v) ∨
    (∀ u ∈ elemConnWitnessTerminals, ∀ v ∈ elemConnWitnessTerminals, u ≠ v →
      elemConn (elemConnWitnessGraph.contractEdge s(3, 4))
        (contractTerminals elemConnWitnessTerminals 3 4)
        (contractProj s(3, 4) u) (contractProj s(3, 4) v) =
      elemConn elemConnWitnessGraph elemConnWitnessTerminals u v) :=
  chekuri_korula_reduction elemConnWitnessGraph elemConnWitnessTerminals
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by decide) (by decide)

/-- Joint-hypothesis non-degenerate witness for **Lemma 1.2
(`deletions_later_allow_deletions_now`)** and **Remark 1.1
(`exists_reductionSeq_nonTerminal_independent`)** on `elemConnWitnessGraph`. -/
theorem deletions_later_witness :
    (∀ u ∈ elemConnWitnessTerminals, ∀ v ∈ elemConnWitnessTerminals, u ≠ v →
      elemConn (deleteSingleEdge elemConnWitnessGraph 3 4) elemConnWitnessTerminals u v = 2) ∧
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (T' : Finset W) (φ : Fin 5 → W),
      ElemConnReductionSeq elemConnWitnessGraph elemConnWitnessTerminals H T' φ ∧
        SimpleGraph.IsMinor H elemConnWitnessGraph ∧
        ∀ x y : W, x ∉ T' → y ∉ T' → ¬ H.Adj x y := by
  have hdel : ∀ u ∈ elemConnWitnessTerminals, ∀ v ∈ elemConnWitnessTerminals, u ≠ v →
      elemConn (deleteSingleEdge elemConnWitnessGraph 3 4) elemConnWitnessTerminals u v =
        elemConn elemConnWitnessGraph elemConnWitnessTerminals u v := by
    refine deletions_later_allow_deletions_now
      (ElemConnReductionSeq.refl elemConnWitnessGraph elemConnWitnessTerminals)
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) fun u hu v hv huv ↦ ?_
    refine le_antisymm (elemConn_deleteSingleEdge_le _ _ 3 4 huv) ?_
    rw [elemConnWitnessGraph_elemConn_eq_two hu hv huv]
    have hu3 : u.val < 3 := by
      simp only [elemConnWitnessTerminals, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> decide
    have hv3 : v.val < 3 := by
      simp only [elemConnWitnessTerminals, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> decide
    have hne_pair : ∀ x : Fin 5, x.val < 3 → ∀ y : Fin 5, 3 ≤ y.val → s(x, y) ≠ s(3, 4) := by
      intro x hx y _ heq
      rcases Sym2.eq_iff.1 heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hu3_adj : (deleteSingleEdge elemConnWitnessGraph 3 4).Adj u 3 :=
      (deleteSingleEdge_adj_iff _ _ _ _ _).2 ⟨Or.inl ⟨hu3, by decide⟩, hne_pair u hu3 3 (by decide)⟩
    have h3v_adj : (deleteSingleEdge elemConnWitnessGraph 3 4).Adj 3 v :=
      (deleteSingleEdge_adj_iff _ _ _ _ _).2
        ⟨Or.inr (Or.inl ⟨by decide, hv3⟩), by
          rw [Sym2.eq_swap]; exact hne_pair v hv3 3 (by decide)⟩
    have hu4_adj : (deleteSingleEdge elemConnWitnessGraph 3 4).Adj u 4 :=
      (deleteSingleEdge_adj_iff _ _ _ _ _).2 ⟨Or.inl ⟨hu3, by decide⟩, hne_pair u hu3 4 (by decide)⟩
    have h4v_adj : (deleteSingleEdge elemConnWitnessGraph 3 4).Adj 4 v :=
      (deleteSingleEdge_adj_iff _ _ _ _ _).2
        ⟨Or.inr (Or.inl ⟨by decide, hv3⟩), by
          rw [Sym2.eq_swap]; exact hne_pair v hv3 4 (by decide)⟩
    let p0 : (deleteSingleEdge elemConnWitnessGraph 3 4).Walk u v :=
      SimpleGraph.Walk.cons hu3_adj (SimpleGraph.Walk.cons h3v_adj .nil)
    let p1 : (deleteSingleEdge elemConnWitnessGraph 3 4).Walk u v :=
      SimpleGraph.Walk.cons hu4_adj (SimpleGraph.Walk.cons h4v_adj .nil)
    have hdisj : ElemDisjointWalks (deleteSingleEdge elemConnWitnessGraph 3 4)
        elemConnWitnessTerminals p0 p1 := by
      refine ⟨fun x hx0 hx1 ↦ ?_, fun e he0 he1 ↦ ?_⟩
      · simp only [p0, p1, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hx0 hx1
        rcases hx0 with rfl | rfl | rfl
        · exact hu
        · rcases hx1 with h | h | h
          · exact absurd h.symm (fun h' ↦ by omega)
          · exact absurd h (by decide)
          · exact absurd h.symm (fun h' ↦ by omega)
        · exact hv
      · simp only [p0, p1, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false] at he0 he1
        rcases he0 with rfl | rfl <;> rcases he1 with h | h
        · rcases Sym2.eq_iff.1 h with ⟨_, h34⟩ | ⟨h3u, _⟩
          · exact absurd h34 (by decide)
          · omega
        · rcases Sym2.eq_iff.1 h with ⟨h4u, _⟩ | ⟨_, h34⟩
          · omega
          · exact absurd h34 (by decide)
        · rcases Sym2.eq_iff.1 h with ⟨h3u, _⟩ | ⟨_, hvu⟩
          · omega
          · exact absurd hvu.symm huv
        · rcases Sym2.eq_iff.1 h with ⟨h34, _⟩ | ⟨_, h4v⟩
          · exact absurd h34 (by decide)
          · omega
    refine (hasElemDisjointPaths_iff_le_elemConn _ elemConnWitnessTerminals hu hv huv 2).1 ?_
    refine ⟨fun i ↦ if i.val = 0 then p0 else p1, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · rw [SimpleGraph.Walk.isPath_def]
        have hu_ne3 : u ≠ 3 := fun h ↦ by omega
        have hv_ne3 : v ≠ 3 := fun h ↦ by omega
        simp [p0, hu_ne3, hv_ne3.symm, huv]
      · rw [SimpleGraph.Walk.isPath_def]
        have hu_ne4 : u ≠ 4 := fun h ↦ by omega
        have hv_ne4 : v ≠ 4 := fun h ↦ by omega
        simp [p1, hu_ne4, hv_ne4.symm, huv]
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hdisj
      · exact ⟨fun x hx1 hx0 ↦ hdisj.1 x hx0 hx1, hdisj.2.symm⟩
      · exact absurd rfl hij
  refine ⟨fun u hu v hv huv ↦ (hdel u hu v hv huv).trans
      (elemConnWitnessGraph_elemConn_eq_two hu hv huv),
    exists_reductionSeq_nonTerminal_independent elemConnWitnessGraph elemConnWitnessTerminals⟩

end ElementConnectivityWitness

section HypergraphWitness

/-- Concrete non-uniform 4-vertex, 4-hyperedge hypergraph on `Fin 4`:
three rank-3 hyperedges `{0, 1, 2}`, `{0, 2, 3}`, `{0, 3, 1}` incident to `s = 0`, and one rank-2
hyperedge `{1, 2}` avoiding `0`. Every hyperedge has cardinality `≥ 2`. -/
def hypergraphWitness : MultiHypergraph (Fin 4) (Fin 4) where
  verts := Finset.univ
  edges := Finset.univ
  inc
    | 0 => {0, 1, 2}
    | 1 => {0, 2, 3}
    | 2 => {0, 3, 1}
    | 3 => {1, 2}
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := absurd (Finset.mem_univ _) h

private lemma hypergraphWitness_card_ge_two :
    ∀ e ∈ hypergraphWitness.edges, 2 ≤ #(hypergraphWitness.inc e) := by
  intro e _
  fin_cases e <;> decide

private lemma hypergraphWitness_conn_one_two :
    hyperedgeConn hypergraphWitness 1 2 = 3 := by
  refine le_antisymm ?_ ?_
  · -- Upper bound: `S = {1}` is crossed by hyperedges `0, 2, 3`.
    have hcut : hypergraphWitness.cutCard ({1} : Finset (Fin 4)) = 3 := by
      rw [MultiHypergraph.cutCard_def]
      have hset : hypergraphWitness.cutEdges ({1} : Finset (Fin 4)) = {0, 2, 3} := by
        ext e
        rw [MultiHypergraph.mem_cutEdges_iff]
        fin_cases e <;> decide
      rw [hset]
      decide
    exact (hyperedgeConn_le_cutCard (Finset.subset_univ _) (Finset.mem_singleton_self 1)
      (by decide)).trans_eq hcut
  · -- Lower bound: three pairwise hyperedge-disjoint `(1, 2)`-paths via `e = 0`, `e = 3`,
    -- and `1 –(e = 2)– 3 –(e = 1)– 2` (using Lemma 1.3!).
    let p0 : Hyperwalk hypergraphWitness 1 2 :=
      Hyperwalk.cons 0 (Finset.mem_univ 0) (by decide) (by decide)
        (Hyperwalk.nil (Finset.mem_univ 2))
    let p1 : Hyperwalk hypergraphWitness 1 2 :=
      Hyperwalk.cons 3 (Finset.mem_univ 3) (by decide) (by decide)
        (Hyperwalk.nil (Finset.mem_univ 2))
    let p2 : Hyperwalk hypergraphWitness 1 2 :=
      Hyperwalk.cons (w := (3 : Fin 4)) 2 (Finset.mem_univ 2) (by decide) (by decide)
        (Hyperwalk.cons (w := (2 : Fin 4)) 1 (Finset.mem_univ 1) (by decide) (by decide)
          (Hyperwalk.nil (Finset.mem_univ 2)))
    have hp0_path : p0.IsPath := (Hyperwalk.isPath_iff p0).2 ⟨by decide, by decide⟩
    have hp1_path : p1.IsPath := (Hyperwalk.isPath_iff p1).2 ⟨by decide, by decide⟩
    have hp2_path : p2.IsPath := (Hyperwalk.isPath_iff p2).2 ⟨by decide, by decide⟩
    have hp0_edges : p0.edges = [0] := rfl
    have hp1_edges : p1.edges = [3] := rfl
    have hp2_edges : p2.edges = [2, 1] := rfl
    have hhas : HasHyperedgeDisjointPaths hypergraphWitness 1 2 3 := by
      refine ⟨fun i ↦ match i with | ⟨0, _⟩ => p0 | ⟨1, _⟩ => p1 | ⟨2, _⟩ => p2,
        fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · fin_cases i
        · exact hp0_path
        · exact hp1_path
        · exact hp2_path
      · fin_cases i <;> fin_cases j <;> simp_all [List.Disjoint]
    exact (hasHyperedgeDisjointPaths_iff_le_hyperedgeConn hypergraphWitness
      (Finset.mem_univ 1) (Finset.mem_univ 2) (by decide) 3).1 hhas

/-- Joint-hypothesis non-degenerate witness for **Lemma 1.3 (`lem:hyperedge-connectivity`)** and
**Theorem 1.3 (`exists_complete_h_splitting_off`)** on a non-uniform 4-vertex, 4-hyperedge
hypergraph with `λ_H(1, 2) = 3`. -/
theorem complete_h_splitting_off_witness :
    HasHyperedgeDisjointPaths hypergraphWitness 1 2 3 ∧
      ∃ Hstar : MultiHypergraph (Fin 4) (Fin 4),
        IsCompleteHSplittingOff hypergraphWitness 0 Hstar ∧
          Hstar.degree 0 = 0 ∧
          hyperedgeConn Hstar 1 2 = 3 := by
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have hpaths : HasHyperedgeDisjointPaths hypergraphWitness 1 2 3 :=
    (hasHyperedgeDisjointPaths_iff_le_hyperedgeConn hypergraphWitness
      (Finset.mem_univ 1) (Finset.mem_univ 2) h12 3).2
      (by rw [hypergraphWitness_conn_one_two])
  obtain ⟨Hstar, hsplit, hpres⟩ :=
    exists_complete_h_splitting_off hypergraphWitness 0 hypergraphWitness_card_ge_two
  refine ⟨hpaths, Hstar, hsplit, hsplit.1, ?_⟩
  rw [hpres 1 (Finset.mem_univ 1) 2 (Finset.mem_univ 2) (by decide) (by decide) h12,
    hypergraphWitness_conn_one_two]

end HypergraphWitness

end Papers.arxiv_2508_18637
