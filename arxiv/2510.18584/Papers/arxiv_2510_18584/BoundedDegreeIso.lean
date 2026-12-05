module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2510_18584.BoundedDegreeEncoding

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases

/-!
# Section 3 Degree-10 Reduction Isomorphism and Correctness

This module establishes the graph isomorphism `buildDegGadgetIso` between the abstract Section 3
gadget `degGadgetGraph (paddedGraph G d)` and the materialized `WeightedGraphInstance` produced by
`buildDegGadget`, and proves the degree-10 bound, polynomial weight bound, and YES/NO equivalence
of `vc3ToWtd10`.

## Main results

* `Papers.arxiv_2510_18584.vc3ToWtd10_maxDegree_le_ten`: every output has maximum degree `≤ 10`.
* `Papers.arxiv_2510_18584.vc3ToWtd10_weights_polyBounded`: every output has vertex weights
  bounded by `|V(G')|^c` for every `c ≥ 1`.
* `Papers.arxiv_2510_18584.vc3ToWtd10_mem_iff`,
  `Papers.arxiv_2510_18584.vc3ToWtd10_mem_polyBounded_iff`: reduction correctness.

## References

* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2026).
-/

public section

namespace Papers.arxiv_2510_18584

open SimpleGraph
open Cslib.Complexity

/-- Graph isomorphism between `degGadgetGraph (paddedGraph G d)` and the materialized
`buildDegGadget G k d (2 ^ d)`. -/
private noncomputable def buildDegGadgetIso (G : Graph) (k d : ℕ)
    (hn : G.distinctVertices.length ≤ 2 ^ d) :
    degGadgetGraph (paddedGraph G d) ≃g (buildDegGadget G k d (2 ^ d)).graph.induced := by
  have hN : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  refine { degGadgetRangeEquiv d with map_rel_iff' := fun {x y} => ?_ }
  change (buildDegGadget G k d (2 ^ d)).graph.toSimpleGraph.Adj
      (degGadgetIdx x) (degGadgetIdx y) ↔
    (degGadgetGraph (paddedGraph G d)).Adj x y
  rw [Graph.toSimpleGraph_adj]
  have hmem_edge : ∀ a b : ℕ, (a, b) ∈ (buildDegGadget G k d (2 ^ d)).graph.edges ↔
      (a, b) ∈ degCopyEdges G (2 ^ d) ∨ (a, b) ∈ degMidCopyEdges (2 ^ d) ∨
      (a, b) ∈ degLeafAttachEdges (2 ^ d) ∨ (a, b) ∈ degTreeEdges 0 (2 ^ d) ∨
      (a, b) ∈ degTreeEdges 1 (2 ^ d) ∨ (a, b) ∈ degTreeEdges 2 (2 ^ d) := by
    intro a b; simp only [buildDegGadget_edges, List.mem_append, or_assoc]
  have htree_bounds : ∀ (j : Fin 3) (u : BinNode d),
      5 * 2 ^ d + j.1 * (2 * 2 ^ d - 1) ≤ degGadgetIdx (.tree j u) ∧
      degGadgetIdx (.tree j u) < 5 * 2 ^ d + (j.1 + 1) * (2 * 2 ^ d - 1) := by
    intro j u
    have hu := binHeapIdx_lt u; rw [Nat.pow_succ] at hu
    have hsm : (j.1 + 1) * (2 * 2 ^ d - 1) = j.1 * (2 * 2 ^ d - 1) + (2 * 2 ^ d - 1) :=
      Nat.succ_mul _ _
    rw [degGadgetIdx_tree]
    omega
  have hno_tree_in_other : ∀ a b,
      (a, b) ∈ degCopyEdges G (2 ^ d) ∨ (a, b) ∈ degMidCopyEdges (2 ^ d) →
      a < 5 * 2 ^ d ∧ b < 5 * 2 ^ d := by
    intro a b h
    rcases h with hc | hm
    · obtain ⟨u, hu, v, hv, _, _, hcase⟩ := mem_degCopyEdges_iff.mp hc
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · obtain ⟨v, hv, j, hj, ha, rfl⟩ := mem_degMidCopyEdges_iff.mp hm
      have hmul : (2 + j) * 2 ^ d ≤ 4 * 2 ^ d := Nat.mul_le_mul_right (2 ^ d) (by omega)
      rcases ha with rfl | rfl <;> omega
  have hleaf_rng : ∀ a b, (a, b) ∈ degLeafAttachEdges (2 ^ d) →
      a < 5 * 2 ^ d ∧ 5 * 2 ^ d ≤ b := by
    intro a b h
    obtain ⟨v, hv, hcase⟩ := mem_degLeafAttachEdges_iff.mp h
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have htree_edge_rng : ∀ j a b, (a, b) ∈ degTreeEdges j (2 ^ d) →
      5 * 2 ^ d + j * (2 * 2 ^ d - 1) ≤ a ∧ a < 5 * 2 ^ d + (j + 1) * (2 * 2 ^ d - 1) ∧
      5 * 2 ^ d + j * (2 * 2 ^ d - 1) ≤ b ∧ b < 5 * 2 ^ d + (j + 1) * (2 * 2 ^ d - 1) := by
    intro j a b h
    have hsm : (j + 1) * (2 * 2 ^ d - 1) = j * (2 * 2 ^ d - 1) + (2 * 2 ^ d - 1) :=
      Nat.succ_mul _ _
    obtain ⟨i, hi, rfl, rfl | rfl⟩ := mem_degTreeEdges_iff.mp h <;> omega
  have hmid_eq_j : ∀ (j : Fin 3) (c : ℕ) (u v' : ℕ), u < 2 ^ d → v' < 2 ^ d →
      (2 + j.1) * 2 ^ d + u = (2 + c) * 2 ^ d + v' → j.1 = c ∧ u = v' := by
    intro j c u v' hu hv heq
    have hj : j.1 = c := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (2 + j.1 + 1) * 2 ^ d ≤ (2 + c) * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this; omega
      · have : (2 + c + 1) * 2 ^ d ≤ (2 + j.1) * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this; omega
    rw [hj] at heq
    exact ⟨hj, by omega⟩
  have htree_eq_j : ∀ (j : Fin 3) (c : ℕ) (w : BinNode d) (r : ℕ), r < 2 * 2 ^ d - 1 →
      5 * 2 ^ d + j.1 * (2 * 2 ^ d - 1) + (binHeapIdx w - 1) =
        5 * 2 ^ d + c * (2 * 2 ^ d - 1) + r →
      j.1 = c ∧ binHeapIdx w - 1 = r := by
    intro j c w r hr heq
    have hw := binHeapIdx_lt w; rw [Nat.pow_succ] at hw
    have hj : j.1 = c := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (j.1 + 1) * (2 * 2 ^ d - 1) ≤ c * (2 * 2 ^ d - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this; omega
      · have : (c + 1) * (2 * 2 ^ d - 1) ≤ j.1 * (2 * 2 ^ d - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this; omega
    rw [hj] at heq
    exact ⟨hj, by omega⟩
  cases x with
  | copy1 u =>
    cases y with
    | copy1 v =>
      simp only [degGadgetGraph_adj_copy1_copy1, degGadgetIdx_copy1, hmem_edge]
      constructor
      · rintro ⟨hne, h | h⟩
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · obtain ⟨u', hu', v', hv', _, hadj, hcase⟩ := mem_degCopyEdges_iff.mp hc
            rcases hcase with ⟨h1, h2⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · exact ⟨by omega, by omega, by rwa [h1, h2]⟩
            · omega
            · omega
            · omega
          · obtain ⟨_, _, j, _, _, h2⟩ := mem_degMidCopyEdges_iff.mp hm
            have : 2 * 2 ^ d ≤ (2 + j) * 2 ^ d := Nat.mul_le_mul_right _ (by omega); omega
          · have := (hleaf_rng _ _ hl).2; omega
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · obtain ⟨u', hu', v', hv', _, hadj, hcase⟩ := mem_degCopyEdges_iff.mp hc
            rcases hcase with ⟨h1, h2⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · exact SimpleGraph.Adj.symm
                (show (paddedGraph G d).Adj v u from ⟨by omega, by omega, by rwa [h1, h2]⟩)
            · omega
            · omega
            · omega
          · obtain ⟨_, _, j, _, _, h2⟩ := mem_degMidCopyEdges_iff.mp hm
            have : 2 * 2 ^ d ≤ (2 + j) * 2 ^ d := Nat.mul_le_mul_right _ (by omega); omega
          · have := (hleaf_rng _ _ hl).2; omega
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
      · intro hadj
        have hne : u ≠ v := (paddedGraph G d).ne_of_adj hadj
        refine ⟨fun h => hne (Fin.ext h), ?_⟩
        rcases lt_or_gt_of_ne (show u.1 ≠ v.1 from fun h => hne (Fin.ext h)) with hlt | hgt
        · exact Or.inl (Or.inl (mem_degCopyEdges_iff.mpr
            ⟨u.1, hadj.1, v.1, hadj.2.1, hlt, hadj.2.2, Or.inl ⟨rfl, rfl⟩⟩))
        · have hadj' := SimpleGraph.Adj.symm hadj
          exact Or.inr (Or.inl (mem_degCopyEdges_iff.mpr
            ⟨v.1, hadj'.1, u.1, hadj'.2.1, hgt, hadj'.2.2, Or.inl ⟨rfl, rfl⟩⟩))
    | copy2 v =>
      simp only [degGadgetGraph_adj_copy1_copy2, degGadgetIdx_copy1, degGadgetIdx_copy2,
        hmem_edge]
      constructor
      · rintro ⟨_, h | h⟩
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · obtain ⟨u', hu', v', hv', _, hadj, hcase⟩ := mem_degCopyEdges_iff.mp hc
            rcases hcase with ⟨_, _⟩ | ⟨_, _⟩ | ⟨h1, h2⟩ | ⟨_, _⟩
            · omega
            · omega
            · have h2' : v.1 = v' := by omega
              exact ⟨by omega, by omega, by rwa [h1, h2']⟩
            · omega
          · obtain ⟨_, _, j, _, _, h2⟩ := mem_degMidCopyEdges_iff.mp hm
            have : 2 * 2 ^ d ≤ (2 + j) * 2 ^ d := Nat.mul_le_mul_right _ (by omega); omega
          · have := (hleaf_rng _ _ hl).2; omega
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · obtain ⟨u', hu', v', hv', _, hadj, hcase⟩ := mem_degCopyEdges_iff.mp hc
            rcases hcase with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨h1, h2⟩
            · omega
            · omega
            · omega
            · have h1' : v.1 = u' := by omega
              exact SimpleGraph.Adj.symm
                (show (paddedGraph G d).Adj v u from ⟨by omega, by omega, by rwa [h1', h2]⟩)
          · obtain ⟨_, _, j, _, _, h2⟩ := mem_degMidCopyEdges_iff.mp hm
            have : 2 * 2 ^ d ≤ (2 + j) * 2 ^ d := Nat.mul_le_mul_right _ (by omega); omega
          · have := (hleaf_rng _ _ hl).2; omega
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
      · intro hadj
        have hne : u ≠ v := (paddedGraph G d).ne_of_adj hadj
        refine ⟨by omega, ?_⟩
        rcases lt_or_gt_of_ne (show u.1 ≠ v.1 from fun h => hne (Fin.ext h)) with hlt | hgt
        · exact Or.inl (Or.inl (mem_degCopyEdges_iff.mpr
            ⟨u.1, hadj.1, v.1, hadj.2.1, hlt, hadj.2.2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩))
        · have hadj' := SimpleGraph.Adj.symm hadj
          exact Or.inr (Or.inl (mem_degCopyEdges_iff.mpr
            ⟨v.1, hadj'.1, u.1, hadj'.2.1, hgt, hadj'.2.2, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩))
    | mid j v =>
      simp only [degGadgetGraph_adj_copy1_mid, degGadgetIdx_copy1, degGadgetIdx_mid, hmem_edge]
      have hmul : 2 * 2 ^ d ≤ (2 + j.1) * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
      have hmul_hi : (2 + j.1) * 2 ^ d ≤ 4 * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
      constructor
      · rintro ⟨_, h | h⟩
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · obtain ⟨u', _, v', _, _, _, hcase⟩ := mem_degCopyEdges_iff.mp hc
            rcases hcase with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · obtain ⟨v', hv', j', _, ha, hb⟩ := mem_degMidCopyEdges_iff.mp hm
            rcases ha with h1 | h1
            · have ⟨_, hv_eq⟩ := hmid_eq_j j j' v.1 v' v.2 hv' hb
              exact Fin.ext (by omega)
            · omega
          · have := (hleaf_rng _ _ hl).2; omega
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · obtain ⟨u', _, v', _, _, _, hcase⟩ := mem_degCopyEdges_iff.mp hc
            rcases hcase with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · obtain ⟨_, _, j', _, _, h2⟩ := mem_degMidCopyEdges_iff.mp hm
            have : 2 * 2 ^ d ≤ (2 + j') * 2 ^ d := Nat.mul_le_mul_right _ (by omega); omega
          · have := (hleaf_rng _ _ hl).2; omega
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
      · intro huv; subst huv
        exact ⟨by omega, Or.inl (Or.inr (Or.inl (mem_degMidCopyEdges_iff.mpr
          ⟨u.1, u.2, j.1, j.2, Or.inl rfl, rfl⟩)))⟩
    | tree j w =>
      simp only [degGadgetGraph_adj_copy1_tree, degGadgetIdx_copy1, degGadgetIdx_tree, hmem_edge]
      have htb := htree_bounds j w
      have hw_lt := binHeapIdx_lt w; rw [Nat.pow_succ] at hw_lt
      constructor
      · rintro ⟨_, h | h⟩
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · have := (hno_tree_in_other _ _ (Or.inl hc)).2; omega
          · have := (hno_tree_in_other _ _ (Or.inr hm)).2; omega
          · obtain ⟨v', hv', hcase⟩ := mem_degLeafAttachEdges_iff.mp hl
            rcases hcase with ⟨h1, h2⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · have h2' : 5 * 2 ^ d + j.1 * (2 * 2 ^ d - 1) + (binHeapIdx w - 1) =
                  5 * 2 ^ d + 0 * (2 * 2 ^ d - 1) + (2 ^ d - 1 + v') := by omega
              obtain ⟨hj0, hr⟩ := htree_eq_j j 0 w (2 ^ d - 1 + v') (by omega) h2'
              have hj : j = 0 := Fin.ext hj0
              subst hj
              have hheap : binHeapIdx w = binHeapIdx (binLeaf u) := by
                rw [binHeapIdx_binLeaf]; omega
              exact ⟨rfl, binHeapIdx_injective hheap⟩
            · omega
            · omega
            · omega
            · omega
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · have := (hno_tree_in_other _ _ (Or.inl hc)).1; omega
          · have := (hno_tree_in_other _ _ (Or.inr hm)).1; omega
          · have := (hleaf_rng _ _ hl).1; omega
          · have := (htree_edge_rng 0 _ _ ht0).2.2.1; omega
          · have := (htree_edge_rng 1 _ _ ht1).2.2.1; omega
          · have := (htree_edge_rng 2 _ _ ht2).2.2.1; omega
      · rintro ⟨rfl, rfl⟩
        refine ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inl (mem_degLeafAttachEdges_iff.mpr
          ⟨u.1, u.2, Or.inl ⟨rfl, ?_⟩⟩))))⟩
        rw [binHeapIdx_binLeaf]; simp only [Fin.val_zero, zero_mul, Nat.add_zero]; omega
  | copy2 u =>
    cases y with
    | copy1 v =>
      simp only [degGadgetGraph_adj_copy2_copy1, degGadgetIdx_copy2, degGadgetIdx_copy1,
        hmem_edge]
      constructor
      · rintro ⟨_, h | h⟩
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · obtain ⟨u', hu', v', hv', _, hadj, hcase⟩ := mem_degCopyEdges_iff.mp hc
            rcases hcase with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨h1, h2⟩
            · omega
            · omega
            · omega
            · have h1' : u.1 = u' := by omega
              exact ⟨by omega, by omega, by rwa [h1', h2]⟩
          · obtain ⟨_, _, j, _, _, h2⟩ := mem_degMidCopyEdges_iff.mp hm
            have : 2 * 2 ^ d ≤ (2 + j) * 2 ^ d := Nat.mul_le_mul_right _ (by omega); omega
          · have := (hleaf_rng _ _ hl).2; omega
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · obtain ⟨u', hu', v', hv', _, hadj, hcase⟩ := mem_degCopyEdges_iff.mp hc
            rcases hcase with ⟨_, _⟩ | ⟨_, _⟩ | ⟨h1, h2⟩ | ⟨_, _⟩
            · omega
            · omega
            · have h2' : u.1 = v' := by omega
              exact SimpleGraph.Adj.symm
                (show (paddedGraph G d).Adj v u from ⟨by omega, by omega, by rwa [h1, h2']⟩)
            · omega
          · obtain ⟨_, _, j, _, _, h2⟩ := mem_degMidCopyEdges_iff.mp hm
            have : 2 * 2 ^ d ≤ (2 + j) * 2 ^ d := Nat.mul_le_mul_right _ (by omega); omega
          · have := (hleaf_rng _ _ hl).2; omega
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
      · intro hadj
        have hne : u ≠ v := (paddedGraph G d).ne_of_adj hadj
        refine ⟨by omega, ?_⟩
        rcases lt_or_gt_of_ne (show u.1 ≠ v.1 from fun h => hne (Fin.ext h)) with hlt | hgt
        · exact Or.inl (Or.inl (mem_degCopyEdges_iff.mpr
            ⟨u.1, hadj.1, v.1, hadj.2.1, hlt, hadj.2.2, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩))
        · have hadj' := SimpleGraph.Adj.symm hadj
          exact Or.inr (Or.inl (mem_degCopyEdges_iff.mpr
            ⟨v.1, hadj'.1, u.1, hadj'.2.1, hgt, hadj'.2.2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩))
    | copy2 v =>
      simp only [degGadgetGraph_adj_copy2_copy2, degGadgetIdx_copy2, hmem_edge]
      constructor
      · rintro ⟨_, h | h⟩
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · obtain ⟨u', hu', v', hv', _, hadj, hcase⟩ := mem_degCopyEdges_iff.mp hc
            rcases hcase with ⟨_, _⟩ | ⟨h1, h2⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · omega
            · have h1' : u.1 = u' := by omega
              have h2' : v.1 = v' := by omega
              exact ⟨by omega, by omega, by rwa [h1', h2']⟩
            · omega
            · omega
          · obtain ⟨_, _, j, _, _, h2⟩ := mem_degMidCopyEdges_iff.mp hm
            have : 2 * 2 ^ d ≤ (2 + j) * 2 ^ d := Nat.mul_le_mul_right _ (by omega); omega
          · have := (hleaf_rng _ _ hl).2; omega
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · obtain ⟨u', hu', v', hv', _, hadj, hcase⟩ := mem_degCopyEdges_iff.mp hc
            rcases hcase with ⟨_, _⟩ | ⟨h1, h2⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · omega
            · have h1' : v.1 = u' := by omega
              have h2' : u.1 = v' := by omega
              exact SimpleGraph.Adj.symm
                (show (paddedGraph G d).Adj v u from ⟨by omega, by omega, by rwa [h1', h2']⟩)
            · omega
            · omega
          · obtain ⟨_, _, j, _, _, h2⟩ := mem_degMidCopyEdges_iff.mp hm
            have : 2 * 2 ^ d ≤ (2 + j) * 2 ^ d := Nat.mul_le_mul_right _ (by omega); omega
          · have := (hleaf_rng _ _ hl).2; omega
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
      · intro hadj
        have hne : u ≠ v := (paddedGraph G d).ne_of_adj hadj
        refine ⟨fun h => hne (Fin.ext (by omega)), ?_⟩
        rcases lt_or_gt_of_ne (show u.1 ≠ v.1 from fun h => hne (Fin.ext h)) with hlt | hgt
        · exact Or.inl (Or.inl (mem_degCopyEdges_iff.mpr
            ⟨u.1, hadj.1, v.1, hadj.2.1, hlt, hadj.2.2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))
        · have hadj' := SimpleGraph.Adj.symm hadj
          exact Or.inr (Or.inl (mem_degCopyEdges_iff.mpr
            ⟨v.1, hadj'.1, u.1, hadj'.2.1, hgt, hadj'.2.2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))
    | mid j v =>
      simp only [degGadgetGraph_adj_copy2_mid, degGadgetIdx_copy2, degGadgetIdx_mid, hmem_edge]
      have hmul : 2 * 2 ^ d ≤ (2 + j.1) * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
      have hmul_hi : (2 + j.1) * 2 ^ d ≤ 4 * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
      constructor
      · rintro ⟨_, h | h⟩
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · obtain ⟨u', _, v', _, _, _, hcase⟩ := mem_degCopyEdges_iff.mp hc
            rcases hcase with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · obtain ⟨v', hv', j', _, ha, hb⟩ := mem_degMidCopyEdges_iff.mp hm
            rcases ha with h1 | h1
            · omega
            · have ⟨_, hv_eq⟩ := hmid_eq_j j j' v.1 v' v.2 hv' hb
              exact Fin.ext (by omega)
          · have := (hleaf_rng _ _ hl).2; omega
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · obtain ⟨u', _, v', _, _, _, hcase⟩ := mem_degCopyEdges_iff.mp hc
            rcases hcase with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · obtain ⟨_, _, j', _, _, h2⟩ := mem_degMidCopyEdges_iff.mp hm
            have : 2 * 2 ^ d ≤ (2 + j') * 2 ^ d := Nat.mul_le_mul_right _ (by omega); omega
          · have := (hleaf_rng _ _ hl).2; omega
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
      · intro huv; subst huv
        exact ⟨by omega, Or.inl (Or.inr (Or.inl (mem_degMidCopyEdges_iff.mpr
          ⟨u.1, u.2, j.1, j.2, Or.inr rfl, rfl⟩)))⟩
    | tree j w =>
      simp only [degGadgetGraph_adj_copy2_tree, degGadgetIdx_copy2, degGadgetIdx_tree, hmem_edge]
      have htb := htree_bounds j w
      have hw_lt := binHeapIdx_lt w; rw [Nat.pow_succ] at hw_lt
      constructor
      · rintro ⟨_, h | h⟩
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · have := (hno_tree_in_other _ _ (Or.inl hc)).2; omega
          · have := (hno_tree_in_other _ _ (Or.inr hm)).2; omega
          · obtain ⟨v', hv', hcase⟩ := mem_degLeafAttachEdges_iff.mp hl
            rcases hcase with ⟨_, _⟩ | ⟨h1, h2⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · omega
            · have h2' : 5 * 2 ^ d + j.1 * (2 * 2 ^ d - 1) + (binHeapIdx w - 1) =
                  5 * 2 ^ d + 1 * (2 * 2 ^ d - 1) + (2 ^ d - 1 + v') := by omega
              obtain ⟨hj1, hr⟩ := htree_eq_j j 1 w (2 ^ d - 1 + v') (by omega) h2'
              have hj : j = 1 := Fin.ext hj1
              subst hj
              have hheap : binHeapIdx w = binHeapIdx (binLeaf u) := by
                rw [binHeapIdx_binLeaf]; omega
              exact ⟨rfl, binHeapIdx_injective hheap⟩
            · omega
            · omega
            · omega
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · have := (hno_tree_in_other _ _ (Or.inl hc)).1; omega
          · have := (hno_tree_in_other _ _ (Or.inr hm)).1; omega
          · have := (hleaf_rng _ _ hl).1; omega
          · have := (htree_edge_rng 0 _ _ ht0).2.2.1; omega
          · have := (htree_edge_rng 1 _ _ ht1).2.2.1; omega
          · have := (htree_edge_rng 2 _ _ ht2).2.2.1; omega
      · rintro ⟨rfl, rfl⟩
        refine ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inl (mem_degLeafAttachEdges_iff.mpr
          ⟨u.1, u.2, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩))))⟩
        rw [binHeapIdx_binLeaf]; simp only [Fin.val_one, one_mul]; omega
  | mid j u =>
    have hmul : 2 * 2 ^ d ≤ (2 + j.1) * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
    have hmul_hi : (2 + j.1) * 2 ^ d ≤ 4 * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
    cases y with
    | copy1 v =>
      simp only [degGadgetGraph_adj_mid_copy1, degGadgetIdx_mid, degGadgetIdx_copy1, hmem_edge]
      constructor
      · rintro ⟨_, h | h⟩
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · obtain ⟨u', _, v', _, _, _, hcase⟩ := mem_degCopyEdges_iff.mp hc
            rcases hcase with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · obtain ⟨_, _, j', _, _, h2⟩ := mem_degMidCopyEdges_iff.mp hm
            have : 2 * 2 ^ d ≤ (2 + j') * 2 ^ d := Nat.mul_le_mul_right _ (by omega); omega
          · have := (hleaf_rng _ _ hl).2; omega
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · obtain ⟨u', _, v', _, _, _, hcase⟩ := mem_degCopyEdges_iff.mp hc
            rcases hcase with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · obtain ⟨v', hv', j', _, ha, hb⟩ := mem_degMidCopyEdges_iff.mp hm
            rcases ha with h1 | h1
            · have ⟨_, hu_eq⟩ := hmid_eq_j j j' u.1 v' u.2 hv' hb
              exact Fin.ext (by omega)
            · omega
          · have := (hleaf_rng _ _ hl).2; omega
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
      · intro huv; subst huv
        exact ⟨by omega, Or.inr (Or.inr (Or.inl (mem_degMidCopyEdges_iff.mpr
          ⟨u.1, u.2, j.1, j.2, Or.inl rfl, rfl⟩)))⟩
    | copy2 v =>
      simp only [degGadgetGraph_adj_mid_copy2, degGadgetIdx_mid, degGadgetIdx_copy2, hmem_edge]
      constructor
      · rintro ⟨_, h | h⟩
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · obtain ⟨u', _, v', _, _, _, hcase⟩ := mem_degCopyEdges_iff.mp hc
            rcases hcase with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · obtain ⟨_, _, j', _, _, h2⟩ := mem_degMidCopyEdges_iff.mp hm
            have : 2 * 2 ^ d ≤ (2 + j') * 2 ^ d := Nat.mul_le_mul_right _ (by omega); omega
          · have := (hleaf_rng _ _ hl).2; omega
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · obtain ⟨u', _, v', _, _, _, hcase⟩ := mem_degCopyEdges_iff.mp hc
            rcases hcase with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · obtain ⟨v', hv', j', _, ha, hb⟩ := mem_degMidCopyEdges_iff.mp hm
            rcases ha with h1 | h1
            · omega
            · have ⟨_, hu_eq⟩ := hmid_eq_j j j' u.1 v' u.2 hv' hb
              exact Fin.ext (by omega)
          · have := (hleaf_rng _ _ hl).2; omega
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
      · intro huv; subst huv
        exact ⟨by omega, Or.inr (Or.inr (Or.inl (mem_degMidCopyEdges_iff.mpr
          ⟨u.1, u.2, j.1, j.2, Or.inr rfl, rfl⟩)))⟩
    | mid j' v =>
      simp only [degGadgetGraph_adj_mid_mid, degGadgetIdx_mid, hmem_edge, iff_false, not_and]
      intro _ h
      have hmul' : 2 * 2 ^ d ≤ (2 + j'.1) * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
      have hmul'_hi : (2 + j'.1) * 2 ^ d ≤ 4 * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
      rcases h with h | h <;> rcases h with hc | hm | hl | ht0 | ht1 | ht2
      · obtain ⟨u', _, v', _, _, _, hcase⟩ := mem_degCopyEdges_iff.mp hc
        rcases hcase with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · obtain ⟨_, _, _, _, ha, _⟩ := mem_degMidCopyEdges_iff.mp hm
        rcases ha with _ | _ <;> omega
      · have := (hleaf_rng _ _ hl).2; omega
      · have := (htree_edge_rng 0 _ _ ht0).1; omega
      · have := (htree_edge_rng 1 _ _ ht1).1; omega
      · have := (htree_edge_rng 2 _ _ ht2).1; omega
      · obtain ⟨u', _, v', _, _, _, hcase⟩ := mem_degCopyEdges_iff.mp hc
        rcases hcase with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · obtain ⟨_, _, _, _, ha, _⟩ := mem_degMidCopyEdges_iff.mp hm
        rcases ha with _ | _ <;> omega
      · have := (hleaf_rng _ _ hl).2; omega
      · have := (htree_edge_rng 0 _ _ ht0).1; omega
      · have := (htree_edge_rng 1 _ _ ht1).1; omega
      · have := (htree_edge_rng 2 _ _ ht2).1; omega
    | tree j' w =>
      simp only [degGadgetGraph_adj_mid_tree, degGadgetIdx_mid, degGadgetIdx_tree, hmem_edge]
      have htb := htree_bounds j' w
      have hw_lt := binHeapIdx_lt w; rw [Nat.pow_succ] at hw_lt
      constructor
      · rintro ⟨_, h | h⟩
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · have := (hno_tree_in_other _ _ (Or.inl hc)).2; omega
          · have := (hno_tree_in_other _ _ (Or.inr hm)).2; omega
          · obtain ⟨v', hv', hcase⟩ := mem_degLeafAttachEdges_iff.mp hl
            rcases hcase with ⟨_, _⟩ | ⟨_, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · omega
            · omega
            · obtain ⟨hj0, hu_eq⟩ := hmid_eq_j j 0 u.1 v' u.2 hv' (by omega)
              obtain ⟨hj'0, hr⟩ := htree_eq_j j' 0 w (2 ^ d - 1 + v') (by omega) (by omega)
              have hheap : binHeapIdx w = binHeapIdx (binLeaf u) := by
                rw [binHeapIdx_binLeaf]; omega
              exact ⟨Fin.ext (by omega), binHeapIdx_injective hheap⟩
            · obtain ⟨hj1, hu_eq⟩ := hmid_eq_j j 1 u.1 v' u.2 hv' (by omega)
              obtain ⟨hj'1, hr⟩ := htree_eq_j j' 1 w (2 ^ d - 1 + v') (by omega) (by omega)
              have hheap : binHeapIdx w = binHeapIdx (binLeaf u) := by
                rw [binHeapIdx_binLeaf]; omega
              exact ⟨Fin.ext (by omega), binHeapIdx_injective hheap⟩
            · obtain ⟨hj2, hu_eq⟩ := hmid_eq_j j 2 u.1 v' u.2 hv' (by omega)
              obtain ⟨hj'2, hr⟩ := htree_eq_j j' 2 w (2 ^ d - 1 + v') (by omega) (by omega)
              have hheap : binHeapIdx w = binHeapIdx (binLeaf u) := by
                rw [binHeapIdx_binLeaf]; omega
              exact ⟨Fin.ext (by omega), binHeapIdx_injective hheap⟩
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · have := (hno_tree_in_other _ _ (Or.inl hc)).1; omega
          · have := (hno_tree_in_other _ _ (Or.inr hm)).1; omega
          · have := (hleaf_rng _ _ hl).1; omega
          · have := (htree_edge_rng 0 _ _ ht0).2.2.1; omega
          · have := (htree_edge_rng 1 _ _ ht1).2.2.1; omega
          · have := (htree_edge_rng 2 _ _ ht2).2.2.1; omega
      · rintro ⟨rfl, rfl⟩
        refine ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inl (mem_degLeafAttachEdges_iff.mpr
          ⟨u.1, u.2, ?_⟩))))⟩
        rw [binHeapIdx_binLeaf]
        fin_cases j <;> dsimp only
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
  | tree j w =>
    have htb := htree_bounds j w
    have hw_lt := binHeapIdx_lt w; rw [Nat.pow_succ] at hw_lt
    cases y with
    | copy1 u =>
      simp only [degGadgetGraph_adj_tree_copy1, degGadgetIdx_tree, degGadgetIdx_copy1, hmem_edge]
      constructor
      · rintro ⟨_, h | h⟩
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · have := (hno_tree_in_other _ _ (Or.inl hc)).1; omega
          · have := (hno_tree_in_other _ _ (Or.inr hm)).1; omega
          · have := (hleaf_rng _ _ hl).1; omega
          · have := (htree_edge_rng 0 _ _ ht0).2.2.1; omega
          · have := (htree_edge_rng 1 _ _ ht1).2.2.1; omega
          · have := (htree_edge_rng 2 _ _ ht2).2.2.1; omega
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · have := (hno_tree_in_other _ _ (Or.inl hc)).2; omega
          · have := (hno_tree_in_other _ _ (Or.inr hm)).2; omega
          · obtain ⟨v', hv', hcase⟩ := mem_degLeafAttachEdges_iff.mp hl
            rcases hcase with ⟨h1, h2⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · obtain ⟨hj0, hr⟩ := htree_eq_j j 0 w (2 ^ d - 1 + v') (by omega) (by omega)
              have hj : j = 0 := Fin.ext hj0
              subst hj
              have hheap : binHeapIdx w = binHeapIdx (binLeaf u) := by
                rw [binHeapIdx_binLeaf]; omega
              exact ⟨rfl, binHeapIdx_injective hheap⟩
            · omega
            · omega
            · omega
            · omega
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
      · rintro ⟨rfl, rfl⟩
        refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl (mem_degLeafAttachEdges_iff.mpr
          ⟨u.1, u.2, Or.inl ⟨rfl, ?_⟩⟩))))⟩
        rw [binHeapIdx_binLeaf]; simp only [Fin.val_zero, zero_mul, Nat.add_zero]; omega
    | copy2 u =>
      simp only [degGadgetGraph_adj_tree_copy2, degGadgetIdx_tree, degGadgetIdx_copy2, hmem_edge]
      constructor
      · rintro ⟨_, h | h⟩
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · have := (hno_tree_in_other _ _ (Or.inl hc)).1; omega
          · have := (hno_tree_in_other _ _ (Or.inr hm)).1; omega
          · have := (hleaf_rng _ _ hl).1; omega
          · have := (htree_edge_rng 0 _ _ ht0).2.2.1; omega
          · have := (htree_edge_rng 1 _ _ ht1).2.2.1; omega
          · have := (htree_edge_rng 2 _ _ ht2).2.2.1; omega
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · have := (hno_tree_in_other _ _ (Or.inl hc)).2; omega
          · have := (hno_tree_in_other _ _ (Or.inr hm)).2; omega
          · obtain ⟨v', hv', hcase⟩ := mem_degLeafAttachEdges_iff.mp hl
            rcases hcase with ⟨_, _⟩ | ⟨h1, h2⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · omega
            · obtain ⟨hj1, hr⟩ := htree_eq_j j 1 w (2 ^ d - 1 + v') (by omega) (by omega)
              have hj : j = 1 := Fin.ext hj1
              subst hj
              have hheap : binHeapIdx w = binHeapIdx (binLeaf u) := by
                rw [binHeapIdx_binLeaf]; omega
              exact ⟨rfl, binHeapIdx_injective hheap⟩
            · omega
            · omega
            · omega
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
      · rintro ⟨rfl, rfl⟩
        refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl (mem_degLeafAttachEdges_iff.mpr
          ⟨u.1, u.2, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩))))⟩
        rw [binHeapIdx_binLeaf]; simp only [Fin.val_one, one_mul]; omega
    | mid j' u =>
      simp only [degGadgetGraph_adj_tree_mid, degGadgetIdx_tree, degGadgetIdx_mid, hmem_edge]
      have hmul : 2 * 2 ^ d ≤ (2 + j'.1) * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
      have hmul_hi : (2 + j'.1) * 2 ^ d ≤ 4 * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
      constructor
      · rintro ⟨_, h | h⟩
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · have := (hno_tree_in_other _ _ (Or.inl hc)).1; omega
          · have := (hno_tree_in_other _ _ (Or.inr hm)).1; omega
          · have := (hleaf_rng _ _ hl).1; omega
          · have := (htree_edge_rng 0 _ _ ht0).2.2.1; omega
          · have := (htree_edge_rng 1 _ _ ht1).2.2.1; omega
          · have := (htree_edge_rng 2 _ _ ht2).2.2.1; omega
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · have := (hno_tree_in_other _ _ (Or.inl hc)).2; omega
          · have := (hno_tree_in_other _ _ (Or.inr hm)).2; omega
          · obtain ⟨v', hv', hcase⟩ := mem_degLeafAttachEdges_iff.mp hl
            rcases hcase with ⟨_, _⟩ | ⟨_, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · omega
            · omega
            · obtain ⟨hj'0, hu_eq⟩ := hmid_eq_j j' 0 u.1 v' u.2 hv' (by omega)
              obtain ⟨hj0, hr⟩ := htree_eq_j j 0 w (2 ^ d - 1 + v') (by omega) (by omega)
              have hheap : binHeapIdx w = binHeapIdx (binLeaf u) := by
                rw [binHeapIdx_binLeaf]; omega
              exact ⟨Fin.ext (by omega), binHeapIdx_injective hheap⟩
            · obtain ⟨hj'1, hu_eq⟩ := hmid_eq_j j' 1 u.1 v' u.2 hv' (by omega)
              obtain ⟨hj1, hr⟩ := htree_eq_j j 1 w (2 ^ d - 1 + v') (by omega) (by omega)
              have hheap : binHeapIdx w = binHeapIdx (binLeaf u) := by
                rw [binHeapIdx_binLeaf]; omega
              exact ⟨Fin.ext (by omega), binHeapIdx_injective hheap⟩
            · obtain ⟨hj'2, hu_eq⟩ := hmid_eq_j j' 2 u.1 v' u.2 hv' (by omega)
              obtain ⟨hj2, hr⟩ := htree_eq_j j 2 w (2 ^ d - 1 + v') (by omega) (by omega)
              have hheap : binHeapIdx w = binHeapIdx (binLeaf u) := by
                rw [binHeapIdx_binLeaf]; omega
              exact ⟨Fin.ext (by omega), binHeapIdx_injective hheap⟩
          · have := (htree_edge_rng 0 _ _ ht0).1; omega
          · have := (htree_edge_rng 1 _ _ ht1).1; omega
          · have := (htree_edge_rng 2 _ _ ht2).1; omega
      · rintro ⟨rfl, rfl⟩
        refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl (mem_degLeafAttachEdges_iff.mpr
          ⟨u.1, u.2, ?_⟩))))⟩
        rw [binHeapIdx_binLeaf]
        fin_cases j' <;> dsimp only
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    | tree j' w' =>
      simp only [degGadgetGraph_adj_tree_tree, degGadgetIdx_tree, hmem_edge, binHeapIdx_adj_iff]
      have htb' := htree_bounds j' w'
      have hw'_lt := binHeapIdx_lt w'; rw [Nat.pow_succ] at hw'_lt
      have extract_te : ∀ (t : ℕ) (a b : ℕ) (ja jb : Fin 3) (wa wb : BinNode d),
          a = 5 * 2 ^ d + ja.1 * (2 * 2 ^ d - 1) + (binHeapIdx wa - 1) →
          b = 5 * 2 ^ d + jb.1 * (2 * 2 ^ d - 1) + (binHeapIdx wb - 1) →
          (a, b) ∈ degTreeEdges t (2 ^ d) →
          ja = jb ∧
            (binHeapIdx wb = 2 * binHeapIdx wa ∨ binHeapIdx wb = 2 * binHeapIdx wa + 1) := by
        intro t a b ja jb wa wb ha hb hte
        have hwa := binHeapIdx_lt wa; rw [Nat.pow_succ] at hwa
        have hwb := binHeapIdx_lt wb; rw [Nat.pow_succ] at hwb
        obtain ⟨i, hi, ha', hb'⟩ := mem_degTreeEdges_iff.mp hte
        obtain ⟨hja, hra⟩ := htree_eq_j ja t wa i (by omega) (ha.symm.trans ha')
        have hjb_and : jb.1 = t ∧ (binHeapIdx wb - 1 = 2 * i + 1 ∨
            binHeapIdx wb - 1 = 2 * i + 2) := by
          rcases hb' with hb' | hb'
          · obtain ⟨hjb, hrb⟩ := htree_eq_j jb t wb (2 * i + 1) (by omega) (hb.symm.trans hb')
            exact ⟨hjb, Or.inl hrb⟩
          · obtain ⟨hjb, hrb⟩ := htree_eq_j jb t wb (2 * i + 2) (by omega) (hb.symm.trans hb')
            exact ⟨hjb, Or.inr hrb⟩
        refine ⟨Fin.ext (hja.trans hjb_and.1.symm), ?_⟩
        rcases hjb_and.2 with hrb | hrb <;> omega
      constructor
      · rintro ⟨_, h | h⟩
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · have := (hno_tree_in_other _ _ (Or.inl hc)).1; omega
          · have := (hno_tree_in_other _ _ (Or.inr hm)).1; omega
          · have := (hleaf_rng _ _ hl).1; omega
          · obtain ⟨rfl, hch⟩ := extract_te 0 _ _ j j' w w' rfl rfl ht0
            exact ⟨rfl, hch.elim Or.inl (Or.inr ∘ Or.inl)⟩
          · obtain ⟨rfl, hch⟩ := extract_te 1 _ _ j j' w w' rfl rfl ht1
            exact ⟨rfl, hch.elim Or.inl (Or.inr ∘ Or.inl)⟩
          · obtain ⟨rfl, hch⟩ := extract_te 2 _ _ j j' w w' rfl rfl ht2
            exact ⟨rfl, hch.elim Or.inl (Or.inr ∘ Or.inl)⟩
        · rcases h with hc | hm | hl | ht0 | ht1 | ht2
          · have := (hno_tree_in_other _ _ (Or.inl hc)).1; omega
          · have := (hno_tree_in_other _ _ (Or.inr hm)).1; omega
          · have := (hleaf_rng _ _ hl).1; omega
          · obtain ⟨rfl, hch⟩ := extract_te 0 _ _ j' j w' w rfl rfl ht0
            exact ⟨rfl, Or.inr (Or.inr hch)⟩
          · obtain ⟨rfl, hch⟩ := extract_te 1 _ _ j' j w' w rfl rfl ht1
            exact ⟨rfl, Or.inr (Or.inr hch)⟩
          · obtain ⟨rfl, hch⟩ := extract_te 2 _ _ j' j w' w rfl rfl ht2
            exact ⟨rfl, Or.inr (Or.inr hch)⟩
      · rintro ⟨rfl, hch⟩
        have hne : 5 * 2 ^ d + j.1 * (2 * 2 ^ d - 1) + (binHeapIdx w - 1) ≠
            5 * 2 ^ d + j.1 * (2 * 2 ^ d - 1) + (binHeapIdx w' - 1) := by
          rcases hch with h | h | h | h <;> omega
        refine ⟨hne, ?_⟩
        have mk_te : ∀ {wa wb : BinNode d},
            binHeapIdx wb = 2 * binHeapIdx wa ∨ binHeapIdx wb = 2 * binHeapIdx wa + 1 →
            (5 * 2 ^ d + j.1 * (2 * 2 ^ d - 1) + (binHeapIdx wa - 1),
             5 * 2 ^ d + j.1 * (2 * 2 ^ d - 1) + (binHeapIdx wb - 1)) ∈
              degTreeEdges j.1 (2 ^ d) := by
          intro wa wb hc
          have hwa := binHeapIdx_lt wa; rw [Nat.pow_succ] at hwa
          have hwb := binHeapIdx_lt wb; rw [Nat.pow_succ] at hwb
          refine mem_degTreeEdges_iff.mpr
            ⟨binHeapIdx wa - 1, by rcases hc with h | h <;> omega, rfl, ?_⟩
          rcases hc with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        rcases hch with h | h | h | h
        · have hmem := mk_te (Or.inl h)
          fin_cases j
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hmem))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmem)))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hmem)))))
        · have hmem := mk_te (Or.inr h)
          fin_cases j
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hmem))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmem)))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hmem)))))
        · have hmem := mk_te (Or.inl h)
          fin_cases j
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmem))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmem)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hmem)))))
        · have hmem := mk_te (Or.inr h)
          fin_cases j
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmem))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmem)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hmem)))))

private theorem colorOf_range {n : ℕ} (ws : List ℕ) (es : List (ℕ × ℕ)) {i : ℕ} (hi : i < n) :
    colorOf ⟨List.range n, es⟩ ws i = ws.getD i 0 := by
  unfold colorOf
  have hmem : i ∈ List.range n := List.mem_range.mpr hi
  have hidx : (List.range n).idxOf i = i := by
    have h1 := List.idxOf_lt_length_iff.mpr hmem
    have h2 : (List.range n)[(List.range n).idxOf i]'h1 = i := List.getElem_idxOf h1
    rw [List.getElem_range] at h2
    exact h2
  simp [hidx, List.getD_eq_getElem?_getD]

private theorem buildDegGadget_weights_match (G : Graph) (k d : ℕ)
    (hn : G.distinctVertices.length ≤ 2 ^ d) (x : DegGadgetVertex d) :
    (buildDegGadget G k d (2 ^ d)).weightFn (buildDegGadgetIso G k d hn x) =
      degGadgetWeight d k x := by
  set N := 2 ^ d
  have hN : 1 ≤ N := Nat.one_le_two_pow
  set β := 3 * N + k + 3
  set tw := degTreeWeights d N β
  have htw := degTreeWeights_spec (d + 1) d β le_rfl
  dsimp only at htw
  have htw_len : tw.length = 2 * N - 1 := degTreeWeights_length d β
  rw [WeightedGraphInstance.weightFn_apply]
  change colorOf (buildDegGadget G k d N).graph
      (buildDegGadget G k d N).weights (degGadgetIdx x) = _
  have hgr : (buildDegGadget G k d N).graph =
      ⟨List.range (11 * N - 3), (buildDegGadget G k d N).graph.edges⟩ := by
    rw [← buildDegGadget_vertices G k d N]
  rw [hgr, colorOf_range _ _ (degGadgetIdx_lt x), buildDegGadget_weights]
  dsimp only
  cases x with
  | copy1 v =>
    rw [degGadgetIdx_copy1, degGadgetWeight_copy1]
    have h1 : v.1 < (List.replicate (2 * N) 2).length := by rw [List.length_replicate]; omega
    rw [List.getD_eq_getElem?_getD, List.append_assoc, List.append_assoc, List.append_assoc,
      List.getElem?_append_left h1, List.getElem?_eq_getElem h1, Option.getD_some,
      List.getElem_replicate]
  | copy2 v =>
    rw [degGadgetIdx_copy2, degGadgetWeight_copy2]
    have h1 : N + v.1 < (List.replicate (2 * N) 2).length := by rw [List.length_replicate]; omega
    rw [List.getD_eq_getElem?_getD, List.append_assoc, List.append_assoc, List.append_assoc,
      List.getElem?_append_left h1, List.getElem?_eq_getElem h1, Option.getD_some,
      List.getElem_replicate]
  | mid j v =>
    rw [degGadgetIdx_mid, degGadgetWeight_mid]
    have hmul_lo : 2 * N ≤ (2 + j.1) * N := Nat.mul_le_mul_right N (by omega)
    have hmul_hi : (2 + j.1) * N ≤ 4 * N := Nat.mul_le_mul_right N (by omega)
    have hge : (List.replicate (2 * N) 2).length ≤ (2 + j.1) * N + v.1 := by
      rw [List.length_replicate]; omega
    have hlt : (2 + j.1) * N + v.1 - (List.replicate (2 * N) 2).length <
        (List.replicate (3 * N) 1).length := by
      rw [List.length_replicate, List.length_replicate]; omega
    rw [List.getD_eq_getElem?_getD, List.append_assoc, List.append_assoc, List.append_assoc,
      List.getElem?_append_right hge, List.getElem?_append_left hlt,
      List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_replicate]
  | tree j u =>
    rw [degGadgetIdx_tree, degGadgetWeight_tree, binWeight_apply, degBeta_eq]
    have hu := binHeapIdx_bounds u
    have hult := binHeapIdx_lt u; rw [Nat.pow_succ] at hult
    have htw_u : tw.getD (binHeapIdx u - 1) 0 = β + 3 * binDepth u :=
      htw.2 (binHeapIdx u - 1) (binDepth u) (by omega) (by omega)
        (Nat.lt_succ_of_le (binDepth_le u))
    have hge1 : (List.replicate (2 * N) 2).length ≤
        5 * N + j.1 * (2 * N - 1) + (binHeapIdx u - 1) := by rw [List.length_replicate]; omega
    have hge2 : (List.replicate (3 * N) 1).length ≤
        5 * N + j.1 * (2 * N - 1) + (binHeapIdx u - 1) - (List.replicate (2 * N) 2).length := by
      rw [List.length_replicate, List.length_replicate]; omega
    rw [List.getD_eq_getElem?_getD, List.append_assoc, List.append_assoc, List.append_assoc,
      List.getElem?_append_right hge1, List.getElem?_append_right hge2]
    simp only [List.length_replicate]
    have hidx : 5 * N + j.1 * (2 * N - 1) + (binHeapIdx u - 1) - 2 * N - 3 * N =
        j.1 * (2 * N - 1) + (binHeapIdx u - 1) := by omega
    rw [hidx]
    fin_cases j
    · simp only [zero_mul, Nat.zero_add]
      have hlt : binHeapIdx u - 1 < tw.length := by omega
      rw [List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
      exact htw_u
    · simp only [one_mul]
      have hge3 : tw.length ≤ (2 * N - 1) + (binHeapIdx u - 1) := by omega
      have hlt : (2 * N - 1) + (binHeapIdx u - 1) - tw.length < tw.length := by omega
      rw [List.getElem?_append_right hge3, List.getElem?_append_left hlt,
        ← List.getD_eq_getElem?_getD]
      have he : (2 * N - 1) + (binHeapIdx u - 1) - tw.length = binHeapIdx u - 1 := by omega
      rw [he]; exact htw_u
    · have hge3 : tw.length ≤ 2 * (2 * N - 1) + (binHeapIdx u - 1) := by omega
      have hge4 : tw.length ≤ 2 * (2 * N - 1) + (binHeapIdx u - 1) - tw.length := by omega
      rw [List.getElem?_append_right hge3, List.getElem?_append_right hge4,
        ← List.getD_eq_getElem?_getD]
      have he : 2 * (2 * N - 1) + (binHeapIdx u - 1) - tw.length - tw.length =
          binHeapIdx u - 1 := by omega
      rw [he]; exact htw_u

private theorem buildDegGadget_k_eq (G : Graph) (k d : ℕ) :
    (buildDegGadget G k d (2 ^ d)).k = degTarget d k := by
  rw [buildDegGadget_k, degTarget_eq, degAlpha_eq, alphaSum_eq, degBeta_eq]
  have hsum : ∀ m (f : ℕ → ℕ), ((List.range m).map f).sum = ∑ l ∈ Finset.range m, f l := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, Finset.sum_range_succ, ih]
  rw [hsum]

private theorem degYesInst_spec (c : ℕ) :
    degYesInst ∈ WeightedTreedepthMaxDegPolyBounded 10 c := by
  rw [mem_WeightedTreedepthMaxDegPolyBounded_iff, mem_WeightedTreedepthPolyBounded_iff,
    mem_WeightedTreedepth_iff]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [WeightedGraphInstance.hasPositiveWeights_iff]
    intro v hv
    simp only [degYesInst_vertices, List.mem_singleton] at hv; subst hv
    rw [degYesInst_colorOf_zero]; decide
  · refine (weightedTreedepth_le_sum _ _).trans ?_
    have hcard : Fintype.card {v : ℕ // v ∈ degYesInst.graph.vertices} = 1 := by
      rw [Graph.card_vertexSubtype]; decide
    have hwt : ∀ v : {v : ℕ // v ∈ degYesInst.graph.vertices}, degYesInst.weightFn v = 1 := by
      intro ⟨v, hv⟩; simp only [degYesInst_vertices, List.mem_singleton] at hv; subst hv
      rw [WeightedGraphInstance.weightFn_apply]; dsimp only; exact degYesInst_colorOf_zero
    have hsum : ∑ v : {v : ℕ // v ∈ degYesInst.graph.vertices}, degYesInst.weightFn v = 1 := by
      simp only [hwt, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard]
    rw [hsum]; exact le_rfl
  · intro v hv
    simp only [degYesInst_vertices, List.mem_singleton] at hv; subst hv
    have h1 : degYesInst.graph.vertices.toFinset.card = 1 := by decide
    rw [h1, one_pow, degYesInst_colorOf_zero]
  · refine degYesInst.graph.induced.maxDegree_le_of_forall_degree_le 10 fun u => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hcard : Fintype.card {v : ℕ // v ∈ degYesInst.graph.vertices} = 1 := by
      rw [Graph.card_vertexSubtype]; decide
    exact (Finset.card_le_univ _).trans (by omega)

private theorem degYesInst_mem : degYesInst ∈ WeightedTreedepth :=
  ((mem_WeightedTreedepthPolyBounded_iff.mp
    (mem_WeightedTreedepthMaxDegPolyBounded_iff.mp (degYesInst_spec 1)).1)).1

private theorem degYesInst_maxDegree_le_ten : degYesInst.graph.induced.maxDegree ≤ 10 :=
  (mem_WeightedTreedepthMaxDegPolyBounded_iff.mp (degYesInst_spec 1)).2

private theorem degYesInst_weights_poly (c : ℕ) :
    ∀ v ∈ degYesInst.graph.vertices,
      colorOf degYesInst.graph degYesInst.weights v ≤
        degYesInst.graph.vertices.toFinset.card ^ c :=
  (mem_WeightedTreedepthPolyBounded_iff.mp
    (mem_WeightedTreedepthMaxDegPolyBounded_iff.mp (degYesInst_spec c)).1).2

private theorem degNoInst_not_mem : degNoInst ∉ WeightedTreedepth := by
  intro hmem
  rw [mem_WeightedTreedepth_iff] at hmem
  rcases hmem with ⟨_, hwtd⟩
  obtain ⟨T, hT, hd⟩ := hasWeightedTreedepthLe_iff.mp (weightedTreedepth_le_iff.mp hwtd)
  let v0 : {v : ℕ // v ∈ degNoInst.graph.vertices} := ⟨0, by rw [degNoInst_vertices]; simp⟩
  let v1 : {v : ℕ // v ∈ degNoInst.graph.vertices} := ⟨1, by rw [degNoInst_vertices]; simp⟩
  have hadj : degNoInst.graph.induced.Adj v0 v1 := by
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    exact ⟨by decide, Or.inl (by rw [degNoInst_edges]; simp [v0, v1])⟩
  have hw0 : degNoInst.weightFn v0 = 1 := by
    rw [WeightedGraphInstance.weightFn_apply]; decide
  have hw1 : degNoInst.weightFn v1 = 1 := by
    rw [WeightedGraphInstance.weightFn_apply]; decide
  have hne : v0 ≠ v1 := by decide
  rcases (isTreedepthDecomposition_iff.mp hT) hadj with h | h
  · have hsub : ({v0, v1} : Finset _) ⊆ T.closedAncestors v1 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ForestOrder.mem_closedAncestors.mpr h
      · exact ForestOrder.mem_closedAncestors.mpr (T.le_refl v1)
    have hpw : 2 ≤ pathWeight T degNoInst.weightFn v1 := by
      rw [pathWeight_eq_sum]
      calc 2 = degNoInst.weightFn v0 + degNoInst.weightFn v1 := by rw [hw0, hw1]
        _ = ∑ z ∈ ({v0, v1} : Finset _), degNoInst.weightFn z := by
            rw [Finset.sum_pair hne]
        _ ≤ ∑ z ∈ T.closedAncestors v1, degNoInst.weightFn z :=
            Finset.sum_le_sum_of_subset hsub
    have := hpw.trans ((pathWeight_le_weightedDepth T _ v1).trans hd)
    rw [degNoInst_k] at this; omega
  · have hsub : ({v1, v0} : Finset _) ⊆ T.closedAncestors v0 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ForestOrder.mem_closedAncestors.mpr h
      · exact ForestOrder.mem_closedAncestors.mpr (T.le_refl v0)
    have hpw : 2 ≤ pathWeight T degNoInst.weightFn v0 := by
      rw [pathWeight_eq_sum]
      calc 2 = degNoInst.weightFn v1 + degNoInst.weightFn v0 := by rw [hw0, hw1]
        _ = ∑ z ∈ ({v1, v0} : Finset _), degNoInst.weightFn z := by
            rw [Finset.sum_pair hne.symm]
        _ ≤ ∑ z ∈ T.closedAncestors v0, degNoInst.weightFn z :=
            Finset.sum_le_sum_of_subset hsub
    have := hpw.trans ((pathWeight_le_weightedDepth T _ v0).trans hd)
    rw [degNoInst_k] at this; omega

private theorem degNoInst_maxDegree_le_ten : degNoInst.graph.induced.maxDegree ≤ 10 := by
  refine degNoInst.graph.induced.maxDegree_le_of_forall_degree_le 10 fun u => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hcard : Fintype.card {v : ℕ // v ∈ degNoInst.graph.vertices} = 2 := by
    rw [Graph.card_vertexSubtype]; decide
  exact (Finset.card_le_univ _).trans (by omega)

private theorem degNoInst_weights_poly (c : ℕ) :
    ∀ v ∈ degNoInst.graph.vertices,
      colorOf degNoInst.graph degNoInst.weights v ≤
        degNoInst.graph.vertices.toFinset.card ^ c := by
  intro v hv
  have hcard : degNoInst.graph.vertices.toFinset.card = 2 := by decide
  rw [hcard]
  have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  simp only [degNoInst_vertices, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · have h0 : colorOf degNoInst.graph degNoInst.weights 0 = 1 := by decide
    rw [h0]; exact h1
  · have h0 : colorOf degNoInst.graph degNoInst.weights 1 = 1 := by decide
    rw [h0]; exact h1

/-- The output of `vc3ToWtd10 x` always has maximum degree at most 10 (`main.tex:820-821`). -/
theorem vc3ToWtd10_maxDegree_le_ten (x : VertexCoverInstance) :
    (vc3ToWtd10 x).graph.induced.maxDegree ≤ 10 := by
  classical
  suffices h : ∀ y : WeightedGraphInstance, y = vc3ToWtd10 x → y.graph.induced.maxDegree ≤ 10 from
    h _ rfl
  intro y hy
  by_cases hdeg : maxDegreeLeBool 3 x.graph = true
  · by_cases hk0 : x.k = 0
    · rw [vc3ToWtd10_of_k_zero hdeg hk0] at hy
      split_ifs at hy <;> subst hy
      · exact degYesInst_maxDegree_le_ten
      · exact degNoInst_maxDegree_le_ten
    · by_cases hk1 : x.k = 1
      · rw [vc3ToWtd10_of_k_one hdeg hk1] at hy
        split_ifs at hy <;> subst hy
        · exact degYesInst_maxDegree_le_ten
        · exact degNoInst_maxDegree_le_ten
      · by_cases hbig : x.graph.distinctVertices.length ≤ x.k + 1
        · rw [vc3ToWtd10_of_small_n hdeg (by omega) hbig] at hy
          split_ifs at hy <;> subst hy
          · exact degYesInst_maxDegree_le_ten
          · exact degNoInst_maxDegree_le_ten
        · rw [vc3ToWtd10_of_general hdeg (by omega) hbig] at hy
          dsimp only at hy
          have hn1 : 1 ≤ x.graph.distinctVertices.length := by omega
          obtain ⟨hpow, hle, _, _⟩ := nextPow2_spec hn1
          set d := (nextPow2 x.graph.distinctVertices.length).1
          rw [hpow] at hy
          subst hy
          let hiso := buildDegGadgetIso x.graph x.k d (hpow ▸ hle)
          have hpad_deg : (paddedGraph x.graph d).maxDegree ≤ 3 :=
            (paddedGraph_maxDegree_le x.graph d).trans
              ((maxDegreeLeBool_eq_true_iff 3 x.graph).mp hdeg)
          have hdeg_g := degGadgetGraph_maxDegree_le_ten (paddedGraph x.graph d) hpad_deg
          refine SimpleGraph.maxDegree_le_of_forall_degree_le
            (buildDegGadget x.graph x.k d (2 ^ d)).graph.induced 10 fun u => ?_
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hbij :
              ((buildDegGadget x.graph x.k d (2 ^ d)).graph.induced.neighborFinset u).card =
              ((degGadgetGraph (paddedGraph x.graph d)).neighborFinset (hiso.symm u)).card := by
            refine Finset.card_bij (fun v _ => hiso.symm v) ?_ ?_ ?_
            · intro v hv
              rw [SimpleGraph.mem_neighborFinset] at hv ⊢
              exact hiso.symm.map_rel_iff.mpr hv
            · intro _ _ _ _ h; exact hiso.symm.injective h
            · intro v hv
              rw [SimpleGraph.mem_neighborFinset] at hv
              refine ⟨hiso v, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_,
                hiso.symm_apply_apply v⟩
              have := hiso.map_rel_iff.mpr hv
              simpa using this
          rw [hbij, SimpleGraph.card_neighborFinset_eq_degree]
          exact ((degGadgetGraph (paddedGraph x.graph d)).degree_le_maxDegree _).trans hdeg_g
  · rw [vc3ToWtd10_of_not_deg3 (Bool.eq_false_iff.mpr hdeg)] at hy
    subst hy
    exact degNoInst_maxDegree_le_ten

/-- Every output of `vc3ToWtd10 x` has vertex weights bounded by `|V(G')|^c` for every `c ≥ 1`. -/
theorem vc3ToWtd10_weights_polyBounded {c : ℕ} (hc : 1 ≤ c) (x : VertexCoverInstance) :
    ∀ v ∈ (vc3ToWtd10 x).graph.vertices,
      colorOf (vc3ToWtd10 x).graph (vc3ToWtd10 x).weights v ≤
        (vc3ToWtd10 x).graph.vertices.toFinset.card ^ c := by
  classical
  by_cases hdeg : maxDegreeLeBool 3 x.graph = true
  · by_cases hk0 : x.k = 0
    · rw [vc3ToWtd10_of_k_zero hdeg hk0]
      split_ifs
      · exact degYesInst_weights_poly c
      · exact degNoInst_weights_poly c
    · by_cases hk1 : x.k = 1
      · rw [vc3ToWtd10_of_k_one hdeg hk1]
        split_ifs
        · exact degYesInst_weights_poly c
        · exact degNoInst_weights_poly c
      · by_cases hbig : x.graph.distinctVertices.length ≤ x.k + 1
        · rw [vc3ToWtd10_of_small_n hdeg (by omega) hbig]
          split_ifs
          · exact degYesInst_weights_poly c
          · exact degNoInst_weights_poly c
        · rw [vc3ToWtd10_of_general hdeg (by omega) hbig]
          dsimp only
          have hk2 : 2 ≤ x.k := by omega
          have hn4 : 4 ≤ x.graph.distinctVertices.length := by omega
          have hn1 : 1 ≤ x.graph.distinctVertices.length := by omega
          obtain ⟨hpow, hle, _, _⟩ := nextPow2_spec hn1
          set d := (nextPow2 x.graph.distinctVertices.length).1
          rw [hpow]
          have hN4 : 4 ≤ 2 ^ d := by omega
          let hiso := buildDegGadgetIso x.graph x.k d (hpow ▸ hle)
          intro v hv
          have hcard : (buildDegGadget x.graph x.k d (2 ^ d)).graph.vertices.toFinset.card =
              11 * 2 ^ d - 3 := by
            rw [buildDegGadget_vertices, List.toFinset_range, Finset.card_range]
          rw [hcard]
          let y := hiso.symm ⟨v, hv⟩
          have hwt : colorOf (buildDegGadget x.graph x.k d (2 ^ d)).graph
              (buildDegGadget x.graph x.k d (2 ^ d)).weights v = degGadgetWeight d x.k y := by
            have := buildDegGadget_weights_match x.graph x.k d (hpow ▸ hle) y
            rw [WeightedGraphInstance.weightFn_apply] at this
            change colorOf _ _ (hiso (hiso.symm ⟨v, hv⟩)).1 = _ at this
            rw [hiso.apply_symm_apply] at this
            exact this
          rw [hwt]
          have hd_lt : d < 2 ^ d := Nat.lt_two_pow_self
          have hle1 : degGadgetWeight d x.k y ≤ 11 * 2 ^ d - 3 := by
            cases y with
            | copy1 _ => rw [degGadgetWeight_copy1]; omega
            | copy2 _ => rw [degGadgetWeight_copy2]; omega
            | mid _ _ => rw [degGadgetWeight_mid]; omega
            | tree _ u =>
              have hdu := binDepth_le u
              rw [degGadgetWeight_tree, binWeight_apply, degBeta_eq]
              omega
          have hpow_mono : 11 * 2 ^ d - 3 ≤ (11 * 2 ^ d - 3) ^ c :=
            le_self_pow₀ (by omega) (by omega)
          exact hle1.trans hpow_mono
  · rw [vc3ToWtd10_of_not_deg3 (Bool.eq_false_iff.mpr hdeg)]
    exact degNoInst_weights_poly c

/-- Correctness of `vc3ToWtd10`: `vc3ToWtd10 x ∈ WeightedTreedepthMaxDeg 10` if and only if
`x ∈ VertexCoverMaxDeg 3`. -/
theorem vc3ToWtd10_mem_iff (x : VertexCoverInstance) :
    vc3ToWtd10 x ∈ WeightedTreedepthMaxDeg 10 ↔ x ∈ VertexCoverMaxDeg 3 := by
  classical
  rw [mem_WeightedTreedepthMaxDeg_iff, and_iff_left (vc3ToWtd10_maxDegree_le_ten x),
    mem_VertexCoverMaxDeg_iff]
  by_cases hdeg : maxDegreeLeBool 3 x.graph = true
  · have hdeg3 : x.graph.induced.maxDegree ≤ 3 :=
      (maxDegreeLeBool_eq_true_iff 3 x.graph).mp hdeg
    rw [and_iff_left hdeg3]
    by_cases hk0 : x.k = 0
    · rw [vc3ToWtd10_of_k_zero hdeg hk0]
      have h0_iff : hasZeroVCBool x.graph = true ↔ x ∈ VertexCover := by
        rw [mem_VertexCover_iff, hk0, hasZeroVCBool_eq_true_iff]
        constructor
        · intro hno
          exact ⟨∅, fun _ h => False.elim (Finset.notMem_empty _ h),
            fun u hu v hv hadj => False.elim (hno u hu v hv hadj), Finset.card_empty⟩
        · rintro ⟨S, _, hcov, hcard⟩ u hu v hv hadj
          have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
          subst hS0; rcases hcov u hu v hv hadj with h | h <;> exact Finset.notMem_empty _ h
      by_cases h0 : hasZeroVCBool x.graph = true
      · simp only [h0, ↓reduceIte]
        exact ⟨fun _ => h0_iff.mp h0, fun _ => degYesInst_mem⟩
      · simp only [h0]
        exact ⟨fun h => False.elim (degNoInst_not_mem h),
          fun h => False.elim (h0 (h0_iff.mpr h))⟩
    · by_cases hk1 : x.k = 1
      · rw [vc3ToWtd10_of_k_one hdeg hk1]
        have h1_iff : hasOneVCBool x.graph = true ↔ x ∈ VertexCover := by
          rw [mem_VertexCover_iff, hk1, hasOneVCBool_eq_true_iff]
          constructor
          · rintro ⟨c, hc, hcov⟩
            refine ⟨{c}, fun v hv => by rw [Finset.mem_singleton.mp hv]; exact hc,
              fun u hu v hv hadj => ?_, Finset.card_singleton c⟩
            rcases hcov u hu v hv with (hno | rfl) | rfl
            · exact False.elim (hno hadj)
            · exact Or.inl (Finset.mem_singleton_self _)
            · exact Or.inr (Finset.mem_singleton_self _)
          · rintro ⟨S, hSV, hcov, hcard⟩
            obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard
            refine ⟨c, hSV c (Finset.mem_singleton_self c), fun u hu v hv => ?_⟩
            by_cases hadj : x.graph.toSimpleGraph.Adj u v
            · rcases hcov u hu v hv hadj with h1 | h2
              · exact Or.inl (Or.inr (Finset.mem_singleton.mp h1))
              · exact Or.inr (Finset.mem_singleton.mp h2)
            · exact Or.inl (Or.inl hadj)
        by_cases h1 : hasOneVCBool x.graph = true
        · simp only [h1, ↓reduceIte]
          exact ⟨fun _ => h1_iff.mp h1, fun _ => degYesInst_mem⟩
        · simp only [h1]
          exact ⟨fun h => False.elim (degNoInst_not_mem h),
            fun h => False.elim (h1 (h1_iff.mpr h))⟩
      · have hk2 : 2 ≤ x.k := by omega
        by_cases hbig : x.graph.distinctVertices.length ≤ x.k + 1
        · rw [vc3ToWtd10_of_small_n hdeg hk2 hbig]
          have hle_iff : x.k ≤ x.graph.distinctVertices.length ↔ x ∈ VertexCover := by
            rw [mem_VertexCover_iff]
            have hVcard : x.graph.distinctVertices.toFinset.card =
                x.graph.distinctVertices.length :=
              List.toFinset_card_of_nodup x.graph.nodup_distinctVertices
            constructor
            · intro hle
              obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (hVcard.symm ▸ hle)
              refine ⟨S, fun v hv => x.graph.mem_distinctVertices.mp
                  (List.mem_toFinset.mp (hSsub hv)), fun u hu v hv hadj => ?_, hScard⟩
              by_contra hneither
              push Not at hneither
              have hu_diff : u ∈ x.graph.distinctVertices.toFinset \ S :=
                Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (x.graph.mem_distinctVertices.mpr hu),
                  hneither.1⟩
              have hv_diff : v ∈ x.graph.distinctVertices.toFinset \ S :=
                Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (x.graph.mem_distinctVertices.mpr hv),
                  hneither.2⟩
              have hne : u ≠ v := x.graph.toSimpleGraph.ne_of_adj hadj
              have h2 : 2 ≤ (x.graph.distinctVertices.toFinset \ S).card := by
                have hpair : ({u, v} : Finset ℕ) ⊆ x.graph.distinctVertices.toFinset \ S := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                exact (Finset.card_pair hne ▸ Finset.card_le_card hpair)
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hVcard, hScard] at h2
              omega
            · rintro ⟨S, hSV, _, hScard⟩
              have hsub : S ⊆ x.graph.distinctVertices.toFinset := fun v hv =>
                List.mem_toFinset.mpr (x.graph.mem_distinctVertices.mpr (hSV v hv))
              have := Finset.card_le_card hsub
              rw [hVcard, hScard] at this; exact this
          by_cases hkn : x.k ≤ x.graph.distinctVertices.length
          · simp only [hkn, ↓reduceIte]
            exact ⟨fun _ => hle_iff.mp hkn, fun _ => degYesInst_mem⟩
          · simp only [hkn, ↓reduceIte]
            exact ⟨fun h => False.elim (degNoInst_not_mem h),
              fun h => False.elim (hkn (hle_iff.mpr h))⟩
        · rw [vc3ToWtd10_of_general hdeg hk2 hbig]
          dsimp only
          have hn1 : 1 ≤ x.graph.distinctVertices.length := by omega
          obtain ⟨hpow, hle, _, _⟩ := nextPow2_spec hn1
          set d := (nextPow2 x.graph.distinctVertices.length).1
          rw [hpow]
          let hiso := buildDegGadgetIso x.graph x.k d (hpow ▸ hle)
          have hwt_eq : weightedTreedepth (degGadgetGraph (paddedGraph x.graph d))
              (degGadgetWeight d x.k) =
              weightedTreedepth (buildDegGadget x.graph x.k d (2 ^ d)).graph.induced
                (buildDegGadget x.graph x.k d (2 ^ d)).weightFn :=
            weightedTreedepth_iso_eq hiso (buildDegGadget_weights_match x.graph x.k d (hpow ▸ hle))
          have hpos : (buildDegGadget x.graph x.k d (2 ^ d)).HasPositiveWeights := by
            rw [WeightedGraphInstance.hasPositiveWeights_iff]
            intro v hv
            let y := hiso.symm ⟨v, hv⟩
            have h1 := buildDegGadget_weights_match x.graph x.k d (hpow ▸ hle) y
            rw [WeightedGraphInstance.weightFn_apply] at h1
            change colorOf _ _ (hiso (hiso.symm ⟨v, hv⟩)).1 = _ at h1
            rw [hiso.apply_symm_apply] at h1
            rw [h1]; exact degGadgetWeight_pos d x.k y
          rw [mem_WeightedTreedepth_iff, and_iff_right hpos, ← hwt_eq,
            buildDegGadget_k_eq, degGadget_wtd_le_iff (by omega),
            paddedGraph_vc_iff x.graph d x.k (hpow ▸ hle) (by omega)]
  · rw [vc3ToWtd10_of_not_deg3 (Bool.eq_false_iff.mpr hdeg)]
    constructor
    · intro h; exact False.elim (degNoInst_not_mem h)
    · rintro ⟨_, hle⟩
      exact False.elim (hdeg ((maxDegreeLeBool_eq_true_iff 3 x.graph).mpr hle))

/-- Correctness with polynomial weight bound `c ≥ 1`. -/
theorem vc3ToWtd10_mem_polyBounded_iff {c : ℕ} (hc : 1 ≤ c) (x : VertexCoverInstance) :
    vc3ToWtd10 x ∈ WeightedTreedepthMaxDegPolyBounded 10 c ↔ x ∈ VertexCoverMaxDeg 3 := by
  rw [mem_WeightedTreedepthMaxDegPolyBounded_iff, mem_WeightedTreedepthPolyBounded_iff,
    ← vc3ToWtd10_mem_iff, mem_WeightedTreedepthMaxDeg_iff]
  exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ => ⟨⟨h1, vc3ToWtd10_weights_polyBounded hc x⟩, h2⟩⟩

end Papers.arxiv_2510_18584
