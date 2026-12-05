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

public import Papers.arxiv_2511_16812.ForestPlusUpperLCost

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Subtree Cost Split at Right Parent `B < P` (`ForestPlusMergeLCost`)

Proves the exact cost decomposition `subtreeCostPlus_eq_lower_add_upperLeft` expressing the
vertical-link cost of `subtreeVerts rf B` as the sum of `lowerCostPlus`, `upperLeftCostPlus`,
and the seam ADL cost (when `0 < k` and `upperLeftVerts rf B k` is nonempty).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2511_16812

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-- Exact cost decomposition of `subtreeCostPlus rf B σ` into `lowerCostPlus` and
`upperLeftCostPlus` at parent block `qStar = rightIdx B P` placed at position `k`. -/
lemma subtreeCostPlus_eq_lower_add_upperLeft [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) {B P : Fin n} (hpar : rf.parent B = some P) (hBP : B < P)
    (k : Fin ((G.leftNeighbors B).length + 1))
    (σ : G.ChartStacking)
    (s₁ : BarStacking k.val
      (G.rightIdx B P hBP (G.dependentGraph_le (hF_dep (rf.adj_of_parent hpar).symm))).val)
    (s₂ : BarStacking
      ((G.leftNeighbors B).length - k.val)
      ((G.rightNeighbors B).length -
        (G.rightIdx B P hBP (G.dependentGraph_le (hF_dep (rf.adj_of_parent hpar).symm))).val - 1))
    (hσB : σ B = BarStacking.glueAtRight
      (G.rightIdx B P hBP (G.dependentGraph_le (hF_dep (rf.adj_of_parent hpar).symm)))
      k s₁ s₂) :
    let hadj := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpar).symm)
    let qStar := G.rightIdx B P hBP hadj
    G.subtreeCostPlus rf B σ =
      G.lowerCostPlus hF_dep rf B k.val qStar.val (Nat.le_of_lt_succ k.isLt)
        (Nat.le_of_lt qStar.isLt) σ s₁ +
      G.upperLeftCostPlus hF_dep rf B ((G.leftNeighbors B).length - k.val)
        ((G.rightNeighbors B).length - qStar.val - 1) (Nat.sub_le _ _) (by omega) σ s₂ +
      (@dite _ (0 < k.val ∧ (G.upperLeftVerts rf B k.val).Nonempty)
        (Classical.propDecidable _)
        (fun h =>
          G.seamAdlCost F ((G.upperLeftVerts rf B k.val).max' h.2)
            (G.upperLeftRightPos F rf B ((G.leftNeighbors B).length - k.val) σ)
            (G.lowerLeftPos F rf B k.val qStar.val σ s₁))
        (fun _ => 0)) := by
  intro hadj qStar
  have hqStar_lt : qStar.val < (G.rightNeighbors B).length := qStar.isLt
  have hk_lt : k.val ≤ (G.leftNeighbors B).length := Nat.le_of_lt_succ k.isLt
  have hq_not_child : ∀ j : Fin (G.rightNeighbors B).length,
      qStar.val ≤ j.val → rf.parent (G.rightNeighbors B)[j.val] ≠ some B := by
    intro j hj hcj
    by_cases heq : j.val = qStar.val
    · have hw : (G.rightNeighbors B)[j.val] = P := by simp [heq, qStar]
      rw [hw] at hcj
      have h1 := rf.idx_lt_of_parent hpar
      have h2 := rf.idx_lt_of_parent hcj
      omega
    · have hgt : qStar.val < j.val := by omega
      have hP_lt : P < (G.rightNeighbors B)[j.val] := by
        have hinc := (List.pairwise_iff_getElem.1 (G.pairwise_lt_rightNeighbors B))
          qStar.val j.val qStar.isLt j.isLt hgt
        rwa [G.getElem_rightIdx B P hBP hadj] at hinc
      have hdep_j : G.dependentGraph.Adj B (G.rightNeighbors B)[j.val] :=
        hF_dep (rf.adj_of_parent hcj)
      exact G.parent_is_highest_dep_right hF_nadl hF_dep rf hpar hBP hP_lt hdep_j
  let UL := G.upperLeftVerts rf B k.val
  let LO := G.leftChildVerts rf B k.val ∪ G.rightChildVerts rf B qStar.val
  have hsub_eq : rf.subtreeVerts B = insert B (UL ∪ LO) := by
    ext x
    rw [rf.mem_subtreeVerts_iff_eq_or_child, Finset.mem_insert]
    refine or_congr_right ?_
    simp only [UL, LO, Finset.mem_union, G.mem_upperLeftVerts, G.mem_leftChildVerts,
      G.mem_rightChildVerts]
    constructor
    · rintro ⟨c, hc, hxc⟩
      have hpc : rf.parent c = some B := (rf.mem_children_iff B c).1 hc
      have hadj_c : G.graph.Adj B c := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpc))
      rcases lt_trichotomy c B with hcB | heq | hBc
      · let i := G.leftIdx c B hcB hadj_c.symm
        by_cases hik : i.val < k.val
        · refine Or.inr (Or.inl ⟨i, ⟨hik, ?_⟩, ?_⟩)
          · simpa [i, G.getElem_leftIdx] using hpc
          · simpa [i, G.getElem_leftIdx] using hxc
        · refine Or.inl ⟨i, ⟨by omega, ?_⟩, ?_⟩
          · simpa [i, G.getElem_leftIdx] using hpc
          · simpa [i, G.getElem_leftIdx] using hxc
      · exact (G.graph.ne_of_adj hadj_c heq.symm).elim
      · let j := G.rightIdx B c hBc hadj_c
        have hj_lt : j.val < qStar.val := by
          by_contra hge; push Not at hge
          exact hq_not_child j hge (by simpa [j, G.getElem_rightIdx] using hpc)
        refine Or.inr (Or.inr ⟨j, ⟨hj_lt, ?_⟩, ?_⟩)
        · simpa [j, G.getElem_rightIdx] using hpc
        · simpa [j, G.getElem_rightIdx] using hxc
    · rintro (⟨i, ⟨_, hpi⟩, hxi⟩ | (⟨i, ⟨_, hpi⟩, hxi⟩ |
        ⟨j, ⟨_, hpj⟩, hxj⟩))
      · exact ⟨(G.leftNeighbors B)[i.val], (rf.mem_children_iff B _).2 hpi, hxi⟩
      · exact ⟨(G.leftNeighbors B)[i.val], (rf.mem_children_iff B _).2 hpi, hxi⟩
      · exact ⟨(G.rightNeighbors B)[j.val], (rf.mem_children_iff B _).2 hpj, hxj⟩
  have hUL_lt_LO : ∀ x ∈ UL, ∀ y ∈ LO, x < y := by
    intro x hx y hy
    rw [G.mem_upperLeftVerts] at hx
    obtain ⟨t, ⟨hkt, hpt⟩, hxt⟩ := hx
    have htB := (G.mem_leftNeighbors.1 (List.getElem_mem t.isLt)).1
    rcases Finset.mem_union.1 hy with hyL | hyR
    · rw [G.mem_leftChildVerts] at hyL
      obtain ⟨i, ⟨hik, hpi⟩, hyi⟩ := hyL
      have hlt : (G.leftNeighbors B)[t.val] < (G.leftNeighbors B)[i.val] :=
        (List.pairwise_iff_getElem.1 (G.pairwise_gt_leftNeighbors B)) i.val t.val i.isLt t.isLt
          (by omega)
      exact G.disjoint_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
        ((rf.mem_children_iff B _).2 hpi) hlt hxt hyi
    · rw [G.mem_rightChildVerts] at hyR
      obtain ⟨j, ⟨_, hpj⟩, hyj⟩ := hyR
      exact (G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpt) htB hxt).trans
        (G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpj)
          (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 hyj)
  have hdisj_UL_LO : Disjoint UL LO := by
    rw [Finset.disjoint_left]; intro x hx hy; exact lt_irrefl x (hUL_lt_LO x hx x hy)
  have hB_not_U : B ∉ UL ∪ LO := by
    intro hB
    simp only [UL, LO, Finset.mem_union, G.mem_upperLeftVerts, G.mem_leftChildVerts,
      G.mem_rightChildVerts] at hB
    rcases hB with ⟨i, ⟨_, hpi⟩, hBi⟩ | (⟨i, ⟨_, hpi⟩, hBi⟩ |
      ⟨j, ⟨_, hpj⟩, hBj⟩)
    · exact rf.self_not_mem_child_subtreeVerts ((rf.mem_children_iff B _).2 hpi) hBi
    · exact rf.self_not_mem_child_subtreeVerts ((rf.mem_children_iff B _).2 hpi) hBi
    · exact rf.self_not_mem_child_subtreeVerts ((rf.mem_children_iff B _).2 hpj) hBj
  have hsub_len_L : (G.leftNeighbors B).length - ((G.leftNeighbors B).length - k.val) =
      k.val := by omega
  have hsub_len_R : (G.rightNeighbors B).length - ((G.rightNeighbors B).length - qStar.val - 1) =
      qStar.val + 1 := by omega
  -- Split `depEdgesIn (rf.subtreeVerts B)` into `UL`, `LO`, `UL × LO`, `(UL ∪ LO) → B`,
  -- and `B → LO`.
  -- (Edges from `B` to `UL` cannot exist.)
  let edgesLtoB := G.depDirectedEdges.filter fun e => e.1 ∈ UL ∪ LO ∧ e.2 = B
  let edgesBtoR := G.depDirectedEdges.filter fun e => e.1 = B ∧ e.2 ∈ LO
  let edgesULtoLO := G.depDirectedEdges.filter fun e => e.1 ∈ UL ∧ e.2 ∈ LO
  have hno_B_to_UL : ∀ e ∈ G.depDirectedEdges, e.1 = B → e.2 ∉ UL := fun e he h1 h2 => by
    rw [G.mem_upperLeftVerts] at h2
    obtain ⟨t, ⟨_, hpt⟩, ht2⟩ := h2
    have he2B := G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
      (G.mem_leftNeighbors.1 (List.getElem_mem t.isLt)).1 ht2
    exact lt_asymm he2B (h1 ▸ (G.mem_depDirectedEdges.1 he).1)
  have hedges_part : G.depEdgesIn (rf.subtreeVerts B) =
      G.depEdgesIn (UL ∪ LO) ∪ edgesLtoB ∪ edgesBtoR := by
    ext e
    simp only [G.mem_depEdgesIn, hsub_eq, edgesLtoB, edgesBtoR, Finset.mem_union,
      Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨he, h1 | h1, h2 | h2⟩
      · have hlt := (G.mem_depDirectedEdges.1 he).1
        rw [h1, h2] at hlt; exact (lt_irrefl B hlt).elim
      · rcases h2 with h2U | h2L
        · exact (hno_B_to_UL e he h1 h2U).elim
        · exact Or.inr ⟨he, h1, h2L⟩
      · exact Or.inl (Or.inr ⟨he, h1, h2⟩)
      · exact Or.inl (Or.inl ⟨he, h1, h2⟩)
    · rintro ((⟨he, h1, h2⟩ | ⟨he, h1, h2⟩) | ⟨he, h1, h2L⟩)
      · exact ⟨he, Or.inr h1, Or.inr h2⟩
      · exact ⟨he, Or.inr h1, Or.inl h2⟩
      · exact ⟨he, Or.inl h1, Or.inr (Or.inr h2L)⟩
  have hdisj_12 : Disjoint (G.depEdgesIn (UL ∪ LO)) edgesLtoB := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact hB_not_U ((Finset.mem_filter.1 h2).2.2 ▸ (G.mem_depEdgesIn.1 h1).2.2)
  have hdisj_123 : Disjoint (G.depEdgesIn (UL ∪ LO) ∪ edgesLtoB) edgesBtoR := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have he1B := (Finset.mem_filter.1 h2).2.1
    rcases Finset.mem_union.1 h1 with h | h
    · exact hB_not_U (he1B ▸ (G.mem_depEdgesIn.1 h).2.1)
    · have hlt := (G.mem_depDirectedEdges.1 (Finset.mem_filter.1 h).1).1
      rw [he1B, (Finset.mem_filter.1 h).2.2] at hlt
      exact lt_irrefl B hlt
  -- Partition `edgesBtoR` into `F`-children `j < qStar` plus optional non-`F` ADL `{B, B + 1}`.
  let childR := G.depDirectedEdges.filter fun e => e.1 = B ∧ e.2 ∈ LO ∧ rf.parent e.2 = some B
  let nonFR := G.depDirectedEdges.filter fun e =>
    e.1 = B ∧ e.2 ∈ LO ∧ rf.parent e.2 ≠ some B
  have hsplit_R : edgesBtoR = childR ∪ nonFR := by
    ext e; simp only [edgesBtoR, childR, nonFR, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj_R : Disjoint childR nonFR := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_filter.1 h2).2.2.2 (Finset.mem_filter.1 h1).2.2.2
  have hchildR_img : childR =
      ((Finset.univ : Finset (Fin qStar.val)).filter fun j =>
        rf.parent ((G.rightNeighbors B)[j.val]'(by omega)) = some B).image
        (fun j => (B, (G.rightNeighbors B)[j.val]'(by omega))) := by
    ext ⟨u, v⟩
    simp only [childR, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hdep, hu, _, hpv⟩
      rw [hu] at hdep
      obtain ⟨hBv, hdep_adj⟩ := G.mem_depDirectedEdges.1 hdep
      have hadj_v := G.dependentGraph_le hdep_adj
      let j := G.rightIdx B v hBv hadj_v
      have hj_lt : j.val < qStar.val := by
        by_contra hge; push Not at hge
        exact hq_not_child j hge (by simpa [j, G.getElem_rightIdx] using hpv)
      refine ⟨⟨j.val, hj_lt⟩, ?_, hu.symm, G.getElem_rightIdx B v hBv hadj_v⟩
      simpa [j, G.getElem_rightIdx] using hpv
    · rintro ⟨j, hpj, hu, hv⟩
      rw [← hu, ← hv]
      have hBj := G.mem_rightNeighbors.1
        (List.getElem_mem (by omega : j.val < (G.rightNeighbors B).length))
      refine ⟨G.mem_depDirectedEdges.2 ⟨hBj.1, hF_dep (rf.adj_of_parent hpj)⟩, rfl,
        Finset.mem_union_right _ ((G.mem_rightChildVerts rf B qStar.val).2
          ⟨⟨j.val, by omega⟩, ⟨j.isLt, hpj⟩, rf.self_mem_subtreeVerts _⟩), hpj⟩
  have hsum_childR : ∑ e ∈ childR, G.edgeLengthOrZero σ e =
      ∑ j : Fin qStar.val,
        if hpj : rf.parent ((G.rightNeighbors B)[j.val]'(by omega)) = some B then
          have hBw := G.mem_rightNeighbors.1
            (List.getElem_mem (by omega : j.val < (G.rightNeighbors B).length))
          G.depEdgeLambda B _ hBw.1 hBw.2 (s₁.posR j).val
            (G.parentBlockPosPlus hF_dep rf _ B hpj (σ _))
        else 0 := by
    rw [hchildR_img, Finset.sum_image, Finset.sum_filter]
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hpj : rf.parent ((G.rightNeighbors B)[j.val]'(by omega)) = some B
      · rw [ite_eq_left hpj, dite_eq_left hpj]
        have hBw := G.mem_rightNeighbors.1
          (List.getElem_mem (by omega : j.val < (G.rightNeighbors B).length))
        rw [G.edgeLengthOrZero_eq_depEdgeLambda σ hBw.1 hBw.2,
          G.parentBlockPosPlus_of_lt hF_dep rf hpj hBw.1 hBw.2, hσB]
        have hidx : G.rightIdx B ((G.rightNeighbors B)[j.val]'(by omega)) hBw.1 hBw.2 =
            ⟨j.val, by omega⟩ :=
          (List.nodup_iff_injective_getElem.1 (G.nodup_rightNeighbors B))
            (G.getElem_rightIdx B _ hBw.1 hBw.2)
        rw [hidx, BarStacking.posR_glueAtRight_lt qStar k s₁ s₂ _ j.isLt]
      · rw [ite_eq_right hpj, dite_eq_right hpj]
    · intro j₁ _ j₂ _ heq
      have hget : (G.rightNeighbors B)[j₁.val]'(by omega) =
          (G.rightNeighbors B)[j₂.val]'(by omega) := congrArg Prod.snd heq
      have hfin := (List.nodup_iff_injective_getElem.1 (G.nodup_rightNeighbors B))
        (show (G.rightNeighbors B)[(⟨j₁.val, by omega⟩ :
            Fin (G.rightNeighbors B).length).val] =
          (G.rightNeighbors B)[(⟨j₂.val, by omega⟩ : Fin (G.rightNeighbors B).length).val]
          from hget)
      have hv := congrArg Fin.val hfin
      exact Fin.ext hv
  have hsum_nonFR : ∑ e ∈ nonFR, G.edgeLengthOrZero σ e =
      (@dite _ (0 < qStar.val ∧ G.IsNonFAdl F B ∧
          ∃ hB : B.val + 1 < n,
            (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B qStar.val)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F B (s₁.posR ⟨0, h.1⟩).val
          (G.leftAdlPos F σ ⟨B.val + 1, h.2.2.choose⟩))
        (fun _ => 0)) := by
    by_cases hcond : 0 < qStar.val ∧ G.IsNonFAdl F B ∧
        ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B qStar.val
    · rw [dite_eq_left hcond]
      obtain ⟨hq_pos, hnfB, hB, hmem⟩ := hcond
      obtain ⟨_, hadl, hnF⟩ := (G.isNonFAdl_iff F B).1 hnfB
      have hsing : nonFR = {(B, ⟨B.val + 1, hB⟩)} := by
        ext ⟨u, v⟩
        simp only [nonFR, Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hdep, hu, hvLO, hnp⟩
          rw [hu] at hdep
          obtain ⟨hBv, hdep_adj⟩ := G.mem_depDirectedEdges.1 hdep
          have hnF' : ¬ F.Adj B v := fun hF => by
            rcases rf.parent_of_adj hF with h1 | h2
            · exact hnp h1
            · rw [hpar] at h2
              have hvP : v = P := Option.some.inj h2.symm
              rw [hvP] at hvLO
              rcases Finset.mem_union.1 hvLO with hvL | hvR
              · rw [G.mem_leftChildVerts] at hvL
                obtain ⟨i, ⟨_, hpi⟩, hPi⟩ := hvL
                exact lt_asymm hBP (G.child_subtreeVerts_lt hF_dep rf
                  ((rf.mem_children_iff B _).2 hpi)
                  (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hPi)
              · rw [G.mem_rightChildVerts] at hvR
                obtain ⟨j, ⟨_, hpj⟩, hPj⟩ := hvR
                have h1' := rf.idx_lt_of_parent hpar
                have h2' := rf.idx_le_of_mem_subtreeVerts hPj
                have h3' := rf.idx_lt_of_parent hpj
                omega
          have hadl' := G.adl_of_dep_not_F hF_nadl hdep_adj hnF'
          rcases (G.adlGraph_adj_iff.1 hadl').2 with h1 | h2
          · dsimp only at h1; exact ⟨hu, Fin.ext (by dsimp; omega)⟩
          · dsimp only at h2; have : B.val < v.val := hBv; omega
        · rintro ⟨hu, hv⟩
          rw [hu, hv]
          refine ⟨G.mem_depDirectedEdges.2 ⟨by change B.val < B.val + 1; omega,
            (G.adlGraph_adj_iff.1 hadl).1⟩, rfl, Finset.mem_union_right _ hmem,
            fun h => hnF (rf.adj_of_parent h)⟩
      rw [hsing, Finset.sum_singleton, ← G.seamAdlCost_eq_edgeLengthOrZero hB hadl hnF σ]
      have hlenR : 0 < (G.rightNeighbors B).length := lt_trans hq_pos qStar.isLt
      rw [G.rightAdlPos_eq_posR_zero hnfB hlenR σ, hσB,
        BarStacking.posR_glueAtRight_lt qStar k s₁ s₂ ⟨0, hlenR⟩ hq_pos]
    · rw [dite_eq_right hcond]
      have hemp : nonFR = ∅ := by
        ext ⟨u, v⟩
        simp only [nonFR, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hdep, hu, hvLO, hnp⟩
        rw [hu] at hdep
        obtain ⟨hBv, hdep_adj⟩ := G.mem_depDirectedEdges.1 hdep
        have hnF' : ¬ F.Adj B v := fun hF => by
          rcases rf.parent_of_adj hF with h1 | h2
          · exact hnp h1
          · rw [hpar] at h2
            have hvP : v = P := Option.some.inj h2.symm
            rw [hvP] at hvLO
            rcases Finset.mem_union.1 hvLO with hvL | hvR
            · rw [G.mem_leftChildVerts] at hvL
              obtain ⟨i, ⟨_, hpi⟩, hPi⟩ := hvL
              exact lt_asymm hBP (G.child_subtreeVerts_lt hF_dep rf
                ((rf.mem_children_iff B _).2 hpi)
                (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hPi)
            · rw [G.mem_rightChildVerts] at hvR
              obtain ⟨j, ⟨_, hpj⟩, hPj⟩ := hvR
              have h1' := rf.idx_lt_of_parent hpar
              have h2' := rf.idx_le_of_mem_subtreeVerts hPj
              have h3' := rf.idx_lt_of_parent hpj
              omega
        have hadl' := G.adl_of_dep_not_F hF_nadl hdep_adj hnF'
        rcases (G.adlGraph_adj_iff.1 hadl').2 with h1 | h2
        · dsimp only at h1
          have hB : B.val + 1 < n := by have := v.isLt; omega
          have hv_eq : v = ⟨B.val + 1, hB⟩ := Fin.ext (by dsimp; omega)
          have hnfB : G.IsNonFAdl F B := (G.isNonFAdl_iff F B).2
            ⟨hB, by rw [← hv_eq]; exact hadl', by rw [← hv_eq]; exact hnF'⟩
          have hv_in_R : v ∈ G.rightChildVerts rf B qStar.val := by
            rcases Finset.mem_union.1 hvLO with hL | hR
            · rw [G.mem_leftChildVerts] at hL
              obtain ⟨i, ⟨_, hpi⟩, hvi⟩ := hL
              exact (lt_asymm hBv (G.child_subtreeVerts_lt hF_dep rf
                ((rf.mem_children_iff B _).2 hpi)
                (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hvi)).elim
            · exact hR
          have hq_pos : 0 < qStar.val := by
            by_contra hq0
            have hR0 : G.rightChildVerts rf B qStar.val = ∅ :=
              (show qStar.val = 0 by omega) ▸ G.rightChildVerts_zero rf B
            rw [hR0] at hv_in_R; exact Finset.notMem_empty _ hv_in_R
          exact hcond ⟨hq_pos, hnfB, hB, hv_eq ▸ hv_in_R⟩
        · dsimp only at h2; have : B.val < v.val := hBv; omega
      rw [hemp, Finset.sum_empty]
  -- Partition `edgesLtoB` into `childLlo` (`i < k`), `childLhi` (`i ≥ k`), and `nonFL`.
  let childLlo := G.depDirectedEdges.filter fun e =>
    e.1 ∈ LO ∧ e.2 = B ∧ rf.parent e.1 = some B
  let childLhi := G.depDirectedEdges.filter fun e =>
    e.1 ∈ UL ∧ e.2 = B ∧ rf.parent e.1 = some B
  let nonFL := G.depDirectedEdges.filter fun e =>
    e.1 ∈ UL ∪ LO ∧ e.2 = B ∧ rf.parent e.1 ≠ some B
  have hsplit_L : edgesLtoB = childLlo ∪ childLhi ∪ nonFL := by
    ext e; simp only [edgesLtoB, childLlo, childLhi, nonFL, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj_L1 : Disjoint childLlo childLhi := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact Finset.disjoint_right.1 hdisj_UL_LO (Finset.mem_filter.1 h1).2.1
      (Finset.mem_filter.1 h2).2.1
  have hdisj_L2 : Disjoint (childLlo ∪ childLhi) nonFL := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have hnp := (Finset.mem_filter.1 h2).2.2.2
    rcases Finset.mem_union.1 h1 with h | h
    · exact hnp (Finset.mem_filter.1 h).2.2.2
    · exact hnp (Finset.mem_filter.1 h).2.2.2
  have hsum_childLlo : ∑ e ∈ childLlo, G.edgeLengthOrZero σ e =
      ∑ i : Fin k.val,
        if hpi : rf.parent ((G.leftNeighbors B)[i.val]'(by omega)) = some B then
          have hwB := G.mem_leftNeighbors.1
            (List.getElem_mem (by omega : i.val < (G.leftNeighbors B).length))
          G.depEdgeLambda _ B hwB.1 hwB.2
            (G.parentBlockPosPlus hF_dep rf _ B hpi (σ _)) (s₁.posL i).val
        else 0 := by
    have himg : childLlo =
        ((Finset.univ : Finset (Fin k.val)).filter fun i =>
          rf.parent ((G.leftNeighbors B)[i.val]'(by omega)) = some B).image
          (fun i => ((G.leftNeighbors B)[i.val]'(by omega), B)) := by
      ext ⟨u, v⟩
      simp only [childLlo, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hdep, huLO, hv, hpu⟩
        rw [hv] at hdep
        obtain ⟨huB, hdep_adj⟩ := G.mem_depDirectedEdges.1 hdep
        have hadj_u := G.dependentGraph_le hdep_adj
        let i := G.leftIdx u B huB hadj_u
        have hik : i.val < k.val := by
          by_contra hge; push Not at hge
          have huUL : u ∈ UL :=
            (G.mem_upperLeftVerts rf B k.val).2 ⟨i, ⟨by omega, by simpa [i,
              G.getElem_leftIdx] using hpu⟩,
            by simpa [i, G.getElem_leftIdx] using rf.self_mem_subtreeVerts u⟩
          exact Finset.disjoint_left.1 hdisj_UL_LO huUL huLO
        refine ⟨⟨i.val, hik⟩, ?_, G.getElem_leftIdx u B huB hadj_u, hv.symm⟩
        simpa [i, G.getElem_leftIdx] using hpu
      · rintro ⟨i, hpi, hu, hv⟩
        rw [← hu, ← hv]
        have hiB := G.mem_leftNeighbors.1
          (List.getElem_mem (by omega : i.val < (G.leftNeighbors B).length))
        refine ⟨G.mem_depDirectedEdges.2 ⟨hiB.1, hF_dep (rf.adj_of_parent hpi).symm⟩,
          Finset.mem_union_left _ ((G.mem_leftChildVerts rf B k.val).2
            ⟨⟨i.val, by omega⟩, ⟨i.isLt, hpi⟩, rf.self_mem_subtreeVerts _⟩), rfl, hpi⟩
    rw [himg, Finset.sum_image, Finset.sum_filter]
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hpi : rf.parent ((G.leftNeighbors B)[i.val]'(by omega)) = some B
      · rw [ite_eq_left hpi, dite_eq_left hpi]
        have hwB := G.mem_leftNeighbors.1
          (List.getElem_mem (by omega : i.val < (G.leftNeighbors B).length))
        rw [G.edgeLengthOrZero_eq_depEdgeLambda σ hwB.1 hwB.2,
          G.parentBlockPosPlus_of_gt hF_dep rf hpi hwB.1 hwB.2, hσB]
        have hidx : G.leftIdx ((G.leftNeighbors B)[i.val]'(by omega)) B hwB.1 hwB.2 =
            ⟨i.val, by omega⟩ :=
          (List.nodup_iff_injective_getElem.1 (G.nodup_leftNeighbors B))
            (G.getElem_leftIdx _ B hwB.1 hwB.2)
        rw [hidx, BarStacking.posL_glueAtRight_lt qStar k s₁ s₂ _ i.isLt]
      · rw [ite_eq_right hpi, dite_eq_right hpi]
    · intro i₁ _ i₂ _ heq
      have hget : (G.leftNeighbors B)[i₁.val]'(by omega) =
          (G.leftNeighbors B)[i₂.val]'(by omega) := congrArg Prod.fst heq
      have hfin := (List.nodup_iff_injective_getElem.1 (G.nodup_leftNeighbors B))
        (show (G.leftNeighbors B)[(⟨i₁.val, by omega⟩ :
            Fin (G.leftNeighbors B).length).val] =
          (G.leftNeighbors B)[(⟨i₂.val, by omega⟩ : Fin (G.leftNeighbors B).length).val]
          from hget)
      have hv := congrArg Fin.val hfin
      exact Fin.ext hv
  have hsum_childLhi : ∑ e ∈ childLhi, G.edgeLengthOrZero σ e =
      ∑ t : Fin ((G.leftNeighbors B).length - k.val),
        let i := k.val + t.val
        let w := (G.leftNeighbors B)[i]'(by omega)
        if hpi : rf.parent w = some B then
          have hwB := G.mem_leftNeighbors.1
            (List.getElem_mem (by omega : i < (G.leftNeighbors B).length))
          G.depEdgeLambda w B hwB.1 hwB.2
            (G.parentBlockPosPlus hF_dep rf w B hpi (σ w)) (qStar.val + 1 + (s₂.posL t).val)
        else 0 := by
    have himg : childLhi =
        ((Finset.univ : Finset (Fin ((G.leftNeighbors B).length - k.val))).filter fun t =>
          rf.parent ((G.leftNeighbors B)[k.val + t.val]'(by omega)) = some B).image
          (fun t => ((G.leftNeighbors B)[k.val + t.val]'(by omega), B)) := by
      ext ⟨u, b⟩
      simp only [childLhi, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hdep, huUL, hb, hpu⟩
        rw [hb] at hdep
        obtain ⟨huB, hdep_adj⟩ := G.mem_depDirectedEdges.1 hdep
        have hadj_u := G.dependentGraph_le hdep_adj
        let i := G.leftIdx u B huB hadj_u
        have hki : k.val ≤ i.val := by
          by_contra hlt; push Not at hlt
          have huLO : u ∈ LO := Finset.mem_union_left _ ((G.mem_leftChildVerts rf B k.val).2
            ⟨i, ⟨by omega, by simpa [i, G.getElem_leftIdx] using hpu⟩,
              by simpa [i, G.getElem_leftIdx] using rf.self_mem_subtreeVerts u⟩)
          exact Finset.disjoint_left.1 hdisj_UL_LO huUL huLO
        refine ⟨⟨i.val - k.val, by omega⟩, ?_, ?_, hb.symm⟩
        · have hi_eq : k.val + (i.val - k.val) = i.val := by omega
          simpa [hi_eq, i, G.getElem_leftIdx] using hpu
        · have hi_eq : k.val + (i.val - k.val) = i.val := by omega
          simp [hi_eq, i]
      · rintro ⟨t, hpt, hu, hb⟩
        rw [← hu, ← hb]
        have htB := G.mem_leftNeighbors.1
          (List.getElem_mem (by omega : k.val + t.val < (G.leftNeighbors B).length))
        refine ⟨G.mem_depDirectedEdges.2 ⟨htB.1, hF_dep (rf.adj_of_parent hpt).symm⟩,
          (G.mem_upperLeftVerts rf B k.val).2
            ⟨⟨k.val + t.val, by omega⟩, ⟨by dsimp; omega, hpt⟩,
              rf.self_mem_subtreeVerts _⟩, rfl, hpt⟩
    rw [himg, Finset.sum_image, Finset.sum_filter]
    · refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only
      by_cases hpt : rf.parent ((G.leftNeighbors B)[k.val + t.val]'(by omega)) = some B
      · rw [ite_eq_left hpt, dite_eq_left hpt]
        have hwB := G.mem_leftNeighbors.1
          (List.getElem_mem (by omega : k.val + t.val < (G.leftNeighbors B).length))
        rw [G.edgeLengthOrZero_eq_depEdgeLambda σ hwB.1 hwB.2,
          G.parentBlockPosPlus_of_gt hF_dep rf hpt hwB.1 hwB.2, hσB]
        have hidx : G.leftIdx ((G.leftNeighbors B)[k.val + t.val]'(by omega)) B hwB.1 hwB.2 =
            ⟨k.val + t.val, by omega⟩ :=
          (List.nodup_iff_injective_getElem.1 (G.nodup_leftNeighbors B))
            (G.getElem_leftIdx _ B hwB.1 hwB.2)
        rw [hidx, BarStacking.posL_glueAtRight_ge qStar k s₁ s₂ _ (by simp)]
        have hsub : k.val + t.val - k.val = t.val := by omega
        simp only [hsub]
      · rw [ite_eq_right hpt, dite_eq_right hpt]
    · intro t₁ _ t₂ _ heq
      have hget : (G.leftNeighbors B)[k.val + t₁.val]'(by omega) =
          (G.leftNeighbors B)[k.val + t₂.val]'(by omega) := congrArg Prod.fst heq
      have hfin := (List.nodup_iff_injective_getElem.1 (G.nodup_leftNeighbors B))
        (show (G.leftNeighbors B)[(⟨k.val + t₁.val, by omega⟩ :
            Fin (G.leftNeighbors B).length).val] =
          (G.leftNeighbors B)[(⟨k.val + t₂.val, by omega⟩ :
            Fin (G.leftNeighbors B).length).val] from hget)
      have hv := congrArg Fin.val hfin; simp at hv; exact Fin.ext (by omega)
  -- Cross-edges `edgesULtoLO` plus `nonFL` match lower/upper closing-ADL terms plus seam_mid!
  have hseam_comb :
      (∑ e ∈ edgesULtoLO, G.edgeLengthOrZero σ e) +
      (∑ e ∈ nonFL, G.edgeLengthOrZero σ e) =
      (@dite _ (0 < k.val ∧ G.IsNonFAdlLeft F B ∧
          ∃ h0 : 0 < B.val,
            (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B k.val)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F ⟨B.val - 1, by omega⟩
          (G.rightAdlPos F σ ⟨B.val - 1, by omega⟩) (s₁.posL ⟨0, h.1⟩).val)
        (fun _ => 0)) +
      (@dite _ (k.val = 0 ∧ 0 < (G.leftNeighbors B).length - k.val ∧ G.IsNonFAdlLeft F B ∧
          (G.upperLeftVerts rf B 1).Nonempty)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F ((G.upperLeftVerts rf B 1).max' h.2.2.2)
          (G.rightAdlPos F σ ((G.upperLeftVerts rf B 1).max' h.2.2.2))
          (qStar.val + 1 + (s₂.posL ⟨0, h.2.1⟩).val))
        (fun _ => 0)) +
      (@dite _ (0 < k.val ∧ (G.upperLeftVerts rf B k.val).Nonempty)
        (Classical.propDecidable _)
        (fun h =>
          G.seamAdlCost F ((G.upperLeftVerts rf B k.val).max' h.2)
            (G.upperLeftRightPos F rf B ((G.leftNeighbors B).length - k.val) σ)
            (G.lowerLeftPos F rf B k.val qStar.val σ s₁))
        (fun _ => 0)) := by
    have hnonFL_sub : ∀ e ∈ nonFL, ∃ h0 : 0 < B.val,
        e = (⟨B.val - 1, by omega⟩, B) ∧ G.IsNonFAdlLeft F B ∧
          (⟨B.val - 1, by omega⟩ : Fin n) ∈ UL ∪ LO := by
      intro e he
      obtain ⟨hdep, he1, he2, hnp⟩ := Finset.mem_filter.1 he
      obtain ⟨hlt, hdep_adj⟩ := G.mem_depDirectedEdges.1 hdep
      have hnF : ¬ F.Adj e.1 B := fun hF => by
        rcases rf.parent_of_adj hF with h1 | h2
        · rw [hpar] at h1
          have he1P : e.1 = P := Option.some.inj h1.symm
          rw [he1P] at he1
          have hP_sub : P ∈ rf.subtreeVerts B := hsub_eq ▸ Finset.mem_insert_of_mem he1
          have h1' := rf.idx_lt_of_parent hpar
          have h2' := rf.idx_le_of_mem_subtreeVerts hP_sub
          omega
        · exact hnp h2
      have hadl := G.adl_of_dep_not_F hF_nadl (he2 ▸ hdep_adj) hnF
      rcases (G.adlGraph_adj_iff.1 hadl).2 with h1 | h2
      · have h0 : 0 < B.val := by omega
        have he1_eq : e.1 = ⟨B.val - 1, by have := B.isLt; omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hu1_lt : e.1.val + 1 < n := by have := B.isLt; omega
        have hBeq : (⟨e.1.val + 1, hu1_lt⟩ : Fin n) = B := Fin.ext (by dsimp; omega)
        have hnf_e1 : G.IsNonFAdl F e.1 := (G.isNonFAdl_iff F e.1).2
          ⟨hu1_lt, by rw [hBeq]; exact hadl, by rw [hBeq]; exact hnF⟩
        have hnflB : G.IsNonFAdlLeft F B := (G.isNonFAdlLeft_iff F B).2
          ⟨h0, by rwa [← he1_eq]⟩
        exact ⟨h0, Prod.ext he1_eq he2, hnflB, he1_eq ▸ he1⟩
      · have : e.1.val < B.val := he2 ▸ hlt; omega
    by_cases hk0 : k.val = 0
    · -- Case `k = 0`: `leftChildVerts B 0 = ∅`, `edgesULtoLO = ∅`, `nonFL` matches upper ADL.
      have hL0 : G.leftChildVerts rf B k.val = ∅ := hk0 ▸ G.leftChildVerts_zero rf B
      have hedgesUL_emp : edgesULtoLO = ∅ := by
        ext e; simp only [edgesULtoLO, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hdep, he1, he2⟩
        simp only [LO, hL0, Finset.empty_union] at he2
        have he1_lt_B : e.1 < B := by
          rw [G.mem_upperLeftVerts] at he1
          obtain ⟨t, ⟨_, hpt⟩, h1t⟩ := he1
          exact G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
            (G.mem_leftNeighbors.1 (List.getElem_mem t.isLt)).1 h1t
        have hB_lt_e2 : B < e.2 := by
          rw [G.mem_rightChildVerts] at he2
          obtain ⟨j, ⟨_, hpj⟩, h2j⟩ := he2
          exact G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpj)
            (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 h2j
        have hnF : ¬ F.Adj e.1 e.2 := fun hF => by
          rw [G.mem_upperLeftVerts] at he1; rw [G.mem_rightChildVerts] at he2
          obtain ⟨t, ⟨_, hpt⟩, h1t⟩ := he1; obtain ⟨j, ⟨_, hpj⟩, h2j⟩ := he2
          have hne : (G.leftNeighbors B)[t.val] ≠ (G.rightNeighbors B)[j.val] :=
            ne_of_lt ((G.mem_leftNeighbors.1 (List.getElem_mem t.isLt)).1.trans
              (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1)
          exact rf.not_adj_between_distinct_children ((rf.mem_children_iff B _).2 hpt)
            ((rf.mem_children_iff B _).2 hpj) hne h1t h2j hF
        have hadl := G.adl_of_dep_not_F hF_nadl (G.mem_depDirectedEdges.1 hdep).2 hnF
        rcases (G.adlGraph_adj_iff.1 hadl).2 with h1 | h2
        · have : e.1.val < B.val := he1_lt_B; have : B.val < e.2.val := hB_lt_e2; omega
        · have : e.1.val < e.2.val := (G.mem_depDirectedEdges.1 hdep).1; omega
      have hnot_lo : ¬ (0 < k.val ∧ G.IsNonFAdlLeft F B ∧
          ∃ h0 : 0 < B.val,
            (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B k.val) :=
        fun h => by have := h.1; omega
      have hnot_mid : ¬ (0 < k.val ∧ (G.upperLeftVerts rf B k.val).Nonempty) :=
        fun h => by have := h.1; omega
      rw [hedgesUL_emp, Finset.sum_empty, zero_add,
        dite_eq_right hnot_lo, dite_eq_right hnot_mid, zero_add, add_zero]
      by_cases hcond : k.val = 0 ∧ 0 < (G.leftNeighbors B).length - k.val ∧
          G.IsNonFAdlLeft F B ∧ (G.upperLeftVerts rf B 1).Nonempty
      · rw [dite_eq_left hcond]
        obtain ⟨_, hLpos, hnflB, hne1⟩ := hcond
        obtain ⟨h0, hnf_pred⟩ := (G.isNonFAdlLeft_iff F B).1 hnflB
        let u0 : Fin n := ⟨B.val - 1, by have := B.isLt; omega⟩
        obtain ⟨hu0_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F u0).1 hnf_pred
        have hBeq : (⟨u0.val + 1, hu0_lt⟩ : Fin n) = B := Fin.ext (by dsimp [u0]; omega)
        have hmax1 : (G.upperLeftVerts rf B 1).max' hne1 = u0 :=
          G.max_upperLeftVerts_one_eq_pred hF_dep hF_reach rf B hnflB hne1
        have hsing : nonFL = {(u0, B)} := by
          ext e; simp only [Finset.mem_singleton]
          constructor
          · intro he; obtain ⟨h0', heq, _, _⟩ := hnonFL_sub e he; exact heq
          · rintro rfl
            have hmem1 : u0 ∈ UL := by
              have hm := Finset.max'_mem _ hne1; rw [hmax1] at hm
              rw [G.mem_upperLeftVerts] at hm ⊢
              obtain ⟨t, ⟨ht1, hpt⟩, hmt⟩ := hm; exact ⟨t, ⟨by omega, hpt⟩, hmt⟩
            have hdep_u0B : G.dependentGraph.Adj u0 B := by
              rw [← hBeq]; exact (G.adlGraph_adj_iff.1 hadl).1
            exact Finset.mem_filter.2 ⟨G.mem_depDirectedEdges.2
              ⟨by change B.val - 1 < B.val; omega, hdep_u0B⟩,
              Finset.mem_union_left _ hmem1, rfl, fun hp => hnF (by
                rw [hBeq]; exact (rf.adj_of_parent hp).symm)⟩
        have hseam := G.seamAdlCost_eq_edgeLengthOrZero hu0_lt hadl hnF σ
        rw [hBeq] at hseam
        rw [hsing, Finset.sum_singleton, hmax1, ← hseam,
          G.leftAdlPos_eq_posL_zero hnflB (by omega) σ, hσB,
          BarStacking.posL_glueAtRight_ge qStar k s₁ s₂ ⟨0, by omega⟩ (by omega)]
        simp [hk0]
      · rw [dite_eq_right hcond]
        have hemp : nonFL = ∅ := by
          ext e; simp only [Finset.notMem_empty, iff_false]; intro he
          obtain ⟨h0, heq, hnflB, hmem⟩ := hnonFL_sub e he
          let u0 : Fin n := ⟨B.val - 1, by have := B.isLt; omega⟩
          have hmemUL : u0 ∈ UL := by
            rcases Finset.mem_union.1 hmem with hU | hLO
            · exact hU
            · simp only [LO, hL0, Finset.empty_union, G.mem_rightChildVerts] at hLO
              obtain ⟨j, ⟨_, hpj⟩, hj⟩ := hLO
              have hlt := G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpj)
                (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 hj
              have : B.val < B.val - 1 := hlt; omega
          obtain ⟨_, hnf_pred⟩ := (G.isNonFAdlLeft_iff F B).1 hnflB
          obtain ⟨hu0_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F u0).1 hnf_pred
          have hBeq : (⟨u0.val + 1, hu0_lt⟩ : Fin n) = B := Fin.ext (by dsimp [u0]; omega)
          obtain ⟨hlen, hget0⟩ := G.getElem_leftNeighbors_zero_of_succ
            (G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1)
          have hlenB : 0 < (G.leftNeighbors B).length := by rw [← hBeq]; exact hlen
          have hget0' : (G.leftNeighbors B)[0]'hlenB = u0 := by simpa [hBeq] using hget0
          have hpar0 : rf.parent ((G.leftNeighbors B)[0]'hlenB) ≠ some B := fun hp => by
            have hF_u0B : F.Adj u0 B := by rw [← hget0']; exact (rf.adj_of_parent hp).symm
            rw [← hBeq] at hF_u0B
            exact hnF hF_u0B
          have hUL_eq : UL = G.upperLeftVerts rf B 1 := by
            change G.upperLeftVerts rf B k.val = _; rw [hk0]
            exact G.upperLeftVerts_pred_of_not_child rf B hlenB hpar0
          exact hcond ⟨hk0, by omega, hnflB, ⟨u0, hUL_eq ▸ hmemUL⟩⟩
        rw [hemp, Finset.sum_empty]
    · -- Case `0 < k`: upper closing ADL is `0`; `edgesULtoLO + nonFL` = lower ADL + seam_mid.
      have hk_pos : 0 < k.val := by omega
      have hnot_up : ¬ (k.val = 0 ∧ 0 < (G.leftNeighbors B).length - k.val ∧
          G.IsNonFAdlLeft F B ∧ (G.upperLeftVerts rf B 1).Nonempty) := fun h => hk0 h.1
      rw [dite_eq_right hnot_up, add_zero]
      by_cases hUL_ne : (G.upperLeftVerts rf B k.val).Nonempty
      · have hmid : 0 < k.val ∧ (G.upperLeftVerts rf B k.val).Nonempty := ⟨hk_pos, hUL_ne⟩
        rw [dite_eq_left hmid]
        let u := (G.upperLeftVerts rf B k.val).max' hUL_ne
        have hu_lt_B : u < B := by
          have hm := Finset.max'_mem _ hUL_ne
          rw [G.mem_upperLeftVerts] at hm
          obtain ⟨t, ⟨_, hpt⟩, hmt⟩ := hm
          exact G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
            (G.mem_leftNeighbors.1 (List.getElem_mem t.isLt)).1 hmt
        have hu_lt_n : u.val + 1 < n := by have : u.val < B.val := hu_lt_B; omega
        let w : Fin n := ⟨u.val + 1, hu_lt_n⟩
        have hUL_sub : ∀ e ∈ edgesULtoLO, e = (u, w) ∧ G.IsNonFAdl F u := by
          intro e he
          obtain ⟨hdep_m, he1, he2⟩ := Finset.mem_filter.1 he
          obtain ⟨hlt, hdep⟩ := G.mem_depDirectedEdges.1 hdep_m
          have he2_not : e.2 ∉ UL := Finset.disjoint_right.1 hdisj_UL_LO he2
          have hnF : ¬ F.Adj e.1 e.2 := fun hF => by
            rw [G.mem_upperLeftVerts] at he1
            obtain ⟨t, ⟨hkt, hpt⟩, het⟩ := he1
            rcases Finset.mem_union.1 he2 with h2L | h2R
            · rw [G.mem_leftChildVerts] at h2L
              obtain ⟨i, ⟨hik, hpi⟩, hei⟩ := h2L
              have hne : (G.leftNeighbors B)[t.val] ≠ (G.leftNeighbors B)[i.val] :=
                ne_of_lt ((List.pairwise_iff_getElem.1 (G.pairwise_gt_leftNeighbors B))
                  i.val t.val i.isLt t.isLt (by omega))
              exact rf.not_adj_between_distinct_children ((rf.mem_children_iff B _).2 hpt)
                ((rf.mem_children_iff B _).2 hpi) hne het hei hF
            · rw [G.mem_rightChildVerts] at h2R
              obtain ⟨j, ⟨_, hpj⟩, hej⟩ := h2R
              have hne : (G.leftNeighbors B)[t.val] ≠ (G.rightNeighbors B)[j.val] :=
                ne_of_lt ((G.mem_leftNeighbors.1 (List.getElem_mem t.isLt)).1.trans
                  (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1)
              exact rf.not_adj_between_distinct_children ((rf.mem_children_iff B _).2 hpt)
                ((rf.mem_children_iff B _).2 hpj) hne het hej hF
          have hbd := G.boundary_nonFAdl_of_convex hF_nadl hF_reach hUL_ne
            (fun x hx => by
              rw [G.mem_upperLeftVerts] at hx; obtain ⟨t, ⟨_, hpt⟩, hxt⟩ := hx
              exact reachable_of_mem_subtreeVerts rf (rf.subtreeVerts_subset_of_parent hpt hxt))
            (fun x hx y hy z hz h1 h2 => G.upperLeftVerts_convex hF_dep rf B k.val hx hy hz h1 h2)
            he1 he2_not hdep hnF
          rcases hbd with ⟨_, hdn⟩ | ⟨he1_eq, hup⟩
          · have : e.1.val < e.2.val := hlt; omega
          · have he1_u : e.1 = u := he1_eq
            have he2_eq : e.2 = w := Fin.ext (by dsimp [w]; rw [← he1_u]; omega)
            refine ⟨Prod.ext he1_u he2_eq, (G.isNonFAdl_iff F u).2 ⟨hu_lt_n, ?_, ?_⟩⟩
            · refine G.adlGraph_adj_iff.2 ⟨?_, Or.inl rfl⟩
              change G.dependentGraph.Adj u w; rw [← he1_u, ← he2_eq]; exact hdep
            · change ¬ F.Adj u w; rw [← he1_u, ← he2_eq]; exact hnF
        have huR_pos_eq :
            G.upperLeftRightPos F rf B ((G.leftNeighbors B).length - k.val) σ =
              G.rightAdlPos F σ u := by
          rw [G.upperLeftRightPos_eq]; dsimp only
          rw [hsub_len_L, dite_eq_right (fun h => hk0 h.1), dite_eq_left hUL_ne]
        rw [huR_pos_eq]
        by_cases hwB : w = B
        · -- Case `u + 1 = B`: `leftChildVerts B k = ∅`, `edgesULtoLO = ∅`, `nonFL` = seam_mid!
          have hwB_val : u.val + 1 = B.val := congrArg Fin.val hwB
          have h0_B : 0 < B.val := by omega
          have hu_pred : u = ⟨B.val - 1, by have := B.isLt; omega⟩ := Fin.ext (by dsimp; omega)
          have hL_empty : G.leftChildVerts rf B k.val = ∅ := by
            ext z; simp only [Finset.notMem_empty, iff_false]; intro hz
            have hu_lt_z := hUL_lt_LO u (Finset.max'_mem _ hUL_ne) z (Finset.mem_union_left _ hz)
            rw [G.mem_leftChildVerts] at hz
            obtain ⟨i, ⟨_, hpi⟩, hzi⟩ := hz
            have hzB := G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpi)
              (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hzi
            have : u.val < z.val := hu_lt_z; have : z.val < B.val := hzB; omega
          have hedgesUL_emp : edgesULtoLO = ∅ := by
            ext e; simp only [Finset.notMem_empty, iff_false]; intro he
            have ⟨heq, _⟩ := hUL_sub e he
            have he2 := (Finset.mem_filter.1 he).2.2
            rw [heq] at he2; change w ∈ LO at he2; rw [hwB] at he2
            rcases Finset.mem_union.1 he2 with hL | hR
            · rw [hL_empty] at hL; exact Finset.notMem_empty _ hL
            · rw [G.mem_rightChildVerts] at hR
              obtain ⟨j, ⟨_, hpj⟩, hBj⟩ := hR
              exact lt_irrefl B (G.child_subtreeVerts_gt hF_dep rf
                ((rf.mem_children_iff B _).2 hpj)
                (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 hBj)
          have hnot_lo : ¬ (0 < k.val ∧ G.IsNonFAdlLeft F B ∧
              ∃ h0 : 0 < B.val,
                (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B k.val) :=
            fun h => by rw [hL_empty] at h; exact Finset.notMem_empty _ h.2.2.choose_spec
          rw [hedgesUL_emp, Finset.sum_empty, zero_add, dite_eq_right hnot_lo, zero_add]
          by_cases hnf_u : G.IsNonFAdl F u
          · obtain ⟨_, hadl, hnF⟩ := (G.isNonFAdl_iff F u).1 hnf_u
            have hnflB : G.IsNonFAdlLeft F B := (G.isNonFAdlLeft_iff F B).2
              ⟨h0_B, by rwa [← hu_pred]⟩
            have hsing : nonFL = {(u, B)} := by
              ext e; simp only [Finset.mem_singleton]
              constructor
              · intro he; obtain ⟨h0', heq, _, _⟩ := hnonFL_sub e he; rw [hu_pred]; exact heq
              · rintro rfl
                have hwB' : (⟨u.val + 1, hu_lt_n⟩ : Fin n) = B := hwB
                have hdep_uB : G.dependentGraph.Adj u B := by
                  rw [← hwB']; exact (G.adlGraph_adj_iff.1 hadl).1
                exact Finset.mem_filter.2 ⟨G.mem_depDirectedEdges.2 ⟨hu_lt_B, hdep_uB⟩,
                  Finset.mem_union_left _ (Finset.max'_mem _ hUL_ne), rfl,
                  fun hp => hnF (by rw [hwB']; exact (rf.adj_of_parent hp).symm)⟩
            have hlp : G.lowerLeftPos F rf B k.val qStar.val σ s₁ =
                (s₁.posL ⟨0, hk_pos⟩).val := by
              rw [G.lowerLeftPos_eq, hL_empty, dite_eq_right Finset.not_nonempty_empty,
                dite_eq_left ⟨hk_pos, hnflB⟩]
            have hwB' : (⟨u.val + 1, hu_lt_n⟩ : Fin n) = B := hwB
            have hseam := G.seamAdlCost_eq_edgeLengthOrZero hu_lt_n hadl hnF σ
            rw [hwB'] at hseam
            change ∑ e ∈ nonFL, G.edgeLengthOrZero σ e = G.seamAdlCost F u _ _
            rw [hsing, Finset.sum_singleton, hlp, ← hseam,
              G.leftAdlPos_eq_posL_zero hnflB (by omega) σ, hσB,
              BarStacking.posL_glueAtRight_lt qStar k s₁ s₂ ⟨0, by omega⟩ hk_pos]
          · have hemp : nonFL = ∅ := by
              ext e; simp only [Finset.notMem_empty, iff_false]; intro he
              obtain ⟨_, _, hnflB, _⟩ := hnonFL_sub e he
              obtain ⟨_, hnf_pred⟩ := (G.isNonFAdlLeft_iff F B).1 hnflB
              exact hnf_u (by rwa [hu_pred])
            change ∑ e ∈ nonFL, G.edgeLengthOrZero σ e = G.seamAdlCost F u _ _
            rw [hemp, Finset.sum_empty, G.seamAdlCost_neg hnf_u]
        · -- Case `w < B`: `nonFL` matches lower closing ADL, `edgesULtoLO` matches seam_mid!
          have hw_lt_B : w < B := lt_of_le_of_ne
            (by change u.val + 1 ≤ B.val; have : u.val < B.val := hu_lt_B; omega) hwB
          have hnonFL_eq : ∑ e ∈ nonFL, G.edgeLengthOrZero σ e =
              (@dite _ (0 < k.val ∧ G.IsNonFAdlLeft F B ∧
                  ∃ h0 : 0 < B.val,
                    (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B k.val)
                (Classical.propDecidable _)
                (fun h => G.seamAdlCost F ⟨B.val - 1, by omega⟩
                  (G.rightAdlPos F σ ⟨B.val - 1, by omega⟩) (s₁.posL ⟨0, h.1⟩).val)
                (fun _ => 0)) := by
            by_cases hcond : 0 < k.val ∧ G.IsNonFAdlLeft F B ∧
                ∃ h0 : 0 < B.val,
                  (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B k.val
            · rw [dite_eq_left hcond]
              obtain ⟨_, hnflB, h0, hmem⟩ := hcond
              let u0 : Fin n := ⟨B.val - 1, by have := B.isLt; omega⟩
              obtain ⟨_, hnf_pred⟩ := (G.isNonFAdlLeft_iff F B).1 hnflB
              obtain ⟨hu0_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F u0).1 hnf_pred
              have hBeq : (⟨u0.val + 1, hu0_lt⟩ : Fin n) = B := Fin.ext (by dsimp [u0]; omega)
              have hsing : nonFL = {(u0, B)} := by
                ext e; simp only [Finset.mem_singleton]
                constructor
                · intro he; obtain ⟨h0', heq, _, _⟩ := hnonFL_sub e he; exact heq
                · rintro rfl
                  have hdep_u0B : G.dependentGraph.Adj u0 B := by
                    rw [← hBeq]; exact (G.adlGraph_adj_iff.1 hadl).1
                  exact Finset.mem_filter.2 ⟨G.mem_depDirectedEdges.2
                    ⟨by change B.val - 1 < B.val; omega, hdep_u0B⟩,
                    Finset.mem_union_right _ (Finset.mem_union_left _ hmem), rfl,
                    fun hp => hnF (by rw [hBeq]; exact (rf.adj_of_parent hp).symm)⟩
              have hseam := G.seamAdlCost_eq_edgeLengthOrZero hu0_lt hadl hnF σ
              rw [hBeq] at hseam
              rw [hsing, Finset.sum_singleton, ← hseam,
                G.leftAdlPos_eq_posL_zero hnflB (by omega) σ, hσB,
                BarStacking.posL_glueAtRight_lt qStar k s₁ s₂ ⟨0, by omega⟩ hk_pos]
            · rw [dite_eq_right hcond]
              have hemp : nonFL = ∅ := by
                ext e; simp only [Finset.notMem_empty, iff_false]; intro he
                obtain ⟨h0, _, hnflB, hmem⟩ := hnonFL_sub e he
                rcases Finset.mem_union.1 hmem with hUL | hLO
                · have hle := Finset.le_max' _ _ hUL
                  have : B.val - 1 ≤ u.val := hle
                  have : u.val + 1 < B.val := hw_lt_B; omega
                · rcases Finset.mem_union.1 hLO with hL | hR
                  · exact hcond ⟨hk_pos, hnflB, h0, hL⟩
                  · rw [G.mem_rightChildVerts] at hR
                    obtain ⟨j, ⟨_, hpj⟩, hj⟩ := hR
                    have hlt := G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpj)
                      (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 hj
                    have : B.val < B.val - 1 := hlt; omega
              rw [hemp, Finset.sum_empty]
          have hUL_eq : ∑ e ∈ edgesULtoLO, G.edgeLengthOrZero σ e =
              G.seamAdlCost F u (G.rightAdlPos F σ u)
                (G.lowerLeftPos F rf B k.val qStar.val σ s₁) := by
            by_cases hnf_u : G.IsNonFAdl F u
            · obtain ⟨_, hadl, hnF⟩ := (G.isNonFAdl_iff F u).1 hnf_u
              have hu_sub : u ∈ rf.subtreeVerts B := by
                have hm := Finset.max'_mem _ hUL_ne
                rw [G.mem_upperLeftVerts] at hm
                obtain ⟨t, ⟨_, hpt⟩, hmt⟩ := hm
                exact rf.subtreeVerts_subset_of_parent hpt hmt
              have hw_sub : w ∈ rf.subtreeVerts B :=
                G.subtreeVerts_convex hF_dep rf hu_sub (rf.self_mem_subtreeVerts B)
                  ((reachable_of_mem_subtreeVerts rf hu_sub).trans
                    (hF_reach u w (G.adlGraph_adj_iff.1 hadl).1))
                  (by change u.val ≤ u.val + 1; omega) hw_lt_B.le
              have hw_in_L : w ∈ G.leftChildVerts rf B k.val := by
                rw [hsub_eq, Finset.mem_insert] at hw_sub
                rcases hw_sub with heq | hmem
                · exact (ne_of_lt hw_lt_B heq).elim
                · rcases Finset.mem_union.1 hmem with hUL | hLO
                  · have hle := Finset.le_max' _ _ hUL
                    have : u.val + 1 ≤ u.val := hle; omega
                  · rcases Finset.mem_union.1 hLO with hL | hR
                    · exact hL
                    · rw [G.mem_rightChildVerts] at hR
                      obtain ⟨j, ⟨_, hpj⟩, hj⟩ := hR
                      exact (lt_asymm hw_lt_B (G.child_subtreeVerts_gt hF_dep rf
                        ((rf.mem_children_iff B _).2 hpj)
                        (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 hj)).elim
              have hL_ne : (G.leftChildVerts rf B k.val).Nonempty := ⟨w, hw_in_L⟩
              have hw_min : (G.leftChildVerts rf B k.val).min' hL_ne = w := by
                apply le_antisymm (Finset.min'_le _ w hw_in_L)
                have hlt := hUL_lt_LO u (Finset.max'_mem _ hUL_ne) _
                  (Finset.mem_union_left _ (Finset.min'_mem _ hL_ne))
                change u.val + 1 ≤ ((G.leftChildVerts rf B k.val).min' hL_ne).val
                have : u.val < ((G.leftChildVerts rf B k.val).min' hL_ne).val := hlt; omega
              have hsing : edgesULtoLO = {(u, w)} := by
                ext e; simp only [Finset.mem_singleton]
                constructor
                · intro he; exact (hUL_sub e he).1
                · rintro rfl
                  exact Finset.mem_filter.2 ⟨G.mem_depDirectedEdges.2
                    ⟨by change u.val < u.val + 1; omega, (G.adlGraph_adj_iff.1 hadl).1⟩,
                    Finset.max'_mem _ hUL_ne, Finset.mem_union_left _ hw_in_L⟩
              have hlp : G.lowerLeftPos F rf B k.val qStar.val σ s₁ = G.leftAdlPos F σ w := by
                rw [G.lowerLeftPos_eq, dite_eq_left hL_ne, hw_min]
              rw [hsing, Finset.sum_singleton, hlp,
                ← G.seamAdlCost_eq_edgeLengthOrZero hu_lt_n hadl hnF σ]
            · have hemp : edgesULtoLO = ∅ := by
                ext e; simp only [Finset.notMem_empty, iff_false]; intro he
                exact hnf_u (hUL_sub e he).2
              rw [hemp, Finset.sum_empty, G.seamAdlCost_neg hnf_u]
          rw [hnonFL_eq, hUL_eq, add_comm]
      · -- Case `0 < k` and `upperLeftVerts rf B k = ∅`:
        have hnot_mid : ¬ (0 < k.val ∧ (G.upperLeftVerts rf B k.val).Nonempty) :=
          fun h => hUL_ne h.2
        rw [dite_eq_right hnot_mid, add_zero]
        have hUL0 : UL = ∅ := Finset.not_nonempty_iff_eq_empty.1 hUL_ne
        have hedgesUL_emp : edgesULtoLO = ∅ := by ext e; simp [edgesULtoLO, hUL0]
        rw [hedgesUL_emp, Finset.sum_empty, zero_add]
        by_cases hcond : 0 < k.val ∧ G.IsNonFAdlLeft F B ∧
            ∃ h0 : 0 < B.val,
              (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B k.val
        · rw [dite_eq_left hcond]
          obtain ⟨_, hnflB, h0, hmem⟩ := hcond
          let u0 : Fin n := ⟨B.val - 1, by have := B.isLt; omega⟩
          obtain ⟨_, hnf_pred⟩ := (G.isNonFAdlLeft_iff F B).1 hnflB
          obtain ⟨hu0_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F u0).1 hnf_pred
          have hBeq : (⟨u0.val + 1, hu0_lt⟩ : Fin n) = B := Fin.ext (by dsimp [u0]; omega)
          have hsing : nonFL = {(u0, B)} := by
            ext e; simp only [Finset.mem_singleton]
            constructor
            · intro he; obtain ⟨h0', heq, _, _⟩ := hnonFL_sub e he; exact heq
            · rintro rfl
              have hdep_u0B : G.dependentGraph.Adj u0 B := by
                rw [← hBeq]; exact (G.adlGraph_adj_iff.1 hadl).1
              exact Finset.mem_filter.2 ⟨G.mem_depDirectedEdges.2
                ⟨by change B.val - 1 < B.val; omega, hdep_u0B⟩,
                Finset.mem_union_right _ (Finset.mem_union_left _ hmem), rfl,
                fun hp => hnF (by rw [hBeq]; exact (rf.adj_of_parent hp).symm)⟩
          have hseam := G.seamAdlCost_eq_edgeLengthOrZero hu0_lt hadl hnF σ
          rw [hBeq] at hseam
          rw [hsing, Finset.sum_singleton, ← hseam,
            G.leftAdlPos_eq_posL_zero hnflB (by omega) σ, hσB,
            BarStacking.posL_glueAtRight_lt qStar k s₁ s₂ ⟨0, by omega⟩ hk_pos]
        · rw [dite_eq_right hcond]
          have hemp : nonFL = ∅ := by
            ext e; simp only [Finset.notMem_empty, iff_false]; intro he
            obtain ⟨h0, _, hnflB, hmem⟩ := hnonFL_sub e he
            rcases Finset.mem_union.1 hmem with hUL | hLO
            · rw [hUL0] at hUL; exact Finset.notMem_empty _ hUL
            · rcases Finset.mem_union.1 hLO with hL | hR
              · exact hcond ⟨hk_pos, hnflB, h0, hL⟩
              · rw [G.mem_rightChildVerts] at hR
                obtain ⟨j, ⟨_, hpj⟩, hj⟩ := hR
                have hlt := G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpj)
                  (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 hj
                have : B.val < B.val - 1 := hlt; omega
          rw [hemp, Finset.sum_empty]
  -- Split `barIndepCost B (σ B)` across `s₁` and `s₂` (`qStar` has `indepBlockCostR = 0`).
  have hbarL_split :
      (∑ i : Fin (G.leftNeighbors B).length, G.indepBlockCostL B i ((σ B).posL i).val) =
      (∑ i : Fin k.val, G.indepBlockCostL B ⟨i.val, by omega⟩ (s₁.posL i).val) +
      (∑ t : Fin ((G.leftNeighbors B).length - k.val),
        G.indepBlockCostL B ⟨k.val + t.val, by omega⟩ (qStar.val + 1 + (s₂.posL t).val)) := by
    have hsplit : ∀ f : Fin (G.leftNeighbors B).length → ℝ,
        ∑ i : Fin (G.leftNeighbors B).length, f i =
        (∑ i : Fin k.val, f ⟨i.val, by omega⟩) +
        ∑ t : Fin ((G.leftNeighbors B).length - k.val), f ⟨k.val + t.val, by omega⟩ := by
      intro f
      have h1 : (Finset.univ : Finset (Fin (G.leftNeighbors B).length)) =
          ((Finset.univ : Finset (Fin k.val)).image
            fun i => (⟨i.val, by omega⟩ : Fin (G.leftNeighbors B).length)) ∪
          ((Finset.univ : Finset (Fin ((G.leftNeighbors B).length - k.val))).image
            fun t => (⟨k.val + t.val, by omega⟩ : Fin (G.leftNeighbors B).length)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
        by_cases h : i.val < k.val
        · exact Or.inl ⟨⟨i.val, h⟩, Fin.ext rfl⟩
        · exact Or.inr ⟨⟨i.val - k.val, by omega⟩, Fin.ext (by simp; omega)⟩
      have hd : Disjoint
          ((Finset.univ : Finset (Fin k.val)).image
            fun i => (⟨i.val, by omega⟩ : Fin (G.leftNeighbors B).length))
          ((Finset.univ : Finset (Fin ((G.leftNeighbors B).length - k.val))).image
            fun t => (⟨k.val + t.val, by omega⟩ : Fin (G.leftNeighbors B).length)) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi1 hi2
        obtain ⟨x, hx⟩ := hi1; obtain ⟨y, hy⟩ := hi2
        have h1' := congrArg Fin.val hx; have h2' := congrArg Fin.val hy; simp at h1' h2'; omega
      rw [h1, Finset.sum_union hd,
        Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h)),
        Finset.sum_image (fun a _ b _ h => Fin.ext (by
          have := congrArg Fin.val h; simp at this; omega))]
    rw [hsplit]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by
        rw [hσB, BarStacking.posL_glueAtRight_lt qStar k s₁ s₂ _ i.isLt]
    · exact Finset.sum_congr rfl fun t _ => by
        rw [hσB, BarStacking.posL_glueAtRight_ge qStar k s₁ s₂ _ (by simp)]
        have hsub : k.val + t.val - k.val = t.val := by omega
        simp only [hsub]
  have hbarR_split :
      (∑ j : Fin (G.rightNeighbors B).length, G.indepBlockCostR B j ((σ B).posR j).val) =
      (∑ j : Fin qStar.val, G.indepBlockCostR B ⟨j.val, by omega⟩ (s₁.posR j).val) +
      (∑ u : Fin ((G.rightNeighbors B).length - qStar.val - 1),
        G.indepBlockCostR B ⟨qStar.val + 1 + u.val, by omega⟩ (k.val + (s₂.posR u).val)) := by
    have hsplit : ∀ f : Fin (G.rightNeighbors B).length → ℝ,
        ∑ j : Fin (G.rightNeighbors B).length, f j =
        (∑ j : Fin qStar.val, f ⟨j.val, by omega⟩) + f qStar +
        ∑ u : Fin ((G.rightNeighbors B).length - qStar.val - 1),
          f ⟨qStar.val + 1 + u.val, by omega⟩ := by
      intro f
      have h1 : (Finset.univ : Finset (Fin (G.rightNeighbors B).length)) =
          ((Finset.univ : Finset (Fin qStar.val)).image
            fun j => (⟨j.val, by omega⟩ : Fin (G.rightNeighbors B).length)) ∪ {qStar} ∪
          ((Finset.univ : Finset (Fin ((G.rightNeighbors B).length - qStar.val - 1))).image
            fun u => (⟨qStar.val + 1 + u.val, by omega⟩ :
              Fin (G.rightNeighbors B).length)) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
          true_and, true_iff]
        rcases lt_trichotomy j.val qStar.val with h | h | h
        · exact Or.inl (Or.inl ⟨⟨j.val, h⟩, Fin.ext rfl⟩)
        · exact Or.inl (Or.inr (Fin.ext h))
        · exact Or.inr ⟨⟨j.val - qStar.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      have hd1 : Disjoint
          ((Finset.univ : Finset (Fin qStar.val)).image
            fun j => (⟨j.val, by omega⟩ : Fin (G.rightNeighbors B).length))
          {qStar} := by
        rw [Finset.disjoint_right]; intro j hj hmem
        rw [Finset.mem_singleton] at hj; rw [hj, Finset.mem_image] at hmem
        obtain ⟨x, _, hx⟩ := hmem
        have := congrArg Fin.val hx; simp at this; omega
      have hd2 : Disjoint
          (((Finset.univ : Finset (Fin qStar.val)).image
            fun j => (⟨j.val, by omega⟩ : Fin (G.rightNeighbors B).length)) ∪ {qStar})
          ((Finset.univ : Finset (Fin ((G.rightNeighbors B).length - qStar.val - 1))).image
            fun u => (⟨qStar.val + 1 + u.val, by omega⟩ :
              Fin (G.rightNeighbors B).length)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton] at hj1 hj2
        obtain ⟨u, hu⟩ := hj2
        rcases hj1 with ⟨x, hx⟩ | rfl
        · have h1' := congrArg Fin.val hx; have h2' := congrArg Fin.val hu; simp at h1' h2'; omega
        · have h2' := congrArg Fin.val hu; simp at h2'; omega
      rw [h1, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton,
        Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h)),
        Finset.sum_image (fun a _ b _ h => Fin.ext (by
          have := congrArg Fin.val h; simp at this; omega))]
    rw [hsplit]
    have hqStar0 : G.indepBlockCostR B qStar ((σ B).posR qStar).val = 0 := by
      rw [G.indepBlockCostR_eq]
      have hdep : G.dependentGraph.Adj B (G.rightNeighbors B)[qStar.val] := by
        rw [G.getElem_rightIdx B P hBP hadj]; exact hF_dep (rf.adj_of_parent hpar).symm
      exact propIte_neg ((G.dependentGraph_adj_iff_not_indep
        (G.mem_rightNeighbors.1 (List.getElem_mem qStar.isLt)).1).1 hdep).2 _ _
    rw [hqStar0, add_zero]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by
        rw [hσB, BarStacking.posR_glueAtRight_lt qStar k s₁ s₂ _ j.isLt]
    · exact Finset.sum_congr rfl fun u _ => by
        rw [hσB, BarStacking.posR_glueAtRight_gt qStar k s₁ s₂ _ (by dsimp; omega)]
        have hsub : qStar.val + 1 + u.val - qStar.val - 1 = u.val := by omega
        simp only [hsub]
  -- Combine `indepBlockCost*` with `childR`, `childLlo`, `childLhi`.
  have hR_comb :
      (∑ j : Fin qStar.val,
        let w := (G.rightNeighbors B)[j.val]'(by omega)
        if hpj : rf.parent w = some B then
          have hBw := G.mem_rightNeighbors.1 (List.getElem_mem _)
          G.depEdgeLambda B w hBw.1 hBw.2 (s₁.posR j).val
            (G.parentBlockPosPlus hF_dep rf w B hpj (σ w))
        else G.indepBlockCostR B ⟨j.val, by omega⟩ (s₁.posR j).val) =
      (∑ e ∈ childR, G.edgeLengthOrZero σ e) +
      ∑ j : Fin qStar.val, G.indepBlockCostR B ⟨j.val, by omega⟩ (s₁.posR j).val := by
    rw [hsum_childR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_; dsimp only
    by_cases hpj : rf.parent ((G.rightNeighbors B)[j.val]'(by omega)) = some B
    · rw [dite_eq_left hpj, dite_eq_left hpj]
      have hBw := G.mem_rightNeighbors.1
        (List.getElem_mem (by omega : j.val < (G.rightNeighbors B).length))
      have hind0 : G.indepBlockCostR B ⟨j.val, by omega⟩ (s₁.posR j).val = 0 := by
        rw [G.indepBlockCostR_eq]
        exact propIte_neg
          ((G.dependentGraph_adj_iff_not_indep hBw.1).1 (hF_dep (rf.adj_of_parent hpj))).2 _ _
      rw [hind0, add_zero]
    · rw [dite_eq_right hpj, dite_eq_right hpj, zero_add]
  have hLlo_comb :
      (∑ i : Fin k.val,
        let w := (G.leftNeighbors B)[i.val]'(by omega)
        if hpi : rf.parent w = some B then
          have hwB := G.mem_leftNeighbors.1 (List.getElem_mem _)
          G.depEdgeLambda w B hwB.1 hwB.2 (G.parentBlockPosPlus hF_dep rf w B hpi (σ w))
            (s₁.posL i).val
        else G.indepBlockCostL B ⟨i.val, by omega⟩ (s₁.posL i).val) =
      (∑ e ∈ childLlo, G.edgeLengthOrZero σ e) +
      ∑ i : Fin k.val, G.indepBlockCostL B ⟨i.val, by omega⟩ (s₁.posL i).val := by
    rw [hsum_childLlo, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; dsimp only
    by_cases hpi : rf.parent ((G.leftNeighbors B)[i.val]'(by omega)) = some B
    · rw [dite_eq_left hpi, dite_eq_left hpi]
      have hwB := G.mem_leftNeighbors.1
        (List.getElem_mem (by omega : i.val < (G.leftNeighbors B).length))
      have hind0 : G.indepBlockCostL B ⟨i.val, by omega⟩ (s₁.posL i).val = 0 := by
        rw [G.indepBlockCostL_eq]
        exact propIte_neg
          ((G.dependentGraph_adj_iff_not_indep hwB.1).1 (hF_dep (rf.adj_of_parent hpi).symm)).2
          _ _
      rw [hind0, add_zero]
    · rw [dite_eq_right hpi, dite_eq_right hpi, zero_add]
  have hLhi_comb :
      (∑ t : Fin ((G.leftNeighbors B).length - k.val),
        let i := k.val + t.val
        let w := (G.leftNeighbors B)[i]'(by omega)
        if hpi : rf.parent w = some B then
          have hwB := G.mem_leftNeighbors.1
            (List.getElem_mem (by omega : i < (G.leftNeighbors B).length))
          G.depEdgeLambda w B hwB.1 hwB.2
            (G.parentBlockPosPlus hF_dep rf w B hpi (σ w)) (qStar.val + 1 + (s₂.posL t).val)
        else G.indepBlockCostL B ⟨i, by omega⟩ (qStar.val + 1 + (s₂.posL t).val)) =
      (∑ e ∈ childLhi, G.edgeLengthOrZero σ e) +
      ∑ t : Fin ((G.leftNeighbors B).length - k.val),
        G.indepBlockCostL B ⟨k.val + t.val, by omega⟩ (qStar.val + 1 + (s₂.posL t).val) := by
    rw [hsum_childLhi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_; dsimp only
    by_cases hpt : rf.parent ((G.leftNeighbors B)[k.val + t.val]'(by omega)) = some B
    · rw [dite_eq_left hpt, dite_eq_left hpt]
      have hwB := G.mem_leftNeighbors.1
        (List.getElem_mem (by omega : k.val + t.val < (G.leftNeighbors B).length))
      have hind0 : G.indepBlockCostL B ⟨k.val + t.val, by omega⟩
          (qStar.val + 1 + (s₂.posL t).val) = 0 := by
        rw [G.indepBlockCostL_eq]
        exact propIte_neg
          ((G.dependentGraph_adj_iff_not_indep hwB.1).1 (hF_dep (rf.adj_of_parent hpt).symm)).2
          _ _
      rw [hind0, add_zero]
    · rw [dite_eq_right hpt, dite_eq_right hpt, zero_add]
  have hLhi_sub :
      (∑ x : Fin ((G.leftNeighbors B).length - k.val),
        let i := (G.leftNeighbors B).length - ((G.leftNeighbors B).length - k.val) + x.val
        let w := (G.leftNeighbors B)[i]'(by omega)
        if hpi : rf.parent w = some B then
          have hwB := G.mem_leftNeighbors.1
            (List.getElem_mem (by omega : i < (G.leftNeighbors B).length))
          G.depEdgeLambda w B hwB.1 hwB.2
            (G.parentBlockPosPlus hF_dep rf w B hpi (σ w))
            ((G.rightNeighbors B).length - ((G.rightNeighbors B).length - qStar.val - 1) +
              (s₂.posL x).val)
        else
          G.indepBlockCostL B ⟨i, by omega⟩
            ((G.rightNeighbors B).length - ((G.rightNeighbors B).length - qStar.val - 1) +
              (s₂.posL x).val)) =
      (∑ e ∈ childLhi, G.edgeLengthOrZero σ e) +
      ∑ t : Fin ((G.leftNeighbors B).length - k.val),
        G.indepBlockCostL B ⟨k.val + t.val, by omega⟩ (qStar.val + 1 + (s₂.posL t).val) := by
    rw [← hLhi_comb]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only; rw [hsub_len_R]
    have hfn : ∀ (m₁ m₂ : ℕ) (hm₁ : m₁ < (G.leftNeighbors B).length)
        (hm₂ : m₂ < (G.leftNeighbors B).length), m₁ = m₂ →
        (if hpi : rf.parent ((G.leftNeighbors B)[m₁]'hm₁) = some B then
          have hwB := G.mem_leftNeighbors.1 (List.getElem_mem hm₁)
          G.depEdgeLambda ((G.leftNeighbors B)[m₁]'hm₁) B hwB.1 hwB.2
            (G.parentBlockPosPlus hF_dep rf _ B hpi (σ _)) (qStar.val + 1 + (s₂.posL x).val)
        else G.indepBlockCostL B ⟨m₁, hm₁⟩ (qStar.val + 1 + (s₂.posL x).val)) =
        (if hpi : rf.parent ((G.leftNeighbors B)[m₂]'hm₂) = some B then
          have hwB := G.mem_leftNeighbors.1 (List.getElem_mem hm₂)
          G.depEdgeLambda ((G.leftNeighbors B)[m₂]'hm₂) B hwB.1 hwB.2
            (G.parentBlockPosPlus hF_dep rf _ B hpi (σ _)) (qStar.val + 1 + (s₂.posL x).val)
        else G.indepBlockCostL B ⟨m₂, hm₂⟩ (qStar.val + 1 + (s₂.posL x).val)) := by
      rintro m _ hm₁ hm₂ rfl; rfl
    exact hfn _ _ _ _ (by omega)
  have hadl_sub :
      (@dite _ ((G.leftNeighbors B).length - ((G.leftNeighbors B).length - k.val) = 0 ∧
          0 < (G.leftNeighbors B).length - k.val ∧ G.IsNonFAdlLeft F B ∧
          (G.upperLeftVerts rf B 1).Nonempty)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F ((G.upperLeftVerts rf B 1).max' h.2.2.2)
          (G.rightAdlPos F σ ((G.upperLeftVerts rf B 1).max' h.2.2.2))
          ((G.rightNeighbors B).length - ((G.rightNeighbors B).length - qStar.val - 1) +
            (s₂.posL ⟨0, h.2.1⟩).val))
        (fun _ => 0)) =
      (@dite _ (k.val = 0 ∧ 0 < (G.leftNeighbors B).length - k.val ∧ G.IsNonFAdlLeft F B ∧
          (G.upperLeftVerts rf B 1).Nonempty)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F ((G.upperLeftVerts rf B 1).max' h.2.2.2)
          (G.rightAdlPos F σ ((G.upperLeftVerts rf B 1).max' h.2.2.2))
          (qStar.val + 1 + (s₂.posL ⟨0, h.2.1⟩).val))
        (fun _ => 0)) := by
    by_cases h1 : k.val = 0 ∧ 0 < (G.leftNeighbors B).length - k.val ∧ G.IsNonFAdlLeft F B ∧
        (G.upperLeftVerts rf B 1).Nonempty
    · have h2 : (G.leftNeighbors B).length - ((G.leftNeighbors B).length - k.val) = 0 ∧
          0 < (G.leftNeighbors B).length - k.val ∧ G.IsNonFAdlLeft F B ∧
          (G.upperLeftVerts rf B 1).Nonempty := ⟨by omega, h1.2⟩
      rw [dite_eq_left h2, dite_eq_left h1, hsub_len_R]
    · have h2 : ¬ ((G.leftNeighbors B).length - ((G.leftNeighbors B).length - k.val) = 0 ∧
          0 < (G.leftNeighbors B).length - k.val ∧ G.IsNonFAdlLeft F B ∧
          (G.upperLeftVerts rf B 1).Nonempty) := fun h => h1 ⟨by omega, h.2⟩
      rw [dite_eq_right h2, dite_eq_right h1]
  rw [G.subtreeCostPlus_eq, G.lowerCostPlus_eq, G.upperLeftCostPlus_eq]; dsimp only
  rw [hLhi_sub, hadl_sub]
  simp only [hsub_len_L, hsub_len_R]
  rw [hsub_eq, Finset.sum_insert hB_not_U, Finset.sum_union hdisj_UL_LO, G.barIndepCost_eq,
    hbarL_split, hbarR_split, ← hsub_eq, hedges_part, Finset.sum_union hdisj_123,
    Finset.sum_union hdisj_12, G.sum_depEdgesIn_union_of_lt hUL_lt_LO σ,
    hsplit_R, Finset.sum_union hdisj_R, hsplit_L, Finset.sum_union hdisj_L2,
    Finset.sum_union hdisj_L1, hR_comb, hLlo_comb, hsum_nonFR]
  linarith [hseam_comb]

end LinkedBarChart

end Papers.arxiv_2511_16812
