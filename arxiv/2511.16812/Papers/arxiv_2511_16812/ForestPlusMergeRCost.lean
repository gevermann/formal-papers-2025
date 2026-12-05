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

public import Papers.arxiv_2511_16812.ForestPlusUpperRCost

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Subtree Cost Split at Left Parent `P < B` (`ForestPlusMergeRCost`)

Proves the exact cost decomposition `subtreeCostPlus_eq_lower_add_upperRight` expressing the
vertical-link cost of `subtreeVerts rf B` as the sum of `lowerCostPlus`, `upperRightCostPlus`,
the parent-bar independent cost, and the seam ADL cost (when applicable).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2511_16812

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-! ### 6. Exact Merge Identity for `P < B` (`subtreeOptPlus B k l r`) -/

/-- Exact cost decomposition of `subtreeCostPlus rf B σ` into `lowerCostPlus` and
`upperRightCostPlus` at parent block `pStar = leftIdx P B` placed at position `k`. -/
lemma subtreeCostPlus_eq_lower_add_upperRight [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) {B P : Fin n} (hpar : rf.parent B = some P) (hPB : P < B)
    (k : Fin ((G.rightNeighbors B).length + 1))
    (σ : G.ChartStacking)
    (s₁ : BarStacking
      (G.leftIdx P B hPB (G.dependentGraph_le (hF_dep (rf.adj_of_parent hpar)))).val
      k.val)
    (s₂ : BarStacking
      ((G.leftNeighbors B).length -
        (G.leftIdx P B hPB (G.dependentGraph_le (hF_dep (rf.adj_of_parent hpar)))).val - 1)
      ((G.rightNeighbors B).length - k.val))
    (hσB : σ B = BarStacking.glueAtLeft
      (G.leftIdx P B hPB (G.dependentGraph_le (hF_dep (rf.adj_of_parent hpar)))) k s₁ s₂) :
    let hadj := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpar))
    let pStar := G.leftIdx P B hPB hadj
    G.subtreeCostPlus rf B σ =
      G.lowerCostPlus hF_dep rf B pStar.val k.val (Nat.le_of_lt pStar.isLt)
        (Nat.le_of_lt_succ k.isLt) σ s₁ +
      G.upperRightCostPlus hF_dep rf B ((G.leftNeighbors B).length - pStar.val - 1)
        ((G.rightNeighbors B).length - k.val) (by omega) (Nat.sub_le _ _) σ s₂ +
      (@dite _ (0 < k.val ∧ (G.upperRightVerts rf B k.val).Nonempty)
        (Classical.propDecidable _)
        (fun h =>
          have hpos : 0 < ((G.upperRightVerts rf B k.val).min' h.2).val := by
            have hm := Finset.min'_mem _ h.2
            rw [G.mem_upperRightVerts] at hm
            obtain ⟨t, ⟨_, hpt⟩, hmt⟩ := hm
            have hlt := G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
              (G.mem_rightNeighbors.1 (List.getElem_mem t.isLt)).1 hmt
            have : B.val < ((G.upperRightVerts rf B k.val).min' h.2).val := hlt; omega
          G.seamAdlCost F ⟨((G.upperRightVerts rf B k.val).min' h.2).val - 1, by omega⟩
            (G.lowerRightPos F rf B pStar.val k.val σ s₁)
            (G.upperRightLeftPos F rf B ((G.rightNeighbors B).length - k.val) σ))
        (fun _ => 0)) := by
  intro hadj pStar
  have hpStar_lt : pStar.val < (G.leftNeighbors B).length := pStar.isLt
  have hk_lt : k.val ≤ (G.rightNeighbors B).length := Nat.le_of_lt_succ k.isLt
  have hp_not_child : ∀ i : Fin (G.leftNeighbors B).length,
      pStar.val ≤ i.val → rf.parent (G.leftNeighbors B)[i.val] ≠ some B := by
    intro i hi hci
    by_cases heq : i.val = pStar.val
    · have hw : (G.leftNeighbors B)[i.val] = P := by
        simp [heq, pStar]
      rw [hw] at hci
      have h1 := rf.idx_lt_of_parent hpar
      have h2 := rf.idx_lt_of_parent hci
      omega
    · have hgt : pStar.val < i.val := by omega
      have hlt_P : (G.leftNeighbors B)[i.val] < P := by
        have hdec := (List.pairwise_iff_getElem.1 (G.pairwise_gt_leftNeighbors B))
          pStar.val i.val pStar.isLt i.isLt hgt
        rwa [G.getElem_leftIdx P B hPB hadj] at hdec
      have hdep_i : G.dependentGraph.Adj (G.leftNeighbors B)[i.val] B :=
        hF_dep (rf.adj_of_parent hci).symm
      exact G.parent_is_highest_dep_left hF_nadl hF_dep rf hpar hPB hlt_P hdep_i
  have hhigh_indep : ∀ i : Fin (G.leftNeighbors B).length,
      pStar.val < i.val → ¬ G.dependentGraph.Adj (G.leftNeighbors B)[i.val] B := by
    intro i hi hdep_i
    have hdec := (List.pairwise_iff_getElem.1 (G.pairwise_gt_leftNeighbors B))
      pStar.val i.val pStar.isLt i.isLt hi
    rw [G.getElem_leftIdx P B hPB hadj] at hdec
    exact G.parent_is_highest_dep_left hF_nadl hF_dep rf hpar hPB hdec hdep_i
  let UL := G.leftChildVerts rf B pStar.val ∪ G.rightChildVerts rf B k.val
  let UR := G.upperRightVerts rf B k.val
  have hsub_eq : rf.subtreeVerts B = insert B (UL ∪ UR) := by
    ext x
    rw [rf.mem_subtreeVerts_iff_eq_or_child, Finset.mem_insert]
    refine or_congr_right ?_
    simp only [UL, UR, Finset.mem_union, G.mem_leftChildVerts, G.mem_rightChildVerts,
      G.mem_upperRightVerts]
    constructor
    · rintro ⟨c, hc, hxc⟩
      have hpc : rf.parent c = some B := (rf.mem_children_iff B c).1 hc
      have hadj_c : G.graph.Adj B c := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpc))
      rcases lt_trichotomy c B with hcB | heq | hBc
      · let i := G.leftIdx c B hcB hadj_c.symm
        have hi_lt : i.val < pStar.val := by
          by_contra hge; push Not at hge
          exact hp_not_child i hge (by simpa [i, G.getElem_leftIdx] using hpc)
        refine Or.inl (Or.inl ⟨i, ⟨hi_lt, ?_⟩, ?_⟩)
        · simpa [i, G.getElem_leftIdx] using hpc
        · simpa [i, G.getElem_leftIdx] using hxc
      · exact (G.graph.ne_of_adj hadj_c heq.symm).elim
      · let j := G.rightIdx B c hBc hadj_c
        by_cases hjk : j.val < k.val
        · refine Or.inl (Or.inr ⟨j, ⟨hjk, ?_⟩, ?_⟩)
          · simpa [j, G.getElem_rightIdx] using hpc
          · simpa [j, G.getElem_rightIdx] using hxc
        · refine Or.inr ⟨j, ⟨by omega, ?_⟩, ?_⟩
          · simpa [j, G.getElem_rightIdx] using hpc
          · simpa [j, G.getElem_rightIdx] using hxc
    · rintro ((⟨i, ⟨_, hpi⟩, hxi⟩ | ⟨j, ⟨_, hpj⟩, hxj⟩) |
        ⟨j, ⟨_, hpj⟩, hxj⟩)
      · exact ⟨(G.leftNeighbors B)[i.val], (rf.mem_children_iff B _).2 hpi, hxi⟩
      · exact ⟨(G.rightNeighbors B)[j.val], (rf.mem_children_iff B _).2 hpj, hxj⟩
      · exact ⟨(G.rightNeighbors B)[j.val], (rf.mem_children_iff B _).2 hpj, hxj⟩
  have hUL_lt_UR : ∀ x ∈ UL, ∀ y ∈ UR, x < y := by
    intro x hx y hy
    rw [G.mem_upperRightVerts] at hy
    obtain ⟨t, ⟨hkt, hpt⟩, hyt⟩ := hy
    have hBt := (G.mem_rightNeighbors.1 (List.getElem_mem t.isLt)).1
    rcases Finset.mem_union.1 hx with hxL | hxR
    · rw [G.mem_leftChildVerts] at hxL
      obtain ⟨i, ⟨_, hpi⟩, hxi⟩ := hxL
      exact (G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpi)
        (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hxi).trans
        (G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpt) hBt hyt)
    · rw [G.mem_rightChildVerts] at hxR
      obtain ⟨j, ⟨hjk, hpj⟩, hxj⟩ := hxR
      have hlt : (G.rightNeighbors B)[j.val] < (G.rightNeighbors B)[t.val] :=
        (List.pairwise_iff_getElem.1 (G.pairwise_lt_rightNeighbors B)) j.val t.val j.isLt t.isLt
          (by omega)
      exact G.disjoint_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpj)
        ((rf.mem_children_iff B _).2 hpt) hlt hxj hyt
  have hdisj_UL_UR : Disjoint UL UR := by
    rw [Finset.disjoint_left]; intro x hx hy; exact lt_irrefl x (hUL_lt_UR x hx x hy)
  have hB_not_U : B ∉ UL ∪ UR := by
    intro hB
    simp only [UL, UR, Finset.mem_union, G.mem_leftChildVerts, G.mem_rightChildVerts,
      G.mem_upperRightVerts] at hB
    rcases hB with (⟨i, ⟨_, hpi⟩, hBi⟩ | ⟨j, ⟨_, hpj⟩, hBj⟩) |
      ⟨j, ⟨_, hpj⟩, hBj⟩
    · exact rf.self_not_mem_child_subtreeVerts ((rf.mem_children_iff B _).2 hpi) hBi
    · exact rf.self_not_mem_child_subtreeVerts ((rf.mem_children_iff B _).2 hpj) hBj
    · exact rf.self_not_mem_child_subtreeVerts ((rf.mem_children_iff B _).2 hpj) hBj
  have hsub_len_L : (G.leftNeighbors B).length - ((G.leftNeighbors B).length - pStar.val - 1) =
      pStar.val + 1 := by omega
  have hsub_len_R : (G.rightNeighbors B).length - ((G.rightNeighbors B).length - k.val) =
    k.val := by
    omega
  -- Split `depEdgesIn (rf.subtreeVerts B)` into `UL`, `UR`, `UL × UR`, `UL → B`, and
  -- `B → (UL ∪ UR)`.
  let edgesLtoB := G.depDirectedEdges.filter fun e => e.1 ∈ UL ∧ e.2 = B
  let edgesBtoR := G.depDirectedEdges.filter fun e => e.1 = B ∧ e.2 ∈ UL ∪ UR
  let edgesULtoUR := G.depDirectedEdges.filter fun e => e.1 ∈ UL ∧ e.2 ∈ UR
  have hno_UR_to_B : ∀ e ∈ G.depDirectedEdges, e.1 ∈ UR → e.2 ≠ B := fun e he h1 h2 => by
    rw [G.mem_upperRightVerts] at h1
    obtain ⟨t, ⟨_, hpt⟩, ht1⟩ := h1
    have hBe1 := G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
      (G.mem_rightNeighbors.1 (List.getElem_mem t.isLt)).1 ht1
    exact lt_asymm hBe1 (h2 ▸ (G.mem_depDirectedEdges.1 he).1)
  have hedges_part : G.depEdgesIn (rf.subtreeVerts B) =
      G.depEdgesIn (UL ∪ UR) ∪ edgesLtoB ∪ edgesBtoR := by
    ext e
    simp only [G.mem_depEdgesIn, hsub_eq, edgesLtoB, edgesBtoR, Finset.mem_union,
      Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨he, h1 | h1, h2 | h2⟩
      · have hlt := (G.mem_depDirectedEdges.1 he).1
        rw [h1, h2] at hlt; exact (lt_irrefl B hlt).elim
      · exact Or.inr ⟨he, h1, h2⟩
      · rcases h1 with h1L | h1R
        · exact Or.inl (Or.inr ⟨he, h1L, h2⟩)
        · exact (hno_UR_to_B e he h1R h2).elim
      · exact Or.inl (Or.inl ⟨he, h1, h2⟩)
    · rintro ((⟨he, h1, h2⟩ | ⟨he, h1L, h2⟩) | ⟨he, h1, h2⟩)
      · exact ⟨he, Or.inr h1, Or.inr h2⟩
      · exact ⟨he, Or.inr (Or.inl h1L), Or.inl h2⟩
      · exact ⟨he, Or.inl h1, Or.inr h2⟩
  have hdisj_12 : Disjoint (G.depEdgesIn (UL ∪ UR)) edgesLtoB := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact hB_not_U ((Finset.mem_filter.1 h2).2.2 ▸ (G.mem_depEdgesIn.1 h1).2.2)
  have hdisj_123 : Disjoint (G.depEdgesIn (UL ∪ UR) ∪ edgesLtoB) edgesBtoR := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have he1B := (Finset.mem_filter.1 h2).2.1
    rcases Finset.mem_union.1 h1 with h | h
    · exact hB_not_U (he1B ▸ (G.mem_depEdgesIn.1 h).2.1)
    · have hlt := (G.mem_depDirectedEdges.1 (Finset.mem_filter.1 h).1).1
      rw [he1B, (Finset.mem_filter.1 h).2.2] at hlt
      exact lt_irrefl B hlt
  -- Partition `edgesLtoB` into `F`-children `i < pStar` plus optional non-`F` ADL `{B - 1, B}`.
  let childL := G.depDirectedEdges.filter fun e => e.1 ∈ UL ∧ e.2 = B ∧ rf.parent e.1 = some B
  let nonFL := G.depDirectedEdges.filter fun e =>
    e.1 ∈ UL ∧ e.2 = B ∧ rf.parent e.1 ≠ some B
  have hsplit_L : edgesLtoB = childL ∪ nonFL := by
    ext e; simp only [edgesLtoB, childL, nonFL, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj_L : Disjoint childL nonFL := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_filter.1 h2).2.2.2 (Finset.mem_filter.1 h1).2.2.2
  have hchildL_img : childL =
      ((Finset.univ : Finset (Fin pStar.val)).filter fun i =>
        rf.parent ((G.leftNeighbors B)[i.val]'(by omega)) = some B).image
        (fun i => ((G.leftNeighbors B)[i.val]'(by omega), B)) := by
    ext ⟨u, v⟩
    simp only [childL, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hdep, _, hv, hpu⟩
      rw [hv] at hdep
      obtain ⟨huB, hdep_adj⟩ := G.mem_depDirectedEdges.1 hdep
      have hadj_u := G.dependentGraph_le hdep_adj
      let i := G.leftIdx u B huB hadj_u
      have hi_lt : i.val < pStar.val := by
        by_contra hge; push Not at hge
        exact hp_not_child i hge (by simpa [i, G.getElem_leftIdx] using hpu)
      refine ⟨⟨i.val, hi_lt⟩, ?_, G.getElem_leftIdx u B huB hadj_u, hv.symm⟩
      simpa [i, G.getElem_leftIdx] using hpu
    · rintro ⟨i, hpi, hu, hv⟩
      rw [← hu, ← hv]
      have hiB := G.mem_leftNeighbors.1
        (List.getElem_mem (by omega : i.val < (G.leftNeighbors B).length))
      refine ⟨G.mem_depDirectedEdges.2 ⟨hiB.1, hF_dep (rf.adj_of_parent hpi).symm⟩,
        Finset.mem_union_left _ ((G.mem_leftChildVerts rf B pStar.val).2
          ⟨⟨i.val, by omega⟩, ⟨i.isLt, hpi⟩, rf.self_mem_subtreeVerts _⟩), rfl, hpi⟩
  have hsum_childL : ∑ e ∈ childL, G.edgeLengthOrZero σ e =
      ∑ i : Fin pStar.val,
        if hpi : rf.parent ((G.leftNeighbors B)[i.val]'(by omega)) = some B then
          have hwB := G.mem_leftNeighbors.1
            (List.getElem_mem (by omega : i.val < (G.leftNeighbors B).length))
          G.depEdgeLambda _ B hwB.1 hwB.2
            (G.parentBlockPosPlus hF_dep rf _ B hpi (σ _)) (s₁.posL i).val
        else 0 := by
    rw [hchildL_img, Finset.sum_image, Finset.sum_filter]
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
        rw [hidx, BarStacking.posL_glueAtLeft_lt pStar k s₁ s₂ _ i.isLt]
      · rw [ite_eq_right hpi, dite_eq_right hpi]
    · intro i₁ _ i₂ _ heq
      have hget : (G.leftNeighbors B)[i₁.val]'(by omega) =
          (G.leftNeighbors B)[i₂.val]'(by omega) := congrArg Prod.fst heq
      have hfin := (List.nodup_iff_injective_getElem.1 (G.nodup_leftNeighbors B))
        (show (G.leftNeighbors B)[(⟨i₁.val, by omega⟩ : Fin (G.leftNeighbors B).length).val] =
          (G.leftNeighbors B)[(⟨i₂.val, by omega⟩ : Fin (G.leftNeighbors B).length).val]
          from hget)
      have hv := congrArg Fin.val hfin
      exact Fin.ext hv
  have hsum_nonFL : ∑ e ∈ nonFL, G.edgeLengthOrZero σ e =
      (@dite _ (0 < pStar.val ∧ G.IsNonFAdlLeft F B ∧
          ∃ h0 : 0 < B.val,
            (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B pStar.val)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F ⟨B.val - 1, by omega⟩
          (G.rightAdlPos F σ ⟨B.val - 1, by omega⟩) (s₁.posL ⟨0, h.1⟩).val)
        (fun _ => 0)) := by
    by_cases hcond : 0 < pStar.val ∧ G.IsNonFAdlLeft F B ∧
        ∃ h0 : 0 < B.val, (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B pStar.val
    · rw [dite_eq_left hcond]
      obtain ⟨hp_pos, hnflB, h0, hmem⟩ := hcond
      obtain ⟨_, hnf_pred⟩ := (G.isNonFAdlLeft_iff F B).1 hnflB
      let u0 : Fin n := ⟨B.val - 1, by omega⟩
      obtain ⟨hpred_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F u0).1 hnf_pred
      have hBeq : (⟨u0.val + 1, hpred_lt⟩ : Fin n) = B := Fin.ext (by simp [u0]; omega)
      have hsing : nonFL = {(u0, B)} := by
        ext ⟨u, v⟩
        simp only [nonFL, Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hdep, huUL, hv, hnp⟩
          rw [hv] at hdep
          obtain ⟨huB, hdep_adj⟩ := G.mem_depDirectedEdges.1 hdep
          have hnF' : ¬ F.Adj u B := fun hF => by
            rcases rf.parent_of_adj hF with h1 | h2
            · rw [hpar] at h1
              have huP : u = P := Option.some.inj h1.symm
              rw [huP] at huUL
              rcases Finset.mem_union.1 huUL with huL | huR
              · rw [G.mem_leftChildVerts] at huL
                obtain ⟨i, ⟨_, hpi⟩, hPi⟩ := huL
                have h1' := rf.idx_lt_of_parent hpar
                have h2' := rf.idx_le_of_mem_subtreeVerts hPi
                have h3' := rf.idx_lt_of_parent hpi
                omega
              · rw [G.mem_rightChildVerts] at huR
                obtain ⟨j, ⟨_, hpj⟩, hPj⟩ := huR
                exact lt_asymm hPB (G.child_subtreeVerts_gt hF_dep rf
                  ((rf.mem_children_iff B _).2 hpj)
                  (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 hPj)
            · exact hnp h2
          have hadl' := G.adl_of_dep_not_F hF_nadl hdep_adj hnF'
          rcases (G.adlGraph_adj_iff.1 hadl').2 with h1 | h2
          · dsimp only at h1; exact ⟨Fin.ext (by dsimp [u0]; omega), hv⟩
          · dsimp only at h2; have : u.val < B.val := huB; omega
        · rintro ⟨hu, hv⟩
          rw [hu, hv]
          have hdep_u0B : G.dependentGraph.Adj u0 B := by
            rw [← hBeq]; exact (G.adlGraph_adj_iff.1 hadl).1
          refine ⟨G.mem_depDirectedEdges.2 ⟨by change B.val - 1 < B.val; omega, hdep_u0B⟩,
            Finset.mem_union_left _ hmem, rfl, fun h => hnF (by
              rw [hBeq]; exact (rf.adj_of_parent h).symm)⟩
      have hseam := G.seamAdlCost_eq_edgeLengthOrZero hpred_lt hadl hnF σ
      rw [hBeq] at hseam
      rw [hsing, Finset.sum_singleton, ← hseam]
      have hlenL : 0 < (G.leftNeighbors B).length := lt_trans hp_pos pStar.isLt
      rw [G.leftAdlPos_eq_posL_zero hnflB hlenL σ, hσB,
        BarStacking.posL_glueAtLeft_lt pStar k s₁ s₂ ⟨0, hlenL⟩ hp_pos]
    · rw [dite_eq_right hcond]
      have hemp : nonFL = ∅ := by
        ext ⟨u, v⟩
        simp only [nonFL, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hdep, huUL, hv, hnp⟩
        rw [hv] at hdep
        obtain ⟨huB, hdep_adj⟩ := G.mem_depDirectedEdges.1 hdep
        have hnF' : ¬ F.Adj u B := fun hF => by
          rcases rf.parent_of_adj hF with h1 | h2
          · rw [hpar] at h1
            have huP : u = P := Option.some.inj h1.symm
            rw [huP] at huUL
            rcases Finset.mem_union.1 huUL with huL | huR
            · rw [G.mem_leftChildVerts] at huL
              obtain ⟨i, ⟨_, hpi⟩, hPi⟩ := huL
              have h1' := rf.idx_lt_of_parent hpar
              have h2' := rf.idx_le_of_mem_subtreeVerts hPi
              have h3' := rf.idx_lt_of_parent hpi
              omega
            · rw [G.mem_rightChildVerts] at huR
              obtain ⟨j, ⟨_, hpj⟩, hPj⟩ := huR
              exact lt_asymm hPB (G.child_subtreeVerts_gt hF_dep rf
                ((rf.mem_children_iff B _).2 hpj)
                (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 hPj)
          · exact hnp h2
        have hadl' := G.adl_of_dep_not_F hF_nadl hdep_adj hnF'
        rcases (G.adlGraph_adj_iff.1 hadl').2 with h1 | h2
        · dsimp only at h1
          have h0 : 0 < B.val := by omega
          have hu_eq : u = ⟨B.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hu1_lt : u.val + 1 < n := by have := B.isLt; omega
          have hBeq : (⟨u.val + 1, hu1_lt⟩ : Fin n) = B := Fin.ext (by dsimp; omega)
          have hnf_u : G.IsNonFAdl F u := (G.isNonFAdl_iff F u).2
            ⟨hu1_lt, by rw [hBeq]; exact hadl', by rw [hBeq]; exact hnF'⟩
          have hnflB : G.IsNonFAdlLeft F B := (G.isNonFAdlLeft_iff F B).2
            ⟨h0, by rwa [← hu_eq]⟩
          have hu_in_L : u ∈ G.leftChildVerts rf B pStar.val := by
            rcases Finset.mem_union.1 huUL with hL | hR
            · exact hL
            · rw [G.mem_rightChildVerts] at hR
              obtain ⟨j, ⟨_, hpj⟩, huj⟩ := hR
              exact (lt_asymm huB (G.child_subtreeVerts_gt hF_dep rf
                ((rf.mem_children_iff B _).2 hpj)
                (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 huj)).elim
          have hp_pos : 0 < pStar.val := by
            rw [G.mem_leftChildVerts] at hu_in_L
            obtain ⟨i, ⟨hip, _⟩, _⟩ := hu_in_L; omega
          exact hcond ⟨hp_pos, hnflB, h0, hu_eq ▸ hu_in_L⟩
        · have : u.val < B.val := huB; omega
      rw [hemp, Finset.sum_empty]
  -- Partition `edgesBtoR` into `childR_lo` (`j < k`), `childR_hi` (`j ≥ k`), and `nonFR`.
  let childRlo := G.depDirectedEdges.filter fun e =>
    e.1 = B ∧ e.2 ∈ UL ∧ rf.parent e.2 = some B
  let childRhi := G.depDirectedEdges.filter fun e =>
    e.1 = B ∧ e.2 ∈ UR ∧ rf.parent e.2 = some B
  let nonFR := G.depDirectedEdges.filter fun e =>
    e.1 = B ∧ e.2 ∈ UL ∪ UR ∧ rf.parent e.2 ≠ some B
  have hsplit_R : edgesBtoR = childRlo ∪ childRhi ∪ nonFR := by
    ext e
    simp only [edgesBtoR, childRlo, childRhi, nonFR, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj_R1 : Disjoint childRlo childRhi := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact Finset.disjoint_left.1 hdisj_UL_UR (Finset.mem_filter.1 h1).2.2.1
      (Finset.mem_filter.1 h2).2.2.1
  have hdisj_R2 : Disjoint (childRlo ∪ childRhi) nonFR := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have hnp := (Finset.mem_filter.1 h2).2.2.2
    rcases Finset.mem_union.1 h1 with h | h
    · exact hnp (Finset.mem_filter.1 h).2.2.2
    · exact hnp (Finset.mem_filter.1 h).2.2.2
  have hsum_childRlo : ∑ e ∈ childRlo, G.edgeLengthOrZero σ e =
      ∑ j : Fin k.val,
        if hpj : rf.parent ((G.rightNeighbors B)[j.val]'(by omega)) = some B then
          have hBw := G.mem_rightNeighbors.1
            (List.getElem_mem (by omega : j.val < (G.rightNeighbors B).length))
          G.depEdgeLambda B _ hBw.1 hBw.2 (s₁.posR j).val
            (G.parentBlockPosPlus hF_dep rf _ B hpj (σ _))
        else 0 := by
    have himg : childRlo =
        ((Finset.univ : Finset (Fin k.val)).filter fun j =>
          rf.parent ((G.rightNeighbors B)[j.val]'(by omega)) = some B).image
          (fun j => (B, (G.rightNeighbors B)[j.val]'(by omega))) := by
      ext ⟨u, v⟩
      simp only [childRlo, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hdep, hu, hvUL, hpv⟩
        rw [hu] at hdep
        obtain ⟨hBv, hdep_adj⟩ := G.mem_depDirectedEdges.1 hdep
        have hadj_v := G.dependentGraph_le hdep_adj
        let j := G.rightIdx B v hBv hadj_v
        have hjk : j.val < k.val := by
          by_contra hge; push Not at hge
          have hvUR : v ∈ UR :=
            (G.mem_upperRightVerts rf B k.val).2 ⟨j, ⟨by omega, by simpa [j,
              G.getElem_rightIdx] using hpv⟩,
            by simpa [j, G.getElem_rightIdx] using rf.self_mem_subtreeVerts v⟩
          exact Finset.disjoint_left.1 hdisj_UL_UR hvUL hvUR
        refine ⟨⟨j.val, hjk⟩, ?_, hu.symm, G.getElem_rightIdx B v hBv hadj_v⟩
        simpa [j, G.getElem_rightIdx] using hpv
      · rintro ⟨j, hpj, hu, hv⟩
        rw [← hu, ← hv]
        have hBj := G.mem_rightNeighbors.1
          (List.getElem_mem (by omega : j.val < (G.rightNeighbors B).length))
        refine ⟨G.mem_depDirectedEdges.2 ⟨hBj.1, hF_dep (rf.adj_of_parent hpj)⟩, rfl,
          Finset.mem_union_right _ ((G.mem_rightChildVerts rf B k.val).2
            ⟨⟨j.val, by omega⟩, ⟨j.isLt, hpj⟩, rf.self_mem_subtreeVerts _⟩), hpj⟩
    rw [himg, Finset.sum_image, Finset.sum_filter]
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
        rw [hidx, BarStacking.posR_glueAtLeft_lt pStar k s₁ s₂ _ j.isLt]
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
  have hsum_childRhi : ∑ e ∈ childRhi, G.edgeLengthOrZero σ e =
      ∑ u : Fin ((G.rightNeighbors B).length - k.val),
        let j := k.val + u.val
        let w := (G.rightNeighbors B)[j]'(by omega)
        if hpj : rf.parent w = some B then
          have hBw := G.mem_rightNeighbors.1
            (List.getElem_mem (by omega : j < (G.rightNeighbors B).length))
          G.depEdgeLambda B w hBw.1 hBw.2 (pStar.val + 1 + (s₂.posR u).val)
            (G.parentBlockPosPlus hF_dep rf w B hpj (σ w))
        else 0 := by
    have himg : childRhi =
        ((Finset.univ : Finset (Fin ((G.rightNeighbors B).length - k.val))).filter fun u =>
          rf.parent ((G.rightNeighbors B)[k.val + u.val]'(by omega)) = some B).image
          (fun u => (B, (G.rightNeighbors B)[k.val + u.val]'(by omega))) := by
      ext ⟨a, v⟩
      simp only [childRhi, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hdep, ha, hvUR, hpv⟩
        rw [ha] at hdep
        obtain ⟨hBv, hdep_adj⟩ := G.mem_depDirectedEdges.1 hdep
        have hadj_v := G.dependentGraph_le hdep_adj
        let j := G.rightIdx B v hBv hadj_v
        have hkj : k.val ≤ j.val := by
          by_contra hlt; push Not at hlt
          have hvUL : v ∈ UL := Finset.mem_union_right _ ((G.mem_rightChildVerts rf B k.val).2
            ⟨j, ⟨by omega, by simpa [j, G.getElem_rightIdx] using hpv⟩,
              by simpa [j, G.getElem_rightIdx] using rf.self_mem_subtreeVerts v⟩)
          exact Finset.disjoint_left.1 hdisj_UL_UR hvUL hvUR
        refine ⟨⟨j.val - k.val, by omega⟩, ?_, ha.symm, ?_⟩
        · have hj_eq : k.val + (j.val - k.val) = j.val := by omega
          simpa [hj_eq, j, G.getElem_rightIdx] using hpv
        · have hj_eq : k.val + (j.val - k.val) = j.val := by omega
          simp [hj_eq, j]
      · rintro ⟨u, hpu, ha, hv⟩
        rw [← ha, ← hv]
        have hBu := G.mem_rightNeighbors.1 (List.getElem_mem (by omega : k.val +
          u.val < (G.rightNeighbors B).length))
        refine ⟨G.mem_depDirectedEdges.2 ⟨hBu.1, hF_dep (rf.adj_of_parent hpu)⟩, rfl,
          (G.mem_upperRightVerts rf B k.val).2
            ⟨⟨k.val + u.val, by omega⟩, ⟨by dsimp; omega, hpu⟩,
              rf.self_mem_subtreeVerts _⟩, hpu⟩
    rw [himg, Finset.sum_image, Finset.sum_filter]
    · refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only
      by_cases hpu : rf.parent ((G.rightNeighbors B)[k.val + u.val]'(by omega)) = some B
      · rw [ite_eq_left hpu, dite_eq_left hpu]
        have hBw := G.mem_rightNeighbors.1 (List.getElem_mem (by omega : k.val +
          u.val < (G.rightNeighbors B).length))
        rw [G.edgeLengthOrZero_eq_depEdgeLambda σ hBw.1 hBw.2,
          G.parentBlockPosPlus_of_lt hF_dep rf hpu hBw.1 hBw.2, hσB]
        have hidx : G.rightIdx B ((G.rightNeighbors B)[k.val + u.val]'(by omega)) hBw.1 hBw.2 =
            ⟨k.val + u.val, by omega⟩ :=
          (List.nodup_iff_injective_getElem.1 (G.nodup_rightNeighbors B))
            (G.getElem_rightIdx B _ hBw.1 hBw.2)
        rw [hidx, BarStacking.posR_glueAtLeft_ge pStar k s₁ s₂ _ (by simp)]
        have hsub : k.val + u.val - k.val = u.val := by omega
        simp only [hsub]
      · rw [ite_eq_right hpu, dite_eq_right hpu]
    · intro u₁ _ u₂ _ heq
      have hget : (G.rightNeighbors B)[k.val + u₁.val]'(by omega) =
          (G.rightNeighbors B)[k.val + u₂.val]'(by omega) := congrArg Prod.snd heq
      have hfin := (List.nodup_iff_injective_getElem.1 (G.nodup_rightNeighbors B))
        (show (G.rightNeighbors B)[(⟨k.val + u₁.val, by omega⟩ : Fin _).val] =
          (G.rightNeighbors B)[(⟨k.val + u₂.val, by omega⟩ : Fin _).val] from hget)
      have hv := congrArg Fin.val hfin; simp at hv; exact Fin.ext (by omega)
  -- Cross-edges `edgesULtoUR` plus `nonFR` match the lower/upper closing-ADL terms plus seam_mid!
  have hseam_comb :
      (∑ e ∈ edgesULtoUR, G.edgeLengthOrZero σ e) +
      (∑ e ∈ nonFR, G.edgeLengthOrZero σ e) =
      (@dite _ (0 < k.val ∧ G.IsNonFAdl F B ∧
          ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B k.val)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F B (s₁.posR ⟨0, h.1⟩).val
          (G.leftAdlPos F σ ⟨B.val + 1, h.2.2.choose⟩))
        (fun _ => 0)) +
      (@dite _ (k.val = 0 ∧ 0 < (G.rightNeighbors B).length - k.val ∧ G.IsNonFAdl F B ∧
          (G.upperRightVerts rf B 1).Nonempty)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F B (pStar.val + 1 + (s₂.posR ⟨0, h.2.1⟩).val)
          (G.leftAdlPos F σ ((G.upperRightVerts rf B 1).min' h.2.2.2)))
        (fun _ => 0)) +
      (@dite _ (0 < k.val ∧ (G.upperRightVerts rf B k.val).Nonempty)
        (Classical.propDecidable _)
        (fun h =>
          have hpos : 0 < ((G.upperRightVerts rf B k.val).min' h.2).val := by
            have hm := Finset.min'_mem _ h.2
            rw [G.mem_upperRightVerts] at hm
            obtain ⟨t, ⟨_, hpt⟩, hmt⟩ := hm
            have hlt := G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
              (G.mem_rightNeighbors.1 (List.getElem_mem t.isLt)).1 hmt
            have : B.val < ((G.upperRightVerts rf B k.val).min' h.2).val := hlt; omega
          G.seamAdlCost F ⟨((G.upperRightVerts rf B k.val).min' h.2).val - 1, by omega⟩
            (G.lowerRightPos F rf B pStar.val k.val σ s₁)
            (G.upperRightLeftPos F rf B ((G.rightNeighbors B).length - k.val) σ))
        (fun _ => 0)) := by
    -- Helper: any edge in `nonFR` must be `(B, B + 1)` with `IsNonFAdl F B`.
    have hnonFR_sub : ∀ e ∈ nonFR, ∃ hB : B.val + 1 < n,
        e = (B, ⟨B.val + 1, hB⟩) ∧ G.IsNonFAdl F B ∧
          (⟨B.val + 1, hB⟩ : Fin n) ∈ UL ∪ UR := by
      intro e he
      obtain ⟨hdep, he1, he2, hnp⟩ := Finset.mem_filter.1 he
      obtain ⟨hlt, hdep_adj⟩ := G.mem_depDirectedEdges.1 hdep
      have hnF : ¬ F.Adj B e.2 := fun hF => by
        rcases rf.parent_of_adj hF with h1 | h2
        · exact hnp h1
        · rw [hpar] at h2
          have he2P : e.2 = P := Option.some.inj h2.symm
          exact lt_asymm hPB (he1 ▸ he2P ▸ hlt)
      have hadl := G.adl_of_dep_not_F hF_nadl (he1 ▸ hdep_adj) hnF
      rcases (G.adlGraph_adj_iff.1 hadl).2 with h1 | h2
      · have hB : B.val + 1 < n := by omega
        have he2_eq : e.2 = ⟨B.val + 1, hB⟩ := Fin.ext (by change e.2.val = B.val + 1; omega)
        exact ⟨hB, Prod.ext he1 he2_eq,
          (G.isNonFAdl_iff F B).2 ⟨hB, he2_eq ▸ hadl, he2_eq ▸ hnF⟩, he2_eq ▸ he2⟩
      · have : B.val < e.2.val := he1 ▸ hlt; omega
    by_cases hk0 : k.val = 0
    · -- Case `k = 0`: `rightChildVerts B 0 = ∅`, `edgesULtoUR = ∅`, `nonFR` matches upper ADL.
      have hR0 : G.rightChildVerts rf B k.val = ∅ := hk0 ▸ G.rightChildVerts_zero rf B
      have hedgesUL_emp : edgesULtoUR = ∅ := by
        ext e; simp only [edgesULtoUR, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hdep, he1, he2⟩
        simp only [UL, hR0, Finset.union_empty] at he1
        have he1_lt_B : e.1 < B := by
          rw [G.mem_leftChildVerts] at he1
          obtain ⟨i, ⟨_, hpi⟩, h1i⟩ := he1
          exact G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpi)
            (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 h1i
        have hB_lt_e2 : B < e.2 := by
          rw [G.mem_upperRightVerts] at he2
          obtain ⟨t, ⟨_, hpt⟩, h2t⟩ := he2
          exact G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
            (G.mem_rightNeighbors.1 (List.getElem_mem t.isLt)).1 h2t
        have hnF : ¬ F.Adj e.1 e.2 := fun hF => by
          rw [G.mem_leftChildVerts] at he1; rw [G.mem_upperRightVerts] at he2
          obtain ⟨i, ⟨_, hpi⟩, h1i⟩ := he1; obtain ⟨t, ⟨_, hpt⟩, h2t⟩ := he2
          have hne : (G.leftNeighbors B)[i.val] ≠ (G.rightNeighbors B)[t.val] :=
            ne_of_lt ((G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1.trans
              (G.mem_rightNeighbors.1 (List.getElem_mem t.isLt)).1)
          exact rf.not_adj_between_distinct_children ((rf.mem_children_iff B _).2 hpi)
            ((rf.mem_children_iff B _).2 hpt) hne h1i h2t hF
        have hadl := G.adl_of_dep_not_F hF_nadl (G.mem_depDirectedEdges.1 hdep).2 hnF
        rcases (G.adlGraph_adj_iff.1 hadl).2 with h1 | h2
        · have : e.1.val < B.val := he1_lt_B; have : B.val < e.2.val := hB_lt_e2; omega
        · have : e.1.val < e.2.val := (G.mem_depDirectedEdges.1 hdep).1; omega
      have hnot_lo : ¬ (0 < k.val ∧ G.IsNonFAdl F B ∧
          ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B k.val) :=
        fun h => by have := h.1; omega
      have hnot_mid : ¬ (0 < k.val ∧ (G.upperRightVerts rf B k.val).Nonempty) :=
        fun h => by have := h.1; omega
      rw [hedgesUL_emp, Finset.sum_empty, zero_add,
        dite_eq_right hnot_lo, dite_eq_right hnot_mid, zero_add, add_zero]
      by_cases hcond : k.val = 0 ∧ 0 < (G.rightNeighbors B).length - k.val ∧ G.IsNonFAdl F B ∧
          (G.upperRightVerts rf B 1).Nonempty
      · rw [dite_eq_left hcond]
        obtain ⟨_, hRpos, hnfB, hne1⟩ := hcond
        obtain ⟨hB_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F B).1 hnfB
        have hmin1 := G.min_upperRightVerts_one_eq_succ hF_dep hF_reach rf B hnfB hne1
        have hsing : nonFR = {(B, ⟨B.val + 1, hB_lt⟩)} := by
          ext e; simp only [Finset.mem_singleton]
          constructor
          · intro he; obtain ⟨hB', heq, _, _⟩ := hnonFR_sub e he; exact heq
          · rintro rfl
            have hmem1 : (⟨B.val + 1, hB_lt⟩ : Fin n) ∈ UR := by
              have hm := Finset.min'_mem _ hne1; rw [hmin1] at hm
              rw [G.mem_upperRightVerts] at hm ⊢
              obtain ⟨t, ⟨ht1, hpt⟩, hmt⟩ := hm; exact ⟨t, ⟨by omega, hpt⟩, hmt⟩
            exact Finset.mem_filter.2 ⟨G.mem_depDirectedEdges.2
              ⟨by change B.val < B.val + 1; omega, (G.adlGraph_adj_iff.1 hadl).1⟩,
              rfl, Finset.mem_union_right _ hmem1, fun hp => hnF (rf.adj_of_parent hp)⟩
        rw [hsing, Finset.sum_singleton, hmin1,
          ← G.seamAdlCost_eq_edgeLengthOrZero hB_lt hadl hnF σ,
          G.rightAdlPos_eq_posR_zero hnfB (by omega) σ, hσB,
          BarStacking.posR_glueAtLeft_ge pStar k s₁ s₂ ⟨0, by omega⟩ (by omega)]
        simp [hk0]
      · rw [dite_eq_right hcond]
        have hemp : nonFR = ∅ := by
          ext e; simp only [Finset.notMem_empty, iff_false]; intro he
          obtain ⟨hB, heq, hnfB, hmem⟩ := hnonFR_sub e he
          have hmemUR : (⟨B.val + 1, hB⟩ : Fin n) ∈ UR := by
            rcases Finset.mem_union.1 hmem with hL | hR
            · simp only [UL, hR0, Finset.union_empty, G.mem_leftChildVerts] at hL
              obtain ⟨i, ⟨_, hpi⟩, hi⟩ := hL
              have hlt := G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpi)
                (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hi
              have : B.val + 1 < B.val := hlt; omega
            · exact hR
          obtain ⟨_, hadl, hnF⟩ := (G.isNonFAdl_iff F B).1 hnfB
          obtain ⟨hlen, hget0⟩ := G.getElem_rightNeighbors_zero_of_succ
            (G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1)
          have hpar0 : rf.parent (G.rightNeighbors B)[0] ≠ some B := fun hp =>
            hnF (hget0 ▸ rf.adj_of_parent hp)
          have hUR_eq : UR = G.upperRightVerts rf B 1 := by
            change G.upperRightVerts rf B k.val = _; rw [hk0]
            exact G.upperRightVerts_pred_of_not_child rf B hlen hpar0
          exact hcond ⟨hk0, by omega, hnfB, ⟨⟨B.val + 1, hB⟩, hUR_eq ▸ hmemUR⟩⟩
        rw [hemp, Finset.sum_empty]
    · -- Case `0 < k`: upper closing ADL is `0`; `edgesULtoUR + nonFR` = lower ADL + seam_mid.
      have hk_pos : 0 < k.val := by omega
      have hnot_up : ¬ (k.val = 0 ∧ 0 < (G.rightNeighbors B).length - k.val ∧
          G.IsNonFAdl F B ∧ (G.upperRightVerts rf B 1).Nonempty) := fun h => hk0 h.1
      rw [dite_eq_right hnot_up, add_zero]
      by_cases hUR_ne : (G.upperRightVerts rf B k.val).Nonempty
      · have hmid : 0 < k.val ∧ (G.upperRightVerts rf B k.val).Nonempty := ⟨hk_pos, hUR_ne⟩
        rw [dite_eq_left hmid]
        let w := (G.upperRightVerts rf B k.val).min' hUR_ne
        have hB_lt_w : B < w := by
          have hm := Finset.min'_mem _ hUR_ne
          rw [G.mem_upperRightVerts] at hm
          obtain ⟨t, ⟨_, hpt⟩, hmt⟩ := hm
          exact G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
            (G.mem_rightNeighbors.1 (List.getElem_mem t.isLt)).1 hmt
        have hw_pos : 0 < w.val := by have : B.val < w.val := hB_lt_w; omega
        let u : Fin n := ⟨w.val - 1, by omega⟩
        have hu_lt_n : u.val + 1 < n := by simp [u]; omega
        have hu_succ : (⟨u.val + 1, hu_lt_n⟩ : Fin n) = w := Fin.ext (by simp [u]; omega)
        have hUL_sub : ∀ e ∈ edgesULtoUR, e = (u, w) ∧ G.IsNonFAdl F u := by
          intro e he
          obtain ⟨hdep, he1, he2⟩ := Finset.mem_filter.1 he
          obtain ⟨hlt, hdep_adj⟩ := G.mem_depDirectedEdges.1 hdep
          have he1_not : e.1 ∉ UR := Finset.disjoint_left.1 hdisj_UL_UR he1
          have hnF : ¬ F.Adj e.2 e.1 := fun hF => by
            rw [G.mem_upperRightVerts] at he2
            obtain ⟨t, ⟨hkt, hpt⟩, het⟩ := he2
            rcases Finset.mem_union.1 he1 with h1L | h1R
            · rw [G.mem_leftChildVerts] at h1L
              obtain ⟨i, ⟨_, hpi⟩, hei⟩ := h1L
              have hne : (G.rightNeighbors B)[t.val] ≠ (G.leftNeighbors B)[i.val] := ne_of_gt
                ((G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1.trans
                  (G.mem_rightNeighbors.1 (List.getElem_mem t.isLt)).1)
              exact rf.not_adj_between_distinct_children ((rf.mem_children_iff B _).2 hpt)
                ((rf.mem_children_iff B _).2 hpi) hne het hei hF
            · rw [G.mem_rightChildVerts] at h1R
              obtain ⟨j, ⟨hjk, hpj⟩, hej⟩ := h1R
              have hne : (G.rightNeighbors B)[t.val] ≠ (G.rightNeighbors B)[j.val] := fun h => by
                have hv := congrArg Fin.val
                  ((List.nodup_iff_injective_getElem.1 (G.nodup_rightNeighbors B)) h)
                omega
              exact rf.not_adj_between_distinct_children ((rf.mem_children_iff B _).2 hpt)
                ((rf.mem_children_iff B _).2 hpj) hne het hej hF
          have hbd := G.boundary_nonFAdl_of_convex hF_nadl hF_reach hUR_ne
            (fun z hz => by
              rw [G.mem_upperRightVerts] at hz
              obtain ⟨t, ⟨_, hpt⟩, hzt⟩ := hz
              exact reachable_of_mem_subtreeVerts rf (rf.subtreeVerts_subset_of_parent hpt hzt))
            (fun a ha b hb z hz h1 h2 => G.upperRightVerts_convex hF_dep rf B k.val ha hb hz h1 h2)
            he2 he1_not hdep_adj.symm hnF
          rcases hbd with ⟨he2_eq, hdn⟩ | ⟨_, hup⟩
          · have he2_w : e.2 = w := he2_eq
            have he1_u : e.1 = u := Fin.ext (by simp [u, ← he2_w]; omega)
            refine ⟨Prod.ext he1_u he2_w, (G.isNonFAdl_iff F u).2 ⟨hu_lt_n, ?_, ?_⟩⟩
            · exact G.adlGraph_adj_iff.2 ⟨by rw [hu_succ, ← he1_u, ← he2_w]; exact hdep_adj,
              Or.inl rfl⟩
            · intro hF; rw [hu_succ, ← he1_u, ← he2_w] at hF; exact hnF hF.symm
          · have : e.1.val < e.2.val := hlt; omega
        have huL_pos_eq : G.upperRightLeftPos F rf B ((G.rightNeighbors B).length - k.val) σ =
            G.leftAdlPos F σ w := by
          rw [G.upperRightLeftPos_eq]; dsimp only
          rw [hsub_len_R, dite_eq_right (fun h => hk0 h.1), dite_eq_left hUR_ne]
        rw [huL_pos_eq]
        -- Case split on whether `u = B` (so `w = B + 1`) or `B < u`!
        by_cases huB : u = B
        · have huB_val : w.val - 1 = B.val := by
            have h := congrArg Fin.val huB; dsimp [u] at h; exact h
          have hB_lt_n : B.val + 1 < n := huB ▸ hu_lt_n
          have hw_succ : w = ⟨B.val + 1, hB_lt_n⟩ :=
            Fin.ext (by change w.val = B.val + 1; omega)
          have hR_empty : G.rightChildVerts rf B k.val = ∅ := by
            ext z; simp only [Finset.notMem_empty, iff_false]; intro hz
            have hz_lt_w := hUL_lt_UR z (Finset.mem_union_right _ hz) w (Finset.min'_mem _ hUR_ne)
            rw [G.mem_rightChildVerts] at hz
            obtain ⟨j, ⟨_, hpj⟩, hzj⟩ := hz
            have hBz := G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpj)
              (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 hzj
            have : B.val < z.val := hBz; have : z.val < w.val := hz_lt_w; omega
          have hedgesUL_emp : edgesULtoUR = ∅ := by
            ext e; simp only [Finset.notMem_empty, iff_false]; intro he
            have ⟨heq, _⟩ := hUL_sub e he
            have he1 := (Finset.mem_filter.1 he).2.1
            rw [heq] at he1; change u ∈ UL at he1; rw [huB] at he1
            rcases Finset.mem_union.1 he1 with hL | hR
            · rw [G.mem_leftChildVerts] at hL
              obtain ⟨i, ⟨_, hpi⟩, hBi⟩ := hL
              exact lt_irrefl B (G.child_subtreeVerts_lt hF_dep rf
                ((rf.mem_children_iff B _).2 hpi)
                (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hBi)
            · rw [hR_empty] at hR; exact Finset.notMem_empty _ hR
          have hnot_lo : ¬ (0 < k.val ∧ G.IsNonFAdl F B ∧
              ∃ hB : B.val + 1 < n,
                (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B k.val) :=
            fun h => by rw [hR_empty] at h; exact Finset.notMem_empty _ h.2.2.choose_spec
          rw [hedgesUL_emp, Finset.sum_empty, zero_add, dite_eq_right hnot_lo, zero_add]
          by_cases hnfB : G.IsNonFAdl F B
          · obtain ⟨_, hadl, hnF⟩ := (G.isNonFAdl_iff F B).1 hnfB
            have hsing : nonFR = {(B, w)} := by
              ext e; simp only [Finset.mem_singleton]
              constructor
              · intro he; obtain ⟨hB', heq, _, _⟩ := hnonFR_sub e he; rw [hw_succ]; exact heq
              · rintro rfl
                exact Finset.mem_filter.2 ⟨G.mem_depDirectedEdges.2
                  ⟨hB_lt_w, hw_succ.symm ▸ (G.adlGraph_adj_iff.1 hadl).1⟩,
                  rfl, Finset.mem_union_right _ (Finset.min'_mem _ hUR_ne),
                  fun hp => hnF (hw_succ ▸ rf.adj_of_parent hp)⟩
            have hrp : G.lowerRightPos F rf B pStar.val k.val σ s₁ =
                (s₁.posR ⟨0, hk_pos⟩).val := by
              rw [G.lowerRightPos_eq, hR_empty, dite_eq_right Finset.not_nonempty_empty,
                dite_eq_left ⟨hk_pos, hnfB⟩]
            change ∑ e ∈ nonFR, G.edgeLengthOrZero σ e = G.seamAdlCost F u _ _
            rw [hsing, Finset.sum_singleton, hrp, huB, hw_succ,
              ← G.seamAdlCost_eq_edgeLengthOrZero hB_lt_n hadl hnF σ,
              G.rightAdlPos_eq_posR_zero hnfB (by omega) σ, hσB,
              BarStacking.posR_glueAtLeft_lt pStar k s₁ s₂ ⟨0, by omega⟩ hk_pos]
          · have hemp : nonFR = ∅ := by
              ext e; simp only [Finset.notMem_empty, iff_false]; intro he
              exact hnfB (hnonFR_sub e he).2.2.1
            change ∑ e ∈ nonFR, G.edgeLengthOrZero σ e = G.seamAdlCost F u _ _
            rw [hemp, Finset.sum_empty, huB, G.seamAdlCost_neg hnfB]
        · -- Case `B < u`: `nonFR` matches lower closing ADL, `edgesULtoUR` matches seam_mid!
          have hB_lt_u : B < u := lt_of_le_of_ne
            (by change B.val ≤ w.val - 1; have : B.val < w.val := hB_lt_w; omega) (Ne.symm huB)
          have hnonFR_eq : ∑ e ∈ nonFR, G.edgeLengthOrZero σ e =
              (@dite _ (0 < k.val ∧ G.IsNonFAdl F B ∧
                  ∃ hB : B.val + 1 < n,
                    (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B k.val)
                (Classical.propDecidable _)
                (fun h => G.seamAdlCost F B (s₁.posR ⟨0, h.1⟩).val
                  (G.leftAdlPos F σ ⟨B.val + 1, h.2.2.choose⟩))
                (fun _ => 0)) := by
            by_cases hcond : 0 < k.val ∧ G.IsNonFAdl F B ∧
                ∃ hB : B.val + 1 < n,
                  (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B k.val
            · rw [dite_eq_left hcond]
              obtain ⟨_, hnfB, hB, hmem⟩ := hcond
              obtain ⟨_, hadl, hnF⟩ := (G.isNonFAdl_iff F B).1 hnfB
              have hsing : nonFR = {(B, ⟨B.val + 1, hB⟩)} := by
                ext e; simp only [Finset.mem_singleton]
                constructor
                · intro he; obtain ⟨hB', heq, _, _⟩ := hnonFR_sub e he; exact heq
                · rintro rfl
                  exact Finset.mem_filter.2 ⟨G.mem_depDirectedEdges.2
                    ⟨by change B.val < B.val + 1; omega, (G.adlGraph_adj_iff.1 hadl).1⟩,
                    rfl, Finset.mem_union_left _ (Finset.mem_union_right _ hmem),
                    fun hp => hnF (rf.adj_of_parent hp)⟩
              rw [hsing, Finset.sum_singleton, ← G.seamAdlCost_eq_edgeLengthOrZero hB hadl hnF σ,
                G.rightAdlPos_eq_posR_zero hnfB (by omega) σ, hσB,
                BarStacking.posR_glueAtLeft_lt pStar k s₁ s₂ ⟨0, by omega⟩ hk_pos]
            · rw [dite_eq_right hcond]
              have hemp : nonFR = ∅ := by
                ext e; simp only [Finset.notMem_empty, iff_false]; intro he
                obtain ⟨hB, _, hnfB, hmem⟩ := hnonFR_sub e he
                rcases Finset.mem_union.1 hmem with hUL | hUR
                · rcases Finset.mem_union.1 hUL with hL | hR
                  · rw [G.mem_leftChildVerts] at hL
                    obtain ⟨i, ⟨_, hpi⟩, hi⟩ := hL
                    have hlt := G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpi)
                      (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hi
                    have : B.val + 1 < B.val := hlt; omega
                  · exact hcond ⟨hk_pos, hnfB, hB, hR⟩
                · have hle := Finset.min'_le _ _ hUR
                  have : w.val ≤ B.val + 1 := hle
                  have : B.val < w.val - 1 := hB_lt_u; omega
              rw [hemp, Finset.sum_empty]
          have hUL_eq : ∑ e ∈ edgesULtoUR, G.edgeLengthOrZero σ e =
              G.seamAdlCost F u (G.lowerRightPos F rf B pStar.val k.val σ s₁)
                (G.leftAdlPos F σ w) := by
            by_cases hnf_u : G.IsNonFAdl F u
            · obtain ⟨_, hadl, hnF⟩ := (G.isNonFAdl_iff F u).1 hnf_u
              have hadl' : G.adlGraph.Adj u w := hu_succ ▸ hadl
              have hw_sub : w ∈ rf.subtreeVerts B := by
                have hm := Finset.min'_mem _ hUR_ne
                rw [G.mem_upperRightVerts] at hm
                obtain ⟨t, ⟨_, hpt⟩, hmt⟩ := hm
                exact rf.subtreeVerts_subset_of_parent hpt hmt
              have hu_sub : u ∈ rf.subtreeVerts B :=
                G.subtreeVerts_convex hF_dep rf (rf.self_mem_subtreeVerts B) hw_sub
                  ((reachable_of_mem_subtreeVerts rf hw_sub).trans
                    (hF_reach w u (G.adlGraph_adj_iff.1 hadl').1.symm))
                  hB_lt_u.le (by change w.val - 1 ≤ w.val; omega)
              have hu_in_R : u ∈ G.rightChildVerts rf B k.val := by
                rw [hsub_eq, Finset.mem_insert] at hu_sub
                rcases hu_sub with heq | hmem
                · exact (ne_of_gt hB_lt_u heq).elim
                · rcases Finset.mem_union.1 hmem with hUL | hUR
                  · rcases Finset.mem_union.1 hUL with hL | hR
                    · rw [G.mem_leftChildVerts] at hL
                      obtain ⟨i, ⟨_, hpi⟩, hi⟩ := hL
                      exact (lt_asymm hB_lt_u (G.child_subtreeVerts_lt hF_dep rf
                        ((rf.mem_children_iff B _).2 hpi)
                        (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hi)).elim
                    · exact hR
                  · have hle := Finset.min'_le _ _ hUR
                    have : w.val ≤ w.val - 1 := hle; omega
              have hR_ne : (G.rightChildVerts rf B k.val).Nonempty := ⟨u, hu_in_R⟩
              have hu_max : (G.rightChildVerts rf B k.val).max' hR_ne = u := by
                apply le_antisymm _ (Finset.le_max' _ u hu_in_R)
                have hlt := hUL_lt_UR _ (Finset.mem_union_right _ (Finset.max'_mem _ hR_ne)) w
                  (Finset.min'_mem _ hUR_ne)
                change ((G.rightChildVerts rf B k.val).max' hR_ne).val ≤ w.val - 1
                have : ((G.rightChildVerts rf B k.val).max' hR_ne).val < w.val := hlt; omega
              have hsing : edgesULtoUR = {(u, w)} := by
                ext e; simp only [Finset.mem_singleton]
                constructor
                · intro he; exact (hUL_sub e he).1
                · rintro rfl
                  exact Finset.mem_filter.2 ⟨G.mem_depDirectedEdges.2
                    ⟨by change w.val - 1 < w.val; omega, (G.adlGraph_adj_iff.1 hadl').1⟩,
                    Finset.mem_union_right _ hu_in_R, Finset.min'_mem _ hUR_ne⟩
              have hrp : G.lowerRightPos F rf B pStar.val k.val σ s₁ = G.rightAdlPos F σ u := by
                rw [G.lowerRightPos_eq, dite_eq_left hR_ne, hu_max]
              rw [hsing, Finset.sum_singleton, hrp, ← hu_succ,
                ← G.seamAdlCost_eq_edgeLengthOrZero hu_lt_n hadl hnF σ]
            · have hemp : edgesULtoUR = ∅ := by
                ext e; simp only [Finset.notMem_empty, iff_false]; intro he
                exact hnf_u (hUL_sub e he).2
              rw [hemp, Finset.sum_empty, G.seamAdlCost_neg hnf_u]
          rw [hnonFR_eq, hUL_eq, add_comm]
      · -- Case `0 < k` and `upperRightVerts rf B k = ∅`:
        have hnot_mid : ¬ (0 < k.val ∧ (G.upperRightVerts rf B k.val).Nonempty) :=
          fun h => hUR_ne h.2
        rw [dite_eq_right hnot_mid, add_zero]
        have hUR0 : UR = ∅ := Finset.not_nonempty_iff_eq_empty.1 hUR_ne
        have hedgesUL_emp : edgesULtoUR = ∅ := by ext e; simp [edgesULtoUR, hUR0]
        rw [hedgesUL_emp, Finset.sum_empty, zero_add]
        by_cases hcond : 0 < k.val ∧ G.IsNonFAdl F B ∧
            ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B k.val
        · rw [dite_eq_left hcond]
          obtain ⟨_, hnfB, hB, hmem⟩ := hcond
          obtain ⟨_, hadl, hnF⟩ := (G.isNonFAdl_iff F B).1 hnfB
          have hsing : nonFR = {(B, ⟨B.val + 1, hB⟩)} := by
            ext e; simp only [Finset.mem_singleton]
            constructor
            · intro he; obtain ⟨hB', heq, _, _⟩ := hnonFR_sub e he; exact heq
            · rintro rfl
              exact Finset.mem_filter.2 ⟨G.mem_depDirectedEdges.2
                ⟨by change B.val < B.val + 1; omega, (G.adlGraph_adj_iff.1 hadl).1⟩,
                rfl, Finset.mem_union_left _ (Finset.mem_union_right _ hmem),
                fun hp => hnF (rf.adj_of_parent hp)⟩
          rw [hsing, Finset.sum_singleton, ← G.seamAdlCost_eq_edgeLengthOrZero hB hadl hnF σ,
            G.rightAdlPos_eq_posR_zero hnfB (by omega) σ, hσB,
            BarStacking.posR_glueAtLeft_lt pStar k s₁ s₂ ⟨0, by omega⟩ hk_pos]
        · rw [dite_eq_right hcond]
          have hemp : nonFR = ∅ := by
            ext e; simp only [Finset.notMem_empty, iff_false]; intro he
            obtain ⟨hB, _, hnfB, hmem⟩ := hnonFR_sub e he
            rw [hUR0, Finset.union_empty] at hmem
            rcases Finset.mem_union.1 hmem with hL | hR
            · rw [G.mem_leftChildVerts] at hL
              obtain ⟨i, ⟨_, hpi⟩, hi⟩ := hL
              have hlt := G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpi)
                (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hi
              have : B.val + 1 < B.val := hlt; omega
            · exact hcond ⟨hk_pos, hnfB, hB, hR⟩
          rw [hemp, Finset.sum_empty]
  -- Split `barIndepCost B (σ B)` into `i < pStar`, `pStar` (0 since dependent!), `i > pStar`,
  -- and `j < k`, `j ≥ k`.
  have hbarL_split :
      (∑ i : Fin (G.leftNeighbors B).length, G.indepBlockCostL B i ((σ B).posL i).val) =
      (∑ i : Fin pStar.val,
        G.indepBlockCostL B ⟨i.val,
          lt_of_lt_of_le i.isLt (Nat.le_of_lt pStar.isLt)⟩ (s₁.posL i).val) +
      (∑ t : Fin ((G.leftNeighbors B).length - pStar.val - 1),
        G.indepBlockCostL B ⟨pStar.val + 1 + t.val, by omega⟩ (k.val + (s₂.posL t).val)) := by
    have hsplit : ∀ f : Fin (G.leftNeighbors B).length → ℝ,
        ∑ i : Fin (G.leftNeighbors B).length, f i =
        (∑ i : Fin pStar.val, f ⟨i.val, by omega⟩) +
        f pStar +
        ∑ t : Fin ((G.leftNeighbors B).length - pStar.val - 1), f ⟨pStar.val + 1 +
          t.val, by omega⟩ := by
      intro f
      have h1 : (Finset.univ : Finset (Fin (G.leftNeighbors B).length)) =
          ((Finset.univ : Finset (Fin pStar.val)).image fun i => ⟨i.val, by omega⟩) ∪
          {pStar} ∪
          ((Finset.univ : Finset (Fin ((G.leftNeighbors B).length - pStar.val - 1))).image
            fun t => ⟨pStar.val + 1 + t.val, by omega⟩) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
          true_and, true_iff]
        rcases lt_trichotomy i.val pStar.val with h | h | h
        · exact Or.inl (Or.inl ⟨⟨i.val, h⟩, Fin.ext rfl⟩)
        · exact Or.inl (Or.inr (Fin.ext h))
        · exact Or.inr ⟨⟨i.val - pStar.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      have hd1 : Disjoint
          ((Finset.univ : Finset (Fin pStar.val)).image fun i : Fin pStar.val =>
            (⟨i.val, by omega⟩ : Fin (G.leftNeighbors B).length)) {pStar} := by
        rw [Finset.disjoint_left]; intro i hi hp'
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hi hp'
        obtain ⟨x, hx⟩ := hi; subst hp'; have := congrArg Fin.val hx; simp at this; omega
      have hd2 : Disjoint
          (((Finset.univ : Finset (Fin pStar.val)).image fun i : Fin pStar.val =>
            (⟨i.val, by omega⟩ : Fin (G.leftNeighbors B).length)) ∪ {pStar})
          ((Finset.univ : Finset (Fin ((G.leftNeighbors B).length - pStar.val - 1))).image
            fun t => (⟨pStar.val + 1 + t.val, by omega⟩ : Fin (G.leftNeighbors B).length)) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton] at hi1 hi2
        obtain ⟨t, ht⟩ := hi2
        rcases hi1 with ⟨x, hx⟩ | rfl
        · have h1' := congrArg Fin.val hx; have h2' := congrArg Fin.val ht; simp at h1' h2'; omega
        · have h2' := congrArg Fin.val ht; simp at h2'; omega
      rw [h1, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton,
        Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h)),
        Finset.sum_image (fun a _ b _ h => Fin.ext (by
          have := congrArg Fin.val h; simp at this; omega))]
    rw [hsplit]
    have hpStar0 : G.indepBlockCostL B pStar ((σ B).posL pStar).val = 0 := by
      rw [G.indepBlockCostL_eq]
      have hdep : G.dependentGraph.Adj (G.leftNeighbors B)[pStar.val] B := by
        rw [G.getElem_leftIdx P B hPB hadj]; exact hF_dep (rf.adj_of_parent hpar)
      exact propIte_neg ((G.dependentGraph_adj_iff_not_indep
        (G.mem_leftNeighbors.1 (List.getElem_mem pStar.isLt)).1).1 hdep).2 _ _
    rw [hpStar0, add_zero]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by
        rw [hσB, BarStacking.posL_glueAtLeft_lt pStar k s₁ s₂ _ i.isLt]
    · exact Finset.sum_congr rfl fun t _ => by
        rw [hσB, BarStacking.posL_glueAtLeft_gt pStar k s₁ s₂ _ (by dsimp; omega)]
        have hsub : pStar.val + 1 + t.val - pStar.val - 1 = t.val := by omega
        simp only [hsub]
  have hbarR_split :
      (∑ j : Fin (G.rightNeighbors B).length, G.indepBlockCostR B j ((σ B).posR j).val) =
      (∑ j : Fin k.val,
        G.indepBlockCostR B ⟨j.val,
          lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩ (s₁.posR j).val) +
      (∑ u : Fin ((G.rightNeighbors B).length - k.val),
        G.indepBlockCostR B ⟨k.val + u.val, by omega⟩ (pStar.val + 1 + (s₂.posR u).val)) := by
    have hsplit : ∀ f : Fin (G.rightNeighbors B).length → ℝ,
        ∑ j : Fin (G.rightNeighbors B).length, f j =
        (∑ j : Fin k.val, f ⟨j.val, by omega⟩) +
        ∑ u : Fin ((G.rightNeighbors B).length - k.val), f ⟨k.val + u.val, by omega⟩ := by
      intro f
      have h1 : (Finset.univ : Finset (Fin (G.rightNeighbors B).length)) =
          ((Finset.univ : Finset (Fin k.val)).image fun j => ⟨j.val, by omega⟩) ∪
          ((Finset.univ : Finset (Fin ((G.rightNeighbors B).length - k.val))).image
            fun u => ⟨k.val + u.val, by omega⟩) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
        by_cases hjk : j.val < k.val
        · exact Or.inl ⟨⟨j.val, hjk⟩, Fin.ext rfl⟩
        · exact Or.inr ⟨⟨j.val - k.val, by omega⟩, Fin.ext (by simp; omega)⟩
      have hd : Disjoint
          ((Finset.univ : Finset (Fin k.val)).image fun j : Fin k.val =>
            (⟨j.val, by omega⟩ : Fin (G.rightNeighbors B).length))
          ((Finset.univ : Finset (Fin ((G.rightNeighbors B).length - k.val))).image
            fun u => (⟨k.val + u.val, by omega⟩ : Fin (G.rightNeighbors B).length)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj1 hj2
        obtain ⟨x, hx⟩ := hj1; obtain ⟨u, hu⟩ := hj2
        have h1' := congrArg Fin.val hx; have h2' := congrArg Fin.val hu; simp at h1' h2'; omega
      rw [h1, Finset.sum_union hd,
        Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h)),
        Finset.sum_image (fun a _ b _ h => Fin.ext (by
          have := congrArg Fin.val h; simp at this; omega))]
    rw [hsplit]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by
        rw [hσB, BarStacking.posR_glueAtLeft_lt pStar k s₁ s₂ _ j.isLt]
    · exact Finset.sum_congr rfl fun u _ => by
        rw [hσB, BarStacking.posR_glueAtLeft_ge pStar k s₁ s₂ _ (by simp)]
        have hsub : k.val + u.val - k.val = u.val := by omega
        simp only [hsub]
  -- Combine `indepBlockCost*` with `childL`, `childRlo`, `childRhi` using `indepBlockCost = 0` on
  -- children.
  have hL_comb :
      (∑ i : Fin pStar.val,
        let w := (G.leftNeighbors B)[i.val]'(by omega)
        if hpi : rf.parent w = some B then
          have hwB := G.mem_leftNeighbors.1 (List.getElem_mem _)
          G.depEdgeLambda w B hwB.1 hwB.2 (G.parentBlockPosPlus hF_dep rf w B hpi (σ w))
            (s₁.posL i).val
        else G.indepBlockCostL B ⟨i.val, by omega⟩ (s₁.posL i).val) =
      (∑ e ∈ childL, G.edgeLengthOrZero σ e) +
      ∑ i : Fin pStar.val, G.indepBlockCostL B ⟨i.val, by omega⟩ (s₁.posL i).val := by
    rw [hsum_childL, ← Finset.sum_add_distrib]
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
  have hRlo_comb :
      (∑ j : Fin k.val,
        let w := (G.rightNeighbors B)[j.val]'(by omega)
        if hpj : rf.parent w = some B then
          have hBw := G.mem_rightNeighbors.1 (List.getElem_mem _)
          G.depEdgeLambda B w hBw.1 hBw.2 (s₁.posR j).val
            (G.parentBlockPosPlus hF_dep rf w B hpj (σ w))
        else G.indepBlockCostR B ⟨j.val, by omega⟩ (s₁.posR j).val) =
      (∑ e ∈ childRlo, G.edgeLengthOrZero σ e) +
      ∑ j : Fin k.val, G.indepBlockCostR B ⟨j.val, by omega⟩ (s₁.posR j).val := by
    rw [hsum_childRlo, ← Finset.sum_add_distrib]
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
  have hRhi_comb :
      (∑ u : Fin ((G.rightNeighbors B).length - k.val),
        let j := k.val + u.val
        let w := (G.rightNeighbors B)[j]'(by omega)
        if hpj : rf.parent w = some B then
          have hBw := G.mem_rightNeighbors.1
            (List.getElem_mem (by omega : j < (G.rightNeighbors B).length))
          G.depEdgeLambda B w hBw.1 hBw.2 (pStar.val + 1 + (s₂.posR u).val)
            (G.parentBlockPosPlus hF_dep rf w B hpj (σ w))
        else G.indepBlockCostR B ⟨j, by omega⟩ (pStar.val + 1 + (s₂.posR u).val)) =
      (∑ e ∈ childRhi, G.edgeLengthOrZero σ e) +
      ∑ u : Fin ((G.rightNeighbors B).length - k.val),
        G.indepBlockCostR B ⟨k.val + u.val, by omega⟩ (pStar.val + 1 + (s₂.posR u).val) := by
    rw [hsum_childRhi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_; dsimp only
    by_cases hpu : rf.parent ((G.rightNeighbors B)[k.val + u.val]'(by omega)) = some B
    · rw [dite_eq_left hpu, dite_eq_left hpu]
      have hBw := G.mem_rightNeighbors.1 (List.getElem_mem (by omega : k.val +
        u.val < (G.rightNeighbors B).length))
      have hind0 : G.indepBlockCostR B ⟨k.val + u.val, by omega⟩
          (pStar.val + 1 + (s₂.posR u).val) = 0 := by
        rw [G.indepBlockCostR_eq]
        exact propIte_neg
          ((G.dependentGraph_adj_iff_not_indep hBw.1).1 (hF_dep (rf.adj_of_parent hpu))).2 _ _
      rw [hind0, add_zero]
    · rw [dite_eq_right hpu, dite_eq_right hpu, zero_add]
  have hRhi_sub :
      (∑ x : Fin ((G.rightNeighbors B).length - k.val),
        let j := (G.rightNeighbors B).length - ((G.rightNeighbors B).length - k.val) + x.val
        let w := (G.rightNeighbors B)[j]'(by omega)
        if hpj : rf.parent w = some B then
          have hBw := G.mem_rightNeighbors.1
            (List.getElem_mem (by omega : j < (G.rightNeighbors B).length))
          G.depEdgeLambda B w hBw.1 hBw.2
            ((G.leftNeighbors B).length - ((G.leftNeighbors B).length - pStar.val - 1) +
              (s₂.posR x).val)
            (G.parentBlockPosPlus hF_dep rf w B hpj (σ w))
        else
          G.indepBlockCostR B ⟨j, by omega⟩
            ((G.leftNeighbors B).length - ((G.leftNeighbors B).length - pStar.val - 1) +
              (s₂.posR x).val)) =
      (∑ e ∈ childRhi, G.edgeLengthOrZero σ e) +
      ∑ u : Fin ((G.rightNeighbors B).length - k.val),
        G.indepBlockCostR B ⟨k.val + u.val, by omega⟩ (pStar.val + 1 + (s₂.posR u).val) := by
    rw [← hRhi_comb]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only; rw [hsub_len_L]
    have hfn : ∀ (m₁ m₂ : ℕ) (hm₁ : m₁ < (G.rightNeighbors B).length)
        (hm₂ : m₂ < (G.rightNeighbors B).length), m₁ = m₂ →
        (if hpj : rf.parent ((G.rightNeighbors B)[m₁]'hm₁) = some B then
          have hBw := G.mem_rightNeighbors.1 (List.getElem_mem hm₁)
          G.depEdgeLambda B ((G.rightNeighbors B)[m₁]'hm₁) hBw.1 hBw.2
            (pStar.val + 1 + (s₂.posR x).val) (G.parentBlockPosPlus hF_dep rf _ B hpj (σ _))
        else G.indepBlockCostR B ⟨m₁, hm₁⟩ (pStar.val + 1 + (s₂.posR x).val)) =
        (if hpj : rf.parent ((G.rightNeighbors B)[m₂]'hm₂) = some B then
          have hBw := G.mem_rightNeighbors.1 (List.getElem_mem hm₂)
          G.depEdgeLambda B ((G.rightNeighbors B)[m₂]'hm₂) hBw.1 hBw.2
            (pStar.val + 1 + (s₂.posR x).val) (G.parentBlockPosPlus hF_dep rf _ B hpj (σ _))
        else G.indepBlockCostR B ⟨m₂, hm₂⟩ (pStar.val + 1 + (s₂.posR x).val)) := by
      rintro m _ hm₁ hm₂ rfl; rfl
    exact hfn _ _ _ _ (by omega)
  have hadl_sub :
      (@dite _ ((G.rightNeighbors B).length - ((G.rightNeighbors B).length - k.val) = 0 ∧
          0 < (G.rightNeighbors B).length - k.val ∧ G.IsNonFAdl F B ∧
          (G.upperRightVerts rf B 1).Nonempty)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F B
          ((G.leftNeighbors B).length - ((G.leftNeighbors B).length - pStar.val - 1) +
            (s₂.posR ⟨0, h.2.1⟩).val)
          (G.leftAdlPos F σ ((G.upperRightVerts rf B 1).min' h.2.2.2)))
        (fun _ => 0)) =
      (@dite _ (k.val = 0 ∧ 0 < (G.rightNeighbors B).length - k.val ∧ G.IsNonFAdl F B ∧
          (G.upperRightVerts rf B 1).Nonempty)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F B (pStar.val + 1 + (s₂.posR ⟨0, h.2.1⟩).val)
          (G.leftAdlPos F σ ((G.upperRightVerts rf B 1).min' h.2.2.2)))
        (fun _ => 0)) := by
    by_cases h1 : k.val = 0 ∧ 0 < (G.rightNeighbors B).length - k.val ∧ G.IsNonFAdl F B ∧
        (G.upperRightVerts rf B 1).Nonempty
    · have h2 : (G.rightNeighbors B).length - ((G.rightNeighbors B).length - k.val) = 0 ∧
          0 < (G.rightNeighbors B).length - k.val ∧ G.IsNonFAdl F B ∧
          (G.upperRightVerts rf B 1).Nonempty := ⟨by omega, h1.2⟩
      rw [dite_eq_left h2, dite_eq_left h1, hsub_len_L]
    · have h2 : ¬ ((G.rightNeighbors B).length - ((G.rightNeighbors B).length - k.val) = 0 ∧
          0 < (G.rightNeighbors B).length - k.val ∧ G.IsNonFAdl F B ∧
          (G.upperRightVerts rf B 1).Nonempty) := fun h => h1 ⟨by omega, h.2⟩
      rw [dite_eq_right h2, dite_eq_right h1]
  rw [G.subtreeCostPlus_eq, G.lowerCostPlus_eq, G.upperRightCostPlus_eq]; dsimp only
  rw [hRhi_sub, hadl_sub]
  simp only [hsub_len_L, hsub_len_R]
  rw [hsub_eq, Finset.sum_insert hB_not_U, Finset.sum_union hdisj_UL_UR, G.barIndepCost_eq,
    hbarL_split, hbarR_split, ← hsub_eq, hedges_part, Finset.sum_union hdisj_123,
    Finset.sum_union hdisj_12, G.sum_depEdgesIn_union_of_lt hUL_lt_UR σ,
    hsplit_L, Finset.sum_union hdisj_L, hsplit_R, Finset.sum_union hdisj_R2,
    Finset.sum_union hdisj_R1, hL_comb, hRlo_comb, hsum_nonFL]
  linarith [hseam_comb]


end LinkedBarChart

end Papers.arxiv_2511_16812
