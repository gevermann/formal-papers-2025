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

public import Papers.arxiv_2511_16812.ForestPlusLower
public import Papers.arxiv_2511_16812.ForestPlusUpperR
public import Papers.arxiv_2511_16812.ForestPlusMergeRCost

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Merge Identity for Left Parent `P < B` (`ForestPlusMergeR`)

Proves `boundaryPos_glueAtLeft` and `subtreeOptPlus_eq_merge_left`, expressing
`subtreeOptPlus rf B k l r` exactly from `lowerOptPlus` and `upperRightOptPlus`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2511_16812

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-- Exact boundary-position identification when gluing `s₁` and `s₂` at `pStar`. -/
lemma boundaryPos_glueAtLeft [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    {B P : Fin n} (hpar : rf.parent B = some P) (hPB : P < B)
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
    G.leftAdlPos F σ (minSubtree rf B) = G.lowerLeftPos F rf B pStar.val k.val σ s₁ ∧
    G.rightAdlPos F σ (maxSubtree rf B) =
      @ite _ ((G.upperRightVerts rf B k.val).Nonempty ∨ (k.val = 0 ∧ G.IsNonFAdl F B))
        (Classical.propDecidable _)
        (G.upperRightRightPos F rf B ((G.leftNeighbors B).length - pStar.val - 1)
          ((G.rightNeighbors B).length - k.val) σ s₂)
        (G.lowerRightPos F rf B pStar.val k.val σ s₁) := by
  intro hadj pStar
  have hp_not_child : ∀ i : Fin (G.leftNeighbors B).length,
      pStar.val ≤ i.val → rf.parent (G.leftNeighbors B)[i.val] ≠ some B := by
    intro i hi hci
    by_cases heq : i.val = pStar.val
    · have hw : (G.leftNeighbors B)[i.val] = P := by
        simp [heq, pStar]
      rw [hw] at hci
      have h1 := rf.idx_lt_of_parent hpar; have h2 := rf.idx_lt_of_parent hci; omega
    · have hdec := (List.pairwise_iff_getElem.1 (G.pairwise_gt_leftNeighbors B))
        pStar.val i.val pStar.isLt i.isLt (by omega)
      rw [G.getElem_leftIdx P B hPB hadj] at hdec
      exact G.parent_is_highest_dep_left hF_nadl hF_dep rf hpar hPB hdec
        (hF_dep (rf.adj_of_parent hci).symm)
  have hsub_eq : rf.subtreeVerts B =
      insert B (G.leftChildVerts rf B pStar.val ∪ G.rightChildVerts rf B k.val ∪
        G.upperRightVerts rf B k.val) := by
    ext x; rw [rf.mem_subtreeVerts_iff_eq_or_child, Finset.mem_insert]
    refine or_congr_right ?_
    simp only [Finset.mem_union, G.mem_leftChildVerts, G.mem_rightChildVerts, G.mem_upperRightVerts]
    constructor
    · rintro ⟨c, hc, hxc⟩
      have hpc : rf.parent c = some B := (rf.mem_children_iff B c).1 hc
      have hadj_c := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpc))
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
  have hsub_len_L : (G.leftNeighbors B).length - ((G.leftNeighbors B).length - pStar.val - 1) =
      pStar.val + 1 := by omega
  have hsub_len_R : (G.rightNeighbors B).length - ((G.rightNeighbors B).length - k.val) =
    k.val := by
    omega
  constructor
  · rw [G.lowerLeftPos_eq]
    by_cases hL : (G.leftChildVerts rf B pStar.val).Nonempty
    · rw [dite_eq_left hL]
      have hmin_eq : minSubtree rf B = (G.leftChildVerts rf B pStar.val).min' hL := by
        apply le_antisymm
        · exact minSubtree_le rf (hsub_eq ▸ Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.min'_mem _ hL))))
        · have hm := minSubtree_mem rf B
          rw [hsub_eq, Finset.mem_insert] at hm
          rcases hm with hB_eq | hmem
          · obtain ⟨z, hz⟩ := hL
            have hzB : z < B := by
              rw [G.mem_leftChildVerts] at hz
              obtain ⟨i, ⟨_, hpi⟩, hzi⟩ := hz
              exact G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpi)
                (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hzi
            have hle := minSubtree_le rf (hsub_eq ▸ Finset.mem_insert_of_mem
              (Finset.mem_union_left _ (Finset.mem_union_left _ hz)))
            rw [hB_eq] at hle; exact (not_le_of_gt hzB hle).elim
          · rcases Finset.mem_union.1 hmem with hLR | h1
            · rcases Finset.mem_union.1 hLR with h1 | h1
              · exact Finset.min'_le _ _ h1
              · rw [G.mem_rightChildVerts] at h1
                obtain ⟨j, ⟨_, hpj⟩, h1j⟩ := h1
                have hBm := G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpj)
                  (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 h1j
                exact (not_le_of_gt hBm (minSubtree_le rf (rf.self_mem_subtreeVerts B))).elim
            · rw [G.mem_upperRightVerts] at h1
              obtain ⟨t, ⟨_, hpt⟩, h1t⟩ := h1
              have hBm := G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
                (G.mem_rightNeighbors.1 (List.getElem_mem t.isLt)).1 h1t
              exact (not_le_of_gt hBm (minSubtree_le rf (rf.self_mem_subtreeVerts B))).elim
      rw [hmin_eq]
    · rw [dite_eq_right hL]
      have hL0 : G.leftChildVerts rf B pStar.val = ∅ := Finset.not_nonempty_iff_eq_empty.1 hL
      have hmin_B : minSubtree rf B = B := by
        apply le_antisymm (minSubtree_le rf (rf.self_mem_subtreeVerts B))
        have hm := minSubtree_mem rf B
        rw [hsub_eq, hL0, Finset.empty_union, Finset.mem_insert] at hm
        rcases hm with hB | hmem
        · rw [hB]
        · rcases Finset.mem_union.1 hmem with hR | hU
          · rw [G.mem_rightChildVerts] at hR
            obtain ⟨j, ⟨_, hpj⟩, h1j⟩ := hR
            exact (G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpj)
              (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 h1j).le
          · rw [G.mem_upperRightVerts] at hU
            obtain ⟨t, ⟨_, hpt⟩, h1t⟩ := hU
            exact (G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
              (G.mem_rightNeighbors.1 (List.getElem_mem t.isLt)).1 h1t).le
      rw [hmin_B]
      by_cases hnfl : G.IsNonFAdlLeft F B
      · have hp_pos : 0 < pStar.val := by
          by_contra hp0
          obtain ⟨h0, hnf_pred⟩ := (G.isNonFAdlLeft_iff F B).1 hnfl
          let u0 : Fin n := ⟨B.val - 1, by omega⟩
          obtain ⟨hpred_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F u0).1 hnf_pred
          have hBeq : (⟨u0.val + 1, hpred_lt⟩ : Fin n) = B := Fin.ext (by simp [u0]; omega)
          obtain ⟨hlen, hget0⟩ := G.getElem_leftNeighbors_zero_of_succ
            (G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1)
          have hP_eq : P = u0 := by
            have := G.getElem_leftIdx P B hPB hadj
            have h0' : (G.leftNeighbors B)[pStar.val] = (G.leftNeighbors B)[0]'(by omega) := by
              simp only [show pStar.val = 0 by omega]
            rw [h0'] at this
            have hget0' : (G.leftNeighbors B)[0]'(by rw [← hBeq]; exact hlen) = u0 := by
              simpa [hBeq] using hget0
            rw [hget0'] at this; exact this.symm
          have hF_uB : F.Adj u0 B := by rw [← hP_eq]; exact rf.adj_of_parent hpar
          rw [← hBeq] at hF_uB
          exact hnF hF_uB
        rw [dite_eq_left ⟨hp_pos, hnfl⟩,
          G.leftAdlPos_eq_posL_zero hnfl (lt_trans hp_pos pStar.isLt) σ, hσB,
          BarStacking.posL_glueAtLeft_lt pStar k s₁ s₂
            ⟨0, lt_trans hp_pos pStar.isLt⟩ hp_pos]
      · rw [dite_eq_right (fun h => hnfl h.2), G.leftAdlPos_eq_zero_of_not hnfl σ]
  · by_cases hUR : (G.upperRightVerts rf B k.val).Nonempty
    · rw [ite_eq_left (Or.inl hUR)]
      rw [G.upperRightRightPos_eq]; dsimp only
      rw [hsub_len_R, dite_eq_left hUR]
      have hmax_eq : maxSubtree rf B = (G.upperRightVerts rf B k.val).max' hUR := by
        apply le_antisymm
        · have hm := maxSubtree_mem rf B
          rw [hsub_eq, Finset.mem_insert] at hm
          rcases hm with hB | hmem
          · obtain ⟨z, hz⟩ := hUR
            have hz' := hz
            rw [G.mem_upperRightVerts] at hz
            obtain ⟨t, ⟨_, hpt⟩, hzt⟩ := hz
            have hBz := G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
              (G.mem_rightNeighbors.1 (List.getElem_mem t.isLt)).1 hzt
            have hle := le_maxSubtree rf
              (hsub_eq ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hz'))
            rw [hB] at hle; exact (not_le_of_gt hBz hle).elim
          · rcases Finset.mem_union.1 hmem with hLR | hU
            · rcases Finset.mem_union.1 hLR with hL | hR
              · rw [G.mem_leftChildVerts] at hL
                obtain ⟨i, ⟨_, hpi⟩, hi⟩ := hL
                have hlt := G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpi)
                  (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hi
                exact (not_le_of_gt hlt (le_maxSubtree rf (rf.self_mem_subtreeVerts B))).elim
              · rw [G.mem_rightChildVerts] at hR
                obtain ⟨j, ⟨hjk, hpj⟩, hj⟩ := hR
                have hm' := Finset.max'_mem _ hUR
                rw [G.mem_upperRightVerts] at hm'
                obtain ⟨t, ⟨hkt, hpt⟩, ht⟩ := hm'
                have hlt : (G.rightNeighbors B)[j.val] < (G.rightNeighbors B)[t.val] :=
                  (List.pairwise_iff_getElem.1 (G.pairwise_lt_rightNeighbors B)) j.val t.val j.isLt
                    t.isLt (by omega)
                exact (G.disjoint_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpj)
                  ((rf.mem_children_iff B _).2 hpt) hlt hj ht).le
            · exact Finset.le_max' _ _ hU
        · exact le_maxSubtree rf (hsub_eq ▸ Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.max'_mem _ hUR)))
      rw [hmax_eq]
    · have hUR0 : G.upperRightVerts rf B k.val = ∅ := Finset.not_nonempty_iff_eq_empty.1 hUR
      by_cases hk0_adl : k.val = 0 ∧ G.IsNonFAdl F B
      · rw [ite_eq_left (Or.inr hk0_adl)]
        have hR0 : G.rightChildVerts rf B k.val = ∅ := hk0_adl.1 ▸ G.rightChildVerts_zero rf B
        have hmax_B : maxSubtree rf B = B := by
          apply le_antisymm _ (le_maxSubtree rf (rf.self_mem_subtreeVerts B))
          have hm := maxSubtree_mem rf B
          rw [hsub_eq, hR0, hUR0, Finset.union_empty, Finset.union_empty, Finset.mem_insert] at hm
          rcases hm with hB | hL
          · rw [hB]
          · rw [G.mem_leftChildVerts] at hL
            obtain ⟨i, ⟨_, hpi⟩, hi⟩ := hL
            exact (G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpi)
              (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hi).le
        obtain ⟨hB_lt, hadl, _⟩ := (G.isNonFAdl_iff F B).1 hk0_adl.2
        have hlenR : 0 < (G.rightNeighbors B).length :=
          (G.getElem_rightNeighbors_zero_of_succ
            (G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1)).choose
        rw [G.upperRightRightPos_eq]; dsimp only
        rw [hsub_len_L, hsub_len_R, hUR0, dite_eq_right Finset.not_nonempty_empty,
          dite_eq_left ⟨hk0_adl.1, by omega, hk0_adl.2⟩, hmax_B,
          G.rightAdlPos_eq_posR_zero hk0_adl.2 hlenR σ, hσB,
          BarStacking.posR_glueAtLeft_ge pStar k s₁ s₂ ⟨0, hlenR⟩ (by omega)]
        simp [hk0_adl.1]
      · rw [ite_eq_right (fun h => h.elim hUR hk0_adl), G.lowerRightPos_eq]
        by_cases hR : (G.rightChildVerts rf B k.val).Nonempty
        · rw [dite_eq_left hR]
          have hmax_eq : maxSubtree rf B = (G.rightChildVerts rf B k.val).max' hR := by
            apply le_antisymm
            · have hm := maxSubtree_mem rf B
              rw [hsub_eq, hUR0, Finset.union_empty, Finset.mem_insert] at hm
              rcases hm with hB | hmem
              · obtain ⟨z, hz⟩ := hR
                have hBz : B < z := by
                  rw [G.mem_rightChildVerts] at hz
                  obtain ⟨j, ⟨_, hpj⟩, hzj⟩ := hz
                  exact G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpj)
                    (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 hzj
                have hle := le_maxSubtree rf (hsub_eq ▸ Finset.mem_insert_of_mem
                  (Finset.mem_union_left _ (Finset.mem_union_right _ hz)))
                rw [hB] at hle; exact (not_le_of_gt hBz hle).elim
              · rcases Finset.mem_union.1 hmem with hL | hR'
                · rw [G.mem_leftChildVerts] at hL
                  obtain ⟨i, ⟨_, hpi⟩, hi⟩ := hL
                  have hlt := G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpi)
                    (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hi
                  exact (not_le_of_gt hlt (le_maxSubtree rf (rf.self_mem_subtreeVerts B))).elim
                · exact Finset.le_max' _ _ hR'
            · exact le_maxSubtree rf (hsub_eq ▸ Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.max'_mem _ hR))))
          rw [hmax_eq]
        · rw [dite_eq_right hR]
          have hR0 : G.rightChildVerts rf B k.val = ∅ := Finset.not_nonempty_iff_eq_empty.1 hR
          have hmax_B : maxSubtree rf B = B := by
            apply le_antisymm _ (le_maxSubtree rf (rf.self_mem_subtreeVerts B))
            have hm := maxSubtree_mem rf B
            rw [hsub_eq, hR0, hUR0, Finset.union_empty, Finset.union_empty, Finset.mem_insert] at hm
            rcases hm with hB | hL
            · rw [hB]
            · rw [G.mem_leftChildVerts] at hL
              obtain ⟨i, ⟨_, hpi⟩, hi⟩ := hL
              exact (G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpi)
                (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hi).le
          rw [hmax_B]
          by_cases hnfB : G.IsNonFAdl F B
          · have hk_pos : 0 < k.val := by
              by_contra hk0; exact hk0_adl ⟨by omega, hnfB⟩
            have hlenR : 0 < (G.rightNeighbors B).length :=
              lt_of_lt_of_le hk_pos (Nat.le_of_lt_succ k.isLt)
            rw [dite_eq_left ⟨hk_pos, hnfB⟩, G.rightAdlPos_eq_posR_zero hnfB hlenR σ, hσB,
              BarStacking.posR_glueAtLeft_lt pStar k s₁ s₂ ⟨0, hlenR⟩ hk_pos]
          · rw [dite_eq_right (fun h => hnfB h.2), G.rightAdlPos_eq_zero_of_not hnfB σ]

/-- Exact merge theorem for a bar `B` with left parent `P < B`: `P(B, k, l, r)` equals the
optimal seam-aligned combination of `lowerOptPlus` and `upperRightOptPlus`. -/
theorem subtreeOptPlus_eq_merge_left [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) {B P : Fin n} (hpar : rf.parent B = some P) (hPB : P < B)
    (k : Fin ((G.rightNeighbors B).length + 1)) (l r : Fin (G.maxDegree + 1)) :
    let hadj := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpar))
    let pStar := G.leftIdx P B hPB hadj
    let a' := (G.leftNeighbors B).length - pStar.val - 1
    let rR : Fin ((G.rightNeighbors B).length + 1) :=
      ⟨(G.rightNeighbors B).length - k.val, by omega⟩
    G.subtreeOptPlus hF_dep rf B k.val l r =
      if hpos : 0 < k.val ∧ (G.upperRightVerts rf B k.val).Nonempty then
        have hw_pos : 0 < ((G.upperRightVerts rf B k.val).min' hpos.2).val := by
          have hm := Finset.min'_mem _ hpos.2
          rw [G.mem_upperRightVerts] at hm
          obtain ⟨t, ⟨_, hpt⟩, hmt⟩ := hm
          have hlt := G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
            (G.mem_rightNeighbors.1 (List.getElem_mem t.isLt)).1 hmt
          have : B.val < ((G.upperRightVerts rf B k.val).min' hpos.2).val := hlt; omega
        finsetInfTop Finset.univ fun bMid : Fin (G.maxDegree + 1) =>
          (finsetInfTop Finset.univ fun aMid : Fin (G.maxDegree + 1) =>
            G.lowerOptPlus hF_dep rf B pStar.castSucc k l aMid +
              (G.seamAdlCost F ⟨((G.upperRightVerts rf B k.val).min' hpos.2).val - 1, by omega⟩
                aMid.val bMid.val : WithTop ℝ)) +
          G.upperRightOptPlus hF_dep rf B (by omega : a' ≤ (G.leftNeighbors B).length)
            (Fin.last a') rR bMid r
      else @ite _ ((G.upperRightVerts rf B k.val).Nonempty ∨ (k.val = 0 ∧ G.IsNonFAdl F B))
        (Classical.propDecidable _)
        (G.lowerOptPlus hF_dep rf B pStar.castSucc k l ⟨0, Nat.succ_pos _⟩ +
          G.upperRightOptPlus hF_dep rf B (by omega : a' ≤ (G.leftNeighbors B).length)
            (Fin.last a') rR ⟨0, Nat.succ_pos _⟩ r)
        (G.lowerOptPlus hF_dep rf B pStar.castSucc k l r +
          G.upperRightOptPlus hF_dep rf B (by omega : a' ≤ (G.leftNeighbors B).length)
            (Fin.last a') rR ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩) := by
  intro hadj pStar a' rR
  let UL := G.leftChildVerts rf B pStar.val ∪ G.rightChildVerts rf B k.val
  let UR := G.upperRightVerts rf B k.val
  have hdisj_UL_UR : Disjoint UL UR := by
    rw [Finset.disjoint_left]; intro x hx hy
    rw [G.mem_upperRightVerts] at hy
    obtain ⟨t, ⟨hkt, hpt⟩, hyt⟩ := hy
    have hBt := (G.mem_rightNeighbors.1 (List.getElem_mem t.isLt)).1
    rcases Finset.mem_union.1 hx with hxL | hxR
    · rw [G.mem_leftChildVerts] at hxL
      obtain ⟨i, ⟨_, hpi⟩, hxi⟩ := hxL
      exact lt_irrefl x ((G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpi)
        (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hxi).trans
        (G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpt) hBt hyt))
    · rw [G.mem_rightChildVerts] at hxR
      obtain ⟨j, ⟨hjk, hpj⟩, hxj⟩ := hxR
      have hlt := (List.pairwise_iff_getElem.1 (G.pairwise_lt_rightNeighbors B))
        j.val t.val j.isLt t.isLt (by omega)
      exact lt_irrefl x (G.disjoint_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpj)
        ((rf.mem_children_iff B _).2 hpt) hlt hxj hyt)
  have hB_not_UL : B ∉ UL := fun hB => by
    rcases Finset.mem_union.1 hB with hL | hR
    · rw [G.mem_leftChildVerts] at hL; obtain ⟨i, ⟨_, hpi⟩, hBi⟩ := hL
      exact rf.self_not_mem_child_subtreeVerts ((rf.mem_children_iff B _).2 hpi) hBi
    · rw [G.mem_rightChildVerts] at hR; obtain ⟨j, ⟨_, hpj⟩, hBj⟩ := hR
      exact rf.self_not_mem_child_subtreeVerts ((rf.mem_children_iff B _).2 hpj) hBj
  have hB_not_UR : B ∉ UR := fun hB => by
    rw [G.mem_upperRightVerts] at hB; obtain ⟨t, ⟨_, hpt⟩, hBt⟩ := hB
    exact rf.self_not_mem_child_subtreeVerts ((rf.mem_children_iff B _).2 hpt) hBt
  have hsub_len_R : (G.rightNeighbors B).length - rR.val = k.val := by simp [rR]; omega
  -- Glued stacking `σ` agreeing with `σ₁` on `UL`, `σ₂` on `UR`, and `glueAtLeft` on `B`.
  let glueCfg (σ₁ : G.ChartStacking) (s₁ : BarStacking pStar.val k.val)
      (σ₂ : G.ChartStacking) (s₂ : BarStacking a' rR.val) : G.ChartStacking :=
    Function.update (fun u => if u ∈ UR then σ₂ u else σ₁ u) B
      (BarStacking.glueAtLeft pStar k s₁ s₂)
  have hglue_B : ∀ σ₁ s₁ σ₂ s₂,
      glueCfg σ₁ s₁ σ₂ s₂ B = BarStacking.glueAtLeft pStar k s₁ s₂ :=
    fun _ _ _ _ => Function.update_self ..
  have hglue_UR : ∀ σ₁ s₁ σ₂ s₂, ∀ u ∈ UR,
      glueCfg σ₁ s₁ σ₂ s₂ u = σ₂ u := fun σ₁ s₁ σ₂ s₂ u hu => by
    have hne : u ≠ B := fun h => hB_not_UR (h ▸ hu)
    simp [glueCfg, hne, hu]
  have hglue_UL : ∀ σ₁ s₁ σ₂ s₂, ∀ u ∈ UL,
      glueCfg σ₁ s₁ σ₂ s₂ u = σ₁ u := fun σ₁ s₁ σ₂ s₂ u hu => by
    have hne : u ≠ B := fun h => hB_not_UL (h ▸ hu)
    have hnot : u ∉ UR := Finset.disjoint_left.1 hdisj_UL_UR hu
    simp [glueCfg, hne, hnot]
  have hglue_par : ∀ σ₁ s₁ σ₂ s₂,
      G.parentBlockPosPlus hF_dep rf B P hpar (glueCfg σ₁ s₁ σ₂ s₂ B) = k.val :=
        fun σ₁ s₁ σ₂ s₂ => by
    rw [G.parentBlockPosPlus_of_lt hF_dep rf hpar hPB hadj, hglue_B]
    exact congrArg Fin.val (BarStacking.posL_glueAtLeft_self pStar k s₁ s₂)
  -- Helper: when `k = 0`, `lowerRightPos = 0` and `upperRightLeftPos = 0` automatically!
  have hk0_pos : k.val = 0 → ∀ (σ : G.ChartStacking) (s₁ : BarStacking pStar.val k.val),
      G.lowerRightPos F rf B pStar.val k.val σ s₁ = 0 ∧
      G.upperRightLeftPos F rf B rR.val σ = 0 := by
    intro hk0 σ s₁
    constructor
    · rw [G.lowerRightPos_eq]
      have hR0 : G.rightChildVerts rf B k.val = ∅ := hk0 ▸ G.rightChildVerts_zero rf B
      rw [hR0, dite_eq_right Finset.not_nonempty_empty,
        dite_eq_right (fun h => by have := h.1; omega)]
    · rw [G.upperRightLeftPos_eq]; dsimp only; rw [hsub_len_R, hk0]
      by_cases hnfB : G.IsNonFAdl F B
      · rw [dite_eq_left ⟨rfl, hnfB⟩]
      · rw [dite_eq_right (fun h => hnfB h.2)]
        by_cases hne : (G.upperRightVerts rf B 0).Nonempty
        · rw [dite_eq_left hne]
          let w := (G.upperRightVerts rf B 0).min' hne
          refine G.leftAdlPos_eq_zero_of_not ?_ σ
          intro hnfl
          obtain ⟨hw0, hnf_pred⟩ := (G.isNonFAdlLeft_iff F w).1 hnfl
          obtain ⟨hpred_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F _).1 hnf_pred
          let u : Fin n := ⟨w.val - 1, by omega⟩
          have hu_succ : (⟨u.val + 1, hpred_lt⟩ : Fin n) = w := Fin.ext (by simp [u]; omega)
          have hB_lt_w : B < w := by
            have hm := Finset.min'_mem _ hne; rw [G.mem_upperRightVerts] at hm
            obtain ⟨t, ⟨_, hpt⟩, hmt⟩ := hm
            exact G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
              (G.mem_rightNeighbors.1 (List.getElem_mem t.isLt)).1 hmt
          by_cases huB : u = B
          · exact hnfB (huB ▸ hnf_pred)
          · have hB_lt_u : B < u := lt_of_le_of_ne
              (by change B.val ≤ w.val - 1; have : B.val < w.val := hB_lt_w; omega) (Ne.symm huB)
            have hw_sub : w ∈ rf.subtreeVerts B := by
              have hm := Finset.min'_mem _ hne; rw [G.mem_upperRightVerts] at hm
              obtain ⟨t, ⟨_, hpt⟩, hmt⟩ := hm
              exact rf.subtreeVerts_subset_of_parent hpt hmt
            have hu_sub : u ∈ rf.subtreeVerts B :=
              G.subtreeVerts_convex hF_dep rf (rf.self_mem_subtreeVerts B) hw_sub
                ((reachable_of_mem_subtreeVerts rf hw_sub).trans
                  (hF_reach w u (G.adlGraph_adj_iff.1 (hu_succ ▸ hadl)).1.symm))
                hB_lt_u.le (by change w.val - 1 ≤ w.val; omega)
            rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hu_sub with heq | ⟨c, hc, huc⟩
            · exact huB heq
            · have hpc := (rf.mem_children_iff B c).1 hc
              have hadj_c := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpc))
              have hBc : B < c := by
                rcases lt_trichotomy c B with h1 | h1 | h1
                · exact (lt_asymm hB_lt_u (G.child_subtreeVerts_lt hF_dep rf hc h1 huc)).elim
                · exact (G.graph.ne_of_adj hadj_c h1.symm).elim
                · exact h1
              have hu_mem : u ∈ G.upperRightVerts rf B 0 :=
                (G.mem_upperRightVerts rf B 0).2 ⟨G.rightIdx B c hBc hadj_c,
                  ⟨Nat.zero_le _, by simpa [G.getElem_rightIdx] using hpc⟩,
                  by simpa [G.getElem_rightIdx] using huc⟩
              have hle := Finset.min'_le _ u hu_mem
              have : w.val ≤ w.val - 1 := hle; omega
        · rw [dite_eq_right hne]
  rw [G.subtreeOptPlus_child hF_dep rf hpar]
  by_cases hpos : 0 < k.val ∧ (G.upperRightVerts rf B k.val).Nonempty
  · rw [dite_eq_left hpos]
    have hw_pos : 0 < ((G.upperRightVerts rf B k.val).min' hpos.2).val := by
      have hm := Finset.min'_mem _ hpos.2; rw [G.mem_upperRightVerts] at hm
      obtain ⟨t, ⟨_, hpt⟩, hmt⟩ := hm
      have hlt := G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
        (G.mem_rightNeighbors.1 (List.getElem_mem t.isLt)).1 hmt
      have : B.val < ((G.upperRightVerts rf B k.val).min' hpos.2).val := hlt; omega
    apply le_antisymm
    · refine le_finsetInfTop fun bMid _ => ?_
      rw [finsetInfTop_add_right]
      refine le_finsetInfTop fun aMid _ => ?_
      rw [G.lowerOptPlus_eq, G.upperRightOptPlus_eq]
      rw [finsetInfTop_add_right, finsetInfTop_add_right]
      refine le_finsetInfTop fun cfg1 hcfg1 => ?_
      rw [finsetInfTop_add_left]
      refine le_finsetInfTop fun cfg2 hcfg2 => ?_
      obtain ⟨hL1, hR1⟩ := (Finset.mem_filter.1 hcfg1).2
      obtain ⟨hL2, hR2⟩ := (Finset.mem_filter.1 hcfg2).2
      simp only [Fin.val_castSucc, Fin.val_last] at hL1 hR1 hL2 hR2
      let σ := glueCfg cfg1.1 cfg1.2 cfg2.1 cfg2.2
      have hbd := G.boundaryPos_glueAtLeft hF_nadl hF_dep rf hpar hPB k σ cfg1.2 cfg2.2
        (hglue_B ..)
      have hcost := G.subtreeCostPlus_eq_lower_add_upperRight hF_nadl hF_dep hF_reach rf hpar hPB k
        σ cfg1.2 cfg2.2 (hglue_B ..)
      have hmem : σ ∈ Finset.univ.filter fun σ' : G.ChartStacking =>
          G.parentBlockPosPlus hF_dep rf B P hpar (σ' B) = k.val ∧
          G.leftAdlPos F σ' (minSubtree rf B) = l.val ∧
          G.rightAdlPos F σ' (maxSubtree rf B) = r.val := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hglue_par .., ?_, ?_⟩
        · rw [hbd.1, G.lowerLeftPos_eq_of_eq_on rf B pStar.val k.val cfg1.2
            (fun u hu => hglue_UL cfg1.1 cfg1.2 cfg2.1 cfg2.2 u (Finset.mem_union_left _ hu)), hL1]
        · rw [hbd.2, ite_eq_left (Or.inl hpos.2),
            G.upperRightRightPos_eq_of_eq_on rf B a' rR.val cfg2.2
              (fun u hu => hglue_UR cfg1.1 cfg1.2 cfg2.1 cfg2.2 u
                (by rw [hsub_len_R] at hu; exact hu)), hR2]
      refine (finsetInfTop_le hmem).trans ?_
      rw [hcost, dite_eq_left hpos,
        G.lowerCostPlus_eq_of_eq_on hF_dep rf B pStar.val k.val _ _ cfg1.2
          (hglue_UL cfg1.1 cfg1.2 cfg2.1 cfg2.2),
        G.upperRightCostPlus_eq_of_eq_on hF_dep rf B a' rR.val _ _ cfg2.2
          (fun u hu => hglue_UR cfg1.1 cfg1.2 cfg2.1 cfg2.2 u
            (by rw [hsub_len_R] at hu; exact hu)),
        G.lowerRightPos_eq_of_eq_on rf B pStar.val k.val cfg1.2
          (fun u hu => hglue_UL cfg1.1 cfg1.2 cfg2.1 cfg2.2 u (Finset.mem_union_right _ hu)), hR1,
        G.upperRightLeftPos_eq_of_eq_on rf B rR.val
          (fun u hu => hglue_UR cfg1.1 cfg1.2 cfg2.1 cfg2.2 u
            (by rw [hsub_len_R] at hu; exact hu)), hL2]
      simp only [Fin.val_castSucc, Fin.val_last, ← WithTop.coe_add, WithTop.coe_le_coe]
      linarith
    · refine le_finsetInfTop fun σ hσ => ?_
      obtain ⟨hpb, hL, hR⟩ := (Finset.mem_filter.1 hσ).2
      rw [G.parentBlockPosPlus_of_lt hF_dep rf hpar hPB hadj] at hpb
      obtain ⟨s₁', s₂', hmoves⟩ := BarStacking.exists_split_at_left (σ B) pStar
      have hpos_eq : ((σ B).posL pStar) = k := Fin.ext hpb
      let s₁ : BarStacking pStar.val k.val := hpos_eq ▸ s₁'
      let s₂ : BarStacking a' ((G.rightNeighbors B).length - k.val) := hpos_eq ▸ s₂'
      have hσB : σ B = BarStacking.glueAtLeft pStar k s₁ s₂ := by
        apply BarStacking.ext
        rw [BarStacking.moves_glueAtLeft, hmoves]
        cases hpos_eq; rfl
      have hbd := G.boundaryPos_glueAtLeft hF_nadl hF_dep rf hpar hPB k σ s₁ s₂ hσB
      have hcost := G.subtreeCostPlus_eq_lower_add_upperRight hF_nadl hF_dep hF_reach rf hpar hPB k
        σ s₁ s₂ hσB
      let aMid : Fin (G.maxDegree + 1) := ⟨G.lowerRightPos F rf B pStar.val k.val σ s₁,
        G.lowerRightPos_lt rf B pStar.val k.val (Nat.le_of_lt pStar.isLt) σ s₁⟩
      let bMid : Fin (G.maxDegree + 1) := ⟨G.upperRightLeftPos F rf B rR.val σ,
        G.upperRightLeftPos_lt rf B rR.val σ⟩
      refine (finsetInfTop_le (a := bMid) (Finset.mem_univ bMid)).trans ?_
      have h1 : G.lowerOptPlus hF_dep rf B pStar.castSucc k l aMid ≤
          (G.lowerCostPlus hF_dep rf B pStar.val k.val (Nat.le_of_lt pStar.isLt)
            (Nat.le_of_lt_succ k.isLt) σ s₁ : WithTop ℝ) := by
        rw [G.lowerOptPlus_eq]
        exact finsetInfTop_le (a := (σ, s₁))
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbd.1 ▸ hL, rfl⟩)
      have h2 : G.upperRightOptPlus hF_dep rf B (by omega) (Fin.last a') rR bMid r ≤
          (G.upperRightCostPlus hF_dep rf B a' rR.val (by omega) (Nat.sub_le _ _) σ s₂ :
            WithTop ℝ) := by
        rw [G.upperRightOptPlus_eq]
        exact finsetInfTop_le (a := (σ, s₂))
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl,
            by simp [Fin.val_last, ← hR, hbd.2, ite_eq_left (Or.inl hpos.2)]; rfl⟩)
      refine (add_le_add
        ((finsetInfTop_le (a := aMid) (Finset.mem_univ aMid)).trans (add_le_add h1 le_rfl))
        h2).trans ?_
      rw [hcost, dite_eq_left hpos]
      simp only [aMid, bMid, rR, ← WithTop.coe_add, WithTop.coe_le_coe]
      linarith
  · rw [dite_eq_right hpos]
    by_cases hown : (G.upperRightVerts rf B k.val).Nonempty ∨ (k.val = 0 ∧ G.IsNonFAdl F B)
    · rw [ite_eq_left hown]
      have hk0 : k.val = 0 := by
        rcases hown with hne | ⟨hk0, _⟩
        · by_contra hne0; exact hpos ⟨by omega, hne⟩
        · exact hk0
      apply le_antisymm
      · rw [G.lowerOptPlus_eq, G.upperRightOptPlus_eq]
        rw [finsetInfTop_add_right]
        refine le_finsetInfTop fun cfg1 hcfg1 => ?_
        rw [finsetInfTop_add_left]
        refine le_finsetInfTop fun cfg2 hcfg2 => ?_
        obtain ⟨hL1, _⟩ := (Finset.mem_filter.1 hcfg1).2
        obtain ⟨_, hR2⟩ := (Finset.mem_filter.1 hcfg2).2
        simp only [Fin.val_castSucc, Fin.val_last] at hL1 hR2
        let σ := glueCfg cfg1.1 cfg1.2 cfg2.1 cfg2.2
        have hbd := G.boundaryPos_glueAtLeft hF_nadl hF_dep rf hpar hPB k σ cfg1.2 cfg2.2
          (hglue_B ..)
        have hcost := G.subtreeCostPlus_eq_lower_add_upperRight hF_nadl hF_dep hF_reach rf
          hpar hPB k
          σ cfg1.2 cfg2.2 (hglue_B ..)
        have hmem : σ ∈ Finset.univ.filter fun σ' : G.ChartStacking =>
            G.parentBlockPosPlus hF_dep rf B P hpar (σ' B) = k.val ∧
            G.leftAdlPos F σ' (minSubtree rf B) = l.val ∧
            G.rightAdlPos F σ' (maxSubtree rf B) = r.val := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hglue_par .., ?_, ?_⟩
          · rw [hbd.1, G.lowerLeftPos_eq_of_eq_on rf B pStar.val k.val cfg1.2
              (fun u hu => hglue_UL cfg1.1 cfg1.2 cfg2.1 cfg2.2 u (Finset.mem_union_left _ hu)),
                hL1]
          · rw [hbd.2, ite_eq_left hown,
              G.upperRightRightPos_eq_of_eq_on rf B a' rR.val cfg2.2
                (fun u hu => hglue_UR cfg1.1 cfg1.2 cfg2.1 cfg2.2 u
                  (by rw [hsub_len_R] at hu; exact hu)), hR2]
        refine (finsetInfTop_le hmem).trans ?_
        rw [hcost, dite_eq_right hpos, add_zero,
          G.lowerCostPlus_eq_of_eq_on hF_dep rf B pStar.val k.val _ _ cfg1.2
          (hglue_UL cfg1.1 cfg1.2 cfg2.1 cfg2.2),
          G.upperRightCostPlus_eq_of_eq_on hF_dep rf B a' rR.val _ _ cfg2.2
            (fun u hu => hglue_UR cfg1.1 cfg1.2 cfg2.1 cfg2.2 u
              (by rw [hsub_len_R] at hu; exact hu))]
        simp only [Fin.val_castSucc, Fin.val_last, ← WithTop.coe_add, WithTop.coe_le_coe]
        exact le_rfl
      · refine le_finsetInfTop fun σ hσ => ?_
        obtain ⟨hpb, hL, hR⟩ := (Finset.mem_filter.1 hσ).2
        rw [G.parentBlockPosPlus_of_lt hF_dep rf hpar hPB hadj] at hpb
        obtain ⟨s₁', s₂', hmoves⟩ := BarStacking.exists_split_at_left (σ B) pStar
        have hpos_eq : ((σ B).posL pStar) = k := Fin.ext hpb
        let s₁ : BarStacking pStar.val k.val := hpos_eq ▸ s₁'
        let s₂ : BarStacking a' ((G.rightNeighbors B).length - k.val) := hpos_eq ▸ s₂'
        have hσB : σ B = BarStacking.glueAtLeft pStar k s₁ s₂ := by
          apply BarStacking.ext; rw [BarStacking.moves_glueAtLeft, hmoves]; cases hpos_eq; rfl
        have hbd := G.boundaryPos_glueAtLeft hF_nadl hF_dep rf hpar hPB k σ s₁ s₂ hσB
        have hcost := G.subtreeCostPlus_eq_lower_add_upperRight hF_nadl hF_dep hF_reach rf
          hpar hPB k
          σ s₁ s₂ hσB
        have h00 := hk0_pos hk0 σ s₁
        have h1 : G.lowerOptPlus hF_dep rf B pStar.castSucc k l ⟨0, Nat.succ_pos _⟩ ≤
            (G.lowerCostPlus hF_dep rf B pStar.val k.val (Nat.le_of_lt pStar.isLt)
              (Nat.le_of_lt_succ k.isLt) σ s₁ : WithTop ℝ) := by
          rw [G.lowerOptPlus_eq]
          exact finsetInfTop_le (a := (σ, s₁))
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbd.1 ▸ hL, h00.1⟩)
        have h2 : G.upperRightOptPlus hF_dep rf B (by omega) (Fin.last a') rR
              ⟨0, Nat.succ_pos _⟩ r ≤
            (G.upperRightCostPlus hF_dep rf B a' rR.val (by omega) (Nat.sub_le _ _) σ s₂ :
              WithTop ℝ) := by
          rw [G.upperRightOptPlus_eq]
          exact finsetInfTop_le (a := (σ, s₂))
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, h00.2,
              by simp [Fin.val_last, ← hR, hbd.2, ite_eq_left hown]; rfl⟩)
        refine (add_le_add h1 h2).trans ?_
        rw [hcost, dite_eq_right hpos, add_zero]
        simp only [← WithTop.coe_add, WithTop.coe_le_coe]; exact le_rfl
    · rw [ite_eq_right hown]
      have hUR0 : G.upperRightVerts rf B k.val = ∅ :=
        Finset.not_nonempty_iff_eq_empty.1 (fun h => hown (Or.inl h))
      have hup_00 : ∀ (σ : G.ChartStacking) (s₂ : BarStacking a' rR.val),
          G.upperRightLeftPos F rf B rR.val σ = 0 ∧
          G.upperRightRightPos F rf B a' rR.val σ s₂ = 0 := fun σ s₂ => by
        constructor
        · rw [G.upperRightLeftPos_eq]; dsimp only
          simp only [hsub_len_R, hUR0, dite_eq_right Finset.not_nonempty_empty]
          split_ifs <;> rfl
        · rw [G.upperRightRightPos_eq]; dsimp only; rw [hsub_len_R, hUR0]
          rw [dite_eq_right Finset.not_nonempty_empty,
            dite_eq_right (fun h => hown (Or.inr ⟨h.1, h.2.2⟩))]
      apply le_antisymm
      · rw [G.lowerOptPlus_eq, G.upperRightOptPlus_eq]
        rw [finsetInfTop_add_right]
        refine le_finsetInfTop fun cfg1 hcfg1 => ?_
        rw [finsetInfTop_add_left]
        refine le_finsetInfTop fun cfg2 _ => ?_
        obtain ⟨hL1, hR1⟩ := (Finset.mem_filter.1 hcfg1).2
        simp only [Fin.val_castSucc] at hL1 hR1
        let σ := glueCfg cfg1.1 cfg1.2 cfg2.1 cfg2.2
        have hbd := G.boundaryPos_glueAtLeft hF_nadl hF_dep rf hpar hPB k σ cfg1.2 cfg2.2
          (hglue_B ..)
        have hcost := G.subtreeCostPlus_eq_lower_add_upperRight hF_nadl hF_dep hF_reach rf
          hpar hPB k
          σ cfg1.2 cfg2.2 (hglue_B ..)
        have hmem : σ ∈ Finset.univ.filter fun σ' : G.ChartStacking =>
            G.parentBlockPosPlus hF_dep rf B P hpar (σ' B) = k.val ∧
            G.leftAdlPos F σ' (minSubtree rf B) = l.val ∧
            G.rightAdlPos F σ' (maxSubtree rf B) = r.val := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hglue_par .., ?_, ?_⟩
          · rw [hbd.1, G.lowerLeftPos_eq_of_eq_on rf B pStar.val k.val cfg1.2
              (fun u hu => hglue_UL cfg1.1 cfg1.2 cfg2.1 cfg2.2 u (Finset.mem_union_left _ hu)),
                hL1]
          · rw [hbd.2, ite_eq_right hown, G.lowerRightPos_eq_of_eq_on rf B pStar.val k.val cfg1.2
              (fun u hu => hglue_UL cfg1.1 cfg1.2 cfg2.1 cfg2.2 u (Finset.mem_union_right _ hu)),
                hR1]
        refine (finsetInfTop_le hmem).trans ?_
        rw [hcost, dite_eq_right hpos, add_zero,
          G.lowerCostPlus_eq_of_eq_on hF_dep rf B pStar.val k.val _ _ cfg1.2
          (hglue_UL cfg1.1 cfg1.2 cfg2.1 cfg2.2),
          G.upperRightCostPlus_eq_of_eq_on hF_dep rf B a' rR.val _ _ cfg2.2
            (fun u hu => hglue_UR cfg1.1 cfg1.2 cfg2.1 cfg2.2 u
              (by rw [hsub_len_R] at hu; exact hu))]
        simp only [Fin.val_castSucc, Fin.val_last, ← WithTop.coe_add, WithTop.coe_le_coe]
        exact le_rfl
      · refine le_finsetInfTop fun σ hσ => ?_
        obtain ⟨hpb, hL, hR⟩ := (Finset.mem_filter.1 hσ).2
        rw [G.parentBlockPosPlus_of_lt hF_dep rf hpar hPB hadj] at hpb
        obtain ⟨s₁', s₂', hmoves⟩ := BarStacking.exists_split_at_left (σ B) pStar
        have hpos_eq : ((σ B).posL pStar) = k := Fin.ext hpb
        let s₁ : BarStacking pStar.val k.val := hpos_eq ▸ s₁'
        let s₂ : BarStacking a' ((G.rightNeighbors B).length - k.val) := hpos_eq ▸ s₂'
        have hσB : σ B = BarStacking.glueAtLeft pStar k s₁ s₂ := by
          apply BarStacking.ext; rw [BarStacking.moves_glueAtLeft, hmoves]; cases hpos_eq; rfl
        have hbd := G.boundaryPos_glueAtLeft hF_nadl hF_dep rf hpar hPB k σ s₁ s₂ hσB
        have hcost := G.subtreeCostPlus_eq_lower_add_upperRight hF_nadl hF_dep hF_reach rf
          hpar hPB k
          σ s₁ s₂ hσB
        have h1 : G.lowerOptPlus hF_dep rf B pStar.castSucc k l r ≤
            (G.lowerCostPlus hF_dep rf B pStar.val k.val (Nat.le_of_lt pStar.isLt)
              (Nat.le_of_lt_succ k.isLt) σ s₁ : WithTop ℝ) := by
          rw [G.lowerOptPlus_eq]
          exact finsetInfTop_le (a := (σ, s₁))
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbd.1 ▸ hL,
              by simp [Fin.val_castSucc, ← hR, hbd.2, ite_eq_right hown]; rfl⟩)
        have h2 : G.upperRightOptPlus hF_dep rf B (by omega) (Fin.last a') rR
              ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ ≤
            (G.upperRightCostPlus hF_dep rf B a' rR.val (by omega) (Nat.sub_le _ _) σ s₂ :
              WithTop ℝ) := by
          rw [G.upperRightOptPlus_eq]
          exact finsetInfTop_le (a := (σ, s₂))
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hup_00 σ s₂).1, (hup_00 σ s₂).2⟩)
        refine (add_le_add h1 h2).trans ?_
        rw [hcost, dite_eq_right hpos, add_zero]
        simp only [← WithTop.coe_add, WithTop.coe_le_coe]; exact le_rfl

end LinkedBarChart

end Papers.arxiv_2511_16812
