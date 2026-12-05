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
public import Papers.arxiv_2511_16812.ForestPlusUpperL
public import Papers.arxiv_2511_16812.ForestPlusMergeLCost

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Merge Identity for Right Parent `B < P` (`ForestPlusMergeL`)

Proves `boundaryPos_glueAtRight` and `subtreeOptPlus_eq_merge_right`, expressing
`subtreeOptPlus rf B k l r` exactly from `lowerOptPlus` and `upperLeftOptPlus`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2511_16812

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-- Exact boundary-position identification when gluing `s₁` and `s₂` at `qStar`. -/
lemma boundaryPos_glueAtRight [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    {B P : Fin n} (hpar : rf.parent B = some P) (hBP : B < P)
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
    G.leftAdlPos F σ (minSubtree rf B) =
      @ite _ ((G.upperLeftVerts rf B k.val).Nonempty ∨ (k.val = 0 ∧ G.IsNonFAdlLeft F B))
        (Classical.propDecidable _)
        (G.upperLeftLeftPos F rf B ((G.leftNeighbors B).length - k.val)
          ((G.rightNeighbors B).length - qStar.val - 1) σ s₂)
        (G.lowerLeftPos F rf B k.val qStar.val σ s₁) ∧
    G.rightAdlPos F σ (maxSubtree rf B) = G.lowerRightPos F rf B k.val qStar.val σ s₁ := by
  intro hadj qStar
  have hq_not_child : ∀ j : Fin (G.rightNeighbors B).length,
      qStar.val ≤ j.val → rf.parent (G.rightNeighbors B)[j.val] ≠ some B := by
    intro j hj hcj
    by_cases heq : j.val = qStar.val
    · have hw : (G.rightNeighbors B)[j.val] = P := by simp [heq, qStar]
      rw [hw] at hcj
      have h1 := rf.idx_lt_of_parent hpar; have h2 := rf.idx_lt_of_parent hcj; omega
    · have hinc := (List.pairwise_iff_getElem.1 (G.pairwise_lt_rightNeighbors B))
        qStar.val j.val qStar.isLt j.isLt (by omega)
      rw [G.getElem_rightIdx B P hBP hadj] at hinc
      exact G.parent_is_highest_dep_right hF_nadl hF_dep rf hpar hBP hinc
        (hF_dep (rf.adj_of_parent hcj))
  have hsub_eq : rf.subtreeVerts B =
      insert B (G.upperLeftVerts rf B k.val ∪
        (G.leftChildVerts rf B k.val ∪ G.rightChildVerts rf B qStar.val)) := by
    ext x; rw [rf.mem_subtreeVerts_iff_eq_or_child, Finset.mem_insert]
    refine or_congr_right ?_
    simp only [Finset.mem_union, G.mem_upperLeftVerts, G.mem_leftChildVerts, G.mem_rightChildVerts]
    constructor
    · rintro ⟨c, hc, hxc⟩
      have hpc : rf.parent c = some B := (rf.mem_children_iff B c).1 hc
      have hadj_c := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpc))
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
  have hsub_len_L : (G.leftNeighbors B).length - ((G.leftNeighbors B).length - k.val) =
      k.val := by omega
  have hsub_len_R : (G.rightNeighbors B).length - ((G.rightNeighbors B).length - qStar.val - 1) =
      qStar.val + 1 := by omega
  constructor
  · by_cases hUL : (G.upperLeftVerts rf B k.val).Nonempty
    · rw [ite_eq_left (Or.inl hUL)]
      rw [G.upperLeftLeftPos_eq]; dsimp only
      rw [hsub_len_L, dite_eq_left hUL]
      have hmin_eq : minSubtree rf B = (G.upperLeftVerts rf B k.val).min' hUL := by
        apply le_antisymm
        · exact minSubtree_le rf (hsub_eq ▸ Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.min'_mem _ hUL)))
        · have hm := minSubtree_mem rf B
          rw [hsub_eq, Finset.mem_insert] at hm
          rcases hm with hB | hmem
          · obtain ⟨z, hz⟩ := hUL
            have hz' := hz
            rw [G.mem_upperLeftVerts] at hz
            obtain ⟨t, ⟨_, hpt⟩, hzt⟩ := hz
            have hzB := G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
              (G.mem_leftNeighbors.1 (List.getElem_mem t.isLt)).1 hzt
            have hle := minSubtree_le rf
              (hsub_eq ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hz'))
            rw [hB] at hle; exact (not_le_of_gt hzB hle).elim
          · rcases Finset.mem_union.1 hmem with hU | hLR
            · exact Finset.min'_le _ _ hU
            · rcases Finset.mem_union.1 hLR with hL | hR
              · rw [G.mem_leftChildVerts] at hL
                obtain ⟨i, ⟨hik, hpi⟩, hi⟩ := hL
                have hm' := Finset.min'_mem _ hUL
                rw [G.mem_upperLeftVerts] at hm'
                obtain ⟨t, ⟨hkt, hpt⟩, ht⟩ := hm'
                have hlt : (G.leftNeighbors B)[t.val] < (G.leftNeighbors B)[i.val] :=
                  (List.pairwise_iff_getElem.1 (G.pairwise_gt_leftNeighbors B)) i.val t.val i.isLt
                    t.isLt (by omega)
                exact (G.disjoint_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
                  ((rf.mem_children_iff B _).2 hpi) hlt ht hi).le
              · rw [G.mem_rightChildVerts] at hR
                obtain ⟨j, ⟨_, hpj⟩, hj⟩ := hR
                have hgt := G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpj)
                  (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 hj
                exact (not_le_of_gt hgt (minSubtree_le rf (rf.self_mem_subtreeVerts B))).elim
      rw [hmin_eq]
    · have hUL0 : G.upperLeftVerts rf B k.val = ∅ := Finset.not_nonempty_iff_eq_empty.1 hUL
      by_cases hk0_adl : k.val = 0 ∧ G.IsNonFAdlLeft F B
      · rw [ite_eq_left (Or.inr hk0_adl)]
        have hL0 : G.leftChildVerts rf B k.val = ∅ := hk0_adl.1 ▸ G.leftChildVerts_zero rf B
        have hmin_B : minSubtree rf B = B := by
          apply le_antisymm (minSubtree_le rf (rf.self_mem_subtreeVerts B))
          have hm := minSubtree_mem rf B
          rw [hsub_eq, hUL0, hL0, Finset.empty_union, Finset.empty_union, Finset.mem_insert] at hm
          rcases hm with hB | hR
          · rw [hB]
          · rw [G.mem_rightChildVerts] at hR
            obtain ⟨j, ⟨_, hpj⟩, hj⟩ := hR
            exact (G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpj)
              (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 hj).le
        obtain ⟨h0, hnf_pred⟩ := (G.isNonFAdlLeft_iff F B).1 hk0_adl.2
        let u0 : Fin n := ⟨B.val - 1, by have := B.isLt; omega⟩
        obtain ⟨hu0_lt, hadl, _⟩ := (G.isNonFAdl_iff F u0).1 hnf_pred
        have hBeq : (⟨u0.val + 1, hu0_lt⟩ : Fin n) = B := Fin.ext (by dsimp [u0]; omega)
        have hlenL : 0 < (G.leftNeighbors B).length := by
          rw [← hBeq]
          exact (G.getElem_leftNeighbors_zero_of_succ
            (G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1)).1
        rw [G.upperLeftLeftPos_eq]; dsimp only
        rw [hsub_len_L, hsub_len_R, hUL0, dite_eq_right Finset.not_nonempty_empty,
          dite_eq_left ⟨hk0_adl.1, by omega, hk0_adl.2⟩, hmin_B,
          G.leftAdlPos_eq_posL_zero hk0_adl.2 hlenL σ, hσB,
          BarStacking.posL_glueAtRight_ge qStar k s₁ s₂ ⟨0, hlenL⟩ (by omega)]
        simp [hk0_adl.1]
      · rw [ite_eq_right (fun h => h.elim hUL hk0_adl), G.lowerLeftPos_eq]
        by_cases hL : (G.leftChildVerts rf B k.val).Nonempty
        · rw [dite_eq_left hL]
          have hmin_eq : minSubtree rf B = (G.leftChildVerts rf B k.val).min' hL := by
            apply le_antisymm
            · exact minSubtree_le rf (hsub_eq ▸ Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.min'_mem _ hL))))
            · have hm := minSubtree_mem rf B
              rw [hsub_eq, hUL0, Finset.empty_union, Finset.mem_insert] at hm
              rcases hm with hB | hmem
              · obtain ⟨z, hz⟩ := hL
                have hzB : z < B := by
                  rw [G.mem_leftChildVerts] at hz
                  obtain ⟨i, ⟨_, hpi⟩, hzi⟩ := hz
                  exact G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpi)
                    (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hzi
                have hle := minSubtree_le rf (hsub_eq ▸ Finset.mem_insert_of_mem
                  (Finset.mem_union_right _ (Finset.mem_union_left _ hz)))
                rw [hB] at hle; exact (not_le_of_gt hzB hle).elim
              · rcases Finset.mem_union.1 hmem with hL' | hR
                · exact Finset.min'_le _ _ hL'
                · rw [G.mem_rightChildVerts] at hR
                  obtain ⟨j, ⟨_, hpj⟩, hj⟩ := hR
                  have hgt := G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpj)
                    (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 hj
                  exact (not_le_of_gt hgt (minSubtree_le rf (rf.self_mem_subtreeVerts B))).elim
          rw [hmin_eq]
        · rw [dite_eq_right hL]
          have hL0 : G.leftChildVerts rf B k.val = ∅ := Finset.not_nonempty_iff_eq_empty.1 hL
          have hmin_B : minSubtree rf B = B := by
            apply le_antisymm (minSubtree_le rf (rf.self_mem_subtreeVerts B))
            have hm := minSubtree_mem rf B
            rw [hsub_eq, hUL0, hL0, Finset.empty_union, Finset.empty_union, Finset.mem_insert] at hm
            rcases hm with hB | hR
            · rw [hB]
            · rw [G.mem_rightChildVerts] at hR
              obtain ⟨j, ⟨_, hpj⟩, hj⟩ := hR
              exact (G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpj)
                (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 hj).le
          rw [hmin_B]
          by_cases hnflB : G.IsNonFAdlLeft F B
          · have hk_pos : 0 < k.val := by
              by_contra hk0; exact hk0_adl ⟨by omega, hnflB⟩
            have hlenL : 0 < (G.leftNeighbors B).length :=
              lt_of_lt_of_le hk_pos (Nat.le_of_lt_succ k.isLt)
            rw [dite_eq_left ⟨hk_pos, hnflB⟩, G.leftAdlPos_eq_posL_zero hnflB hlenL σ, hσB,
              BarStacking.posL_glueAtRight_lt qStar k s₁ s₂ ⟨0, hlenL⟩ hk_pos]
          · rw [dite_eq_right (fun h => hnflB h.2), G.leftAdlPos_eq_zero_of_not hnflB σ]
  · rw [G.lowerRightPos_eq]
    by_cases hR : (G.rightChildVerts rf B qStar.val).Nonempty
    · rw [dite_eq_left hR]
      have hmax_eq : maxSubtree rf B = (G.rightChildVerts rf B qStar.val).max' hR := by
        apply le_antisymm
        · have hm := maxSubtree_mem rf B
          rw [hsub_eq, Finset.mem_insert] at hm
          rcases hm with hB | hmem
          · obtain ⟨z, hz⟩ := hR
            have hBz : B < z := by
              rw [G.mem_rightChildVerts] at hz
              obtain ⟨j, ⟨_, hpj⟩, hzj⟩ := hz
              exact G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpj)
                (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 hzj
            have hle := le_maxSubtree rf (hsub_eq ▸ Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (Finset.mem_union_right _ hz)))
            rw [hB] at hle; exact (not_le_of_gt hBz hle).elim
          · rcases Finset.mem_union.1 hmem with hU | hLR
            · rw [G.mem_upperLeftVerts] at hU
              obtain ⟨t, ⟨_, hpt⟩, ht⟩ := hU
              have hlt := G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
                (G.mem_leftNeighbors.1 (List.getElem_mem t.isLt)).1 ht
              exact (not_le_of_gt hlt (le_maxSubtree rf (rf.self_mem_subtreeVerts B))).elim
            · rcases Finset.mem_union.1 hLR with hL | hR'
              · rw [G.mem_leftChildVerts] at hL
                obtain ⟨i, ⟨_, hpi⟩, hi⟩ := hL
                have hlt := G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpi)
                  (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hi
                exact (not_le_of_gt hlt (le_maxSubtree rf (rf.self_mem_subtreeVerts B))).elim
              · exact Finset.le_max' _ _ hR'
        · exact le_maxSubtree rf (hsub_eq ▸ Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.max'_mem _ hR))))
      rw [hmax_eq]
    · rw [dite_eq_right hR]
      have hR0 : G.rightChildVerts rf B qStar.val = ∅ := Finset.not_nonempty_iff_eq_empty.1 hR
      have hmax_B : maxSubtree rf B = B := by
        apply le_antisymm _ (le_maxSubtree rf (rf.self_mem_subtreeVerts B))
        have hm := maxSubtree_mem rf B
        rw [hsub_eq, hR0, Finset.union_empty, Finset.mem_insert] at hm
        rcases hm with hB | hmem
        · rw [hB]
        · rcases Finset.mem_union.1 hmem with hU | hL
          · rw [G.mem_upperLeftVerts] at hU
            obtain ⟨t, ⟨_, hpt⟩, ht⟩ := hU
            exact (G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
              (G.mem_leftNeighbors.1 (List.getElem_mem t.isLt)).1 ht).le
          · rw [G.mem_leftChildVerts] at hL
            obtain ⟨i, ⟨_, hpi⟩, hi⟩ := hL
            exact (G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpi)
              (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hi).le
      rw [hmax_B]
      by_cases hnfB : G.IsNonFAdl F B
      · have hq_pos : 0 < qStar.val := by
          by_contra hq0
          obtain ⟨hB_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F B).1 hnfB
          obtain ⟨hlen, hget0⟩ := G.getElem_rightNeighbors_zero_of_succ
            (G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1)
          have hP_eq : P = ⟨B.val + 1, hB_lt⟩ := by
            have := G.getElem_rightIdx B P hBP hadj
            have h0' : (G.rightNeighbors B)[qStar.val] = (G.rightNeighbors B)[0]'hlen := by
              simp only [show qStar.val = 0 by omega]
            rw [h0', hget0] at this; exact this.symm
          exact hnF (by rw [← hP_eq]; exact (rf.adj_of_parent hpar).symm)
        rw [dite_eq_left ⟨hq_pos, hnfB⟩,
          G.rightAdlPos_eq_posR_zero hnfB (lt_trans hq_pos qStar.isLt) σ, hσB,
          BarStacking.posR_glueAtRight_lt qStar k s₁ s₂
            ⟨0, lt_trans hq_pos qStar.isLt⟩ hq_pos]
      · rw [dite_eq_right (fun h => hnfB h.2), G.rightAdlPos_eq_zero_of_not hnfB σ]

/-- Exact merge theorem for a bar `B` with right parent `B < P`: `P(B, k, l, r)` equals the
optimal seam-aligned combination of `upperLeftOptPlus` and `lowerOptPlus`. -/
theorem subtreeOptPlus_eq_merge_right [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) {B P : Fin n} (hpar : rf.parent B = some P) (hBP : B < P)
    (k : Fin ((G.leftNeighbors B).length + 1)) (l r : Fin (G.maxDegree + 1)) :
    let hadj := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpar).symm)
    let qStar := G.rightIdx B P hBP hadj
    let b' := (G.rightNeighbors B).length - qStar.val - 1
    let rL : Fin ((G.leftNeighbors B).length + 1) :=
      ⟨(G.leftNeighbors B).length - k.val, by omega⟩
    G.subtreeOptPlus hF_dep rf B k.val l r =
      if hpos : 0 < k.val ∧ (G.upperLeftVerts rf B k.val).Nonempty then
        finsetInfTop Finset.univ fun bMid : Fin (G.maxDegree + 1) =>
          (finsetInfTop Finset.univ fun aMid : Fin (G.maxDegree + 1) =>
            G.upperLeftOptPlus hF_dep rf B (by omega : b' ≤ (G.rightNeighbors B).length)
              rL (Fin.last b') l aMid +
              (G.seamAdlCost F ((G.upperLeftVerts rf B k.val).max' hpos.2)
                aMid.val bMid.val : WithTop ℝ)) +
          G.lowerOptPlus hF_dep rf B k qStar.castSucc bMid r
      else @ite _ ((G.upperLeftVerts rf B k.val).Nonempty ∨ (k.val = 0 ∧ G.IsNonFAdlLeft F B))
        (Classical.propDecidable _)
        (G.upperLeftOptPlus hF_dep rf B (by omega : b' ≤ (G.rightNeighbors B).length)
          rL (Fin.last b') l ⟨0, Nat.succ_pos _⟩ +
          G.lowerOptPlus hF_dep rf B k qStar.castSucc ⟨0, Nat.succ_pos _⟩ r)
        (G.upperLeftOptPlus hF_dep rf B (by omega : b' ≤ (G.rightNeighbors B).length)
          rL (Fin.last b') ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ +
          G.lowerOptPlus hF_dep rf B k qStar.castSucc l r) := by
  intro hadj qStar b' rL
  let UL := G.upperLeftVerts rf B k.val
  let LO := G.leftChildVerts rf B k.val ∪ G.rightChildVerts rf B qStar.val
  have hdisj_UL_LO : Disjoint UL LO := by
    rw [Finset.disjoint_left]; intro x hx hy
    rw [G.mem_upperLeftVerts] at hx
    obtain ⟨t, ⟨hkt, hpt⟩, hxt⟩ := hx
    have htB := (G.mem_leftNeighbors.1 (List.getElem_mem t.isLt)).1
    rcases Finset.mem_union.1 hy with hyL | hyR
    · rw [G.mem_leftChildVerts] at hyL
      obtain ⟨i, ⟨hik, hpi⟩, hyi⟩ := hyL
      have hlt := (List.pairwise_iff_getElem.1 (G.pairwise_gt_leftNeighbors B))
        i.val t.val i.isLt t.isLt (by omega)
      exact lt_irrefl x (G.disjoint_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
        ((rf.mem_children_iff B _).2 hpi) hlt hxt hyi)
    · rw [G.mem_rightChildVerts] at hyR
      obtain ⟨j, ⟨_, hpj⟩, hyj⟩ := hyR
      exact lt_irrefl x ((G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
        htB hxt).trans (G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpj)
          (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 hyj))
  have hB_not_LO : B ∉ LO := fun hB => by
    rcases Finset.mem_union.1 hB with hL | hR
    · rw [G.mem_leftChildVerts] at hL; obtain ⟨i, ⟨_, hpi⟩, hBi⟩ := hL
      exact rf.self_not_mem_child_subtreeVerts ((rf.mem_children_iff B _).2 hpi) hBi
    · rw [G.mem_rightChildVerts] at hR; obtain ⟨j, ⟨_, hpj⟩, hBj⟩ := hR
      exact rf.self_not_mem_child_subtreeVerts ((rf.mem_children_iff B _).2 hpj) hBj
  have hB_not_UL : B ∉ UL := fun hB => by
    rw [G.mem_upperLeftVerts] at hB; obtain ⟨t, ⟨_, hpt⟩, hBt⟩ := hB
    exact rf.self_not_mem_child_subtreeVerts ((rf.mem_children_iff B _).2 hpt) hBt
  have hsub_len_L : (G.leftNeighbors B).length - rL.val = k.val := by simp [rL]; omega
  -- Glued stacking `σ` agreeing with `σ₁` on `LO`, `σ₂` on `UL`, and `glueAtRight` on `B`.
  let glueCfg (σ₁ : G.ChartStacking) (s₁ : BarStacking k.val qStar.val)
      (σ₂ : G.ChartStacking) (s₂ : BarStacking rL.val b') : G.ChartStacking :=
    Function.update (fun u => if u ∈ UL then σ₂ u else σ₁ u) B
      (BarStacking.glueAtRight qStar k s₁ s₂)
  have hglue_B : ∀ σ₁ s₁ σ₂ s₂,
      glueCfg σ₁ s₁ σ₂ s₂ B = BarStacking.glueAtRight qStar k s₁ s₂ :=
    fun _ _ _ _ => Function.update_self ..
  have hglue_UL : ∀ σ₁ s₁ σ₂ s₂, ∀ u ∈ UL,
      glueCfg σ₁ s₁ σ₂ s₂ u = σ₂ u := fun σ₁ s₁ σ₂ s₂ u hu => by
    have hne : u ≠ B := fun h => hB_not_UL (h ▸ hu)
    simp [glueCfg, hne, hu]
  have hglue_LO : ∀ σ₁ s₁ σ₂ s₂, ∀ u ∈ LO,
      glueCfg σ₁ s₁ σ₂ s₂ u = σ₁ u := fun σ₁ s₁ σ₂ s₂ u hu => by
    have hne : u ≠ B := fun h => hB_not_LO (h ▸ hu)
    have hnot : u ∉ UL := Finset.disjoint_right.1 hdisj_UL_LO hu
    simp [glueCfg, hne, hnot]
  have hglue_par : ∀ σ₁ s₁ σ₂ s₂,
      G.parentBlockPosPlus hF_dep rf B P hpar (glueCfg σ₁ s₁ σ₂ s₂ B) = k.val :=
    fun σ₁ s₁ σ₂ s₂ => by
      rw [G.parentBlockPosPlus_of_gt hF_dep rf hpar hBP hadj, hglue_B]
      exact congrArg Fin.val (BarStacking.posR_glueAtRight_self qStar k s₁ s₂)
  -- When `k = 0`, `upperLeftRightPos = 0` and `lowerLeftPos = 0` automatically.
  have hk0_pos : k.val = 0 → ∀ (σ : G.ChartStacking) (s₁ : BarStacking k.val qStar.val),
      G.upperLeftRightPos F rf B rL.val σ = 0 ∧
      G.lowerLeftPos F rf B k.val qStar.val σ s₁ = 0 := by
    intro hk0 σ s₁
    constructor
    · rw [G.upperLeftRightPos_eq]; dsimp only; rw [hsub_len_L, hk0]
      by_cases hnflB : G.IsNonFAdlLeft F B
      · rw [dite_eq_left ⟨rfl, hnflB⟩]
      · rw [dite_eq_right (fun h => hnflB h.2)]
        by_cases hne : (G.upperLeftVerts rf B 0).Nonempty
        · rw [dite_eq_left hne]
          let u := (G.upperLeftVerts rf B 0).max' hne
          refine G.rightAdlPos_eq_zero_of_not ?_ σ
          intro hnf_u
          obtain ⟨hu_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F u).1 hnf_u
          let w : Fin n := ⟨u.val + 1, hu_lt⟩
          have hu_lt_B : u < B := by
            have hm := Finset.max'_mem _ hne; rw [G.mem_upperLeftVerts] at hm
            obtain ⟨t, ⟨_, hpt⟩, hmt⟩ := hm
            exact G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
              (G.mem_leftNeighbors.1 (List.getElem_mem t.isLt)).1 hmt
          by_cases hwB : w = B
          · have h0_B : 0 < B.val := by have : u.val < B.val := hu_lt_B; omega
            have hu_pred : u = ⟨B.val - 1, by have := B.isLt; omega⟩ := by
              have : u.val + 1 = B.val := congrArg Fin.val hwB
              exact Fin.ext (by dsimp; omega)
            exact hnflB ((G.isNonFAdlLeft_iff F B).2 ⟨h0_B, by rwa [← hu_pred]⟩)
          · have hw_lt_B : w < B := lt_of_le_of_ne
              (by change u.val + 1 ≤ B.val; have : u.val < B.val := hu_lt_B; omega) hwB
            have hu_sub : u ∈ rf.subtreeVerts B := by
              have hm := Finset.max'_mem _ hne; rw [G.mem_upperLeftVerts] at hm
              obtain ⟨t, ⟨_, hpt⟩, hmt⟩ := hm
              exact rf.subtreeVerts_subset_of_parent hpt hmt
            have hw_sub : w ∈ rf.subtreeVerts B :=
              G.subtreeVerts_convex hF_dep rf hu_sub (rf.self_mem_subtreeVerts B)
                ((reachable_of_mem_subtreeVerts rf hu_sub).trans
                  (hF_reach u w (G.adlGraph_adj_iff.1 hadl).1))
                (by change u.val ≤ u.val + 1; omega) hw_lt_B.le
            rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hw_sub with heq | ⟨c, hc, hwc⟩
            · exact hwB heq
            · have hpc := (rf.mem_children_iff B c).1 hc
              have hadj_c := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpc))
              have hcB : c < B := by
                rcases lt_trichotomy c B with h1 | h1 | h1
                · exact h1
                · exact (G.graph.ne_of_adj hadj_c h1.symm).elim
                · exact (lt_asymm hw_lt_B (G.child_subtreeVerts_gt hF_dep rf hc h1 hwc)).elim
              have hw_mem : w ∈ G.upperLeftVerts rf B 0 :=
                (G.mem_upperLeftVerts rf B 0).2 ⟨G.leftIdx c B hcB hadj_c.symm,
                  ⟨Nat.zero_le _, by simpa [G.getElem_leftIdx] using hpc⟩,
                  by simpa [G.getElem_leftIdx] using hwc⟩
              have hle := Finset.le_max' _ w hw_mem
              have : u.val + 1 ≤ u.val := hle; omega
        · rw [dite_eq_right hne]
    · rw [G.lowerLeftPos_eq]
      have hL0 : G.leftChildVerts rf B k.val = ∅ := hk0 ▸ G.leftChildVerts_zero rf B
      rw [hL0, dite_eq_right Finset.not_nonempty_empty,
        dite_eq_right (fun h => by have := h.1; omega)]
  rw [G.subtreeOptPlus_child hF_dep rf hpar]
  by_cases hpos : 0 < k.val ∧ (G.upperLeftVerts rf B k.val).Nonempty
  · rw [dite_eq_left hpos]
    apply le_antisymm
    · refine le_finsetInfTop fun bMid _ => ?_
      rw [finsetInfTop_add_right]
      refine le_finsetInfTop fun aMid _ => ?_
      rw [G.upperLeftOptPlus_eq, G.lowerOptPlus_eq]
      rw [finsetInfTop_add_right, finsetInfTop_add_right]
      refine le_finsetInfTop fun cfg2 hcfg2 => ?_
      rw [finsetInfTop_add_left]
      refine le_finsetInfTop fun cfg1 hcfg1 => ?_
      obtain ⟨hL2, hR2⟩ := (Finset.mem_filter.1 hcfg2).2
      obtain ⟨hL1, hR1⟩ := (Finset.mem_filter.1 hcfg1).2
      simp only [Fin.val_castSucc, Fin.val_last] at hL1 hR1 hL2 hR2
      let σ := glueCfg cfg1.1 cfg1.2 cfg2.1 cfg2.2
      have hbd := G.boundaryPos_glueAtRight hF_nadl hF_dep rf hpar hBP k σ cfg1.2 cfg2.2
        (hglue_B ..)
      have hcost := G.subtreeCostPlus_eq_lower_add_upperLeft hF_nadl hF_dep hF_reach rf hpar hBP k
        σ cfg1.2 cfg2.2 (hglue_B ..)
      have hmem : σ ∈ Finset.univ.filter fun σ' : G.ChartStacking =>
          G.parentBlockPosPlus hF_dep rf B P hpar (σ' B) = k.val ∧
          G.leftAdlPos F σ' (minSubtree rf B) = l.val ∧
          G.rightAdlPos F σ' (maxSubtree rf B) = r.val := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hglue_par .., ?_, ?_⟩
        · rw [hbd.1, ite_eq_left (Or.inl hpos.2),
            G.upperLeftLeftPos_eq_of_eq_on rf B rL.val b' cfg2.2
              (fun u hu => hglue_UL cfg1.1 cfg1.2 cfg2.1 cfg2.2 u
                (by rw [hsub_len_L] at hu; exact hu)), hL2]
        · rw [hbd.2, G.lowerRightPos_eq_of_eq_on rf B k.val qStar.val cfg1.2
            (fun u hu => hglue_LO cfg1.1 cfg1.2 cfg2.1 cfg2.2 u (Finset.mem_union_right _ hu)), hR1]
      refine (finsetInfTop_le hmem).trans ?_
      rw [hcost, dite_eq_left hpos,
        G.lowerCostPlus_eq_of_eq_on hF_dep rf B k.val qStar.val _ _ cfg1.2
          (hglue_LO cfg1.1 cfg1.2 cfg2.1 cfg2.2),
        G.upperLeftCostPlus_eq_of_eq_on hF_dep rf B rL.val b' _ _ cfg2.2
          (fun u hu => hglue_UL cfg1.1 cfg1.2 cfg2.1 cfg2.2 u
            (by rw [hsub_len_L] at hu; exact hu)),
        G.upperLeftRightPos_eq_of_eq_on rf B rL.val
          (fun u hu => hglue_UL cfg1.1 cfg1.2 cfg2.1 cfg2.2 u
            (by rw [hsub_len_L] at hu; exact hu)), hR2,
        G.lowerLeftPos_eq_of_eq_on rf B k.val qStar.val cfg1.2
          (fun u hu => hglue_LO cfg1.1 cfg1.2 cfg2.1 cfg2.2 u (Finset.mem_union_left _ hu)), hL1]
      simp only [Fin.val_castSucc, Fin.val_last, ← WithTop.coe_add, WithTop.coe_le_coe]
      linarith
    · refine le_finsetInfTop fun σ hσ => ?_
      obtain ⟨hpb, hL, hR⟩ := (Finset.mem_filter.1 hσ).2
      rw [G.parentBlockPosPlus_of_gt hF_dep rf hpar hBP hadj] at hpb
      obtain ⟨s₁', s₂', hmoves⟩ := BarStacking.exists_split_at_right (σ B) qStar
      have hpos_eq : ((σ B).posR qStar) = k := Fin.ext hpb
      let s₁ : BarStacking k.val qStar.val := hpos_eq ▸ s₁'
      let s₂ : BarStacking ((G.leftNeighbors B).length - k.val) b' := hpos_eq ▸ s₂'
      have hσB : σ B = BarStacking.glueAtRight qStar k s₁ s₂ := by
        apply BarStacking.ext
        rw [BarStacking.moves_glueAtRight, hmoves]
        cases hpos_eq; rfl
      have hbd := G.boundaryPos_glueAtRight hF_nadl hF_dep rf hpar hBP k σ s₁ s₂ hσB
      have hcost := G.subtreeCostPlus_eq_lower_add_upperLeft hF_nadl hF_dep hF_reach rf hpar hBP k
        σ s₁ s₂ hσB
      let aMid : Fin (G.maxDegree + 1) := ⟨G.upperLeftRightPos F rf B rL.val σ,
        G.upperLeftRightPos_lt rf B rL.val σ⟩
      let bMid : Fin (G.maxDegree + 1) := ⟨G.lowerLeftPos F rf B k.val qStar.val σ s₁,
        G.lowerLeftPos_lt rf B k.val qStar.val (Nat.le_of_lt qStar.isLt) σ s₁⟩
      refine (finsetInfTop_le (a := bMid) (Finset.mem_univ bMid)).trans ?_
      have h2 : G.upperLeftOptPlus hF_dep rf B (by omega) rL (Fin.last b') l aMid ≤
          (G.upperLeftCostPlus hF_dep rf B rL.val b' (Nat.sub_le _ _) (by omega) σ s₂ :
            WithTop ℝ) := by
        rw [G.upperLeftOptPlus_eq]
        exact finsetInfTop_le (a := (σ, s₂))
          (Finset.mem_filter.2 ⟨Finset.mem_univ _,
            by simp [Fin.val_last, ← hL, hbd.1, ite_eq_left (Or.inl hpos.2)]; rfl, rfl⟩)
      have h1 : G.lowerOptPlus hF_dep rf B k qStar.castSucc bMid r ≤
          (G.lowerCostPlus hF_dep rf B k.val qStar.val (Nat.le_of_lt_succ k.isLt)
            (Nat.le_of_lt qStar.isLt) σ s₁ : WithTop ℝ) := by
        rw [G.lowerOptPlus_eq]
        exact finsetInfTop_le (a := (σ, s₁))
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hbd.2 ▸ hR⟩)
      refine (add_le_add
        ((finsetInfTop_le (a := aMid) (Finset.mem_univ aMid)).trans (add_le_add h2 le_rfl))
        h1).trans ?_
      rw [hcost, dite_eq_left hpos]
      simp only [aMid, bMid, rL, ← WithTop.coe_add, WithTop.coe_le_coe]
      linarith
  · rw [dite_eq_right hpos]
    by_cases hown : (G.upperLeftVerts rf B k.val).Nonempty ∨ (k.val = 0 ∧ G.IsNonFAdlLeft F B)
    · rw [ite_eq_left hown]
      have hk0 : k.val = 0 := by
        rcases hown with hne | ⟨hk0, _⟩
        · by_contra hne0; exact hpos ⟨by omega, hne⟩
        · exact hk0
      apply le_antisymm
      · rw [G.upperLeftOptPlus_eq, G.lowerOptPlus_eq]
        rw [finsetInfTop_add_right]
        refine le_finsetInfTop fun cfg2 hcfg2 => ?_
        rw [finsetInfTop_add_left]
        refine le_finsetInfTop fun cfg1 hcfg1 => ?_
        obtain ⟨hL2, _⟩ := (Finset.mem_filter.1 hcfg2).2
        obtain ⟨_, hR1⟩ := (Finset.mem_filter.1 hcfg1).2
        simp only [Fin.val_castSucc, Fin.val_last] at hL2 hR1
        let σ := glueCfg cfg1.1 cfg1.2 cfg2.1 cfg2.2
        have hbd := G.boundaryPos_glueAtRight hF_nadl hF_dep rf hpar hBP k σ cfg1.2 cfg2.2
          (hglue_B ..)
        have hcost := G.subtreeCostPlus_eq_lower_add_upperLeft hF_nadl hF_dep hF_reach rf
          hpar hBP k σ cfg1.2 cfg2.2 (hglue_B ..)
        have hmem : σ ∈ Finset.univ.filter fun σ' : G.ChartStacking =>
            G.parentBlockPosPlus hF_dep rf B P hpar (σ' B) = k.val ∧
            G.leftAdlPos F σ' (minSubtree rf B) = l.val ∧
            G.rightAdlPos F σ' (maxSubtree rf B) = r.val := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hglue_par .., ?_, ?_⟩
          · rw [hbd.1, ite_eq_left hown,
              G.upperLeftLeftPos_eq_of_eq_on rf B rL.val b' cfg2.2
                (fun u hu => hglue_UL cfg1.1 cfg1.2 cfg2.1 cfg2.2 u
                  (by rw [hsub_len_L] at hu; exact hu)), hL2]
          · rw [hbd.2, G.lowerRightPos_eq_of_eq_on rf B k.val qStar.val cfg1.2
              (fun u hu => hglue_LO cfg1.1 cfg1.2 cfg2.1 cfg2.2 u (Finset.mem_union_right _ hu)),
              hR1]
        refine (finsetInfTop_le hmem).trans ?_
        rw [hcost, dite_eq_right hpos, add_zero,
          G.lowerCostPlus_eq_of_eq_on hF_dep rf B k.val qStar.val _ _ cfg1.2
            (hglue_LO cfg1.1 cfg1.2 cfg2.1 cfg2.2),
          G.upperLeftCostPlus_eq_of_eq_on hF_dep rf B rL.val b' _ _ cfg2.2
            (fun u hu => hglue_UL cfg1.1 cfg1.2 cfg2.1 cfg2.2 u
              (by rw [hsub_len_L] at hu; exact hu))]
        simp only [Fin.val_castSucc, Fin.val_last, ← WithTop.coe_add, WithTop.coe_le_coe]
        linarith
      · refine le_finsetInfTop fun σ hσ => ?_
        obtain ⟨hpb, hL, hR⟩ := (Finset.mem_filter.1 hσ).2
        rw [G.parentBlockPosPlus_of_gt hF_dep rf hpar hBP hadj] at hpb
        obtain ⟨s₁', s₂', hmoves⟩ := BarStacking.exists_split_at_right (σ B) qStar
        have hpos_eq : ((σ B).posR qStar) = k := Fin.ext hpb
        let s₁ : BarStacking k.val qStar.val := hpos_eq ▸ s₁'
        let s₂ : BarStacking ((G.leftNeighbors B).length - k.val) b' := hpos_eq ▸ s₂'
        have hσB : σ B = BarStacking.glueAtRight qStar k s₁ s₂ := by
          apply BarStacking.ext; rw [BarStacking.moves_glueAtRight, hmoves]; cases hpos_eq; rfl
        have hbd := G.boundaryPos_glueAtRight hF_nadl hF_dep rf hpar hBP k σ s₁ s₂ hσB
        have hcost := G.subtreeCostPlus_eq_lower_add_upperLeft hF_nadl hF_dep hF_reach rf
          hpar hBP k σ s₁ s₂ hσB
        have h00 := hk0_pos hk0 σ s₁
        have h2 : G.upperLeftOptPlus hF_dep rf B (by omega) rL (Fin.last b')
              l ⟨0, Nat.succ_pos _⟩ ≤
            (G.upperLeftCostPlus hF_dep rf B rL.val b' (Nat.sub_le _ _) (by omega) σ s₂ :
              WithTop ℝ) := by
          rw [G.upperLeftOptPlus_eq]
          exact finsetInfTop_le (a := (σ, s₂))
            (Finset.mem_filter.2 ⟨Finset.mem_univ _,
              by simp [Fin.val_last, ← hL, hbd.1, ite_eq_left hown]; rfl, h00.1⟩)
        have h1 : G.lowerOptPlus hF_dep rf B k qStar.castSucc ⟨0, Nat.succ_pos _⟩ r ≤
            (G.lowerCostPlus hF_dep rf B k.val qStar.val (Nat.le_of_lt_succ k.isLt)
              (Nat.le_of_lt qStar.isLt) σ s₁ : WithTop ℝ) := by
          rw [G.lowerOptPlus_eq]
          exact finsetInfTop_le (a := (σ, s₁))
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, h00.2, hbd.2 ▸ hR⟩)
        refine (add_le_add h2 h1).trans ?_
        rw [hcost, dite_eq_right hpos, add_zero]
        simp only [← WithTop.coe_add, WithTop.coe_le_coe]
        linarith
    · rw [ite_eq_right hown]
      have hUL0 : G.upperLeftVerts rf B k.val = ∅ :=
        Finset.not_nonempty_iff_eq_empty.1 (fun h => hown (Or.inl h))
      have hup_00 : ∀ (σ : G.ChartStacking) (s₂ : BarStacking rL.val b'),
          G.upperLeftLeftPos F rf B rL.val b' σ s₂ = 0 ∧
          G.upperLeftRightPos F rf B rL.val σ = 0 := fun σ s₂ => by
        constructor
        · rw [G.upperLeftLeftPos_eq]; dsimp only; rw [hsub_len_L, hUL0]
          rw [dite_eq_right Finset.not_nonempty_empty,
            dite_eq_right (fun h => hown (Or.inr ⟨h.1, h.2.2⟩))]
        · rw [G.upperLeftRightPos_eq]; dsimp only
          simp only [hsub_len_L, hUL0, dite_eq_right Finset.not_nonempty_empty]
          split_ifs <;> rfl
      apply le_antisymm
      · rw [G.upperLeftOptPlus_eq, G.lowerOptPlus_eq]
        rw [finsetInfTop_add_right]
        refine le_finsetInfTop fun cfg2 _ => ?_
        rw [finsetInfTop_add_left]
        refine le_finsetInfTop fun cfg1 hcfg1 => ?_
        obtain ⟨hL1, hR1⟩ := (Finset.mem_filter.1 hcfg1).2
        simp only [Fin.val_castSucc] at hL1 hR1
        let σ := glueCfg cfg1.1 cfg1.2 cfg2.1 cfg2.2
        have hbd := G.boundaryPos_glueAtRight hF_nadl hF_dep rf hpar hBP k σ cfg1.2 cfg2.2
          (hglue_B ..)
        have hcost := G.subtreeCostPlus_eq_lower_add_upperLeft hF_nadl hF_dep hF_reach rf
          hpar hBP k σ cfg1.2 cfg2.2 (hglue_B ..)
        have hmem : σ ∈ Finset.univ.filter fun σ' : G.ChartStacking =>
            G.parentBlockPosPlus hF_dep rf B P hpar (σ' B) = k.val ∧
            G.leftAdlPos F σ' (minSubtree rf B) = l.val ∧
            G.rightAdlPos F σ' (maxSubtree rf B) = r.val := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hglue_par .., ?_, ?_⟩
          · rw [hbd.1, ite_eq_right hown, G.lowerLeftPos_eq_of_eq_on rf B k.val qStar.val cfg1.2
              (fun u hu => hglue_LO cfg1.1 cfg1.2 cfg2.1 cfg2.2 u (Finset.mem_union_left _ hu)),
              hL1]
          · rw [hbd.2, G.lowerRightPos_eq_of_eq_on rf B k.val qStar.val cfg1.2
              (fun u hu => hglue_LO cfg1.1 cfg1.2 cfg2.1 cfg2.2 u (Finset.mem_union_right _ hu)),
              hR1]
        refine (finsetInfTop_le hmem).trans ?_
        rw [hcost, dite_eq_right hpos, add_zero,
          G.lowerCostPlus_eq_of_eq_on hF_dep rf B k.val qStar.val _ _ cfg1.2
            (hglue_LO cfg1.1 cfg1.2 cfg2.1 cfg2.2),
          G.upperLeftCostPlus_eq_of_eq_on hF_dep rf B rL.val b' _ _ cfg2.2
            (fun u hu => hglue_UL cfg1.1 cfg1.2 cfg2.1 cfg2.2 u
              (by rw [hsub_len_L] at hu; exact hu))]
        simp only [Fin.val_castSucc, Fin.val_last, ← WithTop.coe_add, WithTop.coe_le_coe]
        linarith
      · refine le_finsetInfTop fun σ hσ => ?_
        obtain ⟨hpb, hL, hR⟩ := (Finset.mem_filter.1 hσ).2
        rw [G.parentBlockPosPlus_of_gt hF_dep rf hpar hBP hadj] at hpb
        obtain ⟨s₁', s₂', hmoves⟩ := BarStacking.exists_split_at_right (σ B) qStar
        have hpos_eq : ((σ B).posR qStar) = k := Fin.ext hpb
        let s₁ : BarStacking k.val qStar.val := hpos_eq ▸ s₁'
        let s₂ : BarStacking ((G.leftNeighbors B).length - k.val) b' := hpos_eq ▸ s₂'
        have hσB : σ B = BarStacking.glueAtRight qStar k s₁ s₂ := by
          apply BarStacking.ext; rw [BarStacking.moves_glueAtRight, hmoves]; cases hpos_eq; rfl
        have hbd := G.boundaryPos_glueAtRight hF_nadl hF_dep rf hpar hBP k σ s₁ s₂ hσB
        have hcost := G.subtreeCostPlus_eq_lower_add_upperLeft hF_nadl hF_dep hF_reach rf
          hpar hBP k σ s₁ s₂ hσB
        have h2 : G.upperLeftOptPlus hF_dep rf B (by omega) rL (Fin.last b')
              ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ ≤
            (G.upperLeftCostPlus hF_dep rf B rL.val b' (Nat.sub_le _ _) (by omega) σ s₂ :
              WithTop ℝ) := by
          rw [G.upperLeftOptPlus_eq]
          exact finsetInfTop_le (a := (σ, s₂))
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hup_00 σ s₂).1, (hup_00 σ s₂).2⟩)
        have h1 : G.lowerOptPlus hF_dep rf B k qStar.castSucc l r ≤
            (G.lowerCostPlus hF_dep rf B k.val qStar.val (Nat.le_of_lt_succ k.isLt)
              (Nat.le_of_lt qStar.isLt) σ s₁ : WithTop ℝ) := by
          rw [G.lowerOptPlus_eq]
          exact finsetInfTop_le (a := (σ, s₁))
            (Finset.mem_filter.2 ⟨Finset.mem_univ _,
              by simp [Fin.val_castSucc, ← hL, hbd.1, ite_eq_right hown]; rfl, hbd.2 ▸ hR⟩)
        refine (add_le_add h2 h1).trans ?_
        rw [hcost, dite_eq_right hpos, add_zero]
        simp only [← WithTop.coe_add, WithTop.coe_le_coe]
        linarith

end LinkedBarChart

end Papers.arxiv_2511_16812
