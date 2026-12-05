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
# Semantic Upper-Left Table `D_↑_L` for Theorem 2 (`ForestPlusUpperL`)

Defines the exact semantic upper-left DP table `upperLeftOptPlus` when bar `B` has parent
`B < P`, and proves its base case and `consR`/`consL` step recurrences matching the `O(M^3)`
operators in `ForestPlusDP`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2511_16812

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-! ### 1. Semantic Upper-Left Table `upperLeftOptPlus` (`D_↑_L`) and Exact Recurrences -/

/-- Semantic upper-left table `D_↑_L(rL, rR, x, y)` in `WithTop ℝ`. -/
noncomputable def upperLeftOptPlus [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {b' : ℕ} (hb' : b' ≤ (G.rightNeighbors B).length)
    (rL : Fin ((G.leftNeighbors B).length + 1)) (rR : Fin (b' + 1))
    (x y : Fin (G.maxDegree + 1)) : WithTop ℝ :=
  finsetInfTop
    (Finset.univ.filter fun cfg : G.ChartStacking × BarStacking rL.val rR.val =>
      G.upperLeftLeftPos F rf B rL.val rR.val cfg.1 cfg.2 = x.val ∧
      G.upperLeftRightPos F rf B rL.val cfg.1 = y.val)
    (fun cfg => (G.upperLeftCostPlus hF_dep rf B rL.val rR.val
      (Nat.le_of_lt_succ rL.isLt) (le_trans (Nat.le_of_lt_succ rR.isLt) hb')
      cfg.1 cfg.2 : WithTop ℝ))

/-- Unfolding equation for `upperLeftOptPlus`. -/
lemma upperLeftOptPlus_eq [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {b' : ℕ} (hb' : b' ≤ (G.rightNeighbors B).length)
    (rL : Fin ((G.leftNeighbors B).length + 1)) (rR : Fin (b' + 1))
    (x y : Fin (G.maxDegree + 1)) :
    G.upperLeftOptPlus hF_dep rf B hb' rL rR x y =
      finsetInfTop
        (Finset.univ.filter fun cfg : G.ChartStacking × BarStacking rL.val rR.val =>
          G.upperLeftLeftPos F rf B rL.val rR.val cfg.1 cfg.2 = x.val ∧
          G.upperLeftRightPos F rf B rL.val cfg.1 = y.val)
        (fun cfg => (G.upperLeftCostPlus hF_dep rf B rL.val rR.val
          (Nat.le_of_lt_succ rL.isLt) (le_trans (Nat.le_of_lt_succ rR.isLt) hb')
          cfg.1 cfg.2 : WithTop ℝ)) := by
  unfold upperLeftOptPlus; rfl

/-- Semantic `consR` step value on `upperLeftOptPlus`. -/
noncomputable def upperLeftConsROpt [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {b' : ℕ} (hb' : b' ≤ (G.rightNeighbors B).length)
    (rL : Fin ((G.leftNeighbors B).length + 1)) (rR : Fin b')
    (x y : Fin (G.maxDegree + 1)) : WithTop ℝ :=
  finsetInfTop
    (Finset.univ.filter fun cfg : G.ChartStacking × BarStacking rL.val rR.val =>
      G.upperLeftLeftPos F rf B rL.val (rR.val + 1) cfg.1 cfg.2.consR = x.val ∧
      G.upperLeftRightPos F rf B rL.val cfg.1 = y.val)
    (fun cfg => (G.upperLeftCostPlus hF_dep rf B rL.val (rR.val + 1)
      (Nat.le_of_lt_succ rL.isLt) (le_trans rR.isLt hb')
      cfg.1 cfg.2.consR : WithTop ℝ))

/-- Semantic `consL` step value on `upperLeftOptPlus`. -/
noncomputable def upperLeftConsLOpt [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {b' : ℕ} (hb' : b' ≤ (G.rightNeighbors B).length)
    (rL : Fin (G.leftNeighbors B).length) (rR : Fin (b' + 1))
    (x y : Fin (G.maxDegree + 1)) : WithTop ℝ :=
  finsetInfTop
    (Finset.univ.filter fun cfg : G.ChartStacking × BarStacking rL.val rR.val =>
      G.upperLeftLeftPos F rf B (rL.val + 1) rR.val cfg.1 cfg.2.consL = x.val ∧
      G.upperLeftRightPos F rf B (rL.val + 1) cfg.1 = y.val)
    (fun cfg => (G.upperLeftCostPlus hF_dep rf B (rL.val + 1) rR.val
      rL.isLt (le_trans (Nat.le_of_lt_succ rR.isLt) hb')
      cfg.1 cfg.2.consL : WithTop ℝ))

/-- Base case `D_↑_L(0, 0, x, y)`: `0` when `x = 0 ∧ y = 0`, else `⊤`. -/
theorem upperLeftOptPlus_zero_zero [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {b' : ℕ} (hb' : b' ≤ (G.rightNeighbors B).length)
    (x y : Fin (G.maxDegree + 1)) :
    G.upperLeftOptPlus hF_dep rf B hb' 0 0 x y =
      if x.val = 0 ∧ y.val = 0 then (0 : WithTop ℝ) else ⊤ := by
  have hU0 := G.upperLeftVerts_end rf B
  have hlp : ∀ cfg : G.ChartStacking × BarStacking 0 0,
      G.upperLeftLeftPos F rf B 0 0 cfg.1 cfg.2 = 0 := fun cfg => by
    rw [G.upperLeftLeftPos_eq]; dsimp only
    simp only [Nat.sub_zero, hU0, dite_eq_right Finset.not_nonempty_empty]
    exact dite_eq_right (by omega)
  have hrp : ∀ σ : G.ChartStacking, G.upperLeftRightPos F rf B 0 σ = 0 := fun σ => by
    rw [G.upperLeftRightPos_eq]; dsimp only
    simp only [Nat.sub_zero, hU0, dite_eq_right Finset.not_nonempty_empty]
    split_ifs <;> rfl
  have hcost : ∀ cfg : G.ChartStacking × BarStacking 0 0,
      G.upperLeftCostPlus hF_dep rf B 0 0 (Nat.zero_le _) (Nat.zero_le _) cfg.1 cfg.2 = 0 := by
    intro cfg; rw [G.upperLeftCostPlus_eq]; dsimp only
    simp only [Nat.sub_zero, hU0, G.depEdgesIn_empty, Finset.sum_empty, Finset.univ_eq_empty,
      add_zero, zero_add]
    exact dite_eq_right (by omega)
  unfold upperLeftOptPlus
  dsimp only [Fin.val_zero]
  by_cases hxy : x.val = 0 ∧ y.val = 0
  · rw [ite_eq_left hxy]
    let cfg0 : G.ChartStacking × BarStacking 0 0 := (default, default)
    apply le_antisymm
    · refine (finsetInfTop_le (a := cfg0) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (hlp cfg0).trans hxy.1.symm, (hrp cfg0.1).trans hxy.2.symm⟩)).trans ?_
      rw [hcost cfg0]; exact le_rfl
    · refine le_finsetInfTop fun cfg _ => ?_
      rw [hcost cfg]; exact le_rfl
  · rw [ite_eq_right hxy, eq_top_iff]
    refine le_finsetInfTop fun cfg hcfg => ?_
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hcfg).2
    simp only [hlp cfg, hrp cfg.1] at h1 h2
    exact (hxy ⟨h1.symm, h2.symm⟩).elim

/-- `upperLeftOptPlus` on `(rL + 1, 0)` equals `upperLeftConsLOpt`. -/
theorem upperLeftOptPlus_succ_zero [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {b' : ℕ} (hb' : b' ≤ (G.rightNeighbors B).length)
    (rL : Fin (G.leftNeighbors B).length) (x y : Fin (G.maxDegree + 1)) :
    G.upperLeftOptPlus hF_dep rf B hb' rL.succ 0 x y =
      G.upperLeftConsLOpt hF_dep rf B hb' rL 0 x y := by
  unfold upperLeftOptPlus upperLeftConsLOpt
  dsimp only [Fin.val_zero, Fin.val_succ]
  apply le_antisymm
  · refine le_finsetInfTop fun cfg hcfg => ?_
    obtain ⟨hL, hR⟩ := (Finset.mem_filter.1 hcfg).2
    exact finsetInfTop_le (a := (cfg.1, cfg.2.consL))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL, hR⟩)
  · refine le_finsetInfTop fun ⟨σ, s⟩ hcfg => ?_
    obtain ⟨hL, hR⟩ := (Finset.mem_filter.1 hcfg).2
    obtain ⟨s', rfl⟩ := BarStacking.eq_consL_of_right_zero s
    exact finsetInfTop_le (a := (σ, s')) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL, hR⟩)

/-- `upperLeftOptPlus` on `(0, rR + 1)` equals `upperLeftConsROpt`. -/
theorem upperLeftOptPlus_zero_succ [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {b' : ℕ} (hb' : b' ≤ (G.rightNeighbors B).length)
    (rR : Fin b') (x y : Fin (G.maxDegree + 1)) :
    G.upperLeftOptPlus hF_dep rf B hb' 0 rR.succ x y =
      G.upperLeftConsROpt hF_dep rf B hb' 0 rR x y := by
  unfold upperLeftOptPlus upperLeftConsROpt
  dsimp only [Fin.val_zero, Fin.val_succ]
  apply le_antisymm
  · refine le_finsetInfTop fun cfg hcfg => ?_
    obtain ⟨hL, hR⟩ := (Finset.mem_filter.1 hcfg).2
    exact finsetInfTop_le (a := (cfg.1, cfg.2.consR))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL, hR⟩)
  · refine le_finsetInfTop fun ⟨σ, s⟩ hcfg => ?_
    obtain ⟨hL, hR⟩ := (Finset.mem_filter.1 hcfg).2
    obtain ⟨s', rfl⟩ := BarStacking.eq_consR_of_left_zero s
    exact finsetInfTop_le (a := (σ, s')) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL, hR⟩)

/-- `upperLeftOptPlus` on `(rL + 1, rR + 1)` equals `min (consL) (consR)`. -/
theorem upperLeftOptPlus_succ_succ [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {b' : ℕ} (hb' : b' ≤ (G.rightNeighbors B).length)
    (rL : Fin (G.leftNeighbors B).length) (rR : Fin b') (x y : Fin (G.maxDegree + 1)) :
    G.upperLeftOptPlus hF_dep rf B hb' rL.succ rR.succ x y =
      min (G.upperLeftConsLOpt hF_dep rf B hb' rL rR.succ x y)
        (G.upperLeftConsROpt hF_dep rf B hb' rL.succ rR x y) := by
  unfold upperLeftOptPlus upperLeftConsLOpt upperLeftConsROpt
  dsimp only [Fin.val_succ]
  apply le_antisymm
  · refine le_min ?_ ?_
    · refine le_finsetInfTop fun cfg hcfg => ?_
      obtain ⟨hL, hR⟩ := (Finset.mem_filter.1 hcfg).2
      exact finsetInfTop_le (a := (cfg.1, cfg.2.consL))
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL, hR⟩)
    · refine le_finsetInfTop fun cfg hcfg => ?_
      obtain ⟨hL, hR⟩ := (Finset.mem_filter.1 hcfg).2
      exact finsetInfTop_le (a := (cfg.1, cfg.2.consR))
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL, hR⟩)
  · refine le_finsetInfTop fun ⟨σ, s⟩ hcfg => ?_
    obtain ⟨hL, hR⟩ := (Finset.mem_filter.1 hcfg).2
    rcases BarStacking.eq_consL_or_consR_succ s with ⟨s', rfl⟩ | ⟨s', rfl⟩
    · exact (min_le_left _ _).trans (finsetInfTop_le (a := (σ, s'))
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL, hR⟩))
    · exact (min_le_right _ _).trans (finsetInfTop_le (a := (σ, s'))
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL, hR⟩))

/-- Exact `consR` recurrence (always `stepIndepTop` for `B < P`). -/
theorem upperLeftConsROpt_eq [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {b' : ℕ} (hb' : b' ≤ (G.rightNeighbors B).length)
    (rL : Fin ((G.leftNeighbors B).length + 1)) (rR : Fin b')
    (x y : Fin (G.maxDegree + 1)) :
    G.upperLeftConsROpt hF_dep rf B hb' rL rR x y =
      G.upperLeftOptPlus hF_dep rf B hb' rL rR.castSucc x y +
        (G.indepBlockCostR B ⟨(G.rightNeighbors B).length - (rR.val + 1), by omega⟩
          ((G.leftNeighbors B).length - rL.val) : WithTop ℝ) := by
  have hlp : ∀ (σ : G.ChartStacking) (s : BarStacking rL.val rR.val),
      G.upperLeftLeftPos F rf B rL.val (rR.val + 1) σ s.consR =
        G.upperLeftLeftPos F rf B rL.val rR.val σ s := fun σ s => by
    rw [G.upperLeftLeftPos_eq, G.upperLeftLeftPos_eq]; dsimp only
    split_ifs with hne h
    · rfl
    · rw [BarStacking.posL_consR]; omega
    · rfl
  unfold upperLeftConsROpt upperLeftOptPlus
  rw [finsetInfTop_add_right]
  refine finsetInfTop_congr ?_ fun cfg _ => ?_
  · ext cfg; simp [hlp]
  · simp only [Fin.val_castSucc]
    rw [G.upperLeftCostPlus_consR hF_dep rf B (Nat.le_of_lt_succ rL.isLt) (le_trans rR.isLt hb'),
      WithTop.coe_add]

private lemma leftNeighbors_zero_of_isNonFAdlLeft [DecidableRel G.graph.Adj]
    {F : SimpleGraph (Fin n)} (rf : RootedForest F) {B : Fin n} (hnflB : G.IsNonFAdlLeft F B) :
    let w : Fin n := ⟨B.val - 1, by have := B.isLt; omega⟩
    ∃ (hlen : 0 < (G.leftNeighbors B).length),
      (G.leftNeighbors B)[0]'hlen = w ∧
      rf.parent ((G.leftNeighbors B)[0]'hlen) ≠ some B ∧
      G.dependentGraph.Adj w B := by
  intro w
  obtain ⟨h0, hnf_pred⟩ := (G.isNonFAdlLeft_iff F B).1 hnflB
  obtain ⟨hw_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F w).1 hnf_pred
  have hBeq : (⟨w.val + 1, hw_lt⟩ : Fin n) = B := Fin.ext (by dsimp [w]; omega)
  obtain ⟨hlen, hget0⟩ := G.getElem_leftNeighbors_zero_of_succ
    (G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1)
  have hlenB : 0 < (G.leftNeighbors B).length := by rw [← hBeq]; exact hlen
  have hget0' : (G.leftNeighbors B)[0]'hlenB = w := by simpa [hBeq] using hget0
  refine ⟨hlenB, hget0', fun hpar => ?_, ?_⟩
  · have hF_wB : F.Adj w B := by rw [← hget0']; exact (rf.adj_of_parent hpar).symm
    rw [← hBeq] at hF_wB
    exact hnF hF_wB
  · rw [← hBeq]; exact (G.adlGraph_adj_iff.1 hadl).1

/-- Exact `consL` child-join recurrence when `upperLeftVerts rf B (a - rL)` is nonempty
(matching `stepJoinChildRightTop`). -/
theorem upperLeftConsLOpt_child_nonempty [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) (B : Fin n) {b' : ℕ} (hb' : b' ≤ (G.rightNeighbors B).length)
    (rL : Fin (G.leftNeighbors B).length) (rR : Fin (b' + 1))
    (hpar : rf.parent (G.leftNeighbors B)[(G.leftNeighbors B).length - (rL.val + 1)] = some B)
    (hne : (G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL.val)).Nonempty)
    (x y : Fin (G.maxDegree + 1)) :
    let i := (G.leftNeighbors B).length - (rL.val + 1)
    let c := (G.leftNeighbors B)[i]
    have hcB := G.mem_leftNeighbors.1
      (List.getElem_mem (by omega : i < (G.leftNeighbors B).length))
    have hpos : 0 < (minSubtree rf c).val := by
      have hi1 : i + 1 = (G.leftNeighbors B).length - rL.val := by omega
      have hlt := G.upperLeft_lt_leftChild hF_dep rf B (by omega) hpar
        (by rw [hi1]; exact Finset.max'_mem _ hne) (minSubtree_mem rf c)
      have : ((G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL.val)).max' hne).val <
        (minSubtree rf c).val := hlt
      omega
    G.upperLeftConsLOpt hF_dep rf B hb' rL rR x y =
      finsetInfTop Finset.univ fun χ : Fin (G.maxDegree + 1) =>
        (finsetInfTop Finset.univ fun y' : Fin (G.maxDegree + 1) =>
          G.upperLeftOptPlus hF_dep rf B hb' rL.castSucc rR x y' +
            (G.seamAdlCost F ⟨(minSubtree rf c).val - 1, by omega⟩ y'.val χ.val : WithTop ℝ)) +
        (finsetInfTop Finset.univ fun k' : Fin ((G.leftNeighbors c).length + 1) =>
          G.subtreeOptPlus hF_dep rf c k'.val χ y +
            (G.depEdgeLambda c B hcB.1 hcB.2 k'.val ((G.rightNeighbors B).length - rR.val) :
              WithTop ℝ)) := by
  intro i c hcB hpos
  have hi1 : i + 1 = (G.leftNeighbors B).length - rL.val := by omega
  have hU_eq : G.upperLeftVerts rf B i =
      G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL.val) ∪ rf.subtreeVerts c := by
    rw [← hi1]; exact G.upperLeftVerts_pred_of_child rf B (by omega) hpar
  have hU_ne : (G.upperLeftVerts rf B i).Nonempty :=
    ⟨c, hU_eq ▸ Finset.mem_union_right _ (rf.self_mem_subtreeVerts c)⟩
  have hmin_eq : (G.upperLeftVerts rf B i).min' hU_ne =
      (G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL.val)).min' hne := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (hU_eq ▸ Finset.mem_union_left _ (Finset.min'_mem _ hne))
    · refine Finset.le_min' _ _ _ fun z hz => ?_
      rw [hU_eq, Finset.mem_union] at hz
      rcases hz with hzl | hzc
      · exact Finset.min'_le _ z hzl
      · exact (G.upperLeft_lt_leftChild hF_dep rf B (by omega) hpar
          (by rw [hi1]; exact Finset.min'_mem _ hne) hzc).le
  have hmax_eq : (G.upperLeftVerts rf B i).max' hU_ne = maxSubtree rf c := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun z hz => ?_
      rw [hU_eq, Finset.mem_union] at hz
      rcases hz with hzl | hzc
      · exact (G.upperLeft_lt_leftChild hF_dep rf B (by omega) hpar
          (hi1 ▸ hzl) (maxSubtree_mem rf c)).le
      · exact le_maxSubtree rf hzc
    · exact Finset.le_max' _ _ (hU_eq ▸ Finset.mem_union_right _ (maxSubtree_mem rf c))
  have hnot_i0_adl : ¬ (i = 0 ∧ G.IsNonFAdlLeft F B) := by
    rintro ⟨hi0, hnflB⟩
    obtain ⟨hlenB, _, hpar0, _⟩ := G.leftNeighbors_zero_of_isNonFAdlLeft rf hnflB
    exact hpar0 (by simpa only [show (G.leftNeighbors B).length - (rL.val + 1) = 0 from hi0] using
      hpar)
  have hnot_old_0 : ¬ ((G.leftNeighbors B).length - rL.val = 0 ∧ G.IsNonFAdlLeft F B) := by
    rintro ⟨h0, _⟩; omega
  have hRP_new : ∀ σ : G.ChartStacking,
      G.upperLeftRightPos F rf B (rL.val + 1) σ =
        G.rightAdlPos F σ (maxSubtree rf c) := fun σ => by
    rw [G.upperLeftRightPos_eq]; dsimp only
    rw [show (G.leftNeighbors B).length - (rL.val + 1) = i from rfl,
      dite_eq_right hnot_i0_adl, dite_eq_left hU_ne, hmax_eq]
  have hRP_old : ∀ σ : G.ChartStacking,
      G.upperLeftRightPos F rf B rL.val σ =
        G.rightAdlPos F σ ((G.upperLeftVerts rf B ((G.leftNeighbors B).length -
          rL.val)).max' hne) := by
    intro σ; rw [G.upperLeftRightPos_eq]; dsimp only
    rw [dite_eq_right hnot_old_0, dite_eq_left hne]
  have hLP_eq : ∀ (σ : G.ChartStacking) (s : BarStacking rL.val rR.val),
      G.upperLeftLeftPos F rf B (rL.val + 1) rR.val σ s.consL =
        G.upperLeftLeftPos F rf B rL.val rR.val σ s := fun σ s => by
    rw [G.upperLeftLeftPos_eq, G.upperLeftLeftPos_eq]; dsimp only
    rw [show (G.leftNeighbors B).length - (rL.val + 1) = i from rfl,
      dite_eq_left hU_ne, dite_eq_left hne, hmin_eq]
  have hpb_lt : ∀ σ : G.ChartStacking,
      G.parentBlockPosPlus hF_dep rf c B hpar (σ c) <
        (G.leftNeighbors c).length + 1 := fun σ => by
    have hle := G.parentBlockPosPlus_le hF_dep rf c B hpar (σ c)
    rw [G.parentPosBoundPlus_of_gt hcB.1] at hle
    exact Nat.lt_succ_of_le hle
  apply le_antisymm
  · refine le_finsetInfTop fun χ _ => ?_
    rw [finsetInfTop_add_right]
    refine le_finsetInfTop fun y' _ => ?_
    rw [finsetInfTop_add_left]
    refine le_finsetInfTop fun k' _ => ?_
    rw [G.subtreeOptPlus_child hF_dep rf hpar]
    unfold upperLeftOptPlus
    rw [finsetInfTop_add_right, finsetInfTop_add_right, finsetInfTop_add_right]
    refine le_finsetInfTop fun cfg2 hcfg2 => ?_
    rw [finsetInfTop_add_left]
    refine le_finsetInfTop fun σ1 hσ1 => ?_
    obtain ⟨hL2, hR2⟩ := (Finset.mem_filter.1 hcfg2).2
    simp only [Fin.val_castSucc] at hL2 hR2
    obtain ⟨hpb1, hL1, hR1⟩ := (Finset.mem_filter.1 hσ1).2
    let σ : G.ChartStacking := fun u => if u ∈ rf.subtreeVerts c then σ1 u else cfg2.1 u
    have hσ_c : ∀ u ∈ rf.subtreeVerts c, σ u = σ1 u := fun u hu => by simp [σ, hu]
    have hσ_U : ∀ u ∈ G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL.val),
        σ u = cfg2.1 u := fun u hu => by
      have hnot : u ∉ rf.subtreeVerts c :=
        Finset.disjoint_left.1
          (hi1 ▸ G.disjoint_upperLeft_leftChild hF_dep rf B (by omega) hpar) hu
      simp [σ, hnot]
    have hLP_σ : G.upperLeftLeftPos F rf B (rL.val + 1) rR.val σ cfg2.2.consL = x.val := by
      rw [hLP_eq, G.upperLeftLeftPos_eq_of_eq_on rf B rL.val rR.val cfg2.2 hσ_U, hL2]
    have hRP_σ : G.upperLeftRightPos F rf B (rL.val + 1) σ = y.val := by
      rw [hRP_new, G.rightAdlPos_eq_of_eq F (hσ_c _ (maxSubtree_mem rf c)), hR1]
    have hcost_eq :
        G.upperLeftCostPlus hF_dep rf B (rL.val + 1) rR.val
          rL.isLt (le_trans (Nat.le_of_lt_succ rR.isLt) hb') σ cfg2.2.consL =
        (G.upperLeftCostPlus hF_dep rf B rL.val rR.val
          (Nat.le_of_succ_le rL.isLt) (le_trans (Nat.le_of_lt_succ rR.isLt) hb') cfg2.1 cfg2.2 +
          G.seamAdlCost F ⟨(minSubtree rf c).val - 1, by omega⟩ y'.val χ.val) +
        (G.subtreeCostPlus rf c σ1 +
          G.depEdgeLambda c B hcB.1 hcB.2 k'.val ((G.rightNeighbors B).length - rR.val)) := by
      rw [G.upperLeftCostPlus_consL_child_nonempty hF_nadl hF_dep hF_reach rf B rL.isLt _
            hpar hne σ cfg2.2,
        G.upperLeftCostPlus_eq_of_eq_on hF_dep rf B rL.val rR.val _ _ cfg2.2 hσ_U,
        G.subtreeCostPlus_eq_of_eq_on rf c hσ_c, hσ_c c (rf.self_mem_subtreeVerts c), hpb1,
        G.leftAdlPos_eq_of_eq F (hσ_c _ (minSubtree_mem rf c)), hL1,
        G.rightAdlPos_eq_of_eq F (hσ_U _ (Finset.max'_mem _ hne)), ← hRP_old cfg2.1, hR2]
      ring
    unfold upperLeftConsLOpt
    refine (finsetInfTop_le (a := (σ, cfg2.2))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hLP_σ, hRP_σ⟩)).trans ?_
    simp only [hcost_eq, WithTop.coe_add]; exact le_rfl
  · unfold upperLeftConsLOpt
    refine le_finsetInfTop fun cfg hcfg => ?_
    obtain ⟨hL, hR⟩ := (Finset.mem_filter.1 hcfg).2
    let χ : Fin (G.maxDegree + 1) := ⟨G.leftAdlPos F cfg.1 (minSubtree rf c),
      G.leftAdlPos_lt F cfg.1 (minSubtree rf c)⟩
    let y' : Fin (G.maxDegree + 1) := ⟨G.upperLeftRightPos F rf B rL.val cfg.1,
      G.upperLeftRightPos_lt rf B rL.val cfg.1⟩
    let k' : Fin ((G.leftNeighbors c).length + 1) :=
      ⟨G.parentBlockPosPlus hF_dep rf c B hpar (cfg.1 c), hpb_lt cfg.1⟩
    refine (finsetInfTop_le (a := χ) (Finset.mem_univ χ)).trans ?_
    have h1 : G.upperLeftOptPlus hF_dep rf B hb' rL.castSucc rR x y' ≤
        (G.upperLeftCostPlus hF_dep rf B rL.val rR.val
          (Nat.le_of_succ_le rL.isLt) (le_trans (Nat.le_of_lt_succ rR.isLt) hb')
          cfg.1 cfg.2 : WithTop ℝ) :=
      finsetInfTop_le (a := cfg)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hLP_eq cfg.1 cfg.2) ▸ hL, rfl⟩)
    have h2 : G.subtreeOptPlus hF_dep rf c k'.val χ y ≤
      (G.subtreeCostPlus rf c cfg.1 : WithTop ℝ) := by
      rw [G.subtreeOptPlus_child hF_dep rf hpar]
      exact finsetInfTop_le (a := cfg.1)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl, (hRP_new cfg.1) ▸ hR⟩)
    refine (add_le_add
      ((finsetInfTop_le (a := y') (Finset.mem_univ y')).trans (add_le_add h1 le_rfl))
      ((finsetInfTop_le (a := k') (Finset.mem_univ k')).trans (add_le_add h2 le_rfl))).trans ?_
    rw [G.upperLeftCostPlus_consL_child_nonempty hF_nadl hF_dep hF_reach rf B rL.isLt _
      hpar hne cfg.1 cfg.2, ← hRP_old cfg.1]
    simp only [χ, y', k', ← WithTop.coe_add, WithTop.coe_le_coe]
    linarith

/-- Exact `consL` first-child recurrence when `upperLeftVerts rf B (a - rL) = ∅`
(matching `stepFirstChildTop`). -/
theorem upperLeftConsLOpt_child_empty [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {b' : ℕ} (hb' : b' ≤ (G.rightNeighbors B).length)
    (rL : Fin (G.leftNeighbors B).length) (rR : Fin (b' + 1))
    (hpar : rf.parent (G.leftNeighbors B)[(G.leftNeighbors B).length - (rL.val + 1)] = some B)
    (hemp : G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL.val) = ∅)
    (x y : Fin (G.maxDegree + 1)) :
    let i := (G.leftNeighbors B).length - (rL.val + 1)
    let c := (G.leftNeighbors B)[i]
    have hcB := G.mem_leftNeighbors.1
      (List.getElem_mem (by omega : i < (G.leftNeighbors B).length))
    G.upperLeftConsLOpt hF_dep rf B hb' rL rR x y =
      G.upperLeftOptPlus hF_dep rf B hb' rL.castSucc rR
          ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ +
        finsetInfTop Finset.univ fun k' : Fin ((G.leftNeighbors c).length + 1) =>
          G.subtreeOptPlus hF_dep rf c k'.val x y +
            (G.depEdgeLambda c B hcB.1 hcB.2 k'.val ((G.rightNeighbors B).length - rR.val) :
              WithTop ℝ) := by
  intro i c hcB
  have hi1 : i + 1 = (G.leftNeighbors B).length - rL.val := by omega
  have hU_eq : G.upperLeftVerts rf B i = rf.subtreeVerts c := by
    rw [G.upperLeftVerts_pred_of_child rf B (by omega) hpar, hi1, hemp, Finset.empty_union]
  have hU_ne : (G.upperLeftVerts rf B i).Nonempty := ⟨c, hU_eq ▸ rf.self_mem_subtreeVerts c⟩
  have hnot_i0_adl : ¬ (i = 0 ∧ G.IsNonFAdlLeft F B) := by
    rintro ⟨hi0, hnflB⟩
    obtain ⟨hlenB, _, hpar0, _⟩ := G.leftNeighbors_zero_of_isNonFAdlLeft rf hnflB
    exact hpar0 (by simpa only [show (G.leftNeighbors B).length - (rL.val + 1) = 0 from hi0] using
      hpar)
  have hLP_new : ∀ (σ : G.ChartStacking) (s : BarStacking rL.val rR.val),
      G.upperLeftLeftPos F rf B (rL.val + 1) rR.val σ s.consL =
        G.leftAdlPos F σ (minSubtree rf c) := fun σ s => by
    rw [G.upperLeftLeftPos_eq]; dsimp only
    rw [show (G.leftNeighbors B).length - (rL.val + 1) = i from rfl, dite_eq_left hU_ne]
    simp only [hU_eq, minSubtree_eq]
  have hRP_new : ∀ σ : G.ChartStacking,
      G.upperLeftRightPos F rf B (rL.val + 1) σ =
        G.rightAdlPos F σ (maxSubtree rf c) := fun σ => by
    rw [G.upperLeftRightPos_eq]; dsimp only
    rw [show (G.leftNeighbors B).length - (rL.val + 1) = i from rfl,
      dite_eq_right hnot_i0_adl, dite_eq_left hU_ne]
    simp only [hU_eq, maxSubtree_eq]
  have hLP_old : ∀ (σ : G.ChartStacking) (s : BarStacking rL.val rR.val),
      G.upperLeftLeftPos F rf B rL.val rR.val σ s = 0 := fun σ s => by
    rw [G.upperLeftLeftPos_eq]; dsimp only; rw [hemp]
    rw [dite_eq_right Finset.not_nonempty_empty, dite_eq_right (fun h => by omega)]
  have hRP_old : ∀ σ : G.ChartStacking, G.upperLeftRightPos F rf B rL.val σ = 0 := fun σ => by
    rw [G.upperLeftRightPos_eq]; dsimp only
    simp only [hemp, dite_eq_right Finset.not_nonempty_empty]
    split_ifs <;> rfl
  have hpb_lt : ∀ σ : G.ChartStacking,
      G.parentBlockPosPlus hF_dep rf c B hpar (σ c) <
        (G.leftNeighbors c).length + 1 := fun σ => by
    have hle := G.parentBlockPosPlus_le hF_dep rf c B hpar (σ c)
    rw [G.parentPosBoundPlus_of_gt hcB.1] at hle
    exact Nat.lt_succ_of_le hle
  apply le_antisymm
  · rw [finsetInfTop_add_left]
    refine le_finsetInfTop fun k' _ => ?_
    rw [G.subtreeOptPlus_child hF_dep rf hpar]
    unfold upperLeftOptPlus
    rw [finsetInfTop_add_right, finsetInfTop_add_right]
    refine le_finsetInfTop fun cfg2 _ => ?_
    rw [finsetInfTop_add_left]
    refine le_finsetInfTop fun σ1 hσ1 => ?_
    obtain ⟨hpb1, hL1, hR1⟩ := (Finset.mem_filter.1 hσ1).2
    have hcost_eq :
        G.upperLeftCostPlus hF_dep rf B (rL.val + 1) rR.val
          rL.isLt (le_trans (Nat.le_of_lt_succ rR.isLt) hb') σ1 cfg2.2.consL =
        G.upperLeftCostPlus hF_dep rf B rL.val rR.val
          (Nat.le_of_succ_le rL.isLt) (le_trans (Nat.le_of_lt_succ rR.isLt) hb') cfg2.1 cfg2.2 +
        (G.subtreeCostPlus rf c σ1 +
          G.depEdgeLambda c B hcB.1 hcB.2 k'.val ((G.rightNeighbors B).length - rR.val)) := by
      rw [G.upperLeftCostPlus_consL_child_empty hF_dep rf B rL.isLt _ hpar hemp σ1 cfg2.2,
        G.upperLeftCostPlus_eq_of_eq_on hF_dep rf B rL.val rR.val _ _ cfg2.2
          (fun u hu => (hemp ▸ hu : u ∈ ∅) |> (Finset.notMem_empty u · |>.elim)), hpb1]
      ring
    unfold upperLeftConsLOpt
    refine (finsetInfTop_le (a := (σ1, cfg2.2))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hLP_new σ1 cfg2.2).trans hL1,
        (hRP_new σ1).trans hR1⟩)).trans ?_
    simp only [Fin.val_castSucc, hcost_eq, WithTop.coe_add]; exact le_rfl
  · unfold upperLeftConsLOpt
    refine le_finsetInfTop fun cfg hcfg => ?_
    obtain ⟨hL, hR⟩ := (Finset.mem_filter.1 hcfg).2
    let k' : Fin ((G.leftNeighbors c).length + 1) :=
      ⟨G.parentBlockPosPlus hF_dep rf c B hpar (cfg.1 c), hpb_lt cfg.1⟩
    have h1 : G.upperLeftOptPlus hF_dep rf B hb' rL.castSucc rR
        ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ ≤
        (G.upperLeftCostPlus hF_dep rf B rL.val rR.val
          (Nat.le_of_succ_le rL.isLt) (le_trans (Nat.le_of_lt_succ rR.isLt) hb')
          cfg.1 cfg.2 : WithTop ℝ) :=
      finsetInfTop_le (a := cfg)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hLP_old cfg.1 cfg.2, hRP_old cfg.1⟩)
    have h2 : G.subtreeOptPlus hF_dep rf c k'.val x y ≤
      (G.subtreeCostPlus rf c cfg.1 : WithTop ℝ) := by
      rw [G.subtreeOptPlus_child hF_dep rf hpar]
      exact finsetInfTop_le (a := cfg.1)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, (hLP_new cfg.1 cfg.2) ▸ hL,
          (hRP_new cfg.1) ▸ hR⟩)
    refine (add_le_add h1
      ((finsetInfTop_le (a := k') (Finset.mem_univ k')).trans (add_le_add h2 le_rfl))).trans ?_
    rw [G.upperLeftCostPlus_consL_child_empty hF_dep rf B rL.isLt _ hpar hemp cfg.1 cfg.2]
    simp only [k', ← WithTop.coe_add, WithTop.coe_le_coe]
    linarith

/-- Exact `consL` closing-ADL recurrence when `i = 0`, `IsNonFAdlLeft F B`, and
`upperLeftVerts rf B 1` is nonempty (matching `stepCloseAdlRightTop`). -/
theorem upperLeftConsLOpt_closeAdl [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) (B : Fin n) {b' : ℕ} (hb' : b' ≤ (G.rightNeighbors B).length)
    (rL : Fin (G.leftNeighbors B).length) (rR : Fin (b' + 1))
    (hi0 : (G.leftNeighbors B).length - (rL.val + 1) = 0)
    (hnf : G.IsNonFAdlLeft F B) (hne : (G.upperLeftVerts rf B 1).Nonempty)
    (x y : Fin (G.maxDegree + 1)) :
    G.upperLeftConsLOpt hF_dep rf B hb' rL rR x y =
      if y.val = 0 then
        finsetInfTop Finset.univ fun y' : Fin (G.maxDegree + 1) =>
          G.upperLeftOptPlus hF_dep rf B hb' rL.castSucc rR x y' +
            (G.seamAdlCost F
              ⟨B.val - 1, by have := ((G.isNonFAdlLeft_iff F B).1 hnf).1; have := B.isLt; omega⟩
              y'.val ((G.rightNeighbors B).length - rR.val) : WithTop ℝ)
      else ⊤ := by
  have hi1 : (G.leftNeighbors B).length - rL.val = 1 := by omega
  let w : Fin n := ⟨B.val - 1, by have := B.isLt; omega⟩
  obtain ⟨hlenB, hget0', hpar0, hdep_wB⟩ := G.leftNeighbors_zero_of_isNonFAdlLeft rf hnf
  have hget_i : (G.leftNeighbors B)[(G.leftNeighbors B).length - (rL.val + 1)] = w := by
    simpa [hi0] using hget0'
  have hpar : rf.parent (G.leftNeighbors B)[(G.leftNeighbors B).length - (rL.val + 1)] ≠
      some B := by simpa only [hi0] using hpar0
  have hind0 : G.indepBlockCostL B ⟨(G.leftNeighbors B).length - (rL.val + 1), by omega⟩
      ((G.rightNeighbors B).length - rR.val) = 0 := by
    rw [G.indepBlockCostL_eq]
    have hdep : G.dependentGraph.Adj
        (G.leftNeighbors B)[(G.leftNeighbors B).length - (rL.val + 1)] B := by
      rw [hget_i]; exact hdep_wB
    exact propIte_neg ((G.dependentGraph_adj_iff_not_indep
      (G.mem_leftNeighbors.1 (List.getElem_mem (by omega))).1).1 hdep).2 _ _
  have hU_eq : G.upperLeftVerts rf B 0 = G.upperLeftVerts rf B 1 :=
    G.upperLeftVerts_pred_of_not_child rf B hlenB hpar0
  have hmax1 : (G.upperLeftVerts rf B 1).max' hne = w :=
    G.max_upperLeftVerts_one_eq_pred hF_dep hF_reach rf B hnf hne
  have hRP_new : ∀ σ : G.ChartStacking,
      G.upperLeftRightPos F rf B (rL.val + 1) σ = 0 := fun σ => by
    rw [G.upperLeftRightPos_eq]; dsimp only; rw [hi0, dite_eq_left ⟨rfl, hnf⟩]
  have hRP_old : ∀ σ : G.ChartStacking,
      G.upperLeftRightPos F rf B rL.val σ =
        G.rightAdlPos F σ ((G.upperLeftVerts rf B 1).max' hne) := by
    intro σ; rw [G.upperLeftRightPos_eq]; dsimp only
    rw [hi1, dite_eq_right (by omega), dite_eq_left hne]
  have hLP_eq : ∀ (σ : G.ChartStacking) (s : BarStacking rL.val rR.val),
      G.upperLeftLeftPos F rf B (rL.val + 1) rR.val σ s.consL =
        G.upperLeftLeftPos F rf B rL.val rR.val σ s := fun σ s => by
    rw [G.upperLeftLeftPos_eq, G.upperLeftLeftPos_eq]; dsimp only
    rw [hi0, hi1, hU_eq, dite_eq_left hne, dite_eq_left hne]
  by_cases hy0 : y.val = 0
  · rw [ite_eq_left hy0]
    apply le_antisymm
    · refine le_finsetInfTop fun y' _ => ?_
      unfold upperLeftOptPlus
      rw [finsetInfTop_add_right]
      refine le_finsetInfTop fun cfg hcfg => ?_
      obtain ⟨hL2, hR2⟩ := (Finset.mem_filter.1 hcfg).2
      simp only [Fin.val_castSucc] at hL2 hR2
      have hcost : G.upperLeftCostPlus hF_dep rf B (rL.val + 1) rR.val
            rL.isLt (le_trans (Nat.le_of_lt_succ rR.isLt) hb') cfg.1 cfg.2.consL =
          G.upperLeftCostPlus hF_dep rf B rL.val rR.val
            (Nat.le_of_succ_le rL.isLt) (le_trans (Nat.le_of_lt_succ rR.isLt) hb') cfg.1 cfg.2 +
          G.seamAdlCost F w y'.val ((G.rightNeighbors B).length - rR.val) := by
        rw [G.upperLeftCostPlus_consL_not_child hF_dep rf B rL.isLt _ hpar,
          hind0, add_zero, dite_eq_left ⟨hi0, hnf, hne⟩, ← hRP_old cfg.1, hR2, hmax1]
      unfold upperLeftConsLOpt
      refine (finsetInfTop_le (a := cfg)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hLP_eq cfg.1 cfg.2).trans hL2,
          (hRP_new cfg.1).trans hy0.symm⟩)).trans ?_
      simp only [Fin.val_castSucc, hcost, WithTop.coe_add]; exact le_rfl
    · unfold upperLeftConsLOpt
      refine le_finsetInfTop fun cfg hcfg => ?_
      obtain ⟨hL, _⟩ := (Finset.mem_filter.1 hcfg).2
      let y' : Fin (G.maxDegree + 1) := ⟨G.upperLeftRightPos F rf B rL.val cfg.1,
        G.upperLeftRightPos_lt rf B rL.val cfg.1⟩
      refine (finsetInfTop_le (a := y') (Finset.mem_univ y')).trans ?_
      have h1 : G.upperLeftOptPlus hF_dep rf B hb' rL.castSucc rR x y' ≤
          (G.upperLeftCostPlus hF_dep rf B rL.val rR.val
            (Nat.le_of_succ_le rL.isLt) (le_trans (Nat.le_of_lt_succ rR.isLt) hb')
            cfg.1 cfg.2 : WithTop ℝ) :=
        finsetInfTop_le (a := cfg)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hLP_eq cfg.1 cfg.2) ▸ hL, rfl⟩)
      refine (add_le_add h1 le_rfl).trans ?_
      rw [G.upperLeftCostPlus_consL_not_child hF_dep rf B rL.isLt _ hpar,
        hind0, add_zero, dite_eq_left ⟨hi0, hnf, hne⟩, ← hRP_old cfg.1, hmax1]
      simp only [y', ← WithTop.coe_add, WithTop.coe_le_coe]; exact le_rfl
  · rw [ite_eq_right hy0, eq_top_iff]
    unfold upperLeftConsLOpt
    refine le_finsetInfTop fun cfg hcfg => ?_
    obtain ⟨_, h2⟩ := (Finset.mem_filter.1 hcfg).2
    rw [hRP_new] at h2
    exact (hy0 h2.symm).elim

/-- Exact `consL` opening-ADL recurrence when `i = 0`, `IsNonFAdlLeft F B`, and
`upperLeftVerts rf B 1 = ∅` (matching `stepOpenAdlLeftTop`). -/
theorem upperLeftConsLOpt_openAdl [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {b' : ℕ} (hb' : b' ≤ (G.rightNeighbors B).length)
    (rL : Fin (G.leftNeighbors B).length) (rR : Fin (b' + 1))
    (hi0 : (G.leftNeighbors B).length - (rL.val + 1) = 0)
    (hnf : G.IsNonFAdlLeft F B) (hemp : G.upperLeftVerts rf B 1 = ∅)
    (x y : Fin (G.maxDegree + 1)) :
    G.upperLeftConsLOpt hF_dep rf B hb' rL rR x y =
      if x.val = (G.rightNeighbors B).length - rR.val then
        G.upperLeftOptPlus hF_dep rf B hb' rL.castSucc rR ⟨0, Nat.succ_pos _⟩ y
      else ⊤ := by
  have hi1 : (G.leftNeighbors B).length - rL.val = 1 := by omega
  let w : Fin n := ⟨B.val - 1, by have := B.isLt; omega⟩
  obtain ⟨hlenB, hget0', hpar0, hdep_wB⟩ := G.leftNeighbors_zero_of_isNonFAdlLeft rf hnf
  have hget_i : (G.leftNeighbors B)[(G.leftNeighbors B).length - (rL.val + 1)] = w := by
    simpa [hi0] using hget0'
  have hpar : rf.parent (G.leftNeighbors B)[(G.leftNeighbors B).length - (rL.val + 1)] ≠
      some B := by simpa only [hi0] using hpar0
  have hind0 : G.indepBlockCostL B ⟨(G.leftNeighbors B).length - (rL.val + 1), by omega⟩
      ((G.rightNeighbors B).length - rR.val) = 0 := by
    rw [G.indepBlockCostL_eq]
    have hdep : G.dependentGraph.Adj
        (G.leftNeighbors B)[(G.leftNeighbors B).length - (rL.val + 1)] B := by
      rw [hget_i]; exact hdep_wB
    exact propIte_neg ((G.dependentGraph_adj_iff_not_indep
      (G.mem_leftNeighbors.1 (List.getElem_mem (by omega))).1).1 hdep).2 _ _
  have hU0 : G.upperLeftVerts rf B 0 = ∅ := by
    rw [G.upperLeftVerts_pred_of_not_child rf B hlenB hpar0, hemp]
  have hRP_new : ∀ σ : G.ChartStacking,
      G.upperLeftRightPos F rf B (rL.val + 1) σ = 0 := fun σ => by
    rw [G.upperLeftRightPos_eq]; dsimp only; rw [hi0, dite_eq_left ⟨rfl, hnf⟩]
  have hRP_old : ∀ σ : G.ChartStacking, G.upperLeftRightPos F rf B rL.val σ = 0 := fun σ => by
    rw [G.upperLeftRightPos_eq]; dsimp only
    simp only [hi1, hemp, dite_eq_right Finset.not_nonempty_empty]
    split_ifs <;> rfl
  have hLP_new : ∀ (σ : G.ChartStacking) (s : BarStacking rL.val rR.val),
      G.upperLeftLeftPos F rf B (rL.val + 1) rR.val σ s.consL =
        (G.rightNeighbors B).length - rR.val := fun σ s => by
    rw [G.upperLeftLeftPos_eq]; dsimp only
    rw [hi0, hU0, dite_eq_right Finset.not_nonempty_empty,
      dite_eq_left ⟨rfl, Nat.succ_pos rL.val, hnf⟩]
    change (G.rightNeighbors B).length - rR.val + (s.consL.posL 0).val = _
    rw [BarStacking.posL_consL_zero, add_zero]
  have hLP_old : ∀ (σ : G.ChartStacking) (s : BarStacking rL.val rR.val),
      G.upperLeftLeftPos F rf B rL.val rR.val σ s = 0 := fun σ s => by
    rw [G.upperLeftLeftPos_eq]; dsimp only
    rw [hi1, hemp, dite_eq_right Finset.not_nonempty_empty, dite_eq_right (by omega)]
  unfold upperLeftConsLOpt upperLeftOptPlus
  by_cases hxp : x.val = (G.rightNeighbors B).length - rR.val
  · rw [ite_eq_left hxp]
    refine finsetInfTop_congr ?_ fun cfg _ => ?_
    · ext cfg; simp [hLP_new, hLP_old, hRP_new, hRP_old, hxp]
    · simp only [Fin.val_castSucc]
      rw [G.upperLeftCostPlus_consL_not_child hF_dep rf B rL.isLt _ hpar,
        hind0, add_zero, dite_eq_right (fun h => Finset.not_nonempty_empty (hemp ▸ h.2.2)),
        add_zero]
  · rw [ite_eq_right hxp, eq_top_iff]
    refine le_finsetInfTop fun cfg hcfg => ?_
    obtain ⟨h1, _⟩ := (Finset.mem_filter.1 hcfg).2
    rw [hLP_new] at h1
    exact (hxp h1.symm).elim

/-- Exact `consL` independent-block recurrence (matching `stepIndepTop`). -/
theorem upperLeftConsLOpt_indep [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {b' : ℕ} (hb' : b' ≤ (G.rightNeighbors B).length)
    (rL : Fin (G.leftNeighbors B).length) (rR : Fin (b' + 1))
    (hpar : rf.parent (G.leftNeighbors B)[(G.leftNeighbors B).length - (rL.val + 1)] ≠ some B)
    (hnot_adl : ¬ ((G.leftNeighbors B).length - (rL.val + 1) = 0 ∧ G.IsNonFAdlLeft F B))
    (x y : Fin (G.maxDegree + 1)) :
    G.upperLeftConsLOpt hF_dep rf B hb' rL rR x y =
      G.upperLeftOptPlus hF_dep rf B hb' rL.castSucc rR x y +
        (G.indepBlockCostL B ⟨(G.leftNeighbors B).length - (rL.val + 1), by omega⟩
          ((G.rightNeighbors B).length - rR.val) : WithTop ℝ) := by
  have hi1 : (G.leftNeighbors B).length - (rL.val + 1) + 1 =
      (G.leftNeighbors B).length - rL.val := by omega
  have hU_eq : G.upperLeftVerts rf B ((G.leftNeighbors B).length - (rL.val + 1)) =
      G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL.val) :=
    hi1 ▸ G.upperLeftVerts_pred_of_not_child rf B (by omega) hpar
  have hnot_old : ¬ ((G.leftNeighbors B).length - rL.val = 0 ∧ G.IsNonFAdlLeft F B) :=
    fun h => by have := h.1; have := rL.isLt; omega
  have hRP : ∀ σ : G.ChartStacking,
      G.upperLeftRightPos F rf B (rL.val + 1) σ =
        G.upperLeftRightPos F rf B rL.val σ := fun σ => by
    rw [G.upperLeftRightPos_eq, G.upperLeftRightPos_eq]; dsimp only
    rw [hU_eq, dite_eq_right hnot_adl, dite_eq_right hnot_old]
  have hLP : ∀ (σ : G.ChartStacking) (s : BarStacking rL.val rR.val),
      G.upperLeftLeftPos F rf B (rL.val + 1) rR.val σ s.consL =
        G.upperLeftLeftPos F rf B rL.val rR.val σ s := fun σ s => by
    rw [G.upperLeftLeftPos_eq, G.upperLeftLeftPos_eq]; dsimp only
    rw [hU_eq]
    by_cases hne : (G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL.val)).Nonempty
    · rw [dite_eq_left hne, dite_eq_left hne]
    · rw [dite_eq_right hne, dite_eq_right hne,
        dite_eq_right (fun h => hnot_adl ⟨h.1, h.2.2⟩),
        dite_eq_right (fun h => hnot_old ⟨h.1, h.2.2⟩)]
  unfold upperLeftConsLOpt upperLeftOptPlus
  rw [finsetInfTop_add_right]
  refine finsetInfTop_congr ?_ fun cfg _ => ?_
  · ext cfg; simp [hLP, hRP]
  · simp only [Fin.val_castSucc]
    rw [G.upperLeftCostPlus_consL_not_child hF_dep rf B rL.isLt _ hpar,
      dite_eq_right (fun h => hnot_adl ⟨h.1, h.2.1⟩), add_zero, WithTop.coe_add]

end LinkedBarChart

end Papers.arxiv_2511_16812
