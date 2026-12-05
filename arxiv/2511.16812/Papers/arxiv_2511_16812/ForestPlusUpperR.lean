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
# Semantic Upper-Right Table `D_↑_R` for Theorem 2 (`ForestPlusUpperR`)

Defines the exact semantic upper-right DP table `upperRightOptPlus` when bar `B` has parent
`P < B`, and proves its base case and `consL`/`consR` step recurrences matching the `O(M^3)`
operators in `ForestPlusDP`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2511_16812

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-! ### 5. Semantic Optimum `upperRightOptPlus` (`D_↑_R`) and Exact Recurrences -/

/-- Semantic upper-right table `D_↑_R(rL, rR, x, y)` in `WithTop ℝ`. -/
noncomputable def upperRightOptPlus [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {a' : ℕ} (ha' : a' ≤ (G.leftNeighbors B).length)
    (rL : Fin (a' + 1)) (rR : Fin ((G.rightNeighbors B).length + 1))
    (x y : Fin (G.maxDegree + 1)) : WithTop ℝ :=
  finsetInfTop
    (Finset.univ.filter fun cfg : G.ChartStacking × BarStacking rL.val rR.val =>
      G.upperRightLeftPos F rf B rR.val cfg.1 = x.val ∧
      G.upperRightRightPos F rf B rL.val rR.val cfg.1 cfg.2 = y.val)
    (fun cfg => (G.upperRightCostPlus hF_dep rf B rL.val rR.val
      (le_trans (Nat.le_of_lt_succ rL.isLt) ha') (Nat.le_of_lt_succ rR.isLt)
      cfg.1 cfg.2 : WithTop ℝ))

/-- Unfolding equation for `upperRightOptPlus`. -/
lemma upperRightOptPlus_eq [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {a' : ℕ} (ha' : a' ≤ (G.leftNeighbors B).length)
    (rL : Fin (a' + 1)) (rR : Fin ((G.rightNeighbors B).length + 1))
    (x y : Fin (G.maxDegree + 1)) :
    G.upperRightOptPlus hF_dep rf B ha' rL rR x y =
      finsetInfTop
        (Finset.univ.filter fun cfg : G.ChartStacking × BarStacking rL.val rR.val =>
          G.upperRightLeftPos F rf B rR.val cfg.1 = x.val ∧
          G.upperRightRightPos F rf B rL.val rR.val cfg.1 cfg.2 = y.val)
        (fun cfg => (G.upperRightCostPlus hF_dep rf B rL.val rR.val
          (le_trans (Nat.le_of_lt_succ rL.isLt) ha') (Nat.le_of_lt_succ rR.isLt)
          cfg.1 cfg.2 : WithTop ℝ)) := by
  unfold upperRightOptPlus; rfl

/-- Semantic `consL` step value on `upperRightOptPlus`. -/
noncomputable def upperRightConsLOpt [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {a' : ℕ} (ha' : a' ≤ (G.leftNeighbors B).length)
    (rL : Fin a') (rR : Fin ((G.rightNeighbors B).length + 1))
    (x y : Fin (G.maxDegree + 1)) : WithTop ℝ :=
  finsetInfTop
    (Finset.univ.filter fun cfg : G.ChartStacking × BarStacking rL.val rR.val =>
      G.upperRightLeftPos F rf B rR.val cfg.1 = x.val ∧
      G.upperRightRightPos F rf B (rL.val + 1) rR.val cfg.1 cfg.2.consL = y.val)
    (fun cfg => (G.upperRightCostPlus hF_dep rf B (rL.val + 1) rR.val
      (le_trans rL.isLt ha') (Nat.le_of_lt_succ rR.isLt)
      cfg.1 cfg.2.consL : WithTop ℝ))

/-- Semantic `consR` step value on `upperRightOptPlus`. -/
noncomputable def upperRightConsROpt [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {a' : ℕ} (ha' : a' ≤ (G.leftNeighbors B).length)
    (rL : Fin (a' + 1)) (rR : Fin (G.rightNeighbors B).length)
    (x y : Fin (G.maxDegree + 1)) : WithTop ℝ :=
  finsetInfTop
    (Finset.univ.filter fun cfg : G.ChartStacking × BarStacking rL.val rR.val =>
      G.upperRightLeftPos F rf B (rR.val + 1) cfg.1 = x.val ∧
      G.upperRightRightPos F rf B rL.val (rR.val + 1) cfg.1 cfg.2.consR = y.val)
    (fun cfg => (G.upperRightCostPlus hF_dep rf B rL.val (rR.val + 1)
      (le_trans (Nat.le_of_lt_succ rL.isLt) ha') rR.isLt
      cfg.1 cfg.2.consR : WithTop ℝ))

/-- Base case `D_↑_R(0, 0, x, y)`: `0` when `x = 0 ∧ y = 0`, else `⊤`. -/
theorem upperRightOptPlus_zero_zero [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {a' : ℕ} (ha' : a' ≤ (G.leftNeighbors B).length)
    (x y : Fin (G.maxDegree + 1)) :
    G.upperRightOptPlus hF_dep rf B ha' 0 0 x y =
      if x.val = 0 ∧ y.val = 0 then (0 : WithTop ℝ) else ⊤ := by
  have hU0 := G.upperRightVerts_end rf B
  have hlp : ∀ σ : G.ChartStacking, G.upperRightLeftPos F rf B 0 σ = 0 := fun σ => by
    rw [G.upperRightLeftPos_eq]; dsimp only
    simp only [Nat.sub_zero, hU0, dite_eq_right Finset.not_nonempty_empty]
    split_ifs <;> rfl
  have hrp : ∀ cfg : G.ChartStacking × BarStacking 0 0,
      G.upperRightRightPos F rf B 0 0 cfg.1 cfg.2 = 0 := fun cfg => by
    rw [G.upperRightRightPos_eq]; dsimp only
    simp only [Nat.sub_zero, hU0, dite_eq_right Finset.not_nonempty_empty]
    exact dite_eq_right (by omega)
  have hcost : ∀ cfg : G.ChartStacking × BarStacking 0 0,
      G.upperRightCostPlus hF_dep rf B 0 0 (Nat.zero_le _) (Nat.zero_le _) cfg.1 cfg.2 = 0 := by
    intro cfg; rw [G.upperRightCostPlus_eq]; dsimp only
    simp only [Nat.sub_zero, hU0, G.depEdgesIn_empty, Finset.sum_empty, Finset.univ_eq_empty,
      add_zero, zero_add]
    exact dite_eq_right (by omega)
  unfold upperRightOptPlus
  dsimp only [Fin.val_zero]
  by_cases hxy : x.val = 0 ∧ y.val = 0
  · rw [ite_eq_left hxy]
    let cfg0 : G.ChartStacking × BarStacking 0 0 := (default, default)
    apply le_antisymm
    · refine (finsetInfTop_le (a := cfg0) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (hlp cfg0.1).trans hxy.1.symm, (hrp cfg0).trans hxy.2.symm⟩)).trans ?_
      rw [hcost cfg0]; exact le_rfl
    · refine le_finsetInfTop fun cfg _ => ?_
      rw [hcost cfg]; exact le_rfl
  · rw [ite_eq_right hxy, eq_top_iff]
    refine le_finsetInfTop fun cfg hcfg => ?_
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hcfg).2
    simp only [hlp cfg.1, hrp cfg] at h1 h2
    exact (hxy ⟨h1.symm, h2.symm⟩).elim

/-- `upperRightOptPlus` on `(rL + 1, 0)` equals `upperRightConsLOpt`. -/
theorem upperRightOptPlus_succ_zero [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {a' : ℕ} (ha' : a' ≤ (G.leftNeighbors B).length)
    (rL : Fin a') (x y : Fin (G.maxDegree + 1)) :
    G.upperRightOptPlus hF_dep rf B ha' rL.succ 0 x y =
      G.upperRightConsLOpt hF_dep rf B ha' rL 0 x y := by
  unfold upperRightOptPlus upperRightConsLOpt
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

/-- `upperRightOptPlus` on `(0, rR + 1)` equals `upperRightConsROpt`. -/
theorem upperRightOptPlus_zero_succ [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {a' : ℕ} (ha' : a' ≤ (G.leftNeighbors B).length)
    (rR : Fin (G.rightNeighbors B).length) (x y : Fin (G.maxDegree + 1)) :
    G.upperRightOptPlus hF_dep rf B ha' 0 rR.succ x y =
      G.upperRightConsROpt hF_dep rf B ha' 0 rR x y := by
  unfold upperRightOptPlus upperRightConsROpt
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

/-- `upperRightOptPlus` on `(rL + 1, rR + 1)` equals `min (consL) (consR)`. -/
theorem upperRightOptPlus_succ_succ [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {a' : ℕ} (ha' : a' ≤ (G.leftNeighbors B).length)
    (rL : Fin a') (rR : Fin (G.rightNeighbors B).length) (x y : Fin (G.maxDegree + 1)) :
    G.upperRightOptPlus hF_dep rf B ha' rL.succ rR.succ x y =
      min (G.upperRightConsLOpt hF_dep rf B ha' rL rR.succ x y)
        (G.upperRightConsROpt hF_dep rf B ha' rL.succ rR x y) := by
  unfold upperRightOptPlus upperRightConsLOpt upperRightConsROpt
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

/-- Exact `consL` recurrence (always `stepIndepTop` for `P < B`). -/
theorem upperRightConsLOpt_eq [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {a' : ℕ} (ha' : a' ≤ (G.leftNeighbors B).length)
    (rL : Fin a') (rR : Fin ((G.rightNeighbors B).length + 1))
    (x y : Fin (G.maxDegree + 1)) :
    G.upperRightConsLOpt hF_dep rf B ha' rL rR x y =
      G.upperRightOptPlus hF_dep rf B ha' rL.castSucc rR x y +
        (G.indepBlockCostL B ⟨(G.leftNeighbors B).length - (rL.val + 1), by omega⟩
          ((G.rightNeighbors B).length - rR.val) : WithTop ℝ) := by
  have hrp : ∀ (σ : G.ChartStacking) (s : BarStacking rL.val rR.val),
      G.upperRightRightPos F rf B (rL.val + 1) rR.val σ s.consL =
        G.upperRightRightPos F rf B rL.val rR.val σ s := fun σ s => by
    rw [G.upperRightRightPos_eq, G.upperRightRightPos_eq]; dsimp only
    split_ifs with hne h
    · rfl
    · rw [BarStacking.posR_consL]; omega
    · rfl
  unfold upperRightConsLOpt upperRightOptPlus
  rw [finsetInfTop_add_right]
  refine finsetInfTop_congr ?_ fun cfg _ => ?_
  · ext cfg; simp [hrp]
  · simp only [Fin.val_castSucc]
    rw [G.upperRightCostPlus_consL hF_dep rf B (le_trans rL.isLt ha') (Nat.le_of_lt_succ rR.isLt),
      WithTop.coe_add]

/-- Exact `consR` child-join recurrence when `upperRightVerts rf B (b - rR)` is nonempty
(matching `stepJoinChildLeftTop`). -/
theorem upperRightConsROpt_child_nonempty [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) (B : Fin n) {a' : ℕ} (ha' : a' ≤ (G.leftNeighbors B).length)
    (rL : Fin (a' + 1)) (rR : Fin (G.rightNeighbors B).length)
    (hpar : rf.parent (G.rightNeighbors B)[(G.rightNeighbors B).length - (rR.val + 1)] = some B)
    (hne : (G.upperRightVerts rf B ((G.rightNeighbors B).length - rR.val)).Nonempty)
    (x y : Fin (G.maxDegree + 1)) :
    let j := (G.rightNeighbors B).length - (rR.val + 1)
    let d := (G.rightNeighbors B)[j]
    have hBd := G.mem_rightNeighbors.1
      (List.getElem_mem (by omega : j < (G.rightNeighbors B).length))
    G.upperRightConsROpt hF_dep rf B ha' rL rR x y =
      finsetInfTop Finset.univ fun χ : Fin (G.maxDegree + 1) =>
        (finsetInfTop Finset.univ fun x' : Fin (G.maxDegree + 1) =>
          G.upperRightOptPlus hF_dep rf B ha' rL rR.castSucc x' y +
            (G.seamAdlCost F (maxSubtree rf d) χ.val x'.val : WithTop ℝ)) +
        (finsetInfTop Finset.univ fun k' : Fin ((G.rightNeighbors d).length + 1) =>
          G.subtreeOptPlus hF_dep rf d k'.val x χ +
            (G.depEdgeLambda B d hBd.1 hBd.2 ((G.leftNeighbors B).length - rL.val) k'.val :
              WithTop ℝ)) := by
  intro j d hBd
  have hj1 : j + 1 = (G.rightNeighbors B).length - rR.val := by omega
  have hU_eq : G.upperRightVerts rf B j =
      rf.subtreeVerts d ∪ G.upperRightVerts rf B ((G.rightNeighbors B).length - rR.val) := by
    rw [← hj1]; exact G.upperRightVerts_pred_of_child rf B (by omega) hpar
  have hU_ne : (G.upperRightVerts rf B j).Nonempty :=
    ⟨d, hU_eq ▸ Finset.mem_union_left _ (rf.self_mem_subtreeVerts d)⟩
  have hmin_eq : (G.upperRightVerts rf B j).min' hU_ne = minSubtree rf d := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (hU_eq ▸ Finset.mem_union_left _ (minSubtree_mem rf d))
    · refine Finset.le_min' _ _ _ fun z hz => ?_
      rw [hU_eq, Finset.mem_union] at hz
      rcases hz with hzd | hzr
      · exact minSubtree_le rf hzd
      · exact (G.rightChild_lt_upperRight hF_dep rf B (by omega) hpar (minSubtree_mem rf d)
          (hj1 ▸ hzr)).le
  have hmax_eq : (G.upperRightVerts rf B j).max' hU_ne =
      (G.upperRightVerts rf B ((G.rightNeighbors B).length - rR.val)).max' hne := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun z hz => ?_
      rw [hU_eq, Finset.mem_union] at hz
      rcases hz with hzd | hzr
      · exact (G.rightChild_lt_upperRight hF_dep rf B (by omega) hpar hzd
          (by rw [hj1]; exact Finset.max'_mem _ hne)).le
      · exact Finset.le_max' _ z hzr
    · exact Finset.le_max' _ _ (hU_eq ▸ Finset.mem_union_right _ (Finset.max'_mem _ hne))
  have hnot_j0_adl : ¬ (j = 0 ∧ G.IsNonFAdl F B) := by
    rintro ⟨hj0, hnfB⟩
    obtain ⟨hB_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F B).1 hnfB
    obtain ⟨hlen, hget0⟩ := G.getElem_rightNeighbors_zero_of_succ
      (G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1)
    have hd_eq : d = ⟨B.val + 1, hB_lt⟩ := by
      have : d = (G.rightNeighbors B)[0]'hlen := by simp only [d, hj0]
      rw [this, hget0]
    exact hnF (hd_eq ▸ rf.adj_of_parent hpar)
  have hnot_old_0 : ¬ ((G.rightNeighbors B).length - rR.val = 0 ∧ G.IsNonFAdl F B) := by
    rintro ⟨h0, _⟩; omega
  have hLP_new : ∀ σ : G.ChartStacking,
      G.upperRightLeftPos F rf B (rR.val + 1) σ =
        G.leftAdlPos F σ (minSubtree rf d) := fun σ => by
    rw [G.upperRightLeftPos_eq]; dsimp only
    rw [show (G.rightNeighbors B).length - (rR.val + 1) = j from rfl,
      dite_eq_right hnot_j0_adl, dite_eq_left hU_ne, hmin_eq]
  have hLP_old : ∀ σ : G.ChartStacking,
      G.upperRightLeftPos F rf B rR.val σ =
        G.leftAdlPos F σ ((G.upperRightVerts rf B ((G.rightNeighbors B).length -
          rR.val)).min' hne) := by
    intro σ; rw [G.upperRightLeftPos_eq]; dsimp only
    rw [dite_eq_right hnot_old_0, dite_eq_left hne]
  have hRP_eq : ∀ (σ : G.ChartStacking) (s : BarStacking rL.val rR.val),
      G.upperRightRightPos F rf B rL.val (rR.val + 1) σ s.consR =
        G.upperRightRightPos F rf B rL.val rR.val σ s := fun σ s => by
    rw [G.upperRightRightPos_eq, G.upperRightRightPos_eq]; dsimp only
    rw [show (G.rightNeighbors B).length - (rR.val + 1) = j from rfl,
      dite_eq_left hU_ne, dite_eq_left hne, hmax_eq]
  have hpb_lt : ∀ σ : G.ChartStacking,
      G.parentBlockPosPlus hF_dep rf d B hpar (σ d) <
        (G.rightNeighbors d).length + 1 := fun σ => by
    have hle := G.parentBlockPosPlus_le hF_dep rf d B hpar (σ d)
    rw [G.parentPosBoundPlus_of_lt hBd.1] at hle
    exact Nat.lt_succ_of_le hle
  apply le_antisymm
  · refine le_finsetInfTop fun χ _ => ?_
    rw [finsetInfTop_add_right]
    refine le_finsetInfTop fun x' _ => ?_
    rw [finsetInfTop_add_left]
    refine le_finsetInfTop fun k' _ => ?_
    rw [G.subtreeOptPlus_child hF_dep rf hpar]
    unfold upperRightOptPlus
    rw [finsetInfTop_add_right, finsetInfTop_add_right, finsetInfTop_add_right]
    refine le_finsetInfTop fun cfg2 hcfg2 => ?_
    rw [finsetInfTop_add_left]
    refine le_finsetInfTop fun σ1 hσ1 => ?_
    obtain ⟨hL2, hR2⟩ := (Finset.mem_filter.1 hcfg2).2
    simp only [Fin.val_castSucc] at hL2 hR2
    obtain ⟨hpb1, hL1, hR1⟩ := (Finset.mem_filter.1 hσ1).2
    let σ : G.ChartStacking := fun u => if u ∈ rf.subtreeVerts d then σ1 u else cfg2.1 u
    have hσ_d : ∀ u ∈ rf.subtreeVerts d, σ u = σ1 u := fun u hu => by simp [σ, hu]
    have hσ_U : ∀ u ∈ G.upperRightVerts rf B ((G.rightNeighbors B).length - rR.val),
        σ u = cfg2.1 u := fun u hu => by
      have hnot : u ∉ rf.subtreeVerts d :=
        Finset.disjoint_right.1
          (hj1 ▸ G.disjoint_rightChild_upperRight hF_dep rf B (by omega) hpar) hu
      simp [σ, hnot]
    have hLP_σ : G.upperRightLeftPos F rf B (rR.val + 1) σ = x.val := by
      rw [hLP_new, G.leftAdlPos_eq_of_eq F (hσ_d _ (minSubtree_mem rf d)), hL1]
    have hRP_σ : G.upperRightRightPos F rf B rL.val (rR.val + 1) σ cfg2.2.consR = y.val := by
      rw [hRP_eq, G.upperRightRightPos_eq_of_eq_on rf B rL.val rR.val cfg2.2 hσ_U, hR2]
    have hcost_eq :
        G.upperRightCostPlus hF_dep rf B rL.val (rR.val + 1)
          (le_trans (Nat.le_of_lt_succ rL.isLt) ha') rR.isLt σ cfg2.2.consR =
        (G.upperRightCostPlus hF_dep rf B rL.val rR.val
          (le_trans (Nat.le_of_lt_succ rL.isLt) ha') (Nat.le_of_succ_le rR.isLt) cfg2.1 cfg2.2 +
          G.seamAdlCost F (maxSubtree rf d) χ.val x'.val) +
        (G.subtreeCostPlus rf d σ1 +
          G.depEdgeLambda B d hBd.1 hBd.2 ((G.leftNeighbors B).length - rL.val) k'.val) := by
      rw [G.upperRightCostPlus_consR_child_nonempty hF_nadl hF_dep hF_reach rf B _ rR.isLt
            hpar hne σ cfg2.2,
        G.upperRightCostPlus_eq_of_eq_on hF_dep rf B rL.val rR.val _ _ cfg2.2 hσ_U,
        G.subtreeCostPlus_eq_of_eq_on rf d hσ_d, hσ_d d (rf.self_mem_subtreeVerts d), hpb1,
        G.rightAdlPos_eq_of_eq F (hσ_d _ (maxSubtree_mem rf d)), hR1,
        G.leftAdlPos_eq_of_eq F (hσ_U _ (Finset.min'_mem _ hne)), ← hLP_old cfg2.1, hL2]
      ring
    unfold upperRightConsROpt
    refine (finsetInfTop_le (a := (σ, cfg2.2))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hLP_σ, hRP_σ⟩)).trans ?_
    simp only [hcost_eq, WithTop.coe_add]; exact le_rfl
  · unfold upperRightConsROpt
    refine le_finsetInfTop fun cfg hcfg => ?_
    obtain ⟨hL, hR⟩ := (Finset.mem_filter.1 hcfg).2
    let χ : Fin (G.maxDegree + 1) := ⟨G.rightAdlPos F cfg.1 (maxSubtree rf d),
      G.rightAdlPos_lt F cfg.1 (maxSubtree rf d)⟩
    let x' : Fin (G.maxDegree + 1) := ⟨G.upperRightLeftPos F rf B rR.val cfg.1,
      G.upperRightLeftPos_lt rf B rR.val cfg.1⟩
    let k' : Fin ((G.rightNeighbors d).length + 1) :=
      ⟨G.parentBlockPosPlus hF_dep rf d B hpar (cfg.1 d), hpb_lt cfg.1⟩
    refine (finsetInfTop_le (a := χ) (Finset.mem_univ χ)).trans ?_
    have h1 : G.upperRightOptPlus hF_dep rf B ha' rL rR.castSucc x' y ≤
        (G.upperRightCostPlus hF_dep rf B rL.val rR.val
          (le_trans (Nat.le_of_lt_succ rL.isLt) ha') (Nat.le_of_succ_le rR.isLt)
          cfg.1 cfg.2 : WithTop ℝ) :=
      finsetInfTop_le (a := cfg)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, (hRP_eq cfg.1 cfg.2) ▸ hR⟩)
    have h2 : G.subtreeOptPlus hF_dep rf d k'.val x χ ≤
      (G.subtreeCostPlus rf d cfg.1 : WithTop ℝ) := by
      rw [G.subtreeOptPlus_child hF_dep rf hpar]
      exact finsetInfTop_le (a := cfg.1)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, (hLP_new cfg.1) ▸ hL, rfl⟩)
    refine (add_le_add
      ((finsetInfTop_le (a := x') (Finset.mem_univ x')).trans (add_le_add h1 le_rfl))
      ((finsetInfTop_le (a := k') (Finset.mem_univ k')).trans (add_le_add h2 le_rfl))).trans ?_
    rw [G.upperRightCostPlus_consR_child_nonempty hF_nadl hF_dep hF_reach rf B _ rR.isLt
      hpar hne cfg.1 cfg.2, ← hLP_old cfg.1]
    simp only [χ, x', k', ← WithTop.coe_add, WithTop.coe_le_coe]
    linarith

/-- Exact `consR` first-child recurrence when `upperRightVerts rf B (b - rR) = ∅`
(matching `stepFirstChildTop`). -/
theorem upperRightConsROpt_child_empty [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {a' : ℕ} (ha' : a' ≤ (G.leftNeighbors B).length)
    (rL : Fin (a' + 1)) (rR : Fin (G.rightNeighbors B).length)
    (hpar : rf.parent (G.rightNeighbors B)[(G.rightNeighbors B).length - (rR.val + 1)] = some B)
    (hemp : G.upperRightVerts rf B ((G.rightNeighbors B).length - rR.val) = ∅)
    (x y : Fin (G.maxDegree + 1)) :
    let j := (G.rightNeighbors B).length - (rR.val + 1)
    let d := (G.rightNeighbors B)[j]
    have hBd := G.mem_rightNeighbors.1
      (List.getElem_mem (by omega : j < (G.rightNeighbors B).length))
    G.upperRightConsROpt hF_dep rf B ha' rL rR x y =
      G.upperRightOptPlus hF_dep rf B ha' rL rR.castSucc
          ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ +
        finsetInfTop Finset.univ fun k' : Fin ((G.rightNeighbors d).length + 1) =>
          G.subtreeOptPlus hF_dep rf d k'.val x y +
            (G.depEdgeLambda B d hBd.1 hBd.2 ((G.leftNeighbors B).length - rL.val) k'.val :
              WithTop ℝ) := by
  intro j d hBd
  have hj1 : j + 1 = (G.rightNeighbors B).length - rR.val := by omega
  have hU_eq : G.upperRightVerts rf B j = rf.subtreeVerts d := by
    rw [G.upperRightVerts_pred_of_child rf B (by omega) hpar, hj1, hemp, Finset.union_empty]
  have hU_ne : (G.upperRightVerts rf B j).Nonempty := ⟨d, hU_eq ▸ rf.self_mem_subtreeVerts d⟩
  have hnot_j0_adl : ¬ (j = 0 ∧ G.IsNonFAdl F B) := by
    rintro ⟨hj0, hnfB⟩
    obtain ⟨hB_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F B).1 hnfB
    obtain ⟨hlen, hget0⟩ := G.getElem_rightNeighbors_zero_of_succ
      (G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1)
    have hd_eq : d = ⟨B.val + 1, hB_lt⟩ := by
      have : d = (G.rightNeighbors B)[0]'hlen := by simp only [d, hj0]
      rw [this, hget0]
    exact hnF (hd_eq ▸ rf.adj_of_parent hpar)
  have hLP_new : ∀ σ : G.ChartStacking,
      G.upperRightLeftPos F rf B (rR.val + 1) σ =
        G.leftAdlPos F σ (minSubtree rf d) := fun σ => by
    rw [G.upperRightLeftPos_eq]; dsimp only
    rw [show (G.rightNeighbors B).length - (rR.val + 1) = j from rfl,
      dite_eq_right hnot_j0_adl, dite_eq_left hU_ne]
    simp only [hU_eq, minSubtree_eq]
  have hRP_new : ∀ (σ : G.ChartStacking) (s : BarStacking rL.val rR.val),
      G.upperRightRightPos F rf B rL.val (rR.val + 1) σ s.consR =
        G.rightAdlPos F σ (maxSubtree rf d) := fun σ s => by
    rw [G.upperRightRightPos_eq]; dsimp only
    rw [show (G.rightNeighbors B).length - (rR.val + 1) = j from rfl, dite_eq_left hU_ne]
    simp only [hU_eq, maxSubtree_eq]
  have hLP_old : ∀ σ : G.ChartStacking, G.upperRightLeftPos F rf B rR.val σ = 0 := fun σ => by
    rw [G.upperRightLeftPos_eq]; dsimp only
    simp only [hemp, dite_eq_right Finset.not_nonempty_empty]
    split_ifs <;> rfl
  have hRP_old : ∀ (σ : G.ChartStacking) (s : BarStacking rL.val rR.val),
      G.upperRightRightPos F rf B rL.val rR.val σ s = 0 := fun σ s => by
    rw [G.upperRightRightPos_eq]; dsimp only; rw [hemp]
    rw [dite_eq_right Finset.not_nonempty_empty, dite_eq_right (fun h => by omega)]
  have hpb_lt : ∀ σ : G.ChartStacking,
      G.parentBlockPosPlus hF_dep rf d B hpar (σ d) <
        (G.rightNeighbors d).length + 1 := fun σ => by
    have hle := G.parentBlockPosPlus_le hF_dep rf d B hpar (σ d)
    rw [G.parentPosBoundPlus_of_lt hBd.1] at hle
    exact Nat.lt_succ_of_le hle
  apply le_antisymm
  · rw [finsetInfTop_add_left]
    refine le_finsetInfTop fun k' _ => ?_
    rw [G.subtreeOptPlus_child hF_dep rf hpar]
    unfold upperRightOptPlus
    rw [finsetInfTop_add_right, finsetInfTop_add_right]
    refine le_finsetInfTop fun cfg2 _ => ?_
    rw [finsetInfTop_add_left]
    refine le_finsetInfTop fun σ1 hσ1 => ?_
    obtain ⟨hpb1, hL1, hR1⟩ := (Finset.mem_filter.1 hσ1).2
    have hcost_eq :
        G.upperRightCostPlus hF_dep rf B rL.val (rR.val + 1)
          (le_trans (Nat.le_of_lt_succ rL.isLt) ha') rR.isLt σ1 cfg2.2.consR =
        G.upperRightCostPlus hF_dep rf B rL.val rR.val
          (le_trans (Nat.le_of_lt_succ rL.isLt) ha') (Nat.le_of_succ_le rR.isLt) cfg2.1 cfg2.2 +
        (G.subtreeCostPlus rf d σ1 +
          G.depEdgeLambda B d hBd.1 hBd.2 ((G.leftNeighbors B).length - rL.val) k'.val) := by
      rw [G.upperRightCostPlus_consR_child_empty hF_dep rf B _ rR.isLt hpar hemp σ1 cfg2.2,
        G.upperRightCostPlus_eq_of_eq_on hF_dep rf B rL.val rR.val _ _ cfg2.2
          (fun u hu => (hemp ▸ hu : u ∈ ∅) |> (Finset.notMem_empty u · |>.elim)), hpb1]
      ring
    unfold upperRightConsROpt
    refine (finsetInfTop_le (a := (σ1, cfg2.2))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hLP_new σ1).trans hL1,
        (hRP_new σ1 cfg2.2).trans hR1⟩)).trans ?_
    simp only [Fin.val_castSucc, hcost_eq, WithTop.coe_add]; exact le_rfl
  · unfold upperRightConsROpt
    refine le_finsetInfTop fun cfg hcfg => ?_
    obtain ⟨hL, hR⟩ := (Finset.mem_filter.1 hcfg).2
    let k' : Fin ((G.rightNeighbors d).length + 1) :=
      ⟨G.parentBlockPosPlus hF_dep rf d B hpar (cfg.1 d), hpb_lt cfg.1⟩
    have h1 : G.upperRightOptPlus hF_dep rf B ha' rL rR.castSucc
        ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ ≤
        (G.upperRightCostPlus hF_dep rf B rL.val rR.val
          (le_trans (Nat.le_of_lt_succ rL.isLt) ha') (Nat.le_of_succ_le rR.isLt)
          cfg.1 cfg.2 : WithTop ℝ) :=
      finsetInfTop_le (a := cfg)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hLP_old cfg.1, hRP_old cfg.1 cfg.2⟩)
    have h2 : G.subtreeOptPlus hF_dep rf d k'.val x y ≤
      (G.subtreeCostPlus rf d cfg.1 : WithTop ℝ) := by
      rw [G.subtreeOptPlus_child hF_dep rf hpar]
      exact finsetInfTop_le (a := cfg.1)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, (hLP_new cfg.1) ▸ hL,
          (hRP_new cfg.1 cfg.2) ▸ hR⟩)
    refine (add_le_add h1
      ((finsetInfTop_le (a := k') (Finset.mem_univ k')).trans (add_le_add h2 le_rfl))).trans ?_
    rw [G.upperRightCostPlus_consR_child_empty hF_dep rf B _ rR.isLt hpar hemp cfg.1 cfg.2]
    simp only [k', ← WithTop.coe_add, WithTop.coe_le_coe]
    linarith

/-- Exact `consR` closing-ADL recurrence when `j = 0`, `IsNonFAdl F B`, and
`upperRightVerts rf B 1` is nonempty (matching `stepCloseAdlLeftTop`). -/
theorem upperRightConsROpt_closeAdl [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {a' : ℕ} (ha' : a' ≤ (G.leftNeighbors B).length)
    (rL : Fin (a' + 1)) (rR : Fin (G.rightNeighbors B).length)
    (hj0 : (G.rightNeighbors B).length - (rR.val + 1) = 0)
    (hnf : G.IsNonFAdl F B) (hne : (G.upperRightVerts rf B 1).Nonempty)
    (x y : Fin (G.maxDegree + 1)) :
    G.upperRightConsROpt hF_dep rf B ha' rL rR x y =
      if x.val = 0 then
        finsetInfTop Finset.univ fun x' : Fin (G.maxDegree + 1) =>
          G.upperRightOptPlus hF_dep rf B ha' rL rR.castSucc x' y +
            (G.seamAdlCost F B ((G.leftNeighbors B).length - rL.val) x'.val : WithTop ℝ)
      else ⊤ := by
  have hj1 : (G.rightNeighbors B).length - rR.val = 1 := by omega
  obtain ⟨hB_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F B).1 hnf
  obtain ⟨hlen, hget0⟩ := G.getElem_rightNeighbors_zero_of_succ
    (G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1)
  have hget_j : (G.rightNeighbors B)[(G.rightNeighbors B).length - (rR.val + 1)] =
    ⟨B.val + 1, hB_lt⟩ := by
    simpa [hj0] using hget0
  have hpar : rf.parent (G.rightNeighbors B)[(G.rightNeighbors B).length - (rR.val + 1)] ≠
      some B :=
    fun h => hnF (hget_j ▸ rf.adj_of_parent h)
  have hpar0 : rf.parent ((G.rightNeighbors B)[0]'hlen) ≠ some B := by
    simpa only [hj0] using hpar
  have hind0 : G.indepBlockCostR B ⟨(G.rightNeighbors B).length - (rR.val + 1), by omega⟩
      ((G.leftNeighbors B).length - rL.val) = 0 := by
    rw [G.indepBlockCostR_eq]
    have hdep : G.dependentGraph.Adj B (G.rightNeighbors B)[(G.rightNeighbors B).length - (rR.val +
      1)] := by
      rw [hget_j]; exact (G.adlGraph_adj_iff.1 hadl).1
    exact propIte_neg ((G.dependentGraph_adj_iff_not_indep
      (G.mem_rightNeighbors.1 (List.getElem_mem (by omega))).1).1 hdep).2 _ _
  have hU_eq : G.upperRightVerts rf B 0 = G.upperRightVerts rf B 1 :=
    G.upperRightVerts_pred_of_not_child rf B hlen hpar0
  have hLP_new : ∀ σ : G.ChartStacking,
      G.upperRightLeftPos F rf B (rR.val + 1) σ = 0 := fun σ => by
    rw [G.upperRightLeftPos_eq]; dsimp only; rw [hj0, dite_eq_left ⟨rfl, hnf⟩]
  have hLP_old : ∀ σ : G.ChartStacking,
      G.upperRightLeftPos F rf B rR.val σ =
        G.leftAdlPos F σ ((G.upperRightVerts rf B 1).min' hne) := by
    intro σ; rw [G.upperRightLeftPos_eq]; dsimp only
    rw [hj1, dite_eq_right (by omega), dite_eq_left hne]
  have hRP_eq : ∀ (σ : G.ChartStacking) (s : BarStacking rL.val rR.val),
      G.upperRightRightPos F rf B rL.val (rR.val + 1) σ s.consR =
        G.upperRightRightPos F rf B rL.val rR.val σ s := fun σ s => by
    rw [G.upperRightRightPos_eq, G.upperRightRightPos_eq]; dsimp only
    rw [hj0, hj1, hU_eq, dite_eq_left hne, dite_eq_left hne]
  by_cases hx0 : x.val = 0
  · rw [ite_eq_left hx0]
    apply le_antisymm
    · refine le_finsetInfTop fun x' _ => ?_
      unfold upperRightOptPlus
      rw [finsetInfTop_add_right]
      refine le_finsetInfTop fun cfg hcfg => ?_
      obtain ⟨hL2, hR2⟩ := (Finset.mem_filter.1 hcfg).2
      simp only [Fin.val_castSucc] at hL2 hR2
      have hcost : G.upperRightCostPlus hF_dep rf B rL.val (rR.val + 1)
            (le_trans (Nat.le_of_lt_succ rL.isLt) ha') rR.isLt cfg.1 cfg.2.consR =
          G.upperRightCostPlus hF_dep rf B rL.val rR.val
            (le_trans (Nat.le_of_lt_succ rL.isLt) ha') (Nat.le_of_succ_le rR.isLt) cfg.1 cfg.2 +
          G.seamAdlCost F B ((G.leftNeighbors B).length - rL.val) x'.val := by
        rw [G.upperRightCostPlus_consR_not_child hF_dep rf B _ rR.isLt hpar,
          hind0, add_zero, dite_eq_left ⟨hj0, hnf, hne⟩, ← hLP_old cfg.1, hL2]
      unfold upperRightConsROpt
      refine (finsetInfTop_le (a := cfg)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hLP_new cfg.1).trans hx0.symm,
          (hRP_eq cfg.1 cfg.2).trans hR2⟩)).trans ?_
      simp only [Fin.val_castSucc, hcost, WithTop.coe_add]; exact le_rfl
    · unfold upperRightConsROpt
      refine le_finsetInfTop fun cfg hcfg => ?_
      obtain ⟨_, hR⟩ := (Finset.mem_filter.1 hcfg).2
      let x' : Fin (G.maxDegree + 1) := ⟨G.upperRightLeftPos F rf B rR.val cfg.1,
        G.upperRightLeftPos_lt rf B rR.val cfg.1⟩
      refine (finsetInfTop_le (a := x') (Finset.mem_univ x')).trans ?_
      have h1 : G.upperRightOptPlus hF_dep rf B ha' rL rR.castSucc x' y ≤
          (G.upperRightCostPlus hF_dep rf B rL.val rR.val
            (le_trans (Nat.le_of_lt_succ rL.isLt) ha') (Nat.le_of_succ_le rR.isLt)
            cfg.1 cfg.2 : WithTop ℝ) :=
        finsetInfTop_le (a := cfg)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, (hRP_eq cfg.1 cfg.2) ▸ hR⟩)
      refine (add_le_add h1 le_rfl).trans ?_
      rw [G.upperRightCostPlus_consR_not_child hF_dep rf B _ rR.isLt hpar,
        hind0, add_zero, dite_eq_left ⟨hj0, hnf, hne⟩, ← hLP_old cfg.1]
      simp only [x', ← WithTop.coe_add, WithTop.coe_le_coe]; exact le_rfl
  · rw [ite_eq_right hx0, eq_top_iff]
    unfold upperRightConsROpt
    refine le_finsetInfTop fun cfg hcfg => ?_
    obtain ⟨h1, _⟩ := (Finset.mem_filter.1 hcfg).2
    rw [hLP_new] at h1
    exact (hx0 h1.symm).elim

/-- Exact `consR` opening-ADL recurrence when `j = 0`, `IsNonFAdl F B`, and
`upperRightVerts rf B 1 = ∅` (matching `stepOpenAdlRightTop`). -/
theorem upperRightConsROpt_openAdl [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {a' : ℕ} (ha' : a' ≤ (G.leftNeighbors B).length)
    (rL : Fin (a' + 1)) (rR : Fin (G.rightNeighbors B).length)
    (hj0 : (G.rightNeighbors B).length - (rR.val + 1) = 0)
    (hnf : G.IsNonFAdl F B) (hemp : G.upperRightVerts rf B 1 = ∅)
    (x y : Fin (G.maxDegree + 1)) :
    G.upperRightConsROpt hF_dep rf B ha' rL rR x y =
      if y.val = (G.leftNeighbors B).length - rL.val then
        G.upperRightOptPlus hF_dep rf B ha' rL rR.castSucc x ⟨0, Nat.succ_pos _⟩
      else ⊤ := by
  have hj1 : (G.rightNeighbors B).length - rR.val = 1 := by omega
  obtain ⟨hB_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F B).1 hnf
  obtain ⟨hlen, hget0⟩ := G.getElem_rightNeighbors_zero_of_succ
    (G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1)
  have hget_j : (G.rightNeighbors B)[(G.rightNeighbors B).length - (rR.val + 1)] =
    ⟨B.val + 1, hB_lt⟩ := by
    simpa [hj0] using hget0
  have hpar : rf.parent (G.rightNeighbors B)[(G.rightNeighbors B).length - (rR.val + 1)] ≠
      some B :=
    fun h => hnF (hget_j ▸ rf.adj_of_parent h)
  have hpar0 : rf.parent ((G.rightNeighbors B)[0]'hlen) ≠ some B := by
    simpa only [hj0] using hpar
  have hind0 : G.indepBlockCostR B ⟨(G.rightNeighbors B).length - (rR.val + 1), by omega⟩
      ((G.leftNeighbors B).length - rL.val) = 0 := by
    rw [G.indepBlockCostR_eq]
    have hdep : G.dependentGraph.Adj B (G.rightNeighbors B)[(G.rightNeighbors B).length - (rR.val +
      1)] := by
      rw [hget_j]; exact (G.adlGraph_adj_iff.1 hadl).1
    exact propIte_neg ((G.dependentGraph_adj_iff_not_indep
      (G.mem_rightNeighbors.1 (List.getElem_mem (by omega))).1).1 hdep).2 _ _
  have hU0 : G.upperRightVerts rf B 0 = ∅ := by
    rw [G.upperRightVerts_pred_of_not_child rf B hlen hpar0, hemp]
  have hLP_new : ∀ σ : G.ChartStacking,
      G.upperRightLeftPos F rf B (rR.val + 1) σ = 0 := fun σ => by
    rw [G.upperRightLeftPos_eq]; dsimp only; rw [hj0, dite_eq_left ⟨rfl, hnf⟩]
  have hLP_old : ∀ σ : G.ChartStacking, G.upperRightLeftPos F rf B rR.val σ = 0 := fun σ => by
    rw [G.upperRightLeftPos_eq]; dsimp only
    simp only [hj1, hemp, dite_eq_right Finset.not_nonempty_empty]
    split_ifs <;> rfl
  have hRP_new : ∀ (σ : G.ChartStacking) (s : BarStacking rL.val rR.val),
      G.upperRightRightPos F rf B rL.val (rR.val + 1) σ s.consR =
        (G.leftNeighbors B).length - rL.val := fun σ s => by
    rw [G.upperRightRightPos_eq]; dsimp only
    rw [hj0, hU0, dite_eq_right Finset.not_nonempty_empty,
      dite_eq_left ⟨rfl, Nat.succ_pos rR.val, hnf⟩]
    change (G.leftNeighbors B).length - rL.val + (s.consR.posR 0).val = _
    rw [BarStacking.posR_consR_zero, add_zero]
  have hRP_old : ∀ (σ : G.ChartStacking) (s : BarStacking rL.val rR.val),
      G.upperRightRightPos F rf B rL.val rR.val σ s = 0 := fun σ s => by
    rw [G.upperRightRightPos_eq]; dsimp only
    rw [hj1, hemp, dite_eq_right Finset.not_nonempty_empty, dite_eq_right (by omega)]
  unfold upperRightConsROpt upperRightOptPlus
  by_cases hyp : y.val = (G.leftNeighbors B).length - rL.val
  · rw [ite_eq_left hyp]
    refine finsetInfTop_congr ?_ fun cfg _ => ?_
    · ext cfg; simp [hLP_new, hLP_old, hRP_new, hRP_old, hyp]
    · simp only [Fin.val_castSucc]
      rw [G.upperRightCostPlus_consR_not_child hF_dep rf B _ rR.isLt hpar,
        hind0, add_zero, dite_eq_right (fun h => Finset.not_nonempty_empty (hemp ▸ h.2.2)),
        add_zero]
  · rw [ite_eq_right hyp, eq_top_iff]
    refine le_finsetInfTop fun cfg hcfg => ?_
    obtain ⟨_, h2⟩ := (Finset.mem_filter.1 hcfg).2
    rw [hRP_new] at h2
    exact (hyp h2.symm).elim

/-- Exact `consR` independent-block recurrence (matching `stepIndepTop`). -/
theorem upperRightConsROpt_indep [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {a' : ℕ} (ha' : a' ≤ (G.leftNeighbors B).length)
    (rL : Fin (a' + 1)) (rR : Fin (G.rightNeighbors B).length)
    (hpar : rf.parent (G.rightNeighbors B)[(G.rightNeighbors B).length - (rR.val + 1)] ≠ some B)
    (hnot_adl : ¬ ((G.rightNeighbors B).length - (rR.val + 1) = 0 ∧ G.IsNonFAdl F B))
    (x y : Fin (G.maxDegree + 1)) :
    G.upperRightConsROpt hF_dep rf B ha' rL rR x y =
      G.upperRightOptPlus hF_dep rf B ha' rL rR.castSucc x y +
        (G.indepBlockCostR B ⟨(G.rightNeighbors B).length - (rR.val + 1), by omega⟩
          ((G.leftNeighbors B).length - rL.val) : WithTop ℝ) := by
  have hj1 : (G.rightNeighbors B).length - (rR.val + 1) + 1 =
    (G.rightNeighbors B).length - rR.val := by
    omega
  have hU_eq : G.upperRightVerts rf B ((G.rightNeighbors B).length - (rR.val + 1)) =
      G.upperRightVerts rf B ((G.rightNeighbors B).length - rR.val) :=
    hj1 ▸ G.upperRightVerts_pred_of_not_child rf B (by omega) hpar
  have hnot_old : ¬ ((G.rightNeighbors B).length - rR.val = 0 ∧ G.IsNonFAdl F B) :=
    fun h => by have := h.1; have := rR.isLt; omega
  have hLP : ∀ σ : G.ChartStacking,
      G.upperRightLeftPos F rf B (rR.val + 1) σ =
        G.upperRightLeftPos F rf B rR.val σ := fun σ => by
    rw [G.upperRightLeftPos_eq, G.upperRightLeftPos_eq]; dsimp only
    rw [hU_eq, dite_eq_right hnot_adl, dite_eq_right hnot_old]
  have hRP : ∀ (σ : G.ChartStacking) (s : BarStacking rL.val rR.val),
      G.upperRightRightPos F rf B rL.val (rR.val + 1) σ s.consR =
        G.upperRightRightPos F rf B rL.val rR.val σ s := fun σ s => by
    rw [G.upperRightRightPos_eq, G.upperRightRightPos_eq]; dsimp only
    rw [hU_eq]
    by_cases hne : (G.upperRightVerts rf B ((G.rightNeighbors B).length - rR.val)).Nonempty
    · rw [dite_eq_left hne, dite_eq_left hne]
    · rw [dite_eq_right hne, dite_eq_right hne,
        dite_eq_right (fun h => hnot_adl ⟨h.1, h.2.2⟩),
        dite_eq_right (fun h => hnot_old ⟨h.1, h.2.2⟩)]
  unfold upperRightConsROpt upperRightOptPlus
  rw [finsetInfTop_add_right]
  refine finsetInfTop_congr ?_ fun cfg _ => ?_
  · ext cfg; simp [hLP, hRP]
  · simp only [Fin.val_castSucc]
    rw [G.upperRightCostPlus_consR_not_child hF_dep rf B _ rR.isLt hpar,
      dite_eq_right (fun h => hnot_adl ⟨h.1, h.2.1⟩), add_zero, WithTop.coe_add]


end LinkedBarChart

end Papers.arxiv_2511_16812
