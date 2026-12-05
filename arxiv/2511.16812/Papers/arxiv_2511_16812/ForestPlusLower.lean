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

public import Papers.arxiv_2511_16812.ForestPlusLowerCost

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semantic Lower Table `D_↓` and Recurrence Proofs for Theorem 2 (`ForestPlusLower`)

Defines the exact semantic lower subproblem `lowerOptPlus` (`D_↓(p, q, x, y)`) for Section 4 of
`arXiv:2511.16812` and proves that it satisfies:

- `lowerOptPlus_zero_zero`: base case at `(0, 0)`.
- `lowerOptPlus_stepL_child`, `lowerOptPlus_stepL_adl`, `lowerOptPlus_stepL_indep`: exact
  left-step recurrences matching `stepJoinChildLeftTop`, `stepOpenAdlLeftTop`, and `stepIndepTop`.
- `lowerOptPlus_stepR_child`, `lowerOptPlus_stepR_adl`, `lowerOptPlus_stepR_indep`: exact
  right-step recurrences matching `stepJoinChildRightTop`, `stepOpenAdlRightTop`, and
  `stepIndepTop`.
- `lowerOptPlus_root_eq`: at a root bar `B`, `lowerOptPlus B a b 0 0 = subtreeOptPlus B 0 0 0`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2511_16812

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-! ### 1. Lower Subproblem Cost, Boundary Positions, and Semantic Optimum `D_↓` -/

/-- Semantic lower table `D_↓(p, q, x, y)` in `WithTop ℝ`. -/
noncomputable def lowerOptPlus [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) (p : Fin ((G.leftNeighbors B).length + 1))
    (q : Fin ((G.rightNeighbors B).length + 1))
    (x y : Fin (G.maxDegree + 1)) : WithTop ℝ :=
  finsetInfTop
    (Finset.univ.filter fun cfg : G.ChartStacking × BarStacking p.val q.val =>
      G.lowerLeftPos F rf B p.val q.val cfg.1 cfg.2 = x.val ∧
      G.lowerRightPos F rf B p.val q.val cfg.1 cfg.2 = y.val)
    (fun cfg => (G.lowerCostPlus hF_dep rf B p.val q.val (Nat.le_of_lt_succ p.isLt)
      (Nat.le_of_lt_succ q.isLt) cfg.1 cfg.2 : WithTop ℝ))

/-- Unfolding equation for `lowerOptPlus`. -/
lemma lowerOptPlus_eq [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) (p : Fin ((G.leftNeighbors B).length + 1))
    (q : Fin ((G.rightNeighbors B).length + 1))
    (x y : Fin (G.maxDegree + 1)) :
    G.lowerOptPlus hF_dep rf B p q x y =
      finsetInfTop
        (Finset.univ.filter fun cfg : G.ChartStacking × BarStacking p.val q.val =>
          G.lowerLeftPos F rf B p.val q.val cfg.1 cfg.2 = x.val ∧
          G.lowerRightPos F rf B p.val q.val cfg.1 cfg.2 = y.val)
        (fun cfg => (G.lowerCostPlus hF_dep rf B p.val q.val (Nat.le_of_lt_succ p.isLt)
          (Nat.le_of_lt_succ q.isLt) cfg.1 cfg.2 : WithTop ℝ)) := by
  unfold lowerOptPlus; rfl

/-- Base case `D_↓(0, 0, x, y)`: `0` when `x = 0 ∧ y = 0`, else `⊤`. -/
theorem lowerOptPlus_zero_zero [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) (x y : Fin (G.maxDegree + 1)) :
    G.lowerOptPlus hF_dep rf B 0 0 x y =
      if x.val = 0 ∧ y.val = 0 then (0 : WithTop ℝ) else ⊤ := by
  have hL0 := G.leftChildVerts_zero rf B
  have hR0 := G.rightChildVerts_zero rf B
  have hlp : ∀ cfg : G.ChartStacking × BarStacking 0 0,
      G.lowerLeftPos F rf B 0 0 cfg.1 cfg.2 = 0 := fun cfg => by
    rw [G.lowerLeftPos_eq]; simp [hL0]
  have hrp : ∀ cfg : G.ChartStacking × BarStacking 0 0,
      G.lowerRightPos F rf B 0 0 cfg.1 cfg.2 = 0 := fun cfg => by
    rw [G.lowerRightPos_eq]; simp [hR0]
  have hcost : ∀ cfg : G.ChartStacking × BarStacking 0 0,
      G.lowerCostPlus hF_dep rf B 0 0 (Nat.zero_le _) (Nat.zero_le _) cfg.1 cfg.2 = 0 :=
    fun cfg => by
    rw [G.lowerCostPlus_eq, hL0, hR0, Finset.union_empty, G.depEdgesIn_empty]
    simp
  unfold lowerOptPlus
  dsimp only [Fin.val_zero]
  by_cases hxy : x.val = 0 ∧ y.val = 0
  · rw [ite_eq_left hxy]
    let cfg0 : G.ChartStacking × BarStacking 0 0 := (default, default)
    apply le_antisymm
    · refine (finsetInfTop_le (a := cfg0) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (hlp cfg0).trans hxy.1.symm, (hrp cfg0).trans hxy.2.symm⟩)).trans ?_
      rw [hcost cfg0]; exact le_rfl
    · refine le_finsetInfTop fun cfg _ => ?_
      rw [hcost cfg]; exact le_rfl
  · rw [ite_eq_right hxy]
    rw [eq_top_iff]
    refine le_finsetInfTop fun cfg hcfg => ?_
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hcfg).2
    simp only [hlp cfg, hrp cfg] at h1 h2
    exact (hxy ⟨h1.symm, h2.symm⟩).elim

/-- Semantic transition value corresponding to `pushL` on `lowerOptPlus`: minimum over all pairs
`(σ, s.pushL)` matching `(x, y)`. -/
noncomputable def lowerPushLOpt [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) (p : Fin (G.leftNeighbors B).length)
    (q : Fin ((G.rightNeighbors B).length + 1))
    (x y : Fin (G.maxDegree + 1)) : WithTop ℝ :=
  finsetInfTop
    (Finset.univ.filter fun cfg : G.ChartStacking × BarStacking p.val q.val =>
      G.lowerLeftPos F rf B (p.val + 1) q.val cfg.1 cfg.2.pushL = x.val ∧
      G.lowerRightPos F rf B (p.val + 1) q.val cfg.1 cfg.2.pushL = y.val)
    (fun cfg => (G.lowerCostPlus hF_dep rf B (p.val + 1) q.val p.isLt
      (Nat.le_of_lt_succ q.isLt) cfg.1 cfg.2.pushL : WithTop ℝ))

/-- Semantic transition value corresponding to `pushR` on `lowerOptPlus`: minimum over all pairs
`(σ, s.pushR)` matching `(x, y)`. -/
noncomputable def lowerPushROpt [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) (p : Fin ((G.leftNeighbors B).length + 1))
    (q : Fin (G.rightNeighbors B).length)
    (x y : Fin (G.maxDegree + 1)) : WithTop ℝ :=
  finsetInfTop
    (Finset.univ.filter fun cfg : G.ChartStacking × BarStacking p.val q.val =>
      G.lowerLeftPos F rf B p.val (q.val + 1) cfg.1 cfg.2.pushR = x.val ∧
      G.lowerRightPos F rf B p.val (q.val + 1) cfg.1 cfg.2.pushR = y.val)
    (fun cfg => (G.lowerCostPlus hF_dep rf B p.val (q.val + 1) (Nat.le_of_lt_succ p.isLt)
      q.isLt cfg.1 cfg.2.pushR : WithTop ℝ))

/-- `lowerOptPlus` on `(p + 1, 0)` equals `lowerPushLOpt`. -/
theorem lowerOptPlus_succ_zero [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) (p : Fin (G.leftNeighbors B).length) (x y : Fin (G.maxDegree + 1)) :
    G.lowerOptPlus hF_dep rf B p.succ 0 x y = G.lowerPushLOpt hF_dep rf B p 0 x y := by
  unfold lowerOptPlus lowerPushLOpt
  apply le_antisymm
  · refine le_finsetInfTop fun cfg hcfg => ?_
    obtain ⟨hL, hR⟩ := (Finset.mem_filter.1 hcfg).2
    exact finsetInfTop_le (a := (cfg.1, cfg.2.pushL))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL, hR⟩)
  · refine le_finsetInfTop fun cfg hcfg => ?_
    obtain ⟨hL, hR⟩ := (Finset.mem_filter.1 hcfg).2
    obtain ⟨s', hs'⟩ := BarStacking.eq_pushL_of_right_zero cfg.2
    rw [hs'] at hL hR ⊢
    exact finsetInfTop_le (a := (cfg.1, s')) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL, hR⟩)

/-- `lowerOptPlus` on `(0, q + 1)` equals `lowerPushROpt`. -/
theorem lowerOptPlus_zero_succ [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) (q : Fin (G.rightNeighbors B).length) (x y : Fin (G.maxDegree + 1)) :
    G.lowerOptPlus hF_dep rf B 0 q.succ x y = G.lowerPushROpt hF_dep rf B 0 q x y := by
  unfold lowerOptPlus lowerPushROpt
  apply le_antisymm
  · refine le_finsetInfTop fun cfg hcfg => ?_
    obtain ⟨hL, hR⟩ := (Finset.mem_filter.1 hcfg).2
    exact finsetInfTop_le (a := (cfg.1, cfg.2.pushR))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL, hR⟩)
  · refine le_finsetInfTop fun cfg hcfg => ?_
    obtain ⟨hL, hR⟩ := (Finset.mem_filter.1 hcfg).2
    obtain ⟨s', hs'⟩ := BarStacking.eq_pushR_of_left_zero cfg.2
    rw [hs'] at hL hR ⊢
    exact finsetInfTop_le (a := (cfg.1, s')) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL, hR⟩)

/-- `lowerOptPlus` on `(p + 1, q + 1)` equals `min (lowerPushLOpt) (lowerPushROpt)`. -/
theorem lowerOptPlus_succ_succ [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) (p : Fin (G.leftNeighbors B).length) (q : Fin (G.rightNeighbors B).length)
    (x y : Fin (G.maxDegree + 1)) :
    G.lowerOptPlus hF_dep rf B p.succ q.succ x y =
      min (G.lowerPushLOpt hF_dep rf B p q.succ x y)
        (G.lowerPushROpt hF_dep rf B p.succ q x y) := by
  unfold lowerOptPlus lowerPushLOpt lowerPushROpt
  apply le_antisymm
  · refine le_min ?_ ?_
    · refine le_finsetInfTop fun cfg hcfg => ?_
      obtain ⟨hL, hR⟩ := (Finset.mem_filter.1 hcfg).2
      exact finsetInfTop_le (a := (cfg.1, cfg.2.pushL))
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL, hR⟩)
    · refine le_finsetInfTop fun cfg hcfg => ?_
      obtain ⟨hL, hR⟩ := (Finset.mem_filter.1 hcfg).2
      exact finsetInfTop_le (a := (cfg.1, cfg.2.pushR))
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL, hR⟩)
  · refine le_finsetInfTop fun cfg hcfg => ?_
    obtain ⟨hL, hR⟩ := (Finset.mem_filter.1 hcfg).2
    rcases BarStacking.eq_pushL_or_pushR_succ cfg.2 with ⟨s', hs'⟩ | ⟨s', hs'⟩
    · rw [hs'] at hL hR ⊢
      exact (min_le_left _ _).trans (finsetInfTop_le (a := (cfg.1, s'))
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL, hR⟩))
    · rw [hs'] at hL hR ⊢
      exact (min_le_right _ _).trans (finsetInfTop_le (a := (cfg.1, s'))
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL, hR⟩))

/-- Exact child-join recurrence for `lowerPushLOpt` (matching `stepJoinChildLeftTop`). -/
theorem lowerPushLOpt_child [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) (B : Fin n) (p : Fin (G.leftNeighbors B).length)
    (q : Fin ((G.rightNeighbors B).length + 1))
    (hpar : rf.parent (G.leftNeighbors B)[p.val] = some B)
    (x y : Fin (G.maxDegree + 1)) :
    let c := (G.leftNeighbors B)[p.val]
    have hcB := G.mem_leftNeighbors.1 (List.getElem_mem p.isLt)
    G.lowerPushLOpt hF_dep rf B p q x y =
      finsetInfTop Finset.univ fun χ : Fin (G.maxDegree + 1) =>
        (finsetInfTop Finset.univ fun x' : Fin (G.maxDegree + 1) =>
          G.lowerOptPlus hF_dep rf B p.castSucc q x' y +
            (G.seamAdlCost F (maxSubtree rf c) χ.val x'.val : WithTop ℝ)) +
        (finsetInfTop Finset.univ fun k' : Fin ((G.leftNeighbors c).length + 1) =>
          G.subtreeOptPlus hF_dep rf c k'.val x χ +
            (G.depEdgeLambda c B hcB.1 hcB.2 k'.val q.val : WithTop ℝ)) := by
  intro c hcB
  have hL_min : (G.leftChildVerts rf B (p.val + 1)).Nonempty := by
    rw [G.leftChildVerts_succ_of_child rf B p.isLt hpar]
    exact ⟨c, Finset.mem_union_left _ (rf.self_mem_subtreeVerts c)⟩
  have hmin_eq : (G.leftChildVerts rf B (p.val + 1)).min' hL_min = minSubtree rf c := by
    apply le_antisymm
    · refine Finset.min'_le _ (minSubtree rf c) ?_
      rw [G.leftChildVerts_succ_of_child rf B p.isLt hpar]
      exact Finset.mem_union_left _ (minSubtree_mem rf c)
    · refine Finset.le_min' _ _ _ fun z hz => ?_
      rw [G.leftChildVerts_succ_of_child rf B p.isLt hpar, Finset.mem_union] at hz
      rcases hz with hzc | hzp
      · exact minSubtree_le rf hzc
      · exact (G.leftChild_lt_prev hF_dep rf B (q := q.val) p.isLt hpar (minSubtree_mem rf c)
          (Finset.mem_union_left _ hzp)).le
  have hLP_eq : ∀ (σ : G.ChartStacking) (s : BarStacking p.val q.val),
      G.lowerLeftPos F rf B (p.val + 1) q.val σ s.pushL = G.leftAdlPos F σ (minSubtree rf c) := by
    intro σ s; rw [G.lowerLeftPos_eq, dite_eq_left hL_min, hmin_eq]
  have hRP_eq : ∀ (σ : G.ChartStacking) (s : BarStacking p.val q.val),
      G.lowerRightPos F rf B (p.val + 1) q.val σ s.pushL =
        G.lowerRightPos F rf B p.val q.val σ s := by
    intro σ s
    rw [G.lowerRightPos_eq, G.lowerRightPos_eq]
    split_ifs <;> simp [BarStacking.posR_pushL]
  have hpb_lt : ∀ σ : G.ChartStacking,
      G.parentBlockPosPlus hF_dep rf c B hpar (σ c) < (G.leftNeighbors c).length + 1 := by
    intro σ
    have hle := G.parentBlockPosPlus_le hF_dep rf c B hpar (σ c)
    rw [G.parentPosBoundPlus_of_gt hcB.1] at hle
    exact Nat.lt_succ_of_le hle
  apply le_antisymm
  · refine le_finsetInfTop fun χ _ => ?_
    rw [finsetInfTop_add_right]
    refine le_finsetInfTop fun x' _ => ?_
    rw [finsetInfTop_add_left]
    refine le_finsetInfTop fun k' _ => ?_
    rw [G.subtreeOptPlus_child hF_dep rf hpar]
    unfold lowerOptPlus
    rw [finsetInfTop_add_right, finsetInfTop_add_right, finsetInfTop_add_right]
    refine le_finsetInfTop fun cfg2 hcfg2 => ?_
    rw [finsetInfTop_add_left]
    refine le_finsetInfTop fun σ1 hσ1 => ?_
    obtain ⟨hL2, hR2⟩ := (Finset.mem_filter.1 hcfg2).2
    simp only [Fin.val_castSucc] at hL2 hR2
    obtain ⟨hpb1, hL1, hR1⟩ := (Finset.mem_filter.1 hσ1).2
    let σ : G.ChartStacking := fun u => if u ∈ rf.subtreeVerts c then σ1 u else cfg2.1 u
    have hσ_c : ∀ u ∈ rf.subtreeVerts c, σ u = σ1 u := fun u hu => by simp [σ, hu]
    have hσ_U : ∀ u ∈ G.leftChildVerts rf B p.val ∪ G.rightChildVerts rf B q.val,
        σ u = cfg2.1 u := fun u hu => by
      have hnot : u ∉ rf.subtreeVerts c :=
        Finset.disjoint_right.1 (G.disjoint_leftChild_prev hF_dep rf B p.isLt hpar) hu
      simp [σ, hnot]
    have hLP_σ : G.lowerLeftPos F rf B (p.val + 1) q.val σ cfg2.2.pushL = x.val := by
      rw [hLP_eq, G.leftAdlPos_eq_of_eq F (hσ_c _ (minSubtree_mem rf c)), hL1]
    have hRP_σ : G.lowerRightPos F rf B (p.val + 1) q.val σ cfg2.2.pushL = y.val := by
      rw [hRP_eq, G.lowerRightPos_eq_of_eq_on rf B p.val q.val cfg2.2
        (fun u hu => hσ_U u (Finset.mem_union_right _ hu)), hR2]
    have hcost_eq :
        G.lowerCostPlus hF_dep rf B (p.val + 1) q.val p.isLt (Nat.le_of_lt_succ q.isLt)
          σ cfg2.2.pushL =
        (G.lowerCostPlus hF_dep rf B p.val q.val (Nat.le_of_succ_le p.isLt)
          (Nat.le_of_lt_succ q.isLt) cfg2.1 cfg2.2 +
          G.seamAdlCost F (maxSubtree rf c) χ.val x'.val) +
        (G.subtreeCostPlus rf c σ1 + G.depEdgeLambda c B hcB.1 hcB.2 k'.val q.val) := by
      rw [G.lowerCostPlus_pushL_child hF_nadl hF_dep hF_reach rf B p.isLt
            (Nat.le_of_lt_succ q.isLt) hpar σ cfg2.2,
        G.lowerCostPlus_eq_of_eq_on hF_dep rf B p.val q.val _ _ cfg2.2 hσ_U,
        G.subtreeCostPlus_eq_of_eq_on rf c hσ_c, hσ_c c (rf.self_mem_subtreeVerts c), hpb1,
        G.lowerLeftPos_eq_of_eq_on rf B p.val q.val cfg2.2
          (fun u hu => hσ_U u (Finset.mem_union_left _ hu)), hL2,
        G.rightAdlPos_eq_of_eq F (hσ_c _ (maxSubtree_mem rf c)), hR1]
      ring
    unfold lowerPushLOpt
    refine (finsetInfTop_le (a := (σ, cfg2.2))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hLP_σ, hRP_σ⟩)).trans ?_
    simp only [Fin.val_castSucc, hcost_eq, WithTop.coe_add]
    exact le_rfl
  · unfold lowerPushLOpt
    refine le_finsetInfTop fun cfg hcfg => ?_
    obtain ⟨hL, hR⟩ := (Finset.mem_filter.1 hcfg).2
    let χ : Fin (G.maxDegree + 1) := ⟨G.rightAdlPos F cfg.1 (maxSubtree rf c),
      G.rightAdlPos_lt F cfg.1 (maxSubtree rf c)⟩
    let x' : Fin (G.maxDegree + 1) := ⟨G.lowerLeftPos F rf B p.val q.val cfg.1 cfg.2,
      G.lowerLeftPos_lt rf B p.val q.val (Nat.le_of_lt_succ q.isLt) cfg.1 cfg.2⟩
    let k' : Fin ((G.leftNeighbors c).length + 1) :=
      ⟨G.parentBlockPosPlus hF_dep rf c B hpar (cfg.1 c), hpb_lt cfg.1⟩
    refine (finsetInfTop_le (a := χ) (Finset.mem_univ χ)).trans ?_
    have h1 : G.lowerOptPlus hF_dep rf B p.castSucc q x' y ≤
        (G.lowerCostPlus hF_dep rf B p.val q.val (Nat.le_of_succ_le p.isLt)
          (Nat.le_of_lt_succ q.isLt) cfg.1 cfg.2 : WithTop ℝ) :=
      finsetInfTop_le (a := cfg)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, (hRP_eq cfg.1 cfg.2) ▸ hR⟩)
    have h2 : G.subtreeOptPlus hF_dep rf c k'.val x χ ≤
        (G.subtreeCostPlus rf c cfg.1 : WithTop ℝ) := by
      rw [G.subtreeOptPlus_child hF_dep rf hpar]
      exact finsetInfTop_le (a := cfg.1)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, (hLP_eq cfg.1 cfg.2) ▸ hL, rfl⟩)
    refine (add_le_add
      ((finsetInfTop_le (a := x') (Finset.mem_univ x')).trans (add_le_add h1 le_rfl))
      ((finsetInfTop_le (a := k') (Finset.mem_univ k')).trans (add_le_add h2 le_rfl))).trans ?_
    rw [G.lowerCostPlus_pushL_child hF_nadl hF_dep hF_reach rf B p.isLt
      (Nat.le_of_lt_succ q.isLt) hpar cfg.1 cfg.2]
    simp only [χ, x', k', ← WithTop.coe_add, WithTop.coe_le_coe]
    linarith

/-- Exact child-join recurrence for `lowerPushROpt` (matching `stepJoinChildRightTop`). -/
theorem lowerPushROpt_child [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) (B : Fin n) (p : Fin ((G.leftNeighbors B).length + 1))
    (q : Fin (G.rightNeighbors B).length)
    (hpar : rf.parent (G.rightNeighbors B)[q.val] = some B)
    (x y : Fin (G.maxDegree + 1)) :
    let d := (G.rightNeighbors B)[q.val]
    have hBd := G.mem_rightNeighbors.1 (List.getElem_mem q.isLt)
    have hwd_pos : 0 < (minSubtree rf d).val := by
      have := G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B d).2 hpar) hBd.1
        (minSubtree_mem rf d)
      have : B.val < (minSubtree rf d).val := this; omega
    G.lowerPushROpt hF_dep rf B p q x y =
      finsetInfTop Finset.univ fun χ : Fin (G.maxDegree + 1) =>
        (finsetInfTop Finset.univ fun y' : Fin (G.maxDegree + 1) =>
          G.lowerOptPlus hF_dep rf B p q.castSucc x y' +
            (G.seamAdlCost F ⟨(minSubtree rf d).val - 1, by omega⟩ y'.val χ.val : WithTop ℝ)) +
        (finsetInfTop Finset.univ fun k' : Fin ((G.rightNeighbors d).length + 1) =>
          G.subtreeOptPlus hF_dep rf d k'.val χ y +
            (G.depEdgeLambda B d hBd.1 hBd.2 p.val k'.val : WithTop ℝ)) := by
  intro d hBd hwd_pos
  have hR_max : (G.rightChildVerts rf B (q.val + 1)).Nonempty := by
    rw [G.rightChildVerts_succ_of_child rf B q.isLt hpar]
    exact ⟨d, Finset.mem_union_right _ (rf.self_mem_subtreeVerts d)⟩
  have hmax_eq : (G.rightChildVerts rf B (q.val + 1)).max' hR_max = maxSubtree rf d := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun z hz => ?_
      rw [G.rightChildVerts_succ_of_child rf B q.isLt hpar, Finset.mem_union] at hz
      rcases hz with hzq | hzd
      · exact (G.prev_lt_rightChild hF_dep rf B (p := p.val) q.isLt hpar
          (Finset.mem_union_right _ hzq) (maxSubtree_mem rf d)).le
      · exact le_maxSubtree rf hzd
    · refine Finset.le_max' _ (maxSubtree rf d) ?_
      rw [G.rightChildVerts_succ_of_child rf B q.isLt hpar]
      exact Finset.mem_union_right _ (maxSubtree_mem rf d)
  have hRP_eq : ∀ (σ : G.ChartStacking) (s : BarStacking p.val q.val),
      G.lowerRightPos F rf B p.val (q.val + 1) σ s.pushR = G.rightAdlPos F σ (maxSubtree rf d) := by
    intro σ s; rw [G.lowerRightPos_eq, dite_eq_left hR_max, hmax_eq]
  have hLP_eq : ∀ (σ : G.ChartStacking) (s : BarStacking p.val q.val),
      G.lowerLeftPos F rf B p.val (q.val + 1) σ s.pushR =
        G.lowerLeftPos F rf B p.val q.val σ s := by
    intro σ s
    rw [G.lowerLeftPos_eq, G.lowerLeftPos_eq]
    split_ifs <;> simp [BarStacking.posL_pushR]
  have hpb_lt : ∀ σ : G.ChartStacking,
      G.parentBlockPosPlus hF_dep rf d B hpar (σ d) < (G.rightNeighbors d).length + 1 := by
    intro σ
    have hle := G.parentBlockPosPlus_le hF_dep rf d B hpar (σ d)
    rw [G.parentPosBoundPlus_of_lt hBd.1] at hle
    exact Nat.lt_succ_of_le hle
  apply le_antisymm
  · refine le_finsetInfTop fun χ _ => ?_
    rw [finsetInfTop_add_right]
    refine le_finsetInfTop fun y' _ => ?_
    rw [finsetInfTop_add_left]
    refine le_finsetInfTop fun k' _ => ?_
    rw [G.subtreeOptPlus_child hF_dep rf hpar]
    unfold lowerOptPlus
    rw [finsetInfTop_add_right, finsetInfTop_add_right, finsetInfTop_add_right]
    refine le_finsetInfTop fun cfg2 hcfg2 => ?_
    rw [finsetInfTop_add_left]
    refine le_finsetInfTop fun σ1 hσ1 => ?_
    obtain ⟨hL2, hR2⟩ := (Finset.mem_filter.1 hcfg2).2
    simp only [Fin.val_castSucc] at hL2 hR2
    obtain ⟨hpb1, hL1, hR1⟩ := (Finset.mem_filter.1 hσ1).2
    let σ : G.ChartStacking := fun u => if u ∈ rf.subtreeVerts d then σ1 u else cfg2.1 u
    have hσ_d : ∀ u ∈ rf.subtreeVerts d, σ u = σ1 u := fun u hu => by simp [σ, hu]
    have hσ_U : ∀ u ∈ G.leftChildVerts rf B p.val ∪ G.rightChildVerts rf B q.val,
        σ u = cfg2.1 u := fun u hu => by
      have hnot : u ∉ rf.subtreeVerts d :=
        Finset.disjoint_left.1 (G.disjoint_prev_rightChild hF_dep rf B q.isLt hpar) hu
      simp [σ, hnot]
    have hRP_σ : G.lowerRightPos F rf B p.val (q.val + 1) σ cfg2.2.pushR = y.val := by
      rw [hRP_eq, G.rightAdlPos_eq_of_eq F (hσ_d _ (maxSubtree_mem rf d)), hR1]
    have hLP_σ : G.lowerLeftPos F rf B p.val (q.val + 1) σ cfg2.2.pushR = x.val := by
      rw [hLP_eq, G.lowerLeftPos_eq_of_eq_on rf B p.val q.val cfg2.2
        (fun u hu => hσ_U u (Finset.mem_union_left _ hu)), hL2]
    have hcost_eq :
        G.lowerCostPlus hF_dep rf B p.val (q.val + 1) (Nat.le_of_lt_succ p.isLt) q.isLt
          σ cfg2.2.pushR =
        (G.lowerCostPlus hF_dep rf B p.val q.val (Nat.le_of_lt_succ p.isLt)
          (Nat.le_of_succ_le q.isLt) cfg2.1 cfg2.2 +
          G.seamAdlCost F ⟨(minSubtree rf d).val - 1, by omega⟩ y'.val χ.val) +
        (G.subtreeCostPlus rf d σ1 + G.depEdgeLambda B d hBd.1 hBd.2 p.val k'.val) := by
      rw [G.lowerCostPlus_pushR_child hF_nadl hF_dep hF_reach rf B (Nat.le_of_lt_succ p.isLt)
            q.isLt hpar σ cfg2.2,
        G.lowerCostPlus_eq_of_eq_on hF_dep rf B p.val q.val _ _ cfg2.2 hσ_U,
        G.subtreeCostPlus_eq_of_eq_on rf d hσ_d, hσ_d d (rf.self_mem_subtreeVerts d), hpb1,
        G.lowerRightPos_eq_of_eq_on rf B p.val q.val cfg2.2
          (fun u hu => hσ_U u (Finset.mem_union_right _ hu)), hR2,
        G.leftAdlPos_eq_of_eq F (hσ_d _ (minSubtree_mem rf d)), hL1]
      ring
    unfold lowerPushROpt
    refine (finsetInfTop_le (a := (σ, cfg2.2))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hLP_σ, hRP_σ⟩)).trans ?_
    simp only [Fin.val_castSucc, hcost_eq, WithTop.coe_add]
    exact le_rfl
  · unfold lowerPushROpt
    refine le_finsetInfTop fun cfg hcfg => ?_
    obtain ⟨hL, hR⟩ := (Finset.mem_filter.1 hcfg).2
    let χ : Fin (G.maxDegree + 1) := ⟨G.leftAdlPos F cfg.1 (minSubtree rf d),
      G.leftAdlPos_lt F cfg.1 (minSubtree rf d)⟩
    let y' : Fin (G.maxDegree + 1) := ⟨G.lowerRightPos F rf B p.val q.val cfg.1 cfg.2,
      G.lowerRightPos_lt rf B p.val q.val (Nat.le_of_lt_succ p.isLt) cfg.1 cfg.2⟩
    let k' : Fin ((G.rightNeighbors d).length + 1) :=
      ⟨G.parentBlockPosPlus hF_dep rf d B hpar (cfg.1 d), hpb_lt cfg.1⟩
    refine (finsetInfTop_le (a := χ) (Finset.mem_univ χ)).trans ?_
    have h1 : G.lowerOptPlus hF_dep rf B p q.castSucc x y' ≤
        (G.lowerCostPlus hF_dep rf B p.val q.val (Nat.le_of_lt_succ p.isLt)
          (Nat.le_of_succ_le q.isLt) cfg.1 cfg.2 : WithTop ℝ) :=
      finsetInfTop_le (a := cfg)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hLP_eq cfg.1 cfg.2) ▸ hL, rfl⟩)
    have h2 : G.subtreeOptPlus hF_dep rf d k'.val χ y ≤
        (G.subtreeCostPlus rf d cfg.1 : WithTop ℝ) := by
      rw [G.subtreeOptPlus_child hF_dep rf hpar]
      exact finsetInfTop_le (a := cfg.1)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl, (hRP_eq cfg.1 cfg.2) ▸ hR⟩)
    refine (add_le_add
      ((finsetInfTop_le (a := y') (Finset.mem_univ y')).trans (add_le_add h1 le_rfl))
      ((finsetInfTop_le (a := k') (Finset.mem_univ k')).trans (add_le_add h2 le_rfl))).trans ?_
    rw [G.lowerCostPlus_pushR_child hF_nadl hF_dep hF_reach rf B (Nat.le_of_lt_succ p.isLt)
      q.isLt hpar cfg.1 cfg.2]
    simp only [χ, y', k', ← WithTop.coe_add, WithTop.coe_le_coe]
    linarith

/-- Exact opening-ADL recurrence for `lowerPushLOpt` when `p = 0` and `{B - 1, B}` is a non-`F`
ADL (matching `stepOpenAdlLeftTop`). -/
theorem lowerPushLOpt_openAdl [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F) (B : Fin n)
    (p : Fin (G.leftNeighbors B).length) (q : Fin ((G.rightNeighbors B).length + 1))
    (hp0 : p.val = 0) (hnfl : G.IsNonFAdlLeft F B)
    (x y : Fin (G.maxDegree + 1)) :
    G.lowerPushLOpt hF_dep rf B p q x y =
      if x.val = q.val then
        G.lowerOptPlus hF_dep rf B p.castSucc q ⟨0, Nat.succ_pos _⟩ y
      else ⊤ := by
  obtain ⟨hB_pos, hnf_pred⟩ := (G.isNonFAdlLeft_iff F B).1 hnfl
  let u : Fin n := ⟨B.val - 1, by omega⟩
  obtain ⟨hpred_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F u).1 hnf_pred
  have hBeq : (⟨u.val + 1, hpred_lt⟩ : Fin n) = B := Fin.ext (by simp [u]; omega)
  have hdep_u : G.dependentGraph.Adj u ⟨u.val + 1, hpred_lt⟩ := (G.adlGraph_adj_iff.1 hadl).1
  obtain ⟨hlen, hget0⟩ := G.getElem_leftNeighbors_zero_of_succ (G.dependentGraph_le hdep_u)
  have hget_p : (G.leftNeighbors B)[p.val] = u := by
    have h0 : (G.leftNeighbors B)[0]'(hp0 ▸ p.isLt) = u := by
      have : (G.leftNeighbors ⟨u.val + 1, hpred_lt⟩)[0]'hlen = u := hget0
      simpa [hBeq] using this
    simpa [hp0] using h0
  have hpar : rf.parent (G.leftNeighbors B)[p.val] ≠ some B := fun h => by
    rw [hget_p] at h
    have hF : F.Adj u B := (rf.adj_of_parent h).symm
    rw [← hBeq] at hF
    exact hnF hF
  have hind0 : G.indepBlockCostL B p q.val = 0 := by
    rw [G.indepBlockCostL_eq]
    have hnd : ¬ G.IsIndependentLink (G.leftNeighbors B)[p.val] B
        (G.mem_leftNeighbors.1 (List.getElem_mem p.isLt)).1
        (G.mem_leftNeighbors.1 (List.getElem_mem p.isLt)).2 := by
      have hdep : G.dependentGraph.Adj (G.leftNeighbors B)[p.val] B := by
        rw [hget_p, ← hBeq]; exact hdep_u
      exact (G.dependentGraph_adj_iff_not_indep
        (G.mem_leftNeighbors.1 (List.getElem_mem p.isLt)).1).1 hdep |>.2
    exact propIte_neg hnd _ _
  have hL0 : G.leftChildVerts rf B p.val = ∅ := by rw [hp0]; exact G.leftChildVerts_zero rf B
  have hL1 : G.leftChildVerts rf B (p.val + 1) = ∅ := by
    rw [G.leftChildVerts_succ_of_not_child rf B p.isLt hpar, hL0]
  have hlp0 : ∀ (σ : G.ChartStacking) (s : BarStacking p.val q.val),
      G.lowerLeftPos F rf B p.val q.val σ s = 0 := fun σ s => by
    rw [G.lowerLeftPos_eq, hL0, dite_eq_right Finset.not_nonempty_empty,
      dite_eq_right (fun h => by omega)]
  have hlp1 : ∀ (σ : G.ChartStacking) (s : BarStacking p.val q.val),
      G.lowerLeftPos F rf B (p.val + 1) q.val σ s.pushL = q.val := fun σ s => by
    rw [G.lowerLeftPos_eq, hL1, dite_eq_right Finset.not_nonempty_empty,
      dite_eq_left ⟨Nat.succ_pos _, hnfl⟩]
    have h0 : (⟨0, Nat.succ_pos p.val⟩ : Fin (p.val + 1)) = Fin.last p.val :=
      Fin.ext (by simp [hp0])
    rw [h0, BarStacking.posL_pushL_last]
  have hrp : ∀ (σ : G.ChartStacking) (s : BarStacking p.val q.val),
      G.lowerRightPos F rf B (p.val + 1) q.val σ s.pushL =
        G.lowerRightPos F rf B p.val q.val σ s := fun σ s => by
    rw [G.lowerRightPos_eq, G.lowerRightPos_eq]; split_ifs <;> simp [BarStacking.posR_pushL]
  unfold lowerPushLOpt lowerOptPlus
  by_cases hxq : x.val = q.val
  · rw [ite_eq_left hxq]
    refine finsetInfTop_congr ?_ fun cfg _ => ?_
    · ext cfg; simp [hlp0, hlp1, hrp, hxq]
    · simp only [Fin.val_castSucc]
      rw [G.lowerCostPlus_pushL_not_child hF_dep rf B p.isLt (Nat.le_of_lt_succ q.isLt) hpar,
        show (⟨p.val, p.isLt⟩ : Fin (G.leftNeighbors B).length) = p from Fin.eta p _,
        hind0, add_zero]
  · rw [ite_eq_right hxq]
    have hemp : (Finset.univ.filter fun cfg : G.ChartStacking × BarStacking p.val q.val =>
        G.lowerLeftPos F rf B (p.val + 1) q.val cfg.1 cfg.2.pushL = x.val ∧
        G.lowerRightPos F rf B (p.val + 1) q.val cfg.1 cfg.2.pushL = y.val) = ∅ := by
      ext cfg; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, hlp1]
      intro ⟨h, _⟩; exact hxq h.symm
    rw [hemp, finsetInfTop_empty]

/-- Exact opening-ADL recurrence for `lowerPushROpt` when `q = 0` and `{B, B + 1}` is a non-`F`
ADL (matching `stepOpenAdlRightTop`). -/
theorem lowerPushROpt_openAdl [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F) (B : Fin n)
    (p : Fin ((G.leftNeighbors B).length + 1)) (q : Fin (G.rightNeighbors B).length)
    (hq0 : q.val = 0) (hnf : G.IsNonFAdl F B)
    (x y : Fin (G.maxDegree + 1)) :
    G.lowerPushROpt hF_dep rf B p q x y =
      if y.val = p.val then
        G.lowerOptPlus hF_dep rf B p q.castSucc x ⟨0, Nat.succ_pos _⟩
      else ⊤ := by
  obtain ⟨hB_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F B).1 hnf
  have hadj : G.graph.Adj B ⟨B.val + 1, hB_lt⟩ := G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1
  obtain ⟨hlen, hget0⟩ := G.getElem_rightNeighbors_zero_of_succ hadj
  have hget_q : (G.rightNeighbors B)[q.val] = ⟨B.val + 1, hB_lt⟩ := by
    simpa [hq0] using hget0
  have hpar : rf.parent (G.rightNeighbors B)[q.val] ≠ some B := fun h => by
    rw [hget_q] at h
    exact hnF (rf.adj_of_parent h)
  have hind0 : G.indepBlockCostR B q p.val = 0 := by
    rw [G.indepBlockCostR_eq]
    have hnd : ¬ G.IsIndependentLink B (G.rightNeighbors B)[q.val]
        (G.mem_rightNeighbors.1 (List.getElem_mem q.isLt)).1
        (G.mem_rightNeighbors.1 (List.getElem_mem q.isLt)).2 := by
      have hdep : G.dependentGraph.Adj B (G.rightNeighbors B)[q.val] := by
        rw [hget_q]; exact (G.adlGraph_adj_iff.1 hadl).1
      exact (G.dependentGraph_adj_iff_not_indep
        (G.mem_rightNeighbors.1 (List.getElem_mem q.isLt)).1).1 hdep |>.2
    exact propIte_neg hnd _ _
  have hR0 : G.rightChildVerts rf B q.val = ∅ := by rw [hq0]; exact G.rightChildVerts_zero rf B
  have hR1 : G.rightChildVerts rf B (q.val + 1) = ∅ := by
    rw [G.rightChildVerts_succ_of_not_child rf B q.isLt hpar, hR0]
  have hrp0 : ∀ (σ : G.ChartStacking) (s : BarStacking p.val q.val),
      G.lowerRightPos F rf B p.val q.val σ s = 0 := fun σ s => by
    rw [G.lowerRightPos_eq, hR0, dite_eq_right Finset.not_nonempty_empty,
      dite_eq_right (fun h => by omega)]
  have hrp1 : ∀ (σ : G.ChartStacking) (s : BarStacking p.val q.val),
      G.lowerRightPos F rf B p.val (q.val + 1) σ s.pushR = p.val := fun σ s => by
    rw [G.lowerRightPos_eq, hR1, dite_eq_right Finset.not_nonempty_empty,
      dite_eq_left ⟨Nat.succ_pos _, hnf⟩]
    have h0 : (⟨0, Nat.succ_pos q.val⟩ : Fin (q.val + 1)) = Fin.last q.val :=
      Fin.ext (by simp [hq0])
    rw [h0, BarStacking.posR_pushR_last]
  have hlp : ∀ (σ : G.ChartStacking) (s : BarStacking p.val q.val),
      G.lowerLeftPos F rf B p.val (q.val + 1) σ s.pushR =
        G.lowerLeftPos F rf B p.val q.val σ s := fun σ s => by
    rw [G.lowerLeftPos_eq, G.lowerLeftPos_eq]; split_ifs <;> simp [BarStacking.posL_pushR]
  unfold lowerPushROpt lowerOptPlus
  by_cases hyp : y.val = p.val
  · rw [ite_eq_left hyp]
    refine finsetInfTop_congr ?_ fun cfg _ => ?_
    · ext cfg; simp [hrp0, hrp1, hlp, hyp]
    · simp only [Fin.val_castSucc]
      rw [G.lowerCostPlus_pushR_not_child hF_dep rf B (Nat.le_of_lt_succ p.isLt) q.isLt hpar,
        show (⟨q.val, q.isLt⟩ : Fin (G.rightNeighbors B).length) = q from Fin.eta q _,
        hind0, add_zero]
  · rw [ite_eq_right hyp]
    have hemp : (Finset.univ.filter fun cfg : G.ChartStacking × BarStacking p.val q.val =>
        G.lowerLeftPos F rf B p.val (q.val + 1) cfg.1 cfg.2.pushR = x.val ∧
        G.lowerRightPos F rf B p.val (q.val + 1) cfg.1 cfg.2.pushR = y.val) = ∅ := by
      ext cfg; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, hrp1]
      intro ⟨_, h⟩; exact hyp h.symm
    rw [hemp, finsetInfTop_empty]

/-- Exact independent-block recurrence for `lowerPushLOpt` (matching `stepIndepTop`). -/
theorem lowerPushLOpt_indep [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F) (B : Fin n)
    (p : Fin (G.leftNeighbors B).length) (q : Fin ((G.rightNeighbors B).length + 1))
    (hpar : rf.parent (G.leftNeighbors B)[p.val] ≠ some B)
    (hnot_open : ¬ (p.val = 0 ∧ G.IsNonFAdlLeft F B))
    (x y : Fin (G.maxDegree + 1)) :
    G.lowerPushLOpt hF_dep rf B p q x y =
      G.lowerOptPlus hF_dep rf B p.castSucc q x y + (G.indepBlockCostL B p q.val : WithTop ℝ) := by
  have hU_eq := G.leftChildVerts_succ_of_not_child rf B p.isLt hpar
  have hlp : ∀ (σ : G.ChartStacking) (s : BarStacking p.val q.val),
      G.lowerLeftPos F rf B (p.val + 1) q.val σ s.pushL =
        G.lowerLeftPos F rf B p.val q.val σ s := fun σ s => by
    rw [G.lowerLeftPos_eq, G.lowerLeftPos_eq, hU_eq]
    by_cases hne : (G.leftChildVerts rf B p.val).Nonempty
    · rw [dite_eq_left hne, dite_eq_left hne]
    · rw [dite_eq_right hne, dite_eq_right hne]
      by_cases h1 : 0 < p.val ∧ G.IsNonFAdlLeft F B
      · rw [dite_eq_left ⟨Nat.succ_pos _, h1.2⟩, dite_eq_left h1]
        have h0 : (⟨0, Nat.succ_pos p.val⟩ : Fin (p.val + 1)) = (⟨0, h1.1⟩ : Fin p.val).castSucc :=
          Fin.ext rfl
        rw [h0, BarStacking.posL_pushL_castSucc]
      · have h2 : ¬ (0 < p.val + 1 ∧ G.IsNonFAdlLeft F B) := by
          rintro ⟨_, hnfl⟩
          by_cases hp0 : p.val = 0
          · exact hnot_open ⟨hp0, hnfl⟩
          · exact h1 ⟨by omega, hnfl⟩
        rw [dite_eq_right h2, dite_eq_right h1]
  have hrp : ∀ (σ : G.ChartStacking) (s : BarStacking p.val q.val),
      G.lowerRightPos F rf B (p.val + 1) q.val σ s.pushL =
        G.lowerRightPos F rf B p.val q.val σ s := fun σ s => by
    rw [G.lowerRightPos_eq, G.lowerRightPos_eq]; split_ifs <;> simp [BarStacking.posR_pushL]
  unfold lowerPushLOpt lowerOptPlus
  rw [finsetInfTop_add_right]
  refine finsetInfTop_congr ?_ fun cfg _ => ?_
  · ext cfg; simp [hlp, hrp]
  · simp only [Fin.val_castSucc]
    rw [G.lowerCostPlus_pushL_not_child hF_dep rf B p.isLt (Nat.le_of_lt_succ q.isLt) hpar,
      show (⟨p.val, p.isLt⟩ : Fin (G.leftNeighbors B).length) = p from Fin.eta p _,
      WithTop.coe_add]

/-- Exact independent-block recurrence for `lowerPushROpt` (matching `stepIndepTop`). -/
theorem lowerPushROpt_indep [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F) (B : Fin n)
    (p : Fin ((G.leftNeighbors B).length + 1)) (q : Fin (G.rightNeighbors B).length)
    (hpar : rf.parent (G.rightNeighbors B)[q.val] ≠ some B)
    (hnot_open : ¬ (q.val = 0 ∧ G.IsNonFAdl F B))
    (x y : Fin (G.maxDegree + 1)) :
    G.lowerPushROpt hF_dep rf B p q x y =
      G.lowerOptPlus hF_dep rf B p q.castSucc x y + (G.indepBlockCostR B q p.val : WithTop ℝ) := by
  have hU_eq := G.rightChildVerts_succ_of_not_child rf B q.isLt hpar
  have hrp : ∀ (σ : G.ChartStacking) (s : BarStacking p.val q.val),
      G.lowerRightPos F rf B p.val (q.val + 1) σ s.pushR =
        G.lowerRightPos F rf B p.val q.val σ s := fun σ s => by
    rw [G.lowerRightPos_eq, G.lowerRightPos_eq, hU_eq]
    by_cases hne : (G.rightChildVerts rf B q.val).Nonempty
    · rw [dite_eq_left hne, dite_eq_left hne]
    · rw [dite_eq_right hne, dite_eq_right hne]
      by_cases h1 : 0 < q.val ∧ G.IsNonFAdl F B
      · rw [dite_eq_left ⟨Nat.succ_pos _, h1.2⟩, dite_eq_left h1]
        have h0 : (⟨0, Nat.succ_pos q.val⟩ : Fin (q.val + 1)) = (⟨0, h1.1⟩ : Fin q.val).castSucc :=
          Fin.ext rfl
        rw [h0, BarStacking.posR_pushR_castSucc]
      · have h2 : ¬ (0 < q.val + 1 ∧ G.IsNonFAdl F B) := by
          rintro ⟨_, hnf⟩
          by_cases hq0 : q.val = 0
          · exact hnot_open ⟨hq0, hnf⟩
          · exact h1 ⟨by omega, hnf⟩
        rw [dite_eq_right h2, dite_eq_right h1]
  have hlp : ∀ (σ : G.ChartStacking) (s : BarStacking p.val q.val),
      G.lowerLeftPos F rf B p.val (q.val + 1) σ s.pushR =
        G.lowerLeftPos F rf B p.val q.val σ s := fun σ s => by
    rw [G.lowerLeftPos_eq, G.lowerLeftPos_eq]; split_ifs <;> simp [BarStacking.posL_pushR]
  unfold lowerPushROpt lowerOptPlus
  rw [finsetInfTop_add_right]
  refine finsetInfTop_congr ?_ fun cfg _ => ?_
  · ext cfg; simp [hlp, hrp]
  · simp only [Fin.val_castSucc]
    rw [G.lowerCostPlus_pushR_not_child hF_dep rf B (Nat.le_of_lt_succ p.isLt) q.isLt hpar,
      show (⟨q.val, q.isLt⟩ : Fin (G.rightNeighbors B).length) = q from Fin.eta q _,
      WithTop.coe_add]

/-! ### 4. Root Identification `lowerOptPlus B a b 0 0 = subtreeOptPlus B 0 0 0` -/

/-- At a root bar `B`, `lowerCostPlus B a b σ (σ B) = subtreeCostPlus rf B σ`. -/
lemma lowerCostPlus_root_eq_subtreeCostPlus [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) {B : Fin n} (hroot : rf.parent B = none) (σ : G.ChartStacking) :
    G.lowerCostPlus hF_dep rf B (G.leftNeighbors B).length (G.rightNeighbors B).length
      le_rfl le_rfl σ (σ B) = G.subtreeCostPlus rf B σ := by
  let U := G.leftChildVerts rf B (G.leftNeighbors B).length ∪
    G.rightChildVerts rf B (G.rightNeighbors B).length
  have hsub_eq : rf.subtreeVerts B = insert B U := by
    ext x
    rw [rf.mem_subtreeVerts_iff_eq_or_child, Finset.mem_insert]
    refine or_congr_right ?_
    simp only [U, Finset.mem_union, G.mem_leftChildVerts, G.mem_rightChildVerts]
    constructor
    · rintro ⟨c, hc, hxc⟩
      have hpc : rf.parent c = some B := (rf.mem_children_iff B c).1 hc
      have hadj : G.graph.Adj B c := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpc))
      rcases lt_trichotomy c B with hlt | heq | hgt
      · refine Or.inl ⟨G.leftIdx c B hlt hadj.symm, ⟨Fin.isLt _, ?_⟩, ?_⟩
        · simpa [G.getElem_leftIdx] using hpc
        · simpa [G.getElem_leftIdx] using hxc
      · exact (G.graph.ne_of_adj hadj heq.symm).elim
      · refine Or.inr ⟨G.rightIdx B c hgt hadj, ⟨Fin.isLt _, ?_⟩, ?_⟩
        · simpa [G.getElem_rightIdx] using hpc
        · simpa [G.getElem_rightIdx] using hxc
    · rintro (⟨i, ⟨_, hpi⟩, hxi⟩ | ⟨j, ⟨_, hpj⟩, hxj⟩)
      · exact ⟨(G.leftNeighbors B)[i.val], (rf.mem_children_iff B _).2 hpi, hxi⟩
      · exact ⟨(G.rightNeighbors B)[j.val], (rf.mem_children_iff B _).2 hpj, hxj⟩
  have hB_not_U : B ∉ U := by
    intro hB
    simp only [U, Finset.mem_union, G.mem_leftChildVerts, G.mem_rightChildVerts] at hB
    rcases hB with ⟨i, ⟨_, hpi⟩, hBi⟩ | ⟨j, ⟨_, hpj⟩, hBj⟩
    · exact rf.self_not_mem_child_subtreeVerts ((rf.mem_children_iff B _).2 hpi) hBi
    · exact rf.self_not_mem_child_subtreeVerts ((rf.mem_children_iff B _).2 hpj) hBj
  have hno_left_child : G.leftChildVerts rf B (G.leftNeighbors B).length = ∅ := by
    ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
    rw [G.mem_leftChildVerts] at hx
    obtain ⟨i, ⟨_, hpi⟩, hxi⟩ := hx
    have hlt := G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpi)
      (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hxi
    have hle := rf.root_le_of_reachable hroot (reachable_of_mem_subtreeVerts rf
      (rf.subtreeVerts_subset_of_parent hpi hxi))
    exact not_le_of_gt hlt hle
  have hU_eq_R : U = G.rightChildVerts rf B (G.rightNeighbors B).length := by
    simp only [U, hno_left_child, Finset.empty_union]
  have hno_left_dep : ∀ i : Fin (G.leftNeighbors B).length,
      rf.parent (G.leftNeighbors B)[i.val] ≠ some B := fun i h => by
    have hlt := (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1
    have hle := rf.root_le_of_reachable hroot (rf.adj_of_parent h).reachable
    exact not_le_of_gt hlt hle
  have hno_left_dep_G : ∀ u : Fin n, u < B → ¬ G.dependentGraph.Adj u B := fun u hu hdep => by
    have hle := rf.root_le_of_reachable hroot (hF_reach u B hdep).symm
    exact not_le_of_gt hu hle
  have hedges_part : G.depEdgesIn (rf.subtreeVerts B) =
      G.depEdgesIn U ∪
      G.depDirectedEdges.filter (fun e => e.1 = B ∧ e.2 ∈ U) := by
    ext e
    simp only [G.mem_depEdgesIn, hsub_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨he, h1 | h1, h2 | h2⟩
      · have hlt := (G.mem_depDirectedEdges.1 he).1
        rw [h1, h2] at hlt
        exact (lt_irrefl B hlt).elim
      · exact Or.inr ⟨he, h1, h2⟩
      · exact (hno_left_dep_G e.1 (h2 ▸ (G.mem_depDirectedEdges.1 he).1)
          (h2 ▸ (G.mem_depDirectedEdges.1 he).2)).elim
      · exact Or.inl ⟨he, h1, h2⟩
    · rintro (⟨he, h1, h2⟩ | ⟨he, h1, h2⟩)
      · exact ⟨he, Or.inr h1, Or.inr h2⟩
      · exact ⟨he, Or.inl h1, Or.inr h2⟩
  have hdisj_e : Disjoint (G.depEdgesIn U)
      (G.depDirectedEdges.filter fun e => e.1 = B ∧ e.2 ∈ U) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact hB_not_U ((Finset.mem_filter.1 h2).2.1 ▸ (G.mem_depEdgesIn.1 h1).2.1)
  let childEdges := G.depDirectedEdges.filter fun e =>
    e.1 = B ∧ e.2 ∈ U ∧ rf.parent e.2 = some B
  let nonFEdges := G.depDirectedEdges.filter fun e =>
    e.1 = B ∧ e.2 ∈ U ∧ rf.parent e.2 ≠ some B
  have hsplit_B : G.depDirectedEdges.filter (fun e => e.1 = B ∧ e.2 ∈ U) =
      childEdges ∪ nonFEdges := by
    ext e; simp only [childEdges, nonFEdges, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj_B : Disjoint childEdges nonFEdges := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_filter.1 h2).2.2.2 (Finset.mem_filter.1 h1).2.2.2
  have hchild_eq_img : childEdges =
      ((Finset.univ : Finset (Fin (G.rightNeighbors B).length)).filter
        (fun j => rf.parent (G.rightNeighbors B)[j.val] = some B)).image
        (fun j => (B, (G.rightNeighbors B)[j.val])) := by
    ext ⟨u, v⟩
    simp only [childEdges, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hdep, hu, _, hpar_v⟩
      rw [hu] at hdep
      obtain ⟨hBv, hdep_adj⟩ := G.mem_depDirectedEdges.1 hdep
      have hadj : G.graph.Adj B v := G.dependentGraph_le hdep_adj
      refine ⟨G.rightIdx B v hBv hadj, ?_, hu.symm, G.getElem_rightIdx B v hBv hadj⟩
      simpa [G.getElem_rightIdx] using hpar_v
    · rintro ⟨j, hpar_j, hu, hv⟩
      rw [← hu, ← hv]
      have hBj := G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)
      have hF : F.Adj B (G.rightNeighbors B)[j.val] := rf.adj_of_parent hpar_j
      refine ⟨G.mem_depDirectedEdges.2 ⟨hBj.1, hF_dep hF⟩, rfl, ?_, hpar_j⟩
      rw [hU_eq_R]
      exact (G.mem_rightChildVerts rf B _).2 ⟨j, ⟨j.isLt, hpar_j⟩, rf.self_mem_subtreeVerts _⟩
  have hsum_child : ∑ e ∈ childEdges, G.edgeLengthOrZero σ e =
      ∑ j : Fin (G.rightNeighbors B).length,
        if hpar : rf.parent (G.rightNeighbors B)[j.val] = some B then
          have hBw := G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)
          G.depEdgeLambda B (G.rightNeighbors B)[j.val] hBw.1 hBw.2
            ((σ B).posR j).val
            (G.parentBlockPosPlus hF_dep rf (G.rightNeighbors B)[j.val] B hpar
              (σ (G.rightNeighbors B)[j.val]))
        else 0 := by
    rw [hchild_eq_img, Finset.sum_image, Finset.sum_filter]
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hpar : rf.parent (G.rightNeighbors B)[j.val] = some B
      · rw [ite_eq_left hpar, dite_eq_left hpar]
        have hBw := G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)
        rw [G.edgeLengthOrZero_eq_depEdgeLambda σ hBw.1 hBw.2,
          G.parentBlockPosPlus_of_lt hF_dep rf hpar hBw.1 hBw.2]
        have hidx : G.rightIdx B (G.rightNeighbors B)[j.val] hBw.1 hBw.2 = j :=
          (List.nodup_iff_injective_getElem.1 (G.nodup_rightNeighbors B))
            (G.getElem_rightIdx B _ hBw.1 hBw.2)
        rw [hidx]
      · rw [ite_eq_right hpar, dite_eq_right hpar]
    · intro j₁ _ j₂ _ heq
      have hget : (G.rightNeighbors B)[j₁.val] = (G.rightNeighbors B)[j₂.val] :=
        congrArg Prod.snd heq
      exact (List.nodup_iff_injective_getElem.1 (G.nodup_rightNeighbors B)) hget
  have hsum_nonF : ∑ e ∈ nonFEdges, G.edgeLengthOrZero σ e =
      (@dite _ (0 < (G.rightNeighbors B).length ∧ G.IsNonFAdl F B ∧
          ∃ hB : B.val + 1 < n,
            (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B (G.rightNeighbors B).length)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F B ((σ B).posR ⟨0, h.1⟩).val
          (G.leftAdlPos F σ ⟨B.val + 1, h.2.2.choose⟩))
        (fun _ => 0)) := by
    by_cases hcond : 0 < (G.rightNeighbors B).length ∧ G.IsNonFAdl F B ∧
        ∃ hB : B.val + 1 < n,
          (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B (G.rightNeighbors B).length
    · rw [dite_eq_left hcond]
      obtain ⟨hRpos, hnfB, hB, hmem⟩ := hcond
      obtain ⟨_, hadl, hnF⟩ := (G.isNonFAdl_iff F B).1 hnfB
      have hsing : nonFEdges = {(B, ⟨B.val + 1, hB⟩)} := by
        ext ⟨u, v⟩
        simp only [nonFEdges, Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hdep, hu, _, hnp⟩
          rw [hu] at hdep
          obtain ⟨hBv, hdep_adj⟩ := G.mem_depDirectedEdges.1 hdep
          have hBv' : B.val < v.val := hBv
          have hnF' : ¬ F.Adj B v := fun hF => by
            rcases rf.parent_of_adj hF with h1 | h2
            · exact hnp h1
            · rw [hroot] at h2; cases h2
          have hadl' := G.adl_of_dep_not_F hF_nadl hdep_adj hnF'
          rcases (G.adlGraph_adj_iff.1 hadl').2 with h1 | h2
          · exact ⟨hu, Fin.ext (by change B.val + 1 = v.val at h1; change v.val = B.val + 1; omega)⟩
          · change v.val + 1 = B.val at h2; omega
        · rintro ⟨hu, hv⟩
          rw [hu, hv]
          refine ⟨G.mem_depDirectedEdges.2 ⟨by change B.val < B.val + 1; omega,
            (G.adlGraph_adj_iff.1 hadl).1⟩, rfl, hU_eq_R.symm ▸ hmem,
            fun hp => hnF (rf.adj_of_parent hp)⟩
      rw [hsing, Finset.sum_singleton, ← G.seamAdlCost_eq_edgeLengthOrZero hB hadl hnF σ,
        G.rightAdlPos_eq_posR_zero hnfB hRpos σ]
    · rw [dite_eq_right hcond]
      have hemp : nonFEdges = ∅ := by
        ext ⟨u, v⟩
        simp only [nonFEdges, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hdep, hu, hvU, hnp⟩
        rw [hu] at hdep
        obtain ⟨hBv, hdep_adj⟩ := G.mem_depDirectedEdges.1 hdep
        have hBv' : B.val < v.val := hBv
        have hnF' : ¬ F.Adj B v := fun hF => by
          rcases rf.parent_of_adj hF with h1 | h2
          · exact hnp h1
          · rw [hroot] at h2; cases h2
        have hadl' := G.adl_of_dep_not_F hF_nadl hdep_adj hnF'
        rcases (G.adlGraph_adj_iff.1 hadl').2 with h1 | h2
        · have hB : B.val + 1 < n := by change B.val + 1 = v.val at h1; omega
          have hv_eq : v = ⟨B.val + 1, hB⟩ := Fin.ext (by
            change B.val + 1 = v.val at h1; change v.val = B.val + 1; omega)
          have hnfB : G.IsNonFAdl F B := (G.isNonFAdl_iff F B).2 ⟨hB, hv_eq ▸ hadl', hv_eq ▸ hnF'⟩
          have hRpos : 0 < (G.rightNeighbors B).length :=
            (G.getElem_rightNeighbors_zero_of_succ
              (hv_eq ▸ G.dependentGraph_le hdep_adj)).choose
          exact hcond ⟨hRpos, hnfB, hB, hv_eq ▸ (hU_eq_R ▸ hvU)⟩
        · change v.val + 1 = B.val at h2; omega
      rw [hemp, Finset.sum_empty]
  have hsum_L :
      (∑ i : Fin (G.leftNeighbors B).length,
        let w := (G.leftNeighbors B)[i.val]'i.isLt
        if hpar : rf.parent w = some B then
          have hmem : w ∈ G.leftNeighbors B := List.getElem_mem _
          have hwB := G.mem_leftNeighbors.1 hmem
          G.depEdgeLambda w B hwB.1 hwB.2
            (G.parentBlockPosPlus hF_dep rf w B hpar (σ w)) ((σ B).posL i).val
        else G.indepBlockCostL B i ((σ B).posL i).val) =
      ∑ i : Fin (G.leftNeighbors B).length, G.indepBlockCostL B i ((σ B).posL i).val :=
    Finset.sum_congr rfl fun i _ => by dsimp only; rw [dite_eq_right (hno_left_dep i)]
  have hsum_R :
      (∑ j : Fin (G.rightNeighbors B).length,
        let w := (G.rightNeighbors B)[j.val]'j.isLt
        if hpar : rf.parent w = some B then
          have hmem : w ∈ G.rightNeighbors B := List.getElem_mem _
          have hBw := G.mem_rightNeighbors.1 hmem
          G.depEdgeLambda B w hBw.1 hBw.2
            ((σ B).posR j).val (G.parentBlockPosPlus hF_dep rf w B hpar (σ w))
        else G.indepBlockCostR B j ((σ B).posR j).val) =
      (∑ j : Fin (G.rightNeighbors B).length,
        if hpar : rf.parent (G.rightNeighbors B)[j.val] = some B then
          have hBw := G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)
          G.depEdgeLambda B (G.rightNeighbors B)[j.val] hBw.1 hBw.2
            ((σ B).posR j).val
            (G.parentBlockPosPlus hF_dep rf (G.rightNeighbors B)[j.val] B hpar
              (σ (G.rightNeighbors B)[j.val]))
        else 0) +
      ∑ j : Fin (G.rightNeighbors B).length, G.indepBlockCostR B j ((σ B).posR j).val := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    by_cases hpar : rf.parent (G.rightNeighbors B)[j.val] = some B
    · rw [dite_eq_left hpar, dite_eq_left hpar]
      have hBw := G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)
      have hind0 : G.indepBlockCostR B j ((σ B).posR j).val = 0 := by
        rw [G.indepBlockCostR_eq]
        have hnd := ((G.dependentGraph_adj_iff_not_indep hBw.1).1
          (hF_dep (rf.adj_of_parent hpar))).2
        exact propIte_neg hnd _ _
      rw [hind0, add_zero]
    · rw [dite_eq_right hpar, dite_eq_right hpar, zero_add]
  have hL_adl0 :
      (@dite _ (0 < (G.leftNeighbors B).length ∧ G.IsNonFAdlLeft F B ∧
          ∃ h0 : 0 < B.val,
            (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B (G.leftNeighbors B).length)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F ⟨B.val - 1, by omega⟩
          (G.rightAdlPos F σ ⟨B.val - 1, by omega⟩) ((σ B).posL ⟨0, h.1⟩).val)
        (fun _ => 0)) = 0 := by
    refine dite_eq_right ?_
    rintro ⟨_, _, _, hmem⟩
    rw [hno_left_child] at hmem
    exact Finset.notMem_empty _ hmem
  rw [G.lowerCostPlus_eq, G.subtreeCostPlus_eq, hsub_eq, Finset.sum_insert hB_not_U,
    G.barIndepCost_eq, ← hsub_eq, hedges_part, Finset.sum_union hdisj_e, hsplit_B,
    Finset.sum_union hdisj_B, hsum_child, hsum_nonF, hsum_L, hsum_R, hL_adl0]
  ring

/-- At a root bar `B`, `lowerLeftPos` and `lowerRightPos` are both `0`. -/
lemma lowerPos_root_eq_zero [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) {B : Fin n} (hroot : rf.parent B = none)
    (σ : G.ChartStacking) (s : BarStacking (G.leftNeighbors B).length (G.rightNeighbors B).length) :
    G.lowerLeftPos F rf B (G.leftNeighbors B).length (G.rightNeighbors B).length σ s = 0 ∧
    G.lowerRightPos F rf B (G.leftNeighbors B).length (G.rightNeighbors B).length σ s = 0 := by
  have hmin_B : minSubtree rf B = B :=
    le_antisymm (minSubtree_le rf (rf.self_mem_subtreeVerts B))
      (rf.root_le_of_reachable hroot (reachable_of_mem_subtreeVerts rf (minSubtree_mem rf B)))
  have hno_left_child : G.leftChildVerts rf B (G.leftNeighbors B).length = ∅ := by
    ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
    rw [G.mem_leftChildVerts] at hx
    obtain ⟨i, ⟨_, hpi⟩, hxi⟩ := hx
    have hlt := G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpi)
      (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hxi
    have hle := rf.root_le_of_reachable hroot (reachable_of_mem_subtreeVerts rf
      (rf.subtreeVerts_subset_of_parent hpi hxi))
    exact not_le_of_gt hlt hle
  have hsub_eq :
      rf.subtreeVerts B = insert B (G.rightChildVerts rf B (G.rightNeighbors B).length) := by
    ext x
    rw [rf.mem_subtreeVerts_iff_eq_or_child, Finset.mem_insert, G.mem_rightChildVerts]
    refine or_congr_right ?_
    constructor
    · rintro ⟨c, hc, hxc⟩
      have hpc : rf.parent c = some B := (rf.mem_children_iff B c).1 hc
      have hadj : G.graph.Adj B c := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpc))
      have hBc : B < c := by
        have hle := rf.root_le_of_reachable hroot (rf.adj_of_parent hpc).reachable
        exact lt_of_le_of_ne hle (G.graph.ne_of_adj hadj)
      refine ⟨G.rightIdx B c hBc hadj, ⟨Fin.isLt _, ?_⟩, ?_⟩
      · simpa [G.getElem_rightIdx] using hpc
      · simpa [G.getElem_rightIdx] using hxc
    · rintro ⟨j, ⟨_, hpj⟩, hxj⟩
      exact ⟨(G.rightNeighbors B)[j.val], (rf.mem_children_iff B _).2 hpj, hxj⟩
  constructor
  · rw [G.lowerLeftPos_eq, hno_left_child, dite_eq_right Finset.not_nonempty_empty]
    refine dite_eq_right fun h => ?_
    exact (G.not_isNonFAdlLeft_minSubtree_root hF_reach rf hroot) (hmin_B.symm ▸ h.2)
  · rw [G.lowerRightPos_eq]
    by_cases hne : (G.rightChildVerts rf B (G.rightNeighbors B).length).Nonempty
    · rw [dite_eq_left hne]
      have hmax_eq : (G.rightChildVerts rf B (G.rightNeighbors B).length).max' hne =
          maxSubtree rf B := by
        apply le_antisymm
        · exact le_maxSubtree rf (by
            rw [hsub_eq]; exact Finset.mem_insert_of_mem (Finset.max'_mem _ hne))
        · have hmem := maxSubtree_mem rf B
          rw [hsub_eq, Finset.mem_insert] at hmem
          rcases hmem with hB_eq | hR_mem
          · obtain ⟨z, hz⟩ := hne
            have hBz : B < z := by
              rw [G.mem_rightChildVerts] at hz
              obtain ⟨j, ⟨_, hpj⟩, hzj⟩ := hz
              exact G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpj)
                (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 hzj
            have hz_le := le_maxSubtree rf (by rw [hsub_eq]; exact Finset.mem_insert_of_mem hz)
            rw [hB_eq] at hz_le
            exact (not_le_of_gt hBz hz_le).elim
          · exact Finset.le_max' _ _ hR_mem
      rw [hmax_eq]
      exact G.rightAdlPos_eq_zero_of_not (G.not_isNonFAdl_maxSubtree_root hF_reach rf hroot) σ
    · rw [dite_eq_right hne]
      have hR0 : G.rightChildVerts rf B (G.rightNeighbors B).length = ∅ :=
        Finset.not_nonempty_iff_eq_empty.1 hne
      have hmax_B : maxSubtree rf B = B := by
        have hmem := maxSubtree_mem rf B
        rw [hsub_eq, hR0] at hmem
        simpa using hmem
      refine dite_eq_right fun h => ?_
      exact (G.not_isNonFAdl_maxSubtree_root hF_reach rf hroot) (hmax_B.symm ▸ h.2)

/-- At a root bar `B`, the final lower table entry `D_↓(|L_B|, |R_B|, 0, 0)` equals
`subtreeOptPlus B 0 0 0`. -/
theorem lowerOptPlus_root_eq [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) {B : Fin n} (hroot : rf.parent B = none) :
    G.lowerOptPlus hF_dep rf B (Fin.last (G.leftNeighbors B).length)
        (Fin.last (G.rightNeighbors B).length)
        ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
      G.subtreeOptPlus hF_dep rf B 0 ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ := by
  rw [G.subtreeOptPlus_root_zero hF_dep hF_reach rf hroot]
  unfold lowerOptPlus
  have hflt : (Finset.univ.filter fun cfg : G.ChartStacking ×
        BarStacking (G.leftNeighbors B).length (G.rightNeighbors B).length =>
      G.lowerLeftPos F rf B (G.leftNeighbors B).length (G.rightNeighbors B).length
        cfg.1 cfg.2 = 0 ∧
      G.lowerRightPos F rf B (G.leftNeighbors B).length (G.rightNeighbors B).length
        cfg.1 cfg.2 = 0) = Finset.univ := by
    ext cfg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact G.lowerPos_root_eq_zero hF_dep hF_reach rf hroot cfg.1 cfg.2
  simp only [Fin.val_last]
  rw [hflt, finsetInfTop_coe Finset.univ_nonempty, WithTop.coe_eq_coe]
  apply le_antisymm
  · refine Finset.le_inf' Finset.univ_nonempty _ fun σ _ => ?_
    rw [← G.lowerCostPlus_root_eq_subtreeCostPlus hF_nadl hF_dep hF_reach rf hroot σ]
    exact Finset.inf'_le _ (Finset.mem_univ (σ, σ B))
  · refine Finset.le_inf' Finset.univ_nonempty _ fun cfg _ => ?_
    let σ' : G.ChartStacking := Function.update cfg.1 B cfg.2
    have hB_not_U : B ∉ G.leftChildVerts rf B (G.leftNeighbors B).length ∪
        G.rightChildVerts rf B (G.rightNeighbors B).length := by
      intro hB
      simp only [Finset.mem_union, G.mem_leftChildVerts, G.mem_rightChildVerts] at hB
      rcases hB with ⟨i, ⟨_, hpi⟩, hBi⟩ | ⟨j, ⟨_, hpj⟩, hBj⟩
      · exact rf.self_not_mem_child_subtreeVerts ((rf.mem_children_iff B _).2 hpi) hBi
      · exact rf.self_not_mem_child_subtreeVerts ((rf.mem_children_iff B _).2 hpj) hBj
    have hσ'_eq : ∀ u ∈ G.leftChildVerts rf B (G.leftNeighbors B).length ∪
        G.rightChildVerts rf B (G.rightNeighbors B).length, σ' u = cfg.1 u := fun u hu => by
      have hne : u ≠ B := fun h => hB_not_U (h ▸ hu)
      simp [σ', hne]
    have hcost : G.subtreeCostPlus rf B σ' =
        G.lowerCostPlus hF_dep rf B (G.leftNeighbors B).length (G.rightNeighbors B).length
          le_rfl le_rfl cfg.1 cfg.2 := by
      rw [← G.lowerCostPlus_root_eq_subtreeCostPlus hF_nadl hF_dep hF_reach rf hroot σ']
      have hσ'B : σ' B = cfg.2 := by simp [σ']
      rw [hσ'B]
      exact G.lowerCostPlus_eq_of_eq_on hF_dep rf B _ _ le_rfl le_rfl cfg.2 hσ'_eq
    rw [← hcost]
    exact Finset.inf'_le _ (Finset.mem_univ σ')

end LinkedBarChart

end Papers.arxiv_2511_16812
