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
# Upper-Left Subproblem Cost and Step Identities (`ForestPlusUpperLCost`)

Defines the exact semantic upper-left subproblem cost `upperLeftCostPlus` and boundary ADL
positions `upperLeftLeftPos`/`upperLeftRightPos` when bar `B` has parent `B < P`, together with
structural lemmas for `upperLeftVerts` and exact `consR`/`consL` step cost identities.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2511_16812

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-! ### 1. Structural Lemmas for `upperLeftVerts` -/

/-- Step identity for `upperLeftVerts` when `l_i` IS an `F`-child of `B`. -/
lemma upperLeftVerts_pred_of_child [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) {i : ℕ} (hi : i < (G.leftNeighbors B).length)
    (hpar : rf.parent (G.leftNeighbors B)[i] = some B) :
    G.upperLeftVerts rf B i =
      G.upperLeftVerts rf B (i + 1) ∪ rf.subtreeVerts (G.leftNeighbors B)[i] := by
  ext x
  simp only [Finset.mem_union, G.mem_upperLeftVerts]
  constructor
  · rintro ⟨t, ⟨hit, hpt⟩, hxt⟩
    by_cases heq : t.val = i
    · exact Or.inr (by simpa [heq] using hxt)
    · exact Or.inl ⟨t, ⟨by omega, hpt⟩, hxt⟩
  · rintro (⟨t, ⟨hit, hpt⟩, hxt⟩ | hx)
    · exact ⟨t, ⟨by omega, hpt⟩, hxt⟩
    · exact ⟨⟨i, hi⟩, ⟨le_rfl, hpar⟩, hx⟩

/-- Step identity for `upperLeftVerts` when `l_i` is NOT an `F`-child of `B`. -/
lemma upperLeftVerts_pred_of_not_child [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) {i : ℕ} (hi : i < (G.leftNeighbors B).length)
    (hpar : rf.parent (G.leftNeighbors B)[i] ≠ some B) :
    G.upperLeftVerts rf B i = G.upperLeftVerts rf B (i + 1) := by
  ext x
  simp only [G.mem_upperLeftVerts]
  constructor
  · rintro ⟨t, ⟨hit, hpt⟩, hxt⟩
    have hne : t.val ≠ i := fun h => hpar (by simpa [h] using hpt)
    exact ⟨t, ⟨by omega, hpt⟩, hxt⟩
  · rintro ⟨t, ⟨hit, hpt⟩, hxt⟩
    exact ⟨t, ⟨by omega, hpt⟩, hxt⟩

/-- Every vertex in `upperLeftVerts rf B (i + 1)` is strictly less than every vertex in
`rf.subtreeVerts (leftNeighbors B)[i]` (since `leftNeighbors B` is strictly decreasing). -/
lemma upperLeft_lt_leftChild [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {i : ℕ} (hi : i < (G.leftNeighbors B).length)
    (hpar : rf.parent (G.leftNeighbors B)[i] = some B)
    {x y : Fin n} (hx : x ∈ G.upperLeftVerts rf B (i + 1))
    (hy : y ∈ rf.subtreeVerts (G.leftNeighbors B)[i]) : x < y := by
  rw [G.mem_upperLeftVerts] at hx
  obtain ⟨t, ⟨hit, hpt⟩, hxt⟩ := hx
  have hdec : (G.leftNeighbors B)[t.val] < (G.leftNeighbors B)[i] :=
    (List.pairwise_iff_getElem.1 (G.pairwise_gt_leftNeighbors B)) i t.val hi t.isLt (by omega)
  exact G.disjoint_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
    ((rf.mem_children_iff B _).2 hpar) hdec hxt hy

/-- `upperLeftVerts rf B (i + 1)` is disjoint from `rf.subtreeVerts (leftNeighbors B)[i]`. -/
lemma disjoint_upperLeft_leftChild [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {i : ℕ} (hi : i < (G.leftNeighbors B).length)
    (hpar : rf.parent (G.leftNeighbors B)[i] = some B) :
    Disjoint (G.upperLeftVerts rf B (i + 1)) (rf.subtreeVerts (G.leftNeighbors B)[i]) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact lt_irrefl x (G.upperLeft_lt_leftChild hF_dep rf B hi hpar hx hy)

/-- If `IsNonFAdlLeft F B` and `upperLeftVerts rf B 1` is nonempty, then its maximum vertex
is `B - 1`. -/
lemma max_upperLeftVerts_one_eq_pred [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) (B : Fin n) (hnf : G.IsNonFAdlLeft F B)
    (hne : (G.upperLeftVerts rf B 1).Nonempty) :
    (G.upperLeftVerts rf B 1).max' hne =
      ⟨B.val - 1, by have := ((G.isNonFAdlLeft_iff F B).1 hnf).1; have := B.isLt; omega⟩ := by
  obtain ⟨h0, hnf_pred⟩ := (G.isNonFAdlLeft_iff F B).1 hnf
  let w : Fin n := ⟨B.val - 1, by have := B.isLt; omega⟩
  obtain ⟨hw_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F w).1 hnf_pred
  have hBeq : (⟨w.val + 1, hw_lt⟩ : Fin n) = B := Fin.ext (by dsimp [w]; omega)
  have hmax_lt_B : (G.upperLeftVerts rf B 1).max' hne < B := by
    have hm := Finset.max'_mem _ hne
    rw [G.mem_upperLeftVerts] at hm
    obtain ⟨t, ⟨_, hpt⟩, hmt⟩ := hm
    exact G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
      (G.mem_leftNeighbors.1 (List.getElem_mem t.isLt)).1 hmt
  have hmax_le_w : (G.upperLeftVerts rf B 1).max' hne ≤ w := by
    change ((G.upperLeftVerts rf B 1).max' hne).val ≤ B.val - 1
    have : ((G.upperLeftVerts rf B 1).max' hne).val < B.val := hmax_lt_B
    omega
  have hmax_sub : (G.upperLeftVerts rf B 1).max' hne ∈ rf.subtreeVerts B := by
    have hm := Finset.max'_mem _ hne
    rw [G.mem_upperLeftVerts] at hm
    obtain ⟨t, ⟨_, hpt⟩, hmt⟩ := hm
    exact rf.subtreeVerts_subset_of_parent hpt hmt
  have hdep_wB : G.dependentGraph.Adj w B := by
    rw [← hBeq]; exact (G.adlGraph_adj_iff.1 hadl).1
  have hw_sub : w ∈ rf.subtreeVerts B :=
    G.subtreeVerts_convex hF_dep rf hmax_sub (rf.self_mem_subtreeVerts B)
      (hF_reach B w hdep_wB.symm) hmax_le_w (by change B.val - 1 ≤ B.val; omega)
  have hw_mem : w ∈ G.upperLeftVerts rf B 1 := by
    rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hw_sub with heq | ⟨c, hc, hwc⟩
    · have : B.val - 1 = B.val := congrArg Fin.val heq; omega
    · have hpc : rf.parent c = some B := (rf.mem_children_iff B c).1 hc
      have hadj : G.graph.Adj c B := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpc).symm)
      have hcB : c < B := by
        rcases lt_trichotomy c B with h1 | h1 | h1
        · exact h1
        · exact (G.graph.ne_of_adj hadj h1).elim
        · have hBw := G.child_subtreeVerts_gt hF_dep rf hc h1 hwc
          have : B.val < B.val - 1 := hBw; omega
      let t := G.leftIdx c B hcB hadj
      have ht_pos : 1 ≤ t.val := by
        by_contra ht0
        have hteq : t.val = 0 := by omega
        obtain ⟨hlen, hget0⟩ := G.getElem_leftNeighbors_zero_of_succ
          (G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1)
        have hc_eq : c = w := by
          have := G.getElem_leftIdx c B hcB hadj
          have h0' : (G.leftNeighbors B)[t.val] =
              (G.leftNeighbors B)[0]'(by rw [← hBeq]; exact hlen) := by
            simp only [hteq]
          have hget0' : (G.leftNeighbors B)[0]'(by rw [← hBeq]; exact hlen) = w := by
            simpa [hBeq] using hget0
          rw [h0', hget0'] at this
          exact this.symm
        have hF_wB : F.Adj w B := by rw [← hc_eq]; exact (rf.adj_of_parent hpc).symm
        rw [← hBeq] at hF_wB
        exact hnF hF_wB
      refine (G.mem_upperLeftVerts rf B 1).2 ⟨t, ⟨ht_pos, ?_⟩, ?_⟩
      · simpa [t, G.getElem_leftIdx] using hpc
      · simpa [t, G.getElem_leftIdx] using hwc
  exact le_antisymm hmax_le_w (Finset.le_max' _ w hw_mem)

/-! ### 2. Upper-Left Subproblem Cost and Boundary Positions -/

/-- Exact vertical-link cost of the upper-left subproblem `(rL, rR)` for a bar `B` with parent on
the right (`B < P`, index `qStar`), covering `l_{a - rL}, ..., l_{a - 1}` and
`r_{b - rR}, ..., r_{b - 1}`. -/
noncomputable def upperLeftCostPlus [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) (rL rR : ℕ)
    (hrL : rL ≤ (G.leftNeighbors B).length) (hrR : rR ≤ (G.rightNeighbors B).length)
    (σ : G.ChartStacking) (s : BarStacking rL rR) : ℝ :=
  let iStart := (G.leftNeighbors B).length - rL
  let jStart := (G.rightNeighbors B).length - rR
  (∑ u ∈ G.upperLeftVerts rf B iStart, G.barIndepCost u (σ u)) +
  (∑ e ∈ G.depEdgesIn (G.upperLeftVerts rf B iStart), G.edgeLengthOrZero σ e) +
  (∑ t : Fin rL,
    let i := iStart + t.val
    let w := (G.leftNeighbors B)[i]'(by omega)
    if hpar : rf.parent w = some B then
      have hwB := G.mem_leftNeighbors.1
        (List.getElem_mem (by omega : i < (G.leftNeighbors B).length))
      G.depEdgeLambda w B hwB.1 hwB.2
        (G.parentBlockPosPlus hF_dep rf w B hpar (σ w)) (jStart + (s.posL t).val)
    else
      G.indepBlockCostL B ⟨i, by omega⟩ (jStart + (s.posL t).val)) +
  (∑ u : Fin rR,
    G.indepBlockCostR B ⟨jStart + u.val, by omega⟩ (iStart + (s.posR u).val)) +
  (@dite _ (iStart = 0 ∧ 0 < rL ∧ G.IsNonFAdlLeft F B ∧ (G.upperLeftVerts rf B 1).Nonempty)
    (Classical.propDecidable _)
    (fun h =>
      G.seamAdlCost F ((G.upperLeftVerts rf B 1).max' h.2.2.2)
        (G.rightAdlPos F σ ((G.upperLeftVerts rf B 1).max' h.2.2.2))
        (jStart + (s.posL ⟨0, h.2.1⟩).val))
    (fun _ => 0))

/-- Left boundary ADL position of the upper-left subproblem `(rL, rR)`. -/
noncomputable def upperLeftLeftPos [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n))
    (rf : RootedForest F) (B : Fin n) (rL rR : ℕ) (σ : G.ChartStacking)
    (s : BarStacking rL rR) : ℕ :=
  let iStart := (G.leftNeighbors B).length - rL
  let jStart := (G.rightNeighbors B).length - rR
  if hne : (G.upperLeftVerts rf B iStart).Nonempty then
    G.leftAdlPos F σ ((G.upperLeftVerts rf B iStart).min' hne)
  else
    @dite _ (iStart = 0 ∧ 0 < rL ∧ G.IsNonFAdlLeft F B) (Classical.propDecidable _)
      (fun h => jStart + (s.posL ⟨0, h.2.1⟩).val)
      (fun _ => 0)

/-- Right boundary ADL position of the upper-left subproblem `(rL, rR)`. -/
noncomputable def upperLeftRightPos [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n))
    (rf : RootedForest F) (B : Fin n) (rL : ℕ) (σ : G.ChartStacking) : ℕ :=
  let iStart := (G.leftNeighbors B).length - rL
  @dite _ (iStart = 0 ∧ G.IsNonFAdlLeft F B) (Classical.propDecidable _)
    (fun _ => 0)
    (fun _ =>
      if hne : (G.upperLeftVerts rf B iStart).Nonempty then
        G.rightAdlPos F σ ((G.upperLeftVerts rf B iStart).max' hne)
      else 0)

/-- Unfolding equation for `upperLeftCostPlus`. -/
lemma upperLeftCostPlus_eq [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) (rL rR : ℕ)
    (hrL : rL ≤ (G.leftNeighbors B).length) (hrR : rR ≤ (G.rightNeighbors B).length)
    (σ : G.ChartStacking) (s : BarStacking rL rR) :
    G.upperLeftCostPlus hF_dep rf B rL rR hrL hrR σ s =
      let iStart := (G.leftNeighbors B).length - rL
      let jStart := (G.rightNeighbors B).length - rR
      (∑ u ∈ G.upperLeftVerts rf B iStart, G.barIndepCost u (σ u)) +
      (∑ e ∈ G.depEdgesIn (G.upperLeftVerts rf B iStart), G.edgeLengthOrZero σ e) +
      (∑ t : Fin rL,
        let i := iStart + t.val
        let w := (G.leftNeighbors B)[i]'(by omega)
        if hpar : rf.parent w = some B then
          have hwB := G.mem_leftNeighbors.1
            (List.getElem_mem (by omega : i < (G.leftNeighbors B).length))
          G.depEdgeLambda w B hwB.1 hwB.2
            (G.parentBlockPosPlus hF_dep rf w B hpar (σ w)) (jStart + (s.posL t).val)
        else
          G.indepBlockCostL B ⟨i, by omega⟩ (jStart + (s.posL t).val)) +
      (∑ u : Fin rR,
        G.indepBlockCostR B ⟨jStart + u.val, by omega⟩ (iStart + (s.posR u).val)) +
      (@dite _ (iStart = 0 ∧ 0 < rL ∧ G.IsNonFAdlLeft F B ∧
          (G.upperLeftVerts rf B 1).Nonempty)
        (Classical.propDecidable _)
        (fun h =>
          G.seamAdlCost F ((G.upperLeftVerts rf B 1).max' h.2.2.2)
            (G.rightAdlPos F σ ((G.upperLeftVerts rf B 1).max' h.2.2.2))
            (jStart + (s.posL ⟨0, h.2.1⟩).val))
        (fun _ => 0)) := by
  unfold upperLeftCostPlus; rfl

/-- Unfolding equation for `upperLeftLeftPos`. -/
lemma upperLeftLeftPos_eq [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n))
    (rf : RootedForest F) (B : Fin n) (rL rR : ℕ) (σ : G.ChartStacking)
    (s : BarStacking rL rR) :
    G.upperLeftLeftPos F rf B rL rR σ s =
      let iStart := (G.leftNeighbors B).length - rL
      let jStart := (G.rightNeighbors B).length - rR
      if hne : (G.upperLeftVerts rf B iStart).Nonempty then
        G.leftAdlPos F σ ((G.upperLeftVerts rf B iStart).min' hne)
      else
        @dite _ (iStart = 0 ∧ 0 < rL ∧ G.IsNonFAdlLeft F B) (Classical.propDecidable _)
          (fun h => jStart + (s.posL ⟨0, h.2.1⟩).val)
          (fun _ => 0) := by
  unfold upperLeftLeftPos; rfl

/-- Unfolding equation for `upperLeftRightPos`. -/
lemma upperLeftRightPos_eq [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n))
    (rf : RootedForest F) (B : Fin n) (rL : ℕ) (σ : G.ChartStacking) :
    G.upperLeftRightPos F rf B rL σ =
      let iStart := (G.leftNeighbors B).length - rL
      @dite _ (iStart = 0 ∧ G.IsNonFAdlLeft F B) (Classical.propDecidable _)
        (fun _ => 0)
        (fun _ =>
          if hne : (G.upperLeftVerts rf B iStart).Nonempty then
            G.rightAdlPos F σ ((G.upperLeftVerts rf B iStart).max' hne)
          else 0) := by
  unfold upperLeftRightPos; rfl

/-- `upperLeftLeftPos` is always strictly less than `G.maxDegree + 1`. -/
lemma upperLeftLeftPos_lt [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) (rL rR : ℕ)
    (hrR : rR ≤ (G.rightNeighbors B).length)
    (σ : G.ChartStacking) (s : BarStacking rL rR) :
    G.upperLeftLeftPos F rf B rL rR σ s < G.maxDegree + 1 := by
  unfold upperLeftLeftPos; dsimp only
  split_ifs with hne h
  · exact G.leftAdlPos_lt F σ _
  · have hlt := (s.posL ⟨0, h.2.1⟩).isLt
    have hdeg := G.length_left_add_right B
    have hmax := G.degree_le_maxDegree B
    omega
  · omega

/-- `upperLeftRightPos` is always strictly less than `G.maxDegree + 1`. -/
lemma upperLeftRightPos_lt [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) (rL : ℕ) (σ : G.ChartStacking) :
    G.upperLeftRightPos F rf B rL σ < G.maxDegree + 1 := by
  unfold upperLeftRightPos; dsimp only
  split_ifs with h1 h2
  · omega
  · exact G.rightAdlPos_lt F σ _
  · omega

/-- `upperLeftCostPlus` depends on `σ` only through `upperLeftVerts rf B (a - rL)`. -/
lemma upperLeftCostPlus_eq_of_eq_on [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) (rL rR : ℕ)
    (hrL : rL ≤ (G.leftNeighbors B).length) (hrR : rR ≤ (G.rightNeighbors B).length)
    {σ₁ σ₂ : G.ChartStacking} (s : BarStacking rL rR)
    (heq : ∀ u ∈ G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL), σ₁ u = σ₂ u) :
    G.upperLeftCostPlus hF_dep rf B rL rR hrL hrR σ₁ s =
      G.upperLeftCostPlus hF_dep rf B rL rR hrL hrR σ₂ s := by
  unfold upperLeftCostPlus; dsimp only
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · exact Finset.sum_congr rfl fun u hu => by rw [heq u hu]
        · refine Finset.sum_congr rfl fun e he => ?_
          have hmem := G.mem_depEdgesIn.1 he
          have hm := G.mem_depDirectedEdges.1 hmem.1
          rw [G.edgeLengthOrZero_eq_depEdgeLambda σ₁ hm.1 (G.dependentGraph_le hm.2),
            G.edgeLengthOrZero_eq_depEdgeLambda σ₂ hm.1 (G.dependentGraph_le hm.2),
            heq e.1 hmem.2.1, heq e.2 hmem.2.2]
      · refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs with hpar
        · have hw_mem :
              (G.leftNeighbors B)[(G.leftNeighbors B).length - rL + t.val]'(by omega) ∈
              G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL) :=
            (G.mem_upperLeftVerts rf B _).2
              ⟨⟨(G.leftNeighbors B).length - rL + t.val, by omega⟩,
                ⟨by dsimp; omega, hpar⟩, rf.self_mem_subtreeVerts _⟩
          rw [heq _ hw_mem]
        · rfl
  · split_ifs with h
    · have hmax_mem : (G.upperLeftVerts rf B 1).max' h.2.2.2 ∈
          G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL) := by
        have hm := Finset.max'_mem _ h.2.2.2
        rw [G.mem_upperLeftVerts] at hm ⊢
        obtain ⟨t, ⟨ht1, hpt⟩, hmt⟩ := hm
        exact ⟨t, ⟨by omega, hpt⟩, hmt⟩
      rw [G.rightAdlPos_eq_of_eq F (heq _ hmax_mem)]
    · rfl

/-- `upperLeftLeftPos` depends on `σ` only through `upperLeftVerts rf B (a - rL)`. -/
lemma upperLeftLeftPos_eq_of_eq_on [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) (rL rR : ℕ)
    {σ₁ σ₂ : G.ChartStacking} (s : BarStacking rL rR)
    (heq : ∀ u ∈ G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL), σ₁ u = σ₂ u) :
    G.upperLeftLeftPos F rf B rL rR σ₁ s = G.upperLeftLeftPos F rf B rL rR σ₂ s := by
  unfold upperLeftLeftPos; dsimp only
  split_ifs with hne
  · exact G.leftAdlPos_eq_of_eq F (heq _ (Finset.min'_mem _ hne))
  · rfl
  · rfl

/-- `upperLeftRightPos` depends on `σ` only through `upperLeftVerts rf B (a - rL)`. -/
lemma upperLeftRightPos_eq_of_eq_on [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) (rL : ℕ) {σ₁ σ₂ : G.ChartStacking}
    (heq : ∀ u ∈ G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL), σ₁ u = σ₂ u) :
    G.upperLeftRightPos F rf B rL σ₁ = G.upperLeftRightPos F rf B rL σ₂ := by
  unfold upperLeftRightPos; dsimp only
  split_ifs with h1 hne
  · rfl
  · exact G.rightAdlPos_eq_of_eq F (heq _ (Finset.max'_mem _ hne))
  · rfl

/-! ### 3. Exact `consR` and `consL` Step Cost Identities -/

/-- Exact `consR` cost step on `upperLeftCostPlus`: prepending `r_{b - (rR + 1)}` (independent for
`B < P`) simply adds `indepBlockCostR B (b - (rR + 1)) (a - rL)`. -/
lemma upperLeftCostPlus_consR [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {rL rR : ℕ}
    (hrL : rL ≤ (G.leftNeighbors B).length) (hrR1 : rR + 1 ≤ (G.rightNeighbors B).length)
    (σ : G.ChartStacking) (s : BarStacking rL rR) :
    G.upperLeftCostPlus hF_dep rf B rL (rR + 1) hrL hrR1 σ s.consR =
      G.upperLeftCostPlus hF_dep rf B rL rR hrL (Nat.le_of_succ_le hrR1) σ s +
      G.indepBlockCostR B ⟨(G.rightNeighbors B).length - (rR + 1), by omega⟩
        ((G.leftNeighbors B).length - rL) := by
  unfold upperLeftCostPlus; dsimp only
  rw [Fin.sum_univ_succ]
  have hR_head : G.indepBlockCostR B
      ⟨(G.rightNeighbors B).length - (rR + 1) + (0 : Fin (rR + 1)).val, by omega⟩
      ((G.leftNeighbors B).length - rL + (s.consR.posR 0).val) =
      G.indepBlockCostR B ⟨(G.rightNeighbors B).length - (rR + 1), by omega⟩
        ((G.leftNeighbors B).length - rL) := by
    rw [BarStacking.posR_consR_zero]; simp
  have hR_tail :
      (∑ u : Fin rR,
        G.indepBlockCostR B ⟨(G.rightNeighbors B).length - (rR + 1) + u.succ.val, by omega⟩
          ((G.leftNeighbors B).length - rL + (s.consR.posR u.succ).val)) =
      ∑ u : Fin rR,
        G.indepBlockCostR B ⟨(G.rightNeighbors B).length - rR + u.val, by omega⟩
          ((G.leftNeighbors B).length - rL + (s.posR u).val) :=
    Finset.sum_congr rfl fun u _ => by
      rw [BarStacking.posR_consR_succ]
      congr 1; exact Fin.ext (by simp; omega)
  have hL_inv : ∀ t : Fin rL,
      (G.rightNeighbors B).length - (rR + 1) + (s.consR.posL t).val =
      (G.rightNeighbors B).length - rR + (s.posL t).val := fun t => by
    rw [BarStacking.posL_consR]; omega
  have hL_sum :
      (∑ t : Fin rL,
        let i := (G.leftNeighbors B).length - rL + t.val
        let w := (G.leftNeighbors B)[i]'(by omega)
        if hpar : rf.parent w = some B then
          have hwB := G.mem_leftNeighbors.1
            (List.getElem_mem (by omega : i < (G.leftNeighbors B).length))
          G.depEdgeLambda w B hwB.1 hwB.2
            (G.parentBlockPosPlus hF_dep rf w B hpar (σ w))
            ((G.rightNeighbors B).length - (rR + 1) + (s.consR.posL t).val)
        else
          G.indepBlockCostL B ⟨i, by omega⟩
            ((G.rightNeighbors B).length - (rR + 1) + (s.consR.posL t).val)) =
      ∑ t : Fin rL,
        let i := (G.leftNeighbors B).length - rL + t.val
        let w := (G.leftNeighbors B)[i]'(by omega)
        if hpar : rf.parent w = some B then
          have hwB := G.mem_leftNeighbors.1
            (List.getElem_mem (by omega : i < (G.leftNeighbors B).length))
          G.depEdgeLambda w B hwB.1 hwB.2
            (G.parentBlockPosPlus hF_dep rf w B hpar (σ w))
            ((G.rightNeighbors B).length - rR + (s.posL t).val)
        else
          G.indepBlockCostL B ⟨i, by omega⟩
            ((G.rightNeighbors B).length - rR + (s.posL t).val) :=
    Finset.sum_congr rfl fun t _ => by dsimp only; rw [hL_inv t]
  have hadl :
      (@dite _ ((G.leftNeighbors B).length - rL = 0 ∧ 0 < rL ∧ G.IsNonFAdlLeft F B ∧
          (G.upperLeftVerts rf B 1).Nonempty)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F ((G.upperLeftVerts rf B 1).max' h.2.2.2)
          (G.rightAdlPos F σ ((G.upperLeftVerts rf B 1).max' h.2.2.2))
          ((G.rightNeighbors B).length - (rR + 1) + (s.consR.posL ⟨0, h.2.1⟩).val))
        (fun _ => 0)) =
      (@dite _ ((G.leftNeighbors B).length - rL = 0 ∧ 0 < rL ∧ G.IsNonFAdlLeft F B ∧
          (G.upperLeftVerts rf B 1).Nonempty)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F ((G.upperLeftVerts rf B 1).max' h.2.2.2)
          (G.rightAdlPos F σ ((G.upperLeftVerts rf B 1).max' h.2.2.2))
          ((G.rightNeighbors B).length - rR + (s.posL ⟨0, h.2.1⟩).val))
        (fun _ => 0)) := by
    by_cases h : (G.leftNeighbors B).length - rL = 0 ∧ 0 < rL ∧ G.IsNonFAdlLeft F B ∧
        (G.upperLeftVerts rf B 1).Nonempty
    · rw [dite_eq_left h, dite_eq_left h, hL_inv ⟨0, h.2.1⟩]
    · rw [dite_eq_right h, dite_eq_right h]
  rw [hR_head, hR_tail, hL_sum, hadl]
  ring

/-- Cross-edges between nonempty `upperLeftVerts rf B (i + 1)` and child `c = (leftNeighbors B)[i]`
equal `seamAdlCost F (minSubtree rf c - 1) (rightAdlPos (max' U)) (leftAdlPos (min c))`. -/
lemma cross_edges_upperLeft_child [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) (B : Fin n) {i : ℕ} (hi : i < (G.leftNeighbors B).length)
    (hpar : rf.parent (G.leftNeighbors B)[i] = some B)
    (hne : (G.upperLeftVerts rf B (i + 1)).Nonempty) (σ : G.ChartStacking) :
    let c := (G.leftNeighbors B)[i]
    have hpos : 0 < (minSubtree rf c).val := by
      have hlt := G.upperLeft_lt_leftChild hF_dep rf B hi hpar
        (Finset.max'_mem _ hne) (minSubtree_mem rf c)
      have : ((G.upperLeftVerts rf B (i + 1)).max' hne).val < (minSubtree rf c).val := hlt
      omega
    ∑ e ∈ G.depDirectedEdges.filter
      (fun e => e.1 ∈ G.upperLeftVerts rf B (i + 1) ∧ e.2 ∈ rf.subtreeVerts c),
      G.edgeLengthOrZero σ e =
      G.seamAdlCost F ⟨(minSubtree rf c).val - 1, by omega⟩
        (G.rightAdlPos F σ ((G.upperLeftVerts rf B (i + 1)).max' hne))
        (G.leftAdlPos F σ (minSubtree rf c)) := by
  intro c hpos
  let vc := minSubtree rf c
  let u : Fin n := ⟨vc.val - 1, by omega⟩
  have hu_lt_n : u.val + 1 < n := by dsimp [u]; omega
  have hu_succ : (⟨u.val + 1, hu_lt_n⟩ : Fin n) = vc := Fin.ext (by dsimp [u]; omega)
  let w := (G.upperLeftVerts rf B (i + 1)).max' hne
  have hw_lt_vc : w < vc :=
    G.upperLeft_lt_leftChild hF_dep rf B hi hpar (Finset.max'_mem _ hne) (minSubtree_mem rf c)
  have hc_ch : c ∈ rf.children B := (rf.mem_children_iff B c).2 hpar
  have hcross_sub : ∀ e ∈ G.depDirectedEdges.filter
      (fun e => e.1 ∈ G.upperLeftVerts rf B (i + 1) ∧ e.2 ∈ rf.subtreeVerts c),
      e = (u, vc) ∧ G.IsNonFAdl F u ∧ u = w := by
    intro e he
    obtain ⟨hdep_m, he1, he2⟩ := Finset.mem_filter.1 he
    obtain ⟨hlt, hdep⟩ := G.mem_depDirectedEdges.1 hdep_m
    have he1_not : e.1 ∉ rf.subtreeVerts c :=
      Finset.disjoint_left.1 (G.disjoint_upperLeft_leftChild hF_dep rf B hi hpar) he1
    have hnF : ¬ F.Adj e.2 e.1 := fun hF => by
      rw [G.mem_upperLeftVerts] at he1
      obtain ⟨t, ⟨hit, hpt⟩, het⟩ := he1
      have hne_c : c ≠ (G.leftNeighbors B)[t.val] := fun h => by
        have := (List.nodup_iff_injective_getElem.1 (G.nodup_leftNeighbors B))
          (show (G.leftNeighbors B)[(⟨i, hi⟩ : Fin _).val] =
            (G.leftNeighbors B)[t.val] from h)
        have hv := congrArg Fin.val this; simp at hv; omega
      exact rf.not_adj_between_distinct_children hc_ch ((rf.mem_children_iff B _).2 hpt) hne_c
        he2 het hF
    have hbd := G.boundary_nonFAdl_of_convex hF_nadl hF_reach
      ⟨c, rf.self_mem_subtreeVerts c⟩
      (fun x hx => reachable_of_mem_subtreeVerts rf hx)
      (fun x hx y hy z hz h1 h2 => G.subtreeVerts_convex hF_dep rf hx hy hz h1 h2)
      he2 he1_not hdep.symm hnF
    rcases hbd with ⟨he2_eq, hdn⟩ | ⟨_, hup⟩
    · have he2_vc : e.2 = vc := he2_eq.trans (minSubtree_eq rf c).symm
      have he1_u : e.1 = u := Fin.ext (by dsimp [u]; rw [← he2_vc]; omega)
      have hu_eq_w : u = w := by
        apply le_antisymm
        · exact Finset.le_max' _ u (he1_u ▸ he1)
        · change w.val ≤ vc.val - 1; have : w.val < vc.val := hw_lt_vc; omega
      refine ⟨Prod.ext he1_u he2_vc, (G.isNonFAdl_iff F u).2 ⟨hu_lt_n, ?_, ?_⟩, hu_eq_w⟩
      · refine G.adlGraph_adj_iff.2 ⟨?_, Or.inl rfl⟩
        rw [hu_succ, ← he1_u, ← he2_vc]; exact hdep
      · rw [hu_succ, ← he1_u, ← he2_vc]; exact fun hF => hnF hF.symm
    · have : e.1.val < e.2.val := hlt; omega
  by_cases hnf : G.IsNonFAdl F u
  · obtain ⟨_, hadl, hnF⟩ := (G.isNonFAdl_iff F u).1 hnf
    have hadl' : G.adlGraph.Adj u vc := by rw [← hu_succ]; exact hadl
    have hw_sub : w ∈ rf.subtreeVerts B := by
      have hm := Finset.max'_mem _ hne
      rw [G.mem_upperLeftVerts] at hm
      obtain ⟨t, ⟨_, hpt⟩, hmt⟩ := hm
      exact rf.subtreeVerts_subset_of_parent hpt hmt
    have hvc_sub : vc ∈ rf.subtreeVerts B :=
      rf.subtreeVerts_subset_of_parent hpar (minSubtree_mem rf c)
    have hu_sub : u ∈ rf.subtreeVerts B :=
      G.subtreeVerts_convex hF_dep rf hw_sub hvc_sub
        ((reachable_of_mem_subtreeVerts rf hvc_sub).trans
          (hF_reach vc u (G.adlGraph_adj_iff.1 hadl').1.symm))
        (by change w.val ≤ vc.val - 1; have : w.val < vc.val := hw_lt_vc; omega)
        (by change vc.val - 1 ≤ vc.val; omega)
    have hu_mem : u ∈ G.upperLeftVerts rf B (i + 1) := by
      rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hu_sub with heq | ⟨c', hc', huc'⟩
      · have hvc_lt_B : vc < B :=
          G.child_subtreeVerts_lt hF_dep rf hc_ch
            (G.mem_leftNeighbors.1 (List.getElem_mem hi)).1 (minSubtree_mem rf c)
        have : u.val = B.val := congrArg Fin.val heq
        have : vc.val < B.val := hvc_lt_B
        have : u.val = vc.val - 1 := rfl
        omega
      · have hpc' : rf.parent c' = some B := (rf.mem_children_iff B c').1 hc'
        have hadj' : G.graph.Adj c' B := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpc').symm)
        have hc'B : c' < B := by
          rcases lt_trichotomy c' B with h1 | h1 | h1
          · exact h1
          · exact (G.graph.ne_of_adj hadj' h1).elim
          · have hBu := G.child_subtreeVerts_gt hF_dep rf hc' h1 huc'
            have hvc_lt_B := G.child_subtreeVerts_lt hF_dep rf hc_ch
              (G.mem_leftNeighbors.1 (List.getElem_mem hi)).1 (minSubtree_mem rf c)
            have : B.val < vc.val - 1 := hBu
            have : vc.val < B.val := hvc_lt_B
            omega
        have hc'_lt_c : c' < c := by
          by_contra hge; push Not at hge
          by_cases heqc : c' = c
          · subst heqc
            have hle := minSubtree_le rf huc'
            have : vc.val ≤ vc.val - 1 := hle; omega
          · have hlt' : c < c' := lt_of_le_of_ne hge (Ne.symm heqc)
            have hlt'' := G.disjoint_subtreeVerts_lt hF_dep rf hc_ch hc' hlt'
              (minSubtree_mem rf c) huc'
            have : vc.val < vc.val - 1 := hlt''; omega
        let t := G.leftIdx c' B hc'B hadj'
        have hit : i + 1 ≤ t.val := by
          by_contra hlt; push Not at hlt
          by_cases heqt : t.val = i
          · have : c' = c := by rw [← G.getElem_leftIdx c' B hc'B hadj']; simp [t, c, heqt]
            exact lt_irrefl c (this ▸ hc'_lt_c)
          · have hdec := (List.pairwise_iff_getElem.1 (G.pairwise_gt_leftNeighbors B))
              t.val i t.isLt hi (by omega)
            rw [G.getElem_leftIdx c' B hc'B hadj'] at hdec
            exact lt_asymm hc'_lt_c hdec
        refine (G.mem_upperLeftVerts rf B (i + 1)).2 ⟨t, ⟨hit, ?_⟩, ?_⟩
        · simpa [t, G.getElem_leftIdx] using hpc'
        · simpa [t, G.getElem_leftIdx] using huc'
    have hu_eq_w : u = w :=
      le_antisymm (Finset.le_max' _ u hu_mem)
        (by change w.val ≤ vc.val - 1; have : w.val < vc.val := hw_lt_vc; omega)
    have hsing : G.depDirectedEdges.filter
        (fun e => e.1 ∈ G.upperLeftVerts rf B (i + 1) ∧ e.2 ∈ rf.subtreeVerts c) =
        {(u, vc)} := by
      ext e; simp only [Finset.mem_singleton]
      constructor
      · intro he; exact (hcross_sub e he).1
      · rintro rfl
        exact Finset.mem_filter.2 ⟨G.mem_depDirectedEdges.2
          ⟨by change vc.val - 1 < vc.val; omega, (G.adlGraph_adj_iff.1 hadl').1⟩,
          hu_mem, minSubtree_mem rf c⟩
    have hseam := G.seamAdlCost_eq_edgeLengthOrZero hu_lt_n hadl hnF σ
    rw [hu_succ] at hseam
    change _ = G.seamAdlCost F u (G.rightAdlPos F σ w) (G.leftAdlPos F σ vc)
    rw [hsing, Finset.sum_singleton, ← hu_eq_w, ← hseam]
  · have hemp : G.depDirectedEdges.filter
        (fun e => e.1 ∈ G.upperLeftVerts rf B (i + 1) ∧ e.2 ∈ rf.subtreeVerts c) = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]
      intro he; exact hnf (hcross_sub e he).2.1
    rw [hemp, Finset.sum_empty, G.seamAdlCost_neg hnf]

private lemma upperLeft_consL_sumR_eq [DecidableRel G.graph.Adj] (B : Fin n) {rL rR : ℕ}
    (hrL1 : rL + 1 ≤ (G.leftNeighbors B).length) (hrR : rR ≤ (G.rightNeighbors B).length)
    (s : BarStacking rL rR) :
    ∑ u : Fin rR, G.indepBlockCostR B ⟨(G.rightNeighbors B).length - rR + u.val, by omega⟩
        ((G.leftNeighbors B).length - (rL + 1) + (s.consL.posR u).val) =
      ∑ u : Fin rR, G.indepBlockCostR B ⟨(G.rightNeighbors B).length - rR + u.val, by omega⟩
        ((G.leftNeighbors B).length - rL + (s.posR u).val) :=
  Finset.sum_congr rfl fun u _ => by rw [BarStacking.posR_consL]; congr 1; omega

private lemma upperLeft_consL_tailL_eq [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F) (B : Fin n) {rL rR : ℕ}
    (hrL1 : rL + 1 ≤ (G.leftNeighbors B).length)
    (σ : G.ChartStacking) (s : BarStacking rL rR) :
    (∑ t : Fin rL,
      let i' := (G.leftNeighbors B).length - (rL + 1) + t.succ.val
      let w := (G.leftNeighbors B)[i']'(by omega)
      if hpar' : rf.parent w = some B then
        have hwB := G.mem_leftNeighbors.1
          (List.getElem_mem (by omega : i' < (G.leftNeighbors B).length))
        G.depEdgeLambda w B hwB.1 hwB.2
          (G.parentBlockPosPlus hF_dep rf w B hpar' (σ w))
          ((G.rightNeighbors B).length - rR + (s.consL.posL t.succ).val)
      else
        G.indepBlockCostL B ⟨i', by omega⟩
          ((G.rightNeighbors B).length - rR + (s.consL.posL t.succ).val)) =
    ∑ t : Fin rL,
      let i' := (G.leftNeighbors B).length - rL + t.val
      let w := (G.leftNeighbors B)[i']'(by omega)
      if hpar' : rf.parent w = some B then
        have hwB := G.mem_leftNeighbors.1
          (List.getElem_mem (by omega : i' < (G.leftNeighbors B).length))
        G.depEdgeLambda w B hwB.1 hwB.2
          (G.parentBlockPosPlus hF_dep rf w B hpar' (σ w))
          ((G.rightNeighbors B).length - rR + (s.posL t).val)
      else
        G.indepBlockCostL B ⟨i', by omega⟩
          ((G.rightNeighbors B).length - rR + (s.posL t).val) :=
  Finset.sum_congr rfl fun t _ => by
    have hi_eq : (G.leftNeighbors B).length - (rL + 1) + t.succ.val =
        (G.leftNeighbors B).length - rL + t.val := by simp; omega
    dsimp only; rw [BarStacking.posL_consL_succ]
    have hfn : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < (G.leftNeighbors B).length)
        (hk₂ : k₂ < (G.leftNeighbors B).length), k₁ = k₂ →
        (if hpar' : rf.parent ((G.leftNeighbors B)[k₁]'hk₁) = some B then
          have hwB := G.mem_leftNeighbors.1 (List.getElem_mem hk₁)
          G.depEdgeLambda ((G.leftNeighbors B)[k₁]'hk₁) B hwB.1 hwB.2
            (G.parentBlockPosPlus hF_dep rf _ B hpar' (σ _))
            ((G.rightNeighbors B).length - rR + (s.posL t).val)
        else
          G.indepBlockCostL B ⟨k₁, hk₁⟩
            ((G.rightNeighbors B).length - rR + (s.posL t).val)) =
        (if hpar' : rf.parent ((G.leftNeighbors B)[k₂]'hk₂) = some B then
          have hwB := G.mem_leftNeighbors.1 (List.getElem_mem hk₂)
          G.depEdgeLambda ((G.leftNeighbors B)[k₂]'hk₂) B hwB.1 hwB.2
            (G.parentBlockPosPlus hF_dep rf _ B hpar' (σ _))
            ((G.rightNeighbors B).length - rR + (s.posL t).val)
        else
          G.indepBlockCostL B ⟨k₂, hk₂⟩
            ((G.rightNeighbors B).length - rR + (s.posL t).val)) := by
      rintro k _ hk₁ hk₂ rfl; rfl
    exact hfn _ _ _ _ hi_eq

private lemma upperLeft_consL_head [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F) (B : Fin n) {rL rR : ℕ}
    (hrL1 : rL + 1 ≤ (G.leftNeighbors B).length)
    (σ : G.ChartStacking) (s : BarStacking rL rR) :
    let i := (G.leftNeighbors B).length - (rL + 1)
    let c := (G.leftNeighbors B)[i]
    have hcB := G.mem_leftNeighbors.1
      (List.getElem_mem (by omega : i < (G.leftNeighbors B).length))
    (let i' := i + (0 : Fin (rL + 1)).val
     let w := (G.leftNeighbors B)[i']'(by omega)
     if hpar' : rf.parent w = some B then
       have hwB := G.mem_leftNeighbors.1
         (List.getElem_mem (by omega : i' < (G.leftNeighbors B).length))
       G.depEdgeLambda w B hwB.1 hwB.2
         (G.parentBlockPosPlus hF_dep rf w B hpar' (σ w))
         ((G.rightNeighbors B).length - rR + (s.consL.posL 0).val)
     else
       G.indepBlockCostL B ⟨i', by omega⟩
         ((G.rightNeighbors B).length - rR + (s.consL.posL 0).val)) =
    if hpar : rf.parent c = some B then
      G.depEdgeLambda c B hcB.1 hcB.2
        (G.parentBlockPosPlus hF_dep rf c B hpar (σ c)) ((G.rightNeighbors B).length - rR)
    else
      G.indepBlockCostL B ⟨i, by omega⟩ ((G.rightNeighbors B).length - rR) := by
  intro i c hcB; dsimp only
  rw [BarStacking.posL_consL_zero, add_zero]
  by_cases hpar : rf.parent c = some B
  · rw [dite_eq_left (by simpa using hpar), dite_eq_left hpar]
    have hfn : ∀ (k : ℕ) (hk : k < (G.leftNeighbors B).length) (heq : k = i)
        (hp : rf.parent ((G.leftNeighbors B)[k]'hk) = some B),
        have hwB := G.mem_leftNeighbors.1 (List.getElem_mem hk)
        G.depEdgeLambda ((G.leftNeighbors B)[k]'hk) B hwB.1 hwB.2
          (G.parentBlockPosPlus hF_dep rf _ B hp (σ _)) ((G.rightNeighbors B).length - rR) =
        G.depEdgeLambda c B hcB.1 hcB.2
          (G.parentBlockPosPlus hF_dep rf c B hpar (σ c)) ((G.rightNeighbors B).length - rR) := by
      rintro _ hk rfl hp; rfl
    exact hfn _ _ (Nat.add_zero i) _
  · rw [dite_eq_right (by simpa using hpar), dite_eq_right hpar]
    congr 1

/-- Exact `consL` cost step when `l_{a - (rL + 1)}` IS an `F`-child of `B` and
`upperLeftVerts rf B (a - rL)` is nonempty. -/
lemma upperLeftCostPlus_consL_child_nonempty [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) (B : Fin n) {rL rR : ℕ}
    (hrL1 : rL + 1 ≤ (G.leftNeighbors B).length) (hrR : rR ≤ (G.rightNeighbors B).length)
    (hpar : rf.parent (G.leftNeighbors B)[(G.leftNeighbors B).length - (rL + 1)] = some B)
    (hne : (G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL)).Nonempty)
    (σ : G.ChartStacking) (s : BarStacking rL rR) :
    let i := (G.leftNeighbors B).length - (rL + 1)
    let c := (G.leftNeighbors B)[i]
    have hcB := G.mem_leftNeighbors.1
      (List.getElem_mem (by omega : i < (G.leftNeighbors B).length))
    have hpos : 0 < (minSubtree rf c).val := by
      have hi1 : i + 1 = (G.leftNeighbors B).length - rL := by omega
      have hlt := G.upperLeft_lt_leftChild hF_dep rf B (by omega) hpar
        (by rw [hi1]; exact Finset.max'_mem _ hne) (minSubtree_mem rf c)
      have : ((G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL)).max' hne).val <
        (minSubtree rf c).val := hlt
      omega
    G.upperLeftCostPlus hF_dep rf B (rL + 1) rR hrL1 hrR σ s.consL =
      G.upperLeftCostPlus hF_dep rf B rL rR (Nat.le_of_succ_le hrL1) hrR σ s +
      G.subtreeCostPlus rf c σ +
      G.depEdgeLambda c B hcB.1 hcB.2
        (G.parentBlockPosPlus hF_dep rf c B hpar (σ c)) ((G.rightNeighbors B).length - rR) +
      G.seamAdlCost F ⟨(minSubtree rf c).val - 1, by omega⟩
        (G.rightAdlPos F σ ((G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL)).max' hne))
        (G.leftAdlPos F σ (minSubtree rf c)) := by
  intro i c hcB hpos
  have hi1 : i + 1 = (G.leftNeighbors B).length - rL := by omega
  have hU_eq : G.upperLeftVerts rf B i =
      G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL) ∪ rf.subtreeVerts c := by
    rw [← hi1]; exact G.upperLeftVerts_pred_of_child rf B (by omega) hpar
  have hlt : ∀ x ∈ G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL),
      ∀ y ∈ rf.subtreeVerts c, x < y := fun _ hx _ hy =>
    G.upperLeft_lt_leftChild hF_dep rf B (by omega) hpar (hi1 ▸ hx) hy
  have hdisj : Disjoint (G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL))
      (rf.subtreeVerts c) :=
    hi1 ▸ G.disjoint_upperLeft_leftChild hF_dep rf B (by omega) hpar
  have hcross : ∑ e ∈ G.depDirectedEdges.filter
      (fun e => e.1 ∈ G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL) ∧
        e.2 ∈ rf.subtreeVerts c),
      G.edgeLengthOrZero σ e =
      G.seamAdlCost F ⟨(minSubtree rf c).val - 1, by omega⟩
        (G.rightAdlPos F σ ((G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL)).max' hne))
        (G.leftAdlPos F σ (minSubtree rf c)) := by
    simpa only [c, i, hi1] using
      G.cross_edges_upperLeft_child hF_nadl hF_dep hF_reach rf B (by omega) hpar (hi1 ▸ hne) σ
  have hnot_adl_new : ¬ (i = 0 ∧ 0 < rL + 1 ∧ G.IsNonFAdlLeft F B ∧
      (G.upperLeftVerts rf B 1).Nonempty) := by
    rintro ⟨hi0, _, hnflB, _⟩
    obtain ⟨h0, hnf_pred⟩ := (G.isNonFAdlLeft_iff F B).1 hnflB
    let w : Fin n := ⟨B.val - 1, by have := B.isLt; omega⟩
    obtain ⟨hw_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F w).1 hnf_pred
    have hBeq : (⟨w.val + 1, hw_lt⟩ : Fin n) = B := Fin.ext (by dsimp [w]; omega)
    obtain ⟨hlen, hget0⟩ := G.getElem_leftNeighbors_zero_of_succ
      (G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1)
    have hc_eq : c = w := by
      have : c = (G.leftNeighbors B)[0]'(by rw [← hBeq]; exact hlen) := by simp only [c, hi0]
      have hget0' : (G.leftNeighbors B)[0]'(by rw [← hBeq]; exact hlen) = w := by
        simpa [hBeq] using hget0
      rw [this, hget0']
    have hF_wB : F.Adj w B := by rw [← hc_eq]; exact (rf.adj_of_parent hpar).symm
    rw [← hBeq] at hF_wB
    exact hnF hF_wB
  have hnot_adl_old : ¬ ((G.leftNeighbors B).length - rL = 0 ∧ 0 < rL ∧ G.IsNonFAdlLeft F B ∧
      (G.upperLeftVerts rf B 1).Nonempty) := by
    rintro ⟨h0, _, _, _⟩; omega
  rw [G.subtreeCostPlus_eq]; unfold upperLeftCostPlus; dsimp only
  rw [hU_eq, Finset.sum_union hdisj, G.sum_depEdgesIn_union_of_lt hlt σ, Fin.sum_univ_succ,
    dite_eq_right hnot_adl_new, dite_eq_right hnot_adl_old]
  have hR_sum := G.upperLeft_consL_sumR_eq B hrL1 hrR s
  have hL_tail := G.upperLeft_consL_tailL_eq hF_dep rf B hrL1 σ s
  have hL_head := (G.upperLeft_consL_head hF_dep rf B hrL1 σ s).trans (dite_eq_left hpar)
  rw [hR_sum, hL_head, hL_tail, hcross]
  ring

/-- Exact `consL` cost step when `l_{a - (rL + 1)}` IS an `F`-child of `B` and
`upperLeftVerts rf B (a - rL) = ∅`. -/
lemma upperLeftCostPlus_consL_child_empty [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {rL rR : ℕ}
    (hrL1 : rL + 1 ≤ (G.leftNeighbors B).length) (hrR : rR ≤ (G.rightNeighbors B).length)
    (hpar : rf.parent (G.leftNeighbors B)[(G.leftNeighbors B).length - (rL + 1)] = some B)
    (hemp : G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL) = ∅)
    (σ : G.ChartStacking) (s : BarStacking rL rR) :
    let i := (G.leftNeighbors B).length - (rL + 1)
    let c := (G.leftNeighbors B)[i]
    have hcB := G.mem_leftNeighbors.1
      (List.getElem_mem (by omega : i < (G.leftNeighbors B).length))
    G.upperLeftCostPlus hF_dep rf B (rL + 1) rR hrL1 hrR σ s.consL =
      G.upperLeftCostPlus hF_dep rf B rL rR (Nat.le_of_succ_le hrL1) hrR σ s +
      G.subtreeCostPlus rf c σ +
      G.depEdgeLambda c B hcB.1 hcB.2
        (G.parentBlockPosPlus hF_dep rf c B hpar (σ c)) ((G.rightNeighbors B).length - rR) := by
  intro i c hcB
  have hi1 : i + 1 = (G.leftNeighbors B).length - rL := by omega
  have hU_eq : G.upperLeftVerts rf B i = rf.subtreeVerts c := by
    rw [G.upperLeftVerts_pred_of_child rf B (by omega) hpar, hi1, hemp, Finset.empty_union]
  have hnot_adl_new : ¬ (i = 0 ∧ 0 < rL + 1 ∧ G.IsNonFAdlLeft F B ∧
      (G.upperLeftVerts rf B 1).Nonempty) := by
    rintro ⟨hi0, _, hnflB, _⟩
    obtain ⟨h0, hnf_pred⟩ := (G.isNonFAdlLeft_iff F B).1 hnflB
    let w : Fin n := ⟨B.val - 1, by have := B.isLt; omega⟩
    obtain ⟨hw_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F w).1 hnf_pred
    have hBeq : (⟨w.val + 1, hw_lt⟩ : Fin n) = B := Fin.ext (by dsimp [w]; omega)
    obtain ⟨hlen, hget0⟩ := G.getElem_leftNeighbors_zero_of_succ
      (G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1)
    have hc_eq : c = w := by
      have : c = (G.leftNeighbors B)[0]'(by rw [← hBeq]; exact hlen) := by simp only [c, hi0]
      have hget0' : (G.leftNeighbors B)[0]'(by rw [← hBeq]; exact hlen) = w := by
        simpa [hBeq] using hget0
      rw [this, hget0']
    have hF_wB : F.Adj w B := by rw [← hc_eq]; exact (rf.adj_of_parent hpar).symm
    rw [← hBeq] at hF_wB
    exact hnF hF_wB
  have hnot_adl_old : ¬ ((G.leftNeighbors B).length - rL = 0 ∧ 0 < rL ∧ G.IsNonFAdlLeft F B ∧
      (G.upperLeftVerts rf B 1).Nonempty) := by
    rintro ⟨h0, _, _, _⟩; omega
  rw [G.subtreeCostPlus_eq]; unfold upperLeftCostPlus; dsimp only
  rw [hU_eq, hemp, G.depEdgesIn_empty, Finset.sum_empty, Finset.sum_empty, Fin.sum_univ_succ,
    dite_eq_right hnot_adl_new, dite_eq_right hnot_adl_old]
  have hR_sum := G.upperLeft_consL_sumR_eq B hrL1 hrR s
  have hL_tail := G.upperLeft_consL_tailL_eq hF_dep rf B hrL1 σ s
  have hL_head := (G.upperLeft_consL_head hF_dep rf B hrL1 σ s).trans (dite_eq_left hpar)
  rw [hR_sum, hL_head, hL_tail]
  ring

/-- Exact `consL` cost step when `l_{a - (rL + 1)}` is NOT an `F`-child of `B`. -/
lemma upperLeftCostPlus_consL_not_child [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {rL rR : ℕ}
    (hrL1 : rL + 1 ≤ (G.leftNeighbors B).length) (hrR : rR ≤ (G.rightNeighbors B).length)
    (hpar : rf.parent (G.leftNeighbors B)[(G.leftNeighbors B).length - (rL + 1)] ≠ some B)
    (σ : G.ChartStacking) (s : BarStacking rL rR) :
    let i := (G.leftNeighbors B).length - (rL + 1)
    G.upperLeftCostPlus hF_dep rf B (rL + 1) rR hrL1 hrR σ s.consL =
      G.upperLeftCostPlus hF_dep rf B rL rR (Nat.le_of_succ_le hrL1) hrR σ s +
      G.indepBlockCostL B ⟨i, by omega⟩ ((G.rightNeighbors B).length - rR) +
      (@dite _ (i = 0 ∧ G.IsNonFAdlLeft F B ∧ (G.upperLeftVerts rf B 1).Nonempty)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F ((G.upperLeftVerts rf B 1).max' h.2.2)
          (G.rightAdlPos F σ ((G.upperLeftVerts rf B 1).max' h.2.2))
          ((G.rightNeighbors B).length - rR))
        (fun _ => 0)) := by
  intro i
  have hi1 : i + 1 = (G.leftNeighbors B).length - rL := by omega
  have hU_eq : G.upperLeftVerts rf B i = G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL) :=
    hi1 ▸ G.upperLeftVerts_pred_of_not_child rf B (by omega) hpar
  have hnot_adl_old : ¬ ((G.leftNeighbors B).length - rL = 0 ∧ 0 < rL ∧ G.IsNonFAdlLeft F B ∧
      (G.upperLeftVerts rf B 1).Nonempty) := by
    rintro ⟨h0, _, _, _⟩; omega
  unfold upperLeftCostPlus; dsimp only
  rw [hU_eq, Fin.sum_univ_succ, dite_eq_right hnot_adl_old]
  have hR_sum := G.upperLeft_consL_sumR_eq B hrL1 hrR s
  have hL_tail := G.upperLeft_consL_tailL_eq hF_dep rf B hrL1 σ s
  have hL_head := (G.upperLeft_consL_head hF_dep rf B hrL1 σ s).trans (dite_eq_right hpar)
  have hadl :
      (@dite _ (i = 0 ∧ 0 < rL + 1 ∧ G.IsNonFAdlLeft F B ∧ (G.upperLeftVerts rf B 1).Nonempty)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F ((G.upperLeftVerts rf B 1).max' h.2.2.2)
          (G.rightAdlPos F σ ((G.upperLeftVerts rf B 1).max' h.2.2.2))
          ((G.rightNeighbors B).length - rR + (s.consL.posL ⟨0, h.2.1⟩).val))
        (fun _ => 0)) =
      (@dite _ (i = 0 ∧ G.IsNonFAdlLeft F B ∧ (G.upperLeftVerts rf B 1).Nonempty)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F ((G.upperLeftVerts rf B 1).max' h.2.2)
          (G.rightAdlPos F σ ((G.upperLeftVerts rf B 1).max' h.2.2))
          ((G.rightNeighbors B).length - rR))
        (fun _ => 0)) := by
    by_cases h1 : i = 0 ∧ G.IsNonFAdlLeft F B ∧ (G.upperLeftVerts rf B 1).Nonempty
    · have h2 : i = 0 ∧ 0 < rL + 1 ∧ G.IsNonFAdlLeft F B ∧
          (G.upperLeftVerts rf B 1).Nonempty :=
        ⟨h1.1, Nat.succ_pos rL, h1.2⟩
      rw [dite_eq_left h2, dite_eq_left h1]
      change G.seamAdlCost F _ _ ((G.rightNeighbors B).length - rR + (s.consL.posL 0).val) = _
      rw [BarStacking.posL_consL_zero, add_zero]
    · have h2 : ¬ (i = 0 ∧ 0 < rL + 1 ∧ G.IsNonFAdlLeft F B ∧
          (G.upperLeftVerts rf B 1).Nonempty) := fun h => h1 ⟨h.1, h.2.2⟩
      rw [dite_eq_right h2, dite_eq_right h1]
  rw [hR_sum, hL_head, hL_tail, hadl]
  ring

end LinkedBarChart

end Papers.arxiv_2511_16812
