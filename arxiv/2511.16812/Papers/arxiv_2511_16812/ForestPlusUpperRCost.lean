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
# Upper-Right Subproblem Cost and Step Identities (`ForestPlusUpperRCost`)

Defines the exact semantic upper-right subproblem cost `upperRightCostPlus` and boundary ADL
positions `upperRightLeftPos`/`upperRightRightPos` when bar `B` has parent `P < B`, together with
`BarStacking.consL`/`consR` decomposition lemmas and exact step cost identities.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2511_16812

/-! ### 1. `BarStacking.consL` / `consR` Decomposition Helpers -/

namespace BarStacking

/-- Every `BarStacking (a + 1) 0` is `s'.consL`. -/
lemma eq_consL_of_right_zero {a : ℕ} (s : BarStacking (a + 1) 0) :
    ∃ s' : BarStacking a 0, s = s'.consL := by
  cases hm : s.moves with
  | nil =>
    have hc := s.count_false; rw [hm] at hc; simp at hc
  | cons b tl =>
    cases b with
    | false =>
      have hcf := s.count_false
      have hct := s.count_true
      rw [hm] at hcf hct
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hcf hct
      refine ⟨⟨tl, by omega, hct⟩, BarStacking.ext (by rw [moves_consL, hm])⟩
    | true =>
      have hct := s.count_true; rw [hm] at hct
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hct
      omega

/-- Every `BarStacking 0 (b + 1)` is `s'.consR`. -/
lemma eq_consR_of_left_zero {b : ℕ} (s : BarStacking 0 (b + 1)) :
    ∃ s' : BarStacking 0 b, s = s'.consR := by
  cases hm : s.moves with
  | nil =>
    have hc := s.count_true; rw [hm] at hc; simp at hc
  | cons x tl =>
    cases x with
    | false =>
      have hcf := s.count_false; rw [hm] at hcf
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hcf
      omega
    | true =>
      have hcf := s.count_false
      have hct := s.count_true
      rw [hm] at hcf hct
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hcf hct
      refine ⟨⟨tl, hcf, by omega⟩, BarStacking.ext (by rw [moves_consR, hm])⟩

/-- Every `BarStacking (a + 1) (b + 1)` is either `s'.consL` or `s'.consR`. -/
lemma eq_consL_or_consR_succ {a b : ℕ} (s : BarStacking (a + 1) (b + 1)) :
    (∃ s' : BarStacking a (b + 1), s = s'.consL) ∨
      (∃ s' : BarStacking (a + 1) b, s = s'.consR) := by
  cases hm : s.moves with
  | nil =>
    have hc := s.count_false; rw [hm] at hc; simp at hc
  | cons x tl =>
    cases x with
    | false =>
      have hcf := s.count_false
      have hct := s.count_true
      rw [hm] at hcf hct
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hcf hct
      exact Or.inl ⟨⟨tl, by omega, hct⟩, BarStacking.ext (by rw [moves_consL, hm])⟩
    | true =>
      have hcf := s.count_false
      have hct := s.count_true
      rw [hm] at hcf hct
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hcf hct
      exact Or.inr ⟨⟨tl, hcf, by omega⟩, BarStacking.ext (by rw [moves_consR, hm])⟩

end BarStacking

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-! ### 2. Structural Lemmas for `upperRightVerts` -/

/-- Step update of `upperRightVerts` when `r_j` is an `F`-child of `B`. -/
lemma upperRightVerts_pred_of_child [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) {j : ℕ} (hj : j < (G.rightNeighbors B).length)
    (hpar : rf.parent (G.rightNeighbors B)[j] = some B) :
    G.upperRightVerts rf B j =
      rf.subtreeVerts (G.rightNeighbors B)[j] ∪ G.upperRightVerts rf B (j + 1) := by
  ext u
  simp only [G.mem_upperRightVerts, Finset.mem_union]
  constructor
  · rintro ⟨t, ⟨hjt, hpt⟩, hut⟩
    by_cases heq : t.val = j
    · exact Or.inl (heq ▸ hut)
    · exact Or.inr ⟨t, ⟨by omega, hpt⟩, hut⟩
  · rintro (hu | ⟨t, ⟨hjt, hpt⟩, hut⟩)
    · exact ⟨⟨j, hj⟩, ⟨le_rfl, hpar⟩, hu⟩
    · exact ⟨t, ⟨by omega, hpt⟩, hut⟩

/-- Step update of `upperRightVerts` when `r_j` is not an `F`-child of `B`. -/
lemma upperRightVerts_pred_of_not_child [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) {j : ℕ} (hj : j < (G.rightNeighbors B).length)
    (hpar : rf.parent (G.rightNeighbors B)[j] ≠ some B) :
    G.upperRightVerts rf B j = G.upperRightVerts rf B (j + 1) := by
  ext u
  simp only [G.mem_upperRightVerts]
  constructor
  · rintro ⟨t, ⟨hjt, hpt⟩, hut⟩
    by_cases heq : t.val = j
    · exact (hpar (heq ▸ hpt)).elim
    · exact ⟨t, ⟨by omega, hpt⟩, hut⟩
  · rintro ⟨t, ⟨hjt, hpt⟩, hut⟩
    exact ⟨t, ⟨by omega, hpt⟩, hut⟩

/-- Every vertex in `rf.subtreeVerts (rightNeighbors B)[j]` lies strictly left of
`upperRightVerts rf B (j + 1)`. -/
lemma rightChild_lt_upperRight [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {j : ℕ} (hj : j < (G.rightNeighbors B).length)
    (hpar : rf.parent (G.rightNeighbors B)[j] = some B)
    {x y : Fin n} (hx : x ∈ rf.subtreeVerts (G.rightNeighbors B)[j])
    (hy : y ∈ G.upperRightVerts rf B (j + 1)) :
    x < y := by
  rw [G.mem_upperRightVerts] at hy
  obtain ⟨t, ⟨hjt, hpt⟩, hyt⟩ := hy
  have hlt : (G.rightNeighbors B)[j] < (G.rightNeighbors B)[t.val] :=
    (List.pairwise_iff_getElem.1 (G.pairwise_lt_rightNeighbors B)) j t.val hj t.isLt (by omega)
  exact G.disjoint_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpar)
    ((rf.mem_children_iff B _).2 hpt) hlt hx hyt

/-- Disjointness of `rf.subtreeVerts (rightNeighbors B)[j]` from `upperRightVerts rf B (j + 1)`. -/
lemma disjoint_rightChild_upperRight [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {j : ℕ} (hj : j < (G.rightNeighbors B).length)
    (hpar : rf.parent (G.rightNeighbors B)[j] = some B) :
    Disjoint (rf.subtreeVerts (G.rightNeighbors B)[j]) (G.upperRightVerts rf B (j + 1)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact lt_irrefl x (G.rightChild_lt_upperRight hF_dep rf B hj hpar hx hy)

/-- When `{B, B + 1}` is a non-`F` ADL and `upperRightVerts rf B 1` is nonempty, its minimum
vertex is `B + 1`. -/
lemma min_upperRightVerts_one_eq_succ [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) (B : Fin n) (hnf : G.IsNonFAdl F B)
    (hne : (G.upperRightVerts rf B 1).Nonempty) :
    (G.upperRightVerts rf B 1).min' hne =
      ⟨B.val + 1, ((G.isNonFAdl_iff F B).1 hnf).choose⟩ := by
  obtain ⟨hB_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F B).1 hnf
  let w : Fin n := ⟨B.val + 1, hB_lt⟩
  have hmin_gt_B : B < (G.upperRightVerts rf B 1).min' hne := by
    have hm := Finset.min'_mem _ hne
    rw [G.mem_upperRightVerts] at hm
    obtain ⟨t, ⟨_, hpt⟩, hmt⟩ := hm
    exact G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpt)
      (G.mem_rightNeighbors.1 (List.getElem_mem t.isLt)).1 hmt
  have hw_le_min : w ≤ (G.upperRightVerts rf B 1).min' hne := by
    change B.val + 1 ≤ ((G.upperRightVerts rf B 1).min' hne).val
    have : B.val < ((G.upperRightVerts rf B 1).min' hne).val := hmin_gt_B
    omega
  have hw_mem : w ∈ G.upperRightVerts rf B 1 := by
    have hmin_sub : (G.upperRightVerts rf B 1).min' hne ∈ rf.subtreeVerts B := by
      have hm := Finset.min'_mem _ hne
      rw [G.mem_upperRightVerts] at hm
      obtain ⟨t, ⟨_, hpt⟩, hmt⟩ := hm
      exact rf.subtreeVerts_subset_of_parent hpt hmt
    have hw_sub : w ∈ rf.subtreeVerts B :=
      G.subtreeVerts_convex hF_dep rf (rf.self_mem_subtreeVerts B) hmin_sub
        (hF_reach B w (G.adlGraph_adj_iff.1 hadl).1)
        (by change B.val ≤ B.val + 1; omega) hw_le_min
    rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hw_sub with heq | ⟨c, hc, hwc⟩
    · have : B.val + 1 = B.val := congrArg Fin.val heq; omega
    · have hpc : rf.parent c = some B := (rf.mem_children_iff B c).1 hc
      have hadj : G.graph.Adj B c := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpc))
      have hBc : B < c := by
        rcases lt_trichotomy c B with h1 | h1 | h1
        · have hwB := G.child_subtreeVerts_lt hF_dep rf hc h1 hwc
          have : B.val + 1 < B.val := hwB; omega
        · exact (G.graph.ne_of_adj hadj h1.symm).elim
        · exact h1
      let t := G.rightIdx B c hBc hadj
      have ht_pos : 1 ≤ t.val := by
        by_contra ht0
        have hteq : t.val = 0 := by omega
        obtain ⟨hlen, hget0⟩ := G.getElem_rightNeighbors_zero_of_succ
          (G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1)
        have hc_eq : c = w := by
          have := G.getElem_rightIdx B c hBc hadj
          have h0 : (G.rightNeighbors B)[t.val] = (G.rightNeighbors B)[0]'hlen := by
            simp only [hteq]
          rw [h0, hget0] at this
          exact this.symm
        exact hnF (by change F.Adj B w; rw [← hc_eq]; exact rf.adj_of_parent hpc)
      refine (G.mem_upperRightVerts rf B 1).2 ⟨t, ⟨ht_pos, ?_⟩, ?_⟩
      · simpa [t, G.getElem_rightIdx] using hpc
      · simpa [t, G.getElem_rightIdx] using hwc
  exact le_antisymm (Finset.min'_le _ w hw_mem) hw_le_min

/-! ### 3. Upper-Right Subproblem Cost, Boundary Positions, and Semantic Optimum `D_↑_R` -/

/-- Exact vertical-link cost of the upper-right subproblem `(rL, rR)` for a bar `B` with parent on
the left (`P < B`, index `pStar`), covering `l_{a - rL}, ..., l_{a - 1}` and
`r_{b - rR}, ..., r_{b - 1}`. -/
noncomputable def upperRightCostPlus [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) (rL rR : ℕ)
    (hrL : rL ≤ (G.leftNeighbors B).length) (hrR : rR ≤ (G.rightNeighbors B).length)
    (σ : G.ChartStacking) (s : BarStacking rL rR) : ℝ :=
  let iStart := (G.leftNeighbors B).length - rL
  let jStart := (G.rightNeighbors B).length - rR
  (∑ u ∈ G.upperRightVerts rf B jStart, G.barIndepCost u (σ u)) +
  (∑ e ∈ G.depEdgesIn (G.upperRightVerts rf B jStart), G.edgeLengthOrZero σ e) +
  (∑ t : Fin rL,
    G.indepBlockCostL B ⟨iStart + t.val, by omega⟩ (jStart + (s.posL t).val)) +
  (∑ u : Fin rR,
    let j := jStart + u.val
    let w := (G.rightNeighbors B)[j]'(by omega)
    if hpar : rf.parent w = some B then
      have hBw := G.mem_rightNeighbors.1
        (List.getElem_mem (by omega : j < (G.rightNeighbors B).length))
      G.depEdgeLambda B w hBw.1 hBw.2
        (iStart + (s.posR u).val) (G.parentBlockPosPlus hF_dep rf w B hpar (σ w))
    else
      G.indepBlockCostR B ⟨j, by omega⟩ (iStart + (s.posR u).val)) +
  (@dite _ (jStart = 0 ∧ 0 < rR ∧ G.IsNonFAdl F B ∧ (G.upperRightVerts rf B 1).Nonempty)
    (Classical.propDecidable _)
    (fun h =>
      G.seamAdlCost F B (iStart + (s.posR ⟨0, h.2.1⟩).val)
        (G.leftAdlPos F σ ((G.upperRightVerts rf B 1).min' h.2.2.2)))
    (fun _ => 0))

/-- Left boundary ADL position of the upper-right subproblem `(rL, rR)`. -/
noncomputable def upperRightLeftPos [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n))
    (rf : RootedForest F) (B : Fin n) (rR : ℕ) (σ : G.ChartStacking) : ℕ :=
  let jStart := (G.rightNeighbors B).length - rR
  @dite _ (jStart = 0 ∧ G.IsNonFAdl F B) (Classical.propDecidable _)
    (fun _ => 0)
    (fun _ =>
      if hne : (G.upperRightVerts rf B jStart).Nonempty then
        G.leftAdlPos F σ ((G.upperRightVerts rf B jStart).min' hne)
      else 0)

/-- Right boundary ADL position of the upper-right subproblem `(rL, rR)`. -/
noncomputable def upperRightRightPos [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n))
    (rf : RootedForest F) (B : Fin n) (rL rR : ℕ) (σ : G.ChartStacking)
    (s : BarStacking rL rR) : ℕ :=
  let iStart := (G.leftNeighbors B).length - rL
  let jStart := (G.rightNeighbors B).length - rR
  if hne : (G.upperRightVerts rf B jStart).Nonempty then
    G.rightAdlPos F σ ((G.upperRightVerts rf B jStart).max' hne)
  else
    @dite _ (jStart = 0 ∧ 0 < rR ∧ G.IsNonFAdl F B) (Classical.propDecidable _)
      (fun h => iStart + (s.posR ⟨0, h.2.1⟩).val)
      (fun _ => 0)

/-- Unfolding equation for `upperRightCostPlus`. -/
lemma upperRightCostPlus_eq [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) (rL rR : ℕ)
    (hrL : rL ≤ (G.leftNeighbors B).length) (hrR : rR ≤ (G.rightNeighbors B).length)
    (σ : G.ChartStacking) (s : BarStacking rL rR) :
    G.upperRightCostPlus hF_dep rf B rL rR hrL hrR σ s =
      let iStart := (G.leftNeighbors B).length - rL
      let jStart := (G.rightNeighbors B).length - rR
      (∑ u ∈ G.upperRightVerts rf B jStart, G.barIndepCost u (σ u)) +
      (∑ e ∈ G.depEdgesIn (G.upperRightVerts rf B jStart), G.edgeLengthOrZero σ e) +
      (∑ t : Fin rL,
        G.indepBlockCostL B ⟨iStart + t.val, by omega⟩ (jStart + (s.posL t).val)) +
      (∑ u : Fin rR,
        let j := jStart + u.val
        let w := (G.rightNeighbors B)[j]'(by omega)
        if hpar : rf.parent w = some B then
          have hBw := G.mem_rightNeighbors.1
            (List.getElem_mem (by omega : j < (G.rightNeighbors B).length))
          G.depEdgeLambda B w hBw.1 hBw.2
            (iStart + (s.posR u).val) (G.parentBlockPosPlus hF_dep rf w B hpar (σ w))
        else
          G.indepBlockCostR B ⟨j, by omega⟩ (iStart + (s.posR u).val)) +
      (@dite _ (jStart = 0 ∧ 0 < rR ∧ G.IsNonFAdl F B ∧ (G.upperRightVerts rf B 1).Nonempty)
        (Classical.propDecidable _)
        (fun h =>
          G.seamAdlCost F B (iStart + (s.posR ⟨0, h.2.1⟩).val)
            (G.leftAdlPos F σ ((G.upperRightVerts rf B 1).min' h.2.2.2)))
        (fun _ => 0)) := by
  unfold upperRightCostPlus; rfl

/-- Unfolding equation for `upperRightLeftPos`. -/
lemma upperRightLeftPos_eq [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n))
    (rf : RootedForest F) (B : Fin n) (rR : ℕ) (σ : G.ChartStacking) :
    G.upperRightLeftPos F rf B rR σ =
      let jStart := (G.rightNeighbors B).length - rR
      @dite _ (jStart = 0 ∧ G.IsNonFAdl F B) (Classical.propDecidable _)
        (fun _ => 0)
        (fun _ =>
          if hne : (G.upperRightVerts rf B jStart).Nonempty then
            G.leftAdlPos F σ ((G.upperRightVerts rf B jStart).min' hne)
          else 0) := by
  unfold upperRightLeftPos; rfl

/-- Unfolding equation for `upperRightRightPos`. -/
lemma upperRightRightPos_eq [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n))
    (rf : RootedForest F) (B : Fin n) (rL rR : ℕ) (σ : G.ChartStacking)
    (s : BarStacking rL rR) :
    G.upperRightRightPos F rf B rL rR σ s =
      let iStart := (G.leftNeighbors B).length - rL
      let jStart := (G.rightNeighbors B).length - rR
      if hne : (G.upperRightVerts rf B jStart).Nonempty then
        G.rightAdlPos F σ ((G.upperRightVerts rf B jStart).max' hne)
      else
        @dite _ (jStart = 0 ∧ 0 < rR ∧ G.IsNonFAdl F B) (Classical.propDecidable _)
          (fun h => iStart + (s.posR ⟨0, h.2.1⟩).val)
          (fun _ => 0) := by
  unfold upperRightRightPos; rfl

/-- `upperRightLeftPos` is always strictly less than `G.maxDegree + 1`. -/
lemma upperRightLeftPos_lt [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) (rR : ℕ) (σ : G.ChartStacking) :
    G.upperRightLeftPos F rf B rR σ < G.maxDegree + 1 := by
  unfold upperRightLeftPos
  dsimp only
  split_ifs with h1 h2
  · omega
  · exact G.leftAdlPos_lt F σ _
  · omega

/-- `upperRightRightPos` is always strictly less than `G.maxDegree + 1`. -/
lemma upperRightRightPos_lt [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) (rL rR : ℕ)
    (hrL : rL ≤ (G.leftNeighbors B).length)
    (σ : G.ChartStacking) (s : BarStacking rL rR) :
    G.upperRightRightPos F rf B rL rR σ s < G.maxDegree + 1 := by
  unfold upperRightRightPos
  dsimp only
  split_ifs with hne h
  · exact G.rightAdlPos_lt F σ _
  · have hlt := (s.posR ⟨0, h.2.1⟩).isLt
    have hdeg := G.length_left_add_right B
    have hmax := G.degree_le_maxDegree B
    omega
  · omega

/-- `upperRightCostPlus` depends on `σ` only through vertices in
`upperRightVerts rf B (b - rR)`. -/
lemma upperRightCostPlus_eq_of_eq_on [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) (rL rR : ℕ) (hrL : rL ≤ (G.leftNeighbors B).length)
    (hrR : rR ≤ (G.rightNeighbors B).length)
    {σ₁ σ₂ : G.ChartStacking} (s : BarStacking rL rR)
    (heq : ∀ u ∈ G.upperRightVerts rf B ((G.rightNeighbors B).length - rR), σ₁ u = σ₂ u) :
    G.upperRightCostPlus hF_dep rf B rL rR hrL hrR σ₁ s =
      G.upperRightCostPlus hF_dep rf B rL rR hrL hrR σ₂ s := by
  unfold upperRightCostPlus
  dsimp only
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
    · refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs with hpar
      · have hw_mem : (G.rightNeighbors B)[(G.rightNeighbors B).length - rR + u.val]'(by omega) ∈
            G.upperRightVerts rf B ((G.rightNeighbors B).length - rR) :=
          (G.mem_upperRightVerts rf B _).2
            ⟨⟨(G.rightNeighbors B).length - rR + u.val, by omega⟩,
              ⟨by dsimp; omega, hpar⟩, rf.self_mem_subtreeVerts _⟩
        rw [heq _ hw_mem]
      · rfl
  · split_ifs with h
    · have hmin_mem : (G.upperRightVerts rf B 1).min' h.2.2.2 ∈
          G.upperRightVerts rf B ((G.rightNeighbors B).length - rR) := by
        have hm := Finset.min'_mem _ h.2.2.2
        rw [G.mem_upperRightVerts] at hm ⊢
        obtain ⟨t, ⟨ht1, hpt⟩, hmt⟩ := hm
        exact ⟨t, ⟨by omega, hpt⟩, hmt⟩
      rw [G.leftAdlPos_eq_of_eq F (heq _ hmin_mem)]
    · rfl

/-- `upperRightLeftPos` depends on `σ` only on `upperRightVerts rf B (b - rR)`. -/
lemma upperRightLeftPos_eq_of_eq_on [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) (rR : ℕ) {σ₁ σ₂ : G.ChartStacking}
    (heq : ∀ u ∈ G.upperRightVerts rf B ((G.rightNeighbors B).length - rR), σ₁ u = σ₂ u) :
    G.upperRightLeftPos F rf B rR σ₁ = G.upperRightLeftPos F rf B rR σ₂ := by
  unfold upperRightLeftPos
  dsimp only
  split_ifs with h1 hne
  · rfl
  · exact G.leftAdlPos_eq_of_eq F (heq _ (Finset.min'_mem _ hne))
  · rfl

/-- `upperRightRightPos` depends on `σ` only on `upperRightVerts rf B (b - rR)`. -/
lemma upperRightRightPos_eq_of_eq_on [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) (rL rR : ℕ) {σ₁ σ₂ : G.ChartStacking}
    (s : BarStacking rL rR)
    (heq : ∀ u ∈ G.upperRightVerts rf B ((G.rightNeighbors B).length - rR), σ₁ u = σ₂ u) :
    G.upperRightRightPos F rf B rL rR σ₁ s = G.upperRightRightPos F rf B rL rR σ₂ s := by
  unfold upperRightRightPos
  dsimp only
  split_ifs with hne
  · exact G.rightAdlPos_eq_of_eq F (heq _ (Finset.max'_mem _ hne))
  · rfl
  · rfl

/-! ### 4. Step Cost Identities (`consL` and `consR`) -/

/-- Exact `consL` cost step (always independent for `P < B`). -/
lemma upperRightCostPlus_consL [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {rL rR : ℕ}
    (hrL1 : rL + 1 ≤ (G.leftNeighbors B).length) (hrR : rR ≤ (G.rightNeighbors B).length)
    (σ : G.ChartStacking) (s : BarStacking rL rR) :
    G.upperRightCostPlus hF_dep rf B (rL + 1) rR hrL1 hrR σ s.consL =
      G.upperRightCostPlus hF_dep rf B rL rR (Nat.le_of_succ_le hrL1) hrR σ s +
      G.indepBlockCostL B ⟨(G.leftNeighbors B).length - (rL + 1), by omega⟩
        ((G.rightNeighbors B).length - rR) := by
  unfold upperRightCostPlus
  dsimp only
  rw [Fin.sum_univ_succ]
  have hL_pos0 : (G.rightNeighbors B).length - rR + (s.consL.posL 0).val =
      (G.rightNeighbors B).length - rR := by
    rw [BarStacking.posL_consL_zero, add_zero]
  have hL_idx0 : (⟨(G.leftNeighbors B).length - (rL + 1) + (0 : Fin (rL + 1)).val, by omega⟩ :
      Fin (G.leftNeighbors B).length) =
      ⟨(G.leftNeighbors B).length - (rL + 1), by omega⟩ := Fin.ext (by simp)
  have hL_tail :
      ∑ t : Fin rL, G.indepBlockCostL B
          ⟨(G.leftNeighbors B).length - (rL + 1) + t.succ.val, by omega⟩
          ((G.rightNeighbors B).length - rR + (s.consL.posL t.succ).val) =
      ∑ t : Fin rL, G.indepBlockCostL B
          ⟨(G.leftNeighbors B).length - rL + t.val, by omega⟩
          ((G.rightNeighbors B).length - rR + (s.posL t).val) :=
    Finset.sum_congr rfl fun t _ => by
      rw [BarStacking.posL_consL_succ]
      congr 1; exact Fin.ext (by simp; omega)
  have hR_inv : ∀ u : Fin rR,
      (G.leftNeighbors B).length - (rL + 1) + (s.consL.posR u).val =
      (G.leftNeighbors B).length - rL + (s.posR u).val := fun u => by
    rw [BarStacking.posR_consL]; omega
  have hR_sum :
      (∑ u : Fin rR,
        let j := (G.rightNeighbors B).length - rR + u.val
        let w := (G.rightNeighbors B)[j]'(by omega)
        if hpar : rf.parent w = some B then
          have hBw := G.mem_rightNeighbors.1
            (List.getElem_mem (by omega : j < (G.rightNeighbors B).length))
          G.depEdgeLambda B w hBw.1 hBw.2
            ((G.leftNeighbors B).length - (rL + 1) + (s.consL.posR u).val)
            (G.parentBlockPosPlus hF_dep rf w B hpar (σ w))
        else
          G.indepBlockCostR B ⟨j, by omega⟩
            ((G.leftNeighbors B).length - (rL + 1) + (s.consL.posR u).val)) =
      ∑ u : Fin rR,
        let j := (G.rightNeighbors B).length - rR + u.val
        let w := (G.rightNeighbors B)[j]'(by omega)
        if hpar : rf.parent w = some B then
          have hBw := G.mem_rightNeighbors.1
            (List.getElem_mem (by omega : j < (G.rightNeighbors B).length))
          G.depEdgeLambda B w hBw.1 hBw.2
            ((G.leftNeighbors B).length - rL + (s.posR u).val)
            (G.parentBlockPosPlus hF_dep rf w B hpar (σ w))
        else
          G.indepBlockCostR B ⟨j, by omega⟩
            ((G.leftNeighbors B).length - rL + (s.posR u).val) :=
    Finset.sum_congr rfl fun u _ => by dsimp only; rw [hR_inv u]
  have hadl :
      (@dite _ ((G.rightNeighbors B).length - rR = 0 ∧ 0 < rR ∧ G.IsNonFAdl F B ∧
          (G.upperRightVerts rf B 1).Nonempty)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F B
          ((G.leftNeighbors B).length - (rL + 1) + (s.consL.posR ⟨0, h.2.1⟩).val)
          (G.leftAdlPos F σ ((G.upperRightVerts rf B 1).min' h.2.2.2)))
        (fun _ => 0)) =
      (@dite _ ((G.rightNeighbors B).length - rR = 0 ∧ 0 < rR ∧ G.IsNonFAdl F B ∧
          (G.upperRightVerts rf B 1).Nonempty)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F B
          ((G.leftNeighbors B).length - rL + (s.posR ⟨0, h.2.1⟩).val)
          (G.leftAdlPos F σ ((G.upperRightVerts rf B 1).min' h.2.2.2)))
        (fun _ => 0)) := by
    split_ifs with h
    · rw [hR_inv ⟨0, h.2.1⟩]
    · rfl
  rw [hL_idx0, hL_pos0, hL_tail, hR_sum, hadl]
  ring

/-- Cross-edge cost between a newly prepended right child `d = (rightNeighbors B)[j]` and
`upperRightVerts rf B (j + 1)`. -/
private lemma cross_edges_upperRight_child [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) (B : Fin n) {j : ℕ} (hj : j < (G.rightNeighbors B).length)
    (hpar : rf.parent (G.rightNeighbors B)[j] = some B)
    (hne : (G.upperRightVerts rf B (j + 1)).Nonempty) (σ : G.ChartStacking) :
    let d := (G.rightNeighbors B)[j]
    let ud := maxSubtree rf d
    let w := (G.upperRightVerts rf B (j + 1)).min' hne
    ∑ e ∈ G.depDirectedEdges.filter
        (fun e => e.1 ∈ rf.subtreeVerts d ∧ e.2 ∈ G.upperRightVerts rf B (j + 1)),
      G.edgeLengthOrZero σ e =
    G.seamAdlCost F ud (G.rightAdlPos F σ ud) (G.leftAdlPos F σ w) := by
  intro d ud w
  have hd_ch : d ∈ rf.children B := (rf.mem_children_iff B d).2 hpar
  have hBd : B < d := (G.mem_rightNeighbors.1 (List.getElem_mem hj)).1
  have hud_lt_w : ud < w :=
    G.rightChild_lt_upperRight hF_dep rf B hj hpar (maxSubtree_mem rf d) (Finset.min'_mem _ hne)
  have hud_lt_n : ud.val + 1 < n := by have : ud.val < w.val := hud_lt_w; omega
  let ud1 : Fin n := ⟨ud.val + 1, hud_lt_n⟩
  have hcross_sub : ∀ e ∈ G.depDirectedEdges.filter
      (fun e => e.1 ∈ rf.subtreeVerts d ∧ e.2 ∈ G.upperRightVerts rf B (j + 1)),
      e = (ud, ud1) ∧ G.IsNonFAdl F ud ∧ ud1 = w := by
    intro e he
    obtain ⟨hdep_e, he1, he2⟩ := Finset.mem_filter.1 he
    obtain ⟨hlt, hdep⟩ := G.mem_depDirectedEdges.1 hdep_e
    have he2_not : e.2 ∉ rf.subtreeVerts d :=
      Finset.disjoint_right.1 (G.disjoint_rightChild_upperRight hF_dep rf B hj hpar) he2
    have hnF : ¬ F.Adj e.1 e.2 := by
      intro hF
      rw [G.mem_upperRightVerts] at he2
      obtain ⟨t, ⟨hjt, hpt⟩, het⟩ := he2
      have hne_d : d ≠ (G.rightNeighbors B)[t.val] := fun h => by
        have := (List.nodup_iff_injective_getElem.1 (G.nodup_rightNeighbors B))
          (show (G.rightNeighbors B)[(⟨j, hj⟩ : Fin _).val] =
            (G.rightNeighbors B)[t.val] from h)
        have hv := congrArg Fin.val this; simp at hv; omega
      exact rf.not_adj_between_distinct_children hd_ch ((rf.mem_children_iff B _).2 hpt) hne_d
        he1 het hF
    have hbd := G.boundary_nonFAdl_of_convex hF_nadl hF_reach
      ⟨d, rf.self_mem_subtreeVerts d⟩
      (fun u hu => reachable_of_mem_subtreeVerts rf hu)
      (fun u hu v hv z hz h1 h2 => G.subtreeVerts_convex hF_dep rf hu hv hz h1 h2)
      he1 he2_not hdep hnF
    rcases hbd with ⟨_, hdn⟩ | ⟨he1_eq, hup⟩
    · have : e.1.val < e.2.val := hlt; omega
    · have he1_ud : e.1 = ud := he1_eq.trans (maxSubtree_eq rf d).symm
      have he2_ud1 : e.2 = ud1 := Fin.ext (by simp [ud1, ← he1_ud, hup])
      have hud1_eq_w : ud1 = w := by
        apply le_antisymm
        · change ud.val + 1 ≤ w.val; have : ud.val < w.val := hud_lt_w; omega
        · exact Finset.min'_le _ ud1 (he2_ud1 ▸ he2)
      refine ⟨Prod.ext he1_ud he2_ud1,
        (G.isNonFAdl_iff F ud).2 ⟨hud_lt_n, ?_, ?_⟩, hud1_eq_w⟩
      · refine G.adlGraph_adj_iff.2 ⟨?_, Or.inl rfl⟩
        change G.dependentGraph.Adj ud ud1; rw [← he1_ud, ← he2_ud1]; exact hdep
      · change ¬ F.Adj ud ud1; rw [← he1_ud, ← he2_ud1]; exact hnF
  by_cases hnf : G.IsNonFAdl F ud
  · obtain ⟨_, hadl, hnF⟩ := (G.isNonFAdl_iff F ud).1 hnf
    have hud1_reach : F.Reachable B ud1 :=
      (reachable_of_mem_subtreeVerts rf
        (rf.subtreeVerts_subset_of_parent hpar (maxSubtree_mem rf d))).trans
        (hF_reach ud ud1 (G.adlGraph_adj_iff.1 hadl).1)
    have hw_sub : w ∈ rf.subtreeVerts B := by
      have hm := Finset.min'_mem _ hne
      rw [G.mem_upperRightVerts] at hm
      obtain ⟨t, ⟨_, hpt⟩, hmt⟩ := hm
      exact rf.subtreeVerts_subset_of_parent hpt hmt
    have hud1_sub : ud1 ∈ rf.subtreeVerts B :=
      G.subtreeVerts_convex hF_dep rf
        (rf.subtreeVerts_subset_of_parent hpar (maxSubtree_mem rf d)) hw_sub hud1_reach
        (by change ud.val ≤ ud.val + 1; omega)
        (by change ud.val + 1 ≤ w.val; have : ud.val < w.val := hud_lt_w; omega)
    have hud1_mem : ud1 ∈ G.upperRightVerts rf B (j + 1) := by
      rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hud1_sub with heq | ⟨c, hc, huc⟩
      · have hBud : B < ud := G.child_subtreeVerts_gt hF_dep rf hd_ch hBd (maxSubtree_mem rf d)
        have : ud.val + 1 = B.val := congrArg Fin.val heq
        have : B.val < ud.val := hBud; omega
      · have hpc : rf.parent c = some B := (rf.mem_children_iff B c).1 hc
        have hadj : G.graph.Adj B c := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpc))
        have hBc : B < c := by
          have hBud : B < ud := G.child_subtreeVerts_gt hF_dep rf hd_ch hBd (maxSubtree_mem rf d)
          rcases lt_trichotomy c B with h1 | h1 | h1
          · have hlt := G.child_subtreeVerts_lt hF_dep rf hc h1 huc
            have : ud.val + 1 < B.val := hlt; have : B.val < ud.val := hBud; omega
          · exact (G.graph.ne_of_adj hadj h1.symm).elim
          · exact h1
        have hd_lt_c : d < c := by
          by_contra hge; push Not at hge
          by_cases heqc : c = d
          · subst heqc
            have hle := le_maxSubtree rf huc
            have : ud.val + 1 ≤ ud.val := hle; omega
          · have hlt' : c < d := lt_of_le_of_ne hge heqc
            have hlt'' := G.disjoint_subtreeVerts_lt hF_dep rf hc hd_ch hlt' huc
              (maxSubtree_mem rf d)
            have : ud.val + 1 < ud.val := hlt''; omega
        let t := G.rightIdx B c hBc hadj
        have hjt : j + 1 ≤ t.val := by
          by_contra hlt; push Not at hlt
          by_cases heqt : t.val = j
          · have : c = d := by rw [← G.getElem_rightIdx B c hBc hadj]; simp [t, d, heqt]
            exact lt_irrefl d (this ▸ hd_lt_c)
          · have hinc := (List.pairwise_iff_getElem.1 (G.pairwise_lt_rightNeighbors B))
              t.val j t.isLt hj (by omega)
            rw [G.getElem_rightIdx B c hBc hadj] at hinc
            exact lt_asymm hd_lt_c hinc
        refine (G.mem_upperRightVerts rf B (j + 1)).2 ⟨t, ⟨hjt, ?_⟩, ?_⟩
        · simpa [t, G.getElem_rightIdx] using hpc
        · simpa [t, G.getElem_rightIdx] using huc
    have hud1_eq_w : ud1 = w :=
      le_antisymm (by change ud.val + 1 ≤ w.val; have : ud.val < w.val := hud_lt_w; omega)
        (Finset.min'_le _ ud1 hud1_mem)
    have hsing : G.depDirectedEdges.filter
        (fun e => e.1 ∈ rf.subtreeVerts d ∧ e.2 ∈ G.upperRightVerts rf B (j + 1)) =
        {(ud, ud1)} := by
      ext e; simp only [Finset.mem_singleton]
      constructor
      · intro he; exact (hcross_sub e he).1
      · rintro rfl
        exact Finset.mem_filter.2 ⟨G.mem_depDirectedEdges.2
          ⟨by change ud.val < ud.val + 1; omega, (G.adlGraph_adj_iff.1 hadl).1⟩,
          maxSubtree_mem rf d, hud1_mem⟩
    rw [hsing, Finset.sum_singleton, ← hud1_eq_w,
      ← G.seamAdlCost_eq_edgeLengthOrZero hud_lt_n hadl hnF σ]
  · have hemp : G.depDirectedEdges.filter
        (fun e => e.1 ∈ rf.subtreeVerts d ∧ e.2 ∈ G.upperRightVerts rf B (j + 1)) = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]; intro he
      exact hnf (hcross_sub e he).2.1
    rw [hemp, Finset.sum_empty, G.seamAdlCost_neg hnf]

private lemma upperRight_consR_sumL_eq [DecidableRel G.graph.Adj] (B : Fin n) {rL rR : ℕ}
    (hrL : rL ≤ (G.leftNeighbors B).length) (hrR1 : rR + 1 ≤ (G.rightNeighbors B).length)
    (s : BarStacking rL rR) :
    ∑ t : Fin rL, G.indepBlockCostL B ⟨(G.leftNeighbors B).length - rL + t.val, by omega⟩
        ((G.rightNeighbors B).length - (rR + 1) + (s.consR.posL t).val) =
      ∑ t : Fin rL, G.indepBlockCostL B ⟨(G.leftNeighbors B).length - rL + t.val, by omega⟩
        ((G.rightNeighbors B).length - rR + (s.posL t).val) :=
  Finset.sum_congr rfl fun t _ => by rw [BarStacking.posL_consR]; congr 1; omega

private lemma upperRight_consR_tailR_eq [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F) (B : Fin n) {rL rR : ℕ}
    (hrR1 : rR + 1 ≤ (G.rightNeighbors B).length)
    (σ : G.ChartStacking) (s : BarStacking rL rR) :
    (∑ u : Fin rR,
      let j' := (G.rightNeighbors B).length - (rR + 1) + u.succ.val
      let w := (G.rightNeighbors B)[j']'(by omega)
      if hpar' : rf.parent w = some B then
        have hBw := G.mem_rightNeighbors.1
          (List.getElem_mem (by omega : j' < (G.rightNeighbors B).length))
        G.depEdgeLambda B w hBw.1 hBw.2
          ((G.leftNeighbors B).length - rL + (s.consR.posR u.succ).val)
          (G.parentBlockPosPlus hF_dep rf w B hpar' (σ w))
      else
        G.indepBlockCostR B ⟨j', by omega⟩
          ((G.leftNeighbors B).length - rL + (s.consR.posR u.succ).val)) =
    ∑ u : Fin rR,
      let j' := (G.rightNeighbors B).length - rR + u.val
      let w := (G.rightNeighbors B)[j']'(by omega)
      if hpar' : rf.parent w = some B then
        have hBw := G.mem_rightNeighbors.1
          (List.getElem_mem (by omega : j' < (G.rightNeighbors B).length))
        G.depEdgeLambda B w hBw.1 hBw.2
          ((G.leftNeighbors B).length - rL + (s.posR u).val)
          (G.parentBlockPosPlus hF_dep rf w B hpar' (σ w))
      else
        G.indepBlockCostR B ⟨j', by omega⟩
          ((G.leftNeighbors B).length - rL + (s.posR u).val) :=
  Finset.sum_congr rfl fun u _ => by
    have hj_eq : (G.rightNeighbors B).length - (rR + 1) + u.succ.val =
        (G.rightNeighbors B).length - rR + u.val := by simp; omega
    dsimp only; rw [BarStacking.posR_consR_succ]
    have hfn : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < (G.rightNeighbors B).length)
        (hk₂ : k₂ < (G.rightNeighbors B).length), k₁ = k₂ →
        (if hpar' : rf.parent ((G.rightNeighbors B)[k₁]'hk₁) = some B then
          have hBw := G.mem_rightNeighbors.1 (List.getElem_mem hk₁)
          G.depEdgeLambda B ((G.rightNeighbors B)[k₁]'hk₁) hBw.1 hBw.2
            ((G.leftNeighbors B).length - rL + (s.posR u).val)
            (G.parentBlockPosPlus hF_dep rf _ B hpar' (σ _))
        else
          G.indepBlockCostR B ⟨k₁, hk₁⟩ ((G.leftNeighbors B).length - rL + (s.posR u).val)) =
        (if hpar' : rf.parent ((G.rightNeighbors B)[k₂]'hk₂) = some B then
          have hBw := G.mem_rightNeighbors.1 (List.getElem_mem hk₂)
          G.depEdgeLambda B ((G.rightNeighbors B)[k₂]'hk₂) hBw.1 hBw.2
            ((G.leftNeighbors B).length - rL + (s.posR u).val)
            (G.parentBlockPosPlus hF_dep rf _ B hpar' (σ _))
        else
          G.indepBlockCostR B ⟨k₂, hk₂⟩
            ((G.leftNeighbors B).length - rL + (s.posR u).val)) := by
      rintro k _ hk₁ hk₂ rfl; rfl
    exact hfn _ _ _ _ hj_eq

private lemma upperRight_consR_head [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F) (B : Fin n) {rL rR : ℕ}
    (hrR1 : rR + 1 ≤ (G.rightNeighbors B).length)
    (σ : G.ChartStacking) (s : BarStacking rL rR) :
    let j := (G.rightNeighbors B).length - (rR + 1)
    let d := (G.rightNeighbors B)[j]
    have hBd := G.mem_rightNeighbors.1
      (List.getElem_mem (by omega : j < (G.rightNeighbors B).length))
    (let j' := j + (0 : Fin (rR + 1)).val
     let w := (G.rightNeighbors B)[j']'(by omega)
     if hpar' : rf.parent w = some B then
       have hBw := G.mem_rightNeighbors.1
         (List.getElem_mem (by omega : j' < (G.rightNeighbors B).length))
       G.depEdgeLambda B w hBw.1 hBw.2
         ((G.leftNeighbors B).length - rL + (s.consR.posR 0).val)
         (G.parentBlockPosPlus hF_dep rf w B hpar' (σ w))
     else
       G.indepBlockCostR B ⟨j', by omega⟩
         ((G.leftNeighbors B).length - rL + (s.consR.posR 0).val)) =
    if hpar : rf.parent d = some B then
      G.depEdgeLambda B d hBd.1 hBd.2 ((G.leftNeighbors B).length - rL)
        (G.parentBlockPosPlus hF_dep rf d B hpar (σ d))
    else
      G.indepBlockCostR B ⟨j, by omega⟩ ((G.leftNeighbors B).length - rL) := by
  intro j d hBd; dsimp only
  rw [BarStacking.posR_consR_zero, add_zero]
  by_cases hpar : rf.parent d = some B
  · rw [dite_eq_left (by simpa using hpar), dite_eq_left hpar]
    have hfn : ∀ (k : ℕ) (hk : k < (G.rightNeighbors B).length) (heq : k = j)
        (hp : rf.parent ((G.rightNeighbors B)[k]'hk) = some B),
        have hBw := G.mem_rightNeighbors.1 (List.getElem_mem hk)
        G.depEdgeLambda B ((G.rightNeighbors B)[k]'hk) hBw.1 hBw.2
          ((G.leftNeighbors B).length - rL) (G.parentBlockPosPlus hF_dep rf _ B hp (σ _)) =
        G.depEdgeLambda B d hBd.1 hBd.2 ((G.leftNeighbors B).length - rL)
          (G.parentBlockPosPlus hF_dep rf d B hpar (σ d)) := by
      rintro _ hk rfl hp; rfl
    exact hfn _ _ (Nat.add_zero j) _
  · rw [dite_eq_right (by simpa using hpar), dite_eq_right hpar]
    congr 1

/-- Exact `consR` cost step when `r_{b - (rR + 1)}` is an `F`-child `d` of `B` and
`upperRightVerts rf B (b - rR)` is nonempty. -/
lemma upperRightCostPlus_consR_child_nonempty [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) (B : Fin n) {rL rR : ℕ}
    (hrL : rL ≤ (G.leftNeighbors B).length) (hrR1 : rR + 1 ≤ (G.rightNeighbors B).length)
    (hpar : rf.parent (G.rightNeighbors B)[(G.rightNeighbors B).length - (rR + 1)] = some B)
    (hne : (G.upperRightVerts rf B ((G.rightNeighbors B).length - rR)).Nonempty)
    (σ : G.ChartStacking) (s : BarStacking rL rR) :
    let j := (G.rightNeighbors B).length - (rR + 1)
    let d := (G.rightNeighbors B)[j]
    have hBd := G.mem_rightNeighbors.1
      (List.getElem_mem (by omega : j < (G.rightNeighbors B).length))
    G.upperRightCostPlus hF_dep rf B rL (rR + 1) hrL hrR1 σ s.consR =
      G.upperRightCostPlus hF_dep rf B rL rR hrL (Nat.le_of_succ_le hrR1) σ s +
      G.subtreeCostPlus rf d σ +
      G.depEdgeLambda B d hBd.1 hBd.2 ((G.leftNeighbors B).length - rL)
        (G.parentBlockPosPlus hF_dep rf d B hpar (σ d)) +
      G.seamAdlCost F (maxSubtree rf d) (G.rightAdlPos F σ (maxSubtree rf d))
        (G.leftAdlPos F σ ((G.upperRightVerts rf B ((G.rightNeighbors B).length -
          rR)).min' hne)) := by
  intro j d hBd
  have hj1 : j + 1 = (G.rightNeighbors B).length - rR := by omega
  have hU_eq : G.upperRightVerts rf B j =
      rf.subtreeVerts d ∪ G.upperRightVerts rf B ((G.rightNeighbors B).length - rR) := by
    rw [← hj1]; exact G.upperRightVerts_pred_of_child rf B (by omega) hpar
  have hlt : ∀ x ∈ rf.subtreeVerts d,
      ∀ y ∈ G.upperRightVerts rf B ((G.rightNeighbors B).length - rR), x < y := fun _ hx _ hy =>
    G.rightChild_lt_upperRight hF_dep rf B (by omega) hpar hx (hj1 ▸ hy)
  have hdisj : Disjoint (rf.subtreeVerts d)
      (G.upperRightVerts rf B ((G.rightNeighbors B).length - rR)) :=
    hj1 ▸ G.disjoint_rightChild_upperRight hF_dep rf B (by omega) hpar
  have hcross : ∑ e ∈ G.depDirectedEdges.filter
      (fun e => e.1 ∈ rf.subtreeVerts d ∧
        e.2 ∈ G.upperRightVerts rf B ((G.rightNeighbors B).length - rR)),
      G.edgeLengthOrZero σ e =
      G.seamAdlCost F (maxSubtree rf d) (G.rightAdlPos F σ (maxSubtree rf d))
        (G.leftAdlPos F σ ((G.upperRightVerts rf B ((G.rightNeighbors B).length -
          rR)).min' hne)) := by
    simpa only [d, j, hj1] using
      G.cross_edges_upperRight_child hF_nadl hF_dep hF_reach rf B (by omega) hpar (hj1 ▸ hne) σ
  have hnot_adl_new : ¬ (j = 0 ∧ 0 < rR + 1 ∧ G.IsNonFAdl F B ∧
      (G.upperRightVerts rf B 1).Nonempty) := by
    rintro ⟨hj0, _, hnfB, _⟩
    obtain ⟨hB_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F B).1 hnfB
    obtain ⟨hlen, hget0⟩ := G.getElem_rightNeighbors_zero_of_succ
      (G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1)
    have hd_eq : d = ⟨B.val + 1, hB_lt⟩ := by
      have : d = (G.rightNeighbors B)[0]'hlen := by simp only [d, hj0]
      rw [this, hget0]
    exact hnF (hd_eq ▸ rf.adj_of_parent hpar)
  have hnot_adl_old : ¬ ((G.rightNeighbors B).length - rR = 0 ∧ 0 < rR ∧ G.IsNonFAdl F B ∧
      (G.upperRightVerts rf B 1).Nonempty) := by
    rintro ⟨h0, _, _, _⟩; omega
  rw [G.subtreeCostPlus_eq]; unfold upperRightCostPlus; dsimp only
  rw [hU_eq, Finset.sum_union hdisj,
    G.sum_depEdgesIn_union_of_lt hlt σ, Fin.sum_univ_succ,
    dite_eq_right hnot_adl_new, dite_eq_right hnot_adl_old]
  have hL_sum := G.upperRight_consR_sumL_eq B hrL hrR1 s
  have hR_tail := G.upperRight_consR_tailR_eq hF_dep rf B hrR1 σ s
  have hR_head := (G.upperRight_consR_head hF_dep rf B hrR1 σ s).trans (dite_eq_left hpar)
  rw [hL_sum, hR_head, hR_tail, hcross]
  ring

/-- Exact `consR` cost step when `r_{b - (rR + 1)}` is the first `F`-child (`upperRightVerts rf B
(b - rR) = ∅`). -/
lemma upperRightCostPlus_consR_child_empty [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {rL rR : ℕ}
    (hrL : rL ≤ (G.leftNeighbors B).length) (hrR1 : rR + 1 ≤ (G.rightNeighbors B).length)
    (hpar : rf.parent (G.rightNeighbors B)[(G.rightNeighbors B).length - (rR + 1)] = some B)
    (hemp : G.upperRightVerts rf B ((G.rightNeighbors B).length - rR) = ∅)
    (σ : G.ChartStacking) (s : BarStacking rL rR) :
    let j := (G.rightNeighbors B).length - (rR + 1)
    let d := (G.rightNeighbors B)[j]
    have hBd := G.mem_rightNeighbors.1
      (List.getElem_mem (by omega : j < (G.rightNeighbors B).length))
    G.upperRightCostPlus hF_dep rf B rL (rR + 1) hrL hrR1 σ s.consR =
      G.upperRightCostPlus hF_dep rf B rL rR hrL (Nat.le_of_succ_le hrR1) σ s +
      G.subtreeCostPlus rf d σ +
      G.depEdgeLambda B d hBd.1 hBd.2 ((G.leftNeighbors B).length - rL)
        (G.parentBlockPosPlus hF_dep rf d B hpar (σ d)) := by
  intro j d hBd
  have hj1 : j + 1 = (G.rightNeighbors B).length - rR := by omega
  have hU_eq : G.upperRightVerts rf B j = rf.subtreeVerts d := by
    rw [G.upperRightVerts_pred_of_child rf B (by omega) hpar, hj1, hemp, Finset.union_empty]
  have hnot_adl_new : ¬ (j = 0 ∧ 0 < rR + 1 ∧ G.IsNonFAdl F B ∧
      (G.upperRightVerts rf B 1).Nonempty) := by
    rintro ⟨hj0, _, hnfB, _⟩
    obtain ⟨hB_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F B).1 hnfB
    obtain ⟨hlen, hget0⟩ := G.getElem_rightNeighbors_zero_of_succ
      (G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1)
    have hd_eq : d = ⟨B.val + 1, hB_lt⟩ := by
      have : d = (G.rightNeighbors B)[0]'hlen := by simp only [d, hj0]
      rw [this, hget0]
    exact hnF (hd_eq ▸ rf.adj_of_parent hpar)
  have hnot_adl_old : ¬ ((G.rightNeighbors B).length - rR = 0 ∧ 0 < rR ∧ G.IsNonFAdl F B ∧
      (G.upperRightVerts rf B 1).Nonempty) := by
    rintro ⟨h0, _, _, _⟩; omega
  rw [G.subtreeCostPlus_eq]; unfold upperRightCostPlus; dsimp only
  rw [hU_eq, hemp, G.depEdgesIn_empty,
    Finset.sum_empty, Finset.sum_empty, Fin.sum_univ_succ,
    dite_eq_right hnot_adl_new, dite_eq_right hnot_adl_old]
  have hL_sum := G.upperRight_consR_sumL_eq B hrL hrR1 s
  have hR_tail := G.upperRight_consR_tailR_eq hF_dep rf B hrR1 σ s
  have hR_head := (G.upperRight_consR_head hF_dep rf B hrR1 σ s).trans (dite_eq_left hpar)
  rw [hL_sum, hR_head, hR_tail]
  ring

/-- Exact `consR` cost step when `r_{b - (rR + 1)}` is NOT an `F`-child of `B`. -/
lemma upperRightCostPlus_consR_not_child [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {rL rR : ℕ}
    (hrL : rL ≤ (G.leftNeighbors B).length) (hrR1 : rR + 1 ≤ (G.rightNeighbors B).length)
    (hpar : rf.parent (G.rightNeighbors B)[(G.rightNeighbors B).length - (rR + 1)] ≠ some B)
    (σ : G.ChartStacking) (s : BarStacking rL rR) :
    let j := (G.rightNeighbors B).length - (rR + 1)
    G.upperRightCostPlus hF_dep rf B rL (rR + 1) hrL hrR1 σ s.consR =
      G.upperRightCostPlus hF_dep rf B rL rR hrL (Nat.le_of_succ_le hrR1) σ s +
      G.indepBlockCostR B ⟨j, by omega⟩ ((G.leftNeighbors B).length - rL) +
      (@dite _ (j = 0 ∧ G.IsNonFAdl F B ∧ (G.upperRightVerts rf B 1).Nonempty)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F B ((G.leftNeighbors B).length - rL)
          (G.leftAdlPos F σ ((G.upperRightVerts rf B 1).min' h.2.2)))
        (fun _ => 0)) := by
  intro j
  have hj1 : j + 1 = (G.rightNeighbors B).length - rR := by omega
  have hU_eq : G.upperRightVerts rf B j =
    G.upperRightVerts rf B ((G.rightNeighbors B).length - rR) :=
    hj1 ▸ G.upperRightVerts_pred_of_not_child rf B (by omega) hpar
  have hnot_adl_old : ¬ ((G.rightNeighbors B).length - rR = 0 ∧ 0 < rR ∧ G.IsNonFAdl F B ∧
      (G.upperRightVerts rf B 1).Nonempty) := by
    rintro ⟨h0, _, _, _⟩; omega
  unfold upperRightCostPlus; dsimp only
  rw [hU_eq, Fin.sum_univ_succ, dite_eq_right hnot_adl_old]
  have hL_sum := G.upperRight_consR_sumL_eq B hrL hrR1 s
  have hR_tail := G.upperRight_consR_tailR_eq hF_dep rf B hrR1 σ s
  have hR_head := (G.upperRight_consR_head hF_dep rf B hrR1 σ s).trans (dite_eq_right hpar)
  have hadl :
      (@dite _ (j = 0 ∧ 0 < rR + 1 ∧ G.IsNonFAdl F B ∧ (G.upperRightVerts rf B 1).Nonempty)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F B
          ((G.leftNeighbors B).length - rL + (s.consR.posR ⟨0, h.2.1⟩).val)
          (G.leftAdlPos F σ ((G.upperRightVerts rf B 1).min' h.2.2.2)))
        (fun _ => 0)) =
      (@dite _ (j = 0 ∧ G.IsNonFAdl F B ∧ (G.upperRightVerts rf B 1).Nonempty)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F B ((G.leftNeighbors B).length - rL)
          (G.leftAdlPos F σ ((G.upperRightVerts rf B 1).min' h.2.2)))
        (fun _ => 0)) := by
    by_cases h1 : j = 0 ∧ G.IsNonFAdl F B ∧ (G.upperRightVerts rf B 1).Nonempty
    · have h2 : j = 0 ∧ 0 < rR + 1 ∧ G.IsNonFAdl F B ∧ (G.upperRightVerts rf B 1).Nonempty :=
        ⟨h1.1, Nat.succ_pos rR, h1.2⟩
      rw [dite_eq_left h2, dite_eq_left h1]
      change G.seamAdlCost F B ((G.leftNeighbors B).length - rL + (s.consR.posR 0).val) _ = _
      rw [BarStacking.posR_consR_zero, add_zero]
    · have h2 : ¬ (j = 0 ∧ 0 < rR + 1 ∧ G.IsNonFAdl F B ∧
          (G.upperRightVerts rf B 1).Nonempty) := fun h => h1 ⟨h.1, h.2.2⟩
      rw [dite_eq_right h2, dite_eq_right h1]
  rw [hL_sum, hR_head, hR_tail, hadl]
  ring


end LinkedBarChart

end Papers.arxiv_2511_16812
