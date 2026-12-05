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

public import Papers.arxiv_2511_16812.ForestPlusStructure
public import Papers.arxiv_2511_16812.WithTopDP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semantic Subproblem Decomposition for Theorem 2 (`ForestPlusSem`)

Defines the exact semantic objective values for Section 4 of `arXiv:2511.16812` on any maximal
spanning forest `F` of `G.dependentGraph` extending `G.nadlGraph` (`rf : RootedForest F`):

- `IsNonFAdl`, `seamAdlCost`, `leftAdlPos`, `rightAdlPos`: boundary non-`F` ADL positions and
  crossing cost `λ(e, x, y)`.
- `subtreeCostPlus`, `subtreeOptPlus`: exact subtree cost and boundary-parameterized optimum
  `P(B, k, l, r)` in `WithTop ℝ`, together with the root decomposition
  `totalVerticalLength_eq_sum_roots_plus` and `minVerticalLength_eq_sum_roots_plus`.
- `lowerCostPlus`, `lowerOptPlus`, `upperRightCostPlus`, `upperRightOptPlus`,
  `upperLeftCostPlus`, `upperLeftOptPlus`: semantic definitions of `D_↓`, `D_↑` (for `P < B` and
  `B < P`), their step recurrences, and the parent-split merge identities.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2511_16812

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-! ### 1. Non-`F` ADLs, Boundary Positions, and Subtree Extremes -/

/-- Whether `{u, u + 1}` is a non-`F` adjacent dependent link (ADL) of `G`. -/
def IsNonFAdl [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n)) (u : Fin n) : Prop :=
  ∃ h : u.val + 1 < n, G.adlGraph.Adj u ⟨u.val + 1, h⟩ ∧ ¬ F.Adj u ⟨u.val + 1, h⟩

/-- Unfolding characterization of `IsNonFAdl`. -/
lemma isNonFAdl_iff [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n)) (u : Fin n) :
    G.IsNonFAdl F u ↔
      ∃ h : u.val + 1 < n, G.adlGraph.Adj u ⟨u.val + 1, h⟩ ∧ ¬ F.Adj u ⟨u.val + 1, h⟩ := by
  unfold IsNonFAdl; rfl

/-- Whether `{v - 1, v}` is a non-`F` ADL entering `v` from the left. -/
def IsNonFAdlLeft [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∃ h : 0 < v.val, G.IsNonFAdl F ⟨v.val - 1, by omega⟩

/-- Unfolding characterization of `IsNonFAdlLeft`. -/
lemma isNonFAdlLeft_iff [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n)) (v : Fin n) :
    G.IsNonFAdlLeft F v ↔ ∃ h : 0 < v.val, G.IsNonFAdl F ⟨v.val - 1, by omega⟩ := by
  unfold IsNonFAdlLeft; rfl

/-- If `{u, u + 1}` is a graph edge, then `u + 1` is at index `0` of `R_u`. -/
lemma getElem_rightNeighbors_zero_of_succ [DecidableRel G.graph.Adj]
    {u : Fin n} {h : u.val + 1 < n} (hadj : G.graph.Adj u ⟨u.val + 1, h⟩) :
    ∃ hlen : 0 < (G.rightNeighbors u).length,
      (G.rightNeighbors u)[0]'hlen = ⟨u.val + 1, h⟩ := by
  have hlt : u < ⟨u.val + 1, h⟩ := by change u.val < u.val + 1; omega
  have hmem : (⟨u.val + 1, h⟩ : Fin n) ∈ G.rightNeighbors u := G.mem_rightNeighbors.2 ⟨hlt, hadj⟩
  have hlen : 0 < (G.rightNeighbors u).length := List.length_pos_of_mem hmem
  refine ⟨hlen, ?_⟩
  have h0_mem : (G.rightNeighbors u)[0]'hlen ∈ G.rightNeighbors u := List.getElem_mem hlen
  have h0_gt : u < (G.rightNeighbors u)[0]'hlen := (G.mem_rightNeighbors.1 h0_mem).1
  let q := G.rightIdx u ⟨u.val + 1, h⟩ hlt hadj
  by_cases hq0 : q.val = 0
  · have hget := G.getElem_rightIdx u ⟨u.val + 1, h⟩ hlt hadj
    simpa [q, hq0] using hget
  · have hinc := (List.pairwise_iff_getElem.1 (G.pairwise_lt_rightNeighbors u)) 0 q.val hlen q.isLt
      (by omega)
    rw [G.getElem_rightIdx u ⟨u.val + 1, h⟩ hlt hadj] at hinc
    have h1 : u.val < ((G.rightNeighbors u)[0]'hlen).val := h0_gt
    have h2 : ((G.rightNeighbors u)[0]'hlen).val < u.val + 1 := hinc
    omega

/-- If `{u, u + 1}` is a graph edge, then `u` is at index `0` of `L_{u+1}`. -/
lemma getElem_leftNeighbors_zero_of_succ [DecidableRel G.graph.Adj]
    {u : Fin n} {h : u.val + 1 < n} (hadj : G.graph.Adj u ⟨u.val + 1, h⟩) :
    ∃ hlen : 0 < (G.leftNeighbors ⟨u.val + 1, h⟩).length,
      (G.leftNeighbors ⟨u.val + 1, h⟩)[0]'hlen = u := by
  have hlt : u < ⟨u.val + 1, h⟩ := by change u.val < u.val + 1; omega
  have hmem : u ∈ G.leftNeighbors ⟨u.val + 1, h⟩ := G.mem_leftNeighbors.2 ⟨hlt, hadj⟩
  have hlen : 0 < (G.leftNeighbors ⟨u.val + 1, h⟩).length := List.length_pos_of_mem hmem
  refine ⟨hlen, ?_⟩
  have h0_mem : (G.leftNeighbors ⟨u.val + 1, h⟩)[0]'hlen ∈ G.leftNeighbors ⟨u.val + 1, h⟩ :=
    List.getElem_mem hlen
  have h0_lt : (G.leftNeighbors ⟨u.val + 1, h⟩)[0]'hlen < ⟨u.val + 1, h⟩ :=
    (G.mem_leftNeighbors.1 h0_mem).1
  let p := G.leftIdx u ⟨u.val + 1, h⟩ hlt hadj
  by_cases hp0 : p.val = 0
  · have hget := G.getElem_leftIdx u ⟨u.val + 1, h⟩ hlt hadj
    simpa [p, hp0] using hget
  · have hdec := (List.pairwise_iff_getElem.1 (G.pairwise_gt_leftNeighbors ⟨u.val + 1, h⟩))
      0 p.val hlen p.isLt (by omega)
    rw [G.getElem_leftIdx u ⟨u.val + 1, h⟩ hlt hadj] at hdec
    have h1 : ((G.leftNeighbors ⟨u.val + 1, h⟩)[0]'hlen).val < u.val + 1 := h0_lt
    have h2 : u.val < ((G.leftNeighbors ⟨u.val + 1, h⟩)[0]'hlen).val := hdec
    omega

/-- Crossing cost of the non-`F` ADL `{u, u + 1}` (or `0` if `{u, u + 1}` is not a non-`F` ADL). -/
noncomputable def seamAdlCost [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n))
    (u : Fin n) (x y : ℕ) : ℝ :=
  @dite _ (G.IsNonFAdl F u) (Classical.propDecidable _)
    (fun h =>
      have hu : u.val + 1 < n := h.choose
      have hadl : G.adlGraph.Adj u ⟨u.val + 1, hu⟩ := h.choose_spec.1
      G.depEdgeLambda u ⟨u.val + 1, hu⟩ (by change u.val < u.val + 1; omega)
        (G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1) x y)
    (fun _ => 0)

/-- When `{u, u + 1}` is a non-`F` ADL, `seamAdlCost` equals `depEdgeLambda`. -/
lemma seamAdlCost_pos [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)} {u : Fin n}
    (hu : u.val + 1 < n) (hadl : G.adlGraph.Adj u ⟨u.val + 1, hu⟩)
    (hnF : ¬ F.Adj u ⟨u.val + 1, hu⟩) (x y : ℕ) :
    G.seamAdlCost F u x y =
      G.depEdgeLambda u ⟨u.val + 1, hu⟩ (by change u.val < u.val + 1; omega)
        (G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1) x y := by
  unfold seamAdlCost
  rw [dite_eq_left ⟨hu, hadl, hnF⟩]

/-- When `{u, u + 1}` is not a non-`F` ADL, `seamAdlCost` is `0`. -/
lemma seamAdlCost_neg [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)} {u : Fin n}
    (h : ¬ G.IsNonFAdl F u) (x y : ℕ) :
    G.seamAdlCost F u x y = 0 := by
  unfold seamAdlCost
  rw [dite_eq_right h]

/-- Right-endpoint position of the non-`F` ADL `{u, u + 1}` in bar `u` (`0` if none exists). -/
noncomputable def rightAdlPos [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n))
    (σ : G.ChartStacking) (u : Fin n) : ℕ :=
  @dite _ (G.IsNonFAdl F u) (Classical.propDecidable _)
    (fun h =>
      have hadj : G.graph.Adj u ⟨u.val + 1, h.choose⟩ :=
        G.dependentGraph_le (G.adlGraph_adj_iff.1 h.choose_spec.1).1
      ((σ u).posR ⟨0, (G.getElem_rightNeighbors_zero_of_succ hadj).choose⟩).val)
    (fun _ => 0)

/-- Left-endpoint position of the non-`F` ADL `{v - 1, v}` in bar `v` (`0` if none exists). -/
noncomputable def leftAdlPos [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n))
    (σ : G.ChartStacking) (v : Fin n) : ℕ :=
  @dite _ (G.IsNonFAdlLeft F v) (Classical.propDecidable _)
    (fun h =>
      have hsub : (⟨v.val - 1, by omega⟩ : Fin n).val + 1 < n := by
        have hv0 := h.choose
        change v.val - 1 + 1 < n
        omega
      have hv_eq : (⟨(⟨v.val - 1, by omega⟩ : Fin n).val + 1, hsub⟩ : Fin n) = v :=
        Fin.ext (by have := h.choose; simp; omega)
      have hadj : G.graph.Adj ⟨v.val - 1, by omega⟩
          ⟨(⟨v.val - 1, by omega⟩ : Fin n).val + 1, hsub⟩ :=
        G.dependentGraph_le (G.adlGraph_adj_iff.1 h.choose_spec.choose_spec.1).1
      have hlen : 0 < (G.leftNeighbors v).length := by
        rw [← hv_eq]; exact (G.getElem_leftNeighbors_zero_of_succ hadj).choose
      ((σ v).posL ⟨0, hlen⟩).val)
    (fun _ => 0)

/-- `rightAdlPos` is always strictly less than `G.maxDegree + 1`. -/
lemma rightAdlPos_lt [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n))
    (σ : G.ChartStacking) (u : Fin n) :
    G.rightAdlPos F σ u < G.maxDegree + 1 := by
  unfold rightAdlPos
  split_ifs with h
  · exact lt_of_lt_of_le (Fin.isLt _) (by
      have hdeg := G.length_left_add_right u
      have hmax := G.degree_le_maxDegree u
      omega)
  · omega

/-- `leftAdlPos` is always strictly less than `G.maxDegree + 1`. -/
lemma leftAdlPos_lt [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n))
    (σ : G.ChartStacking) (v : Fin n) :
    G.leftAdlPos F σ v < G.maxDegree + 1 := by
  unfold leftAdlPos
  split_ifs with h
  · exact lt_of_lt_of_le (Fin.isLt _) (by
      have hdeg := G.length_left_add_right v
      have hmax := G.degree_le_maxDegree v
      omega)
  · omega

/-- `rightAdlPos` depends on `σ` only at vertex `u`. -/
lemma rightAdlPos_eq_of_eq [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n))
    {σ₁ σ₂ : G.ChartStacking} {u : Fin n} (heq : σ₁ u = σ₂ u) :
    G.rightAdlPos F σ₁ u = G.rightAdlPos F σ₂ u := by
  unfold rightAdlPos; split_ifs <;> simp [heq]

/-- `leftAdlPos` depends on `σ` only at vertex `v`. -/
lemma leftAdlPos_eq_of_eq [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n))
    {σ₁ σ₂ : G.ChartStacking} {v : Fin n} (heq : σ₁ v = σ₂ v) :
    G.leftAdlPos F σ₁ v = G.leftAdlPos F σ₂ v := by
  unfold leftAdlPos; split_ifs <;> simp [heq]

/-- `rightAdlPos` equals `0` when `{u, u + 1}` is not a non-`F` ADL. -/
lemma rightAdlPos_eq_zero_of_not [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    {u : Fin n} (h : ¬ G.IsNonFAdl F u) (σ : G.ChartStacking) :
    G.rightAdlPos F σ u = 0 := by
  unfold rightAdlPos; exact dite_eq_right h

/-- `leftAdlPos` equals `0` when `{v - 1, v}` is not a non-`F` ADL. -/
lemma leftAdlPos_eq_zero_of_not [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    {v : Fin n} (h : ¬ G.IsNonFAdlLeft F v) (σ : G.ChartStacking) :
    G.leftAdlPos F σ v = 0 := by
  unfold leftAdlPos; exact dite_eq_right h

/-- When `{u, u + 1}` is a non-`F` ADL, `rightAdlPos` is `(σ u).posR ⟨0, hlen⟩`. -/
lemma rightAdlPos_eq_posR_zero [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    {u : Fin n} (hnf : G.IsNonFAdl F u) (hlen : 0 < (G.rightNeighbors u).length)
    (σ : G.ChartStacking) :
    G.rightAdlPos F σ u = ((σ u).posR ⟨0, hlen⟩).val := by
  unfold rightAdlPos; rw [dite_eq_left hnf]

/-- When `{v - 1, v}` is a non-`F` ADL, `leftAdlPos` is `(σ v).posL ⟨0, hlen⟩`. -/
lemma leftAdlPos_eq_posL_zero [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    {v : Fin n} (hnfl : G.IsNonFAdlLeft F v) (hlen : 0 < (G.leftNeighbors v).length)
    (σ : G.ChartStacking) :
    G.leftAdlPos F σ v = ((σ v).posL ⟨0, hlen⟩).val := by
  unfold leftAdlPos; rw [dite_eq_left hnfl]

/-- When `{u, u + 1}` is a non-`F` ADL, `seamAdlCost F u (rightAdlPos σ u) (leftAdlPos σ (u+1))`
equals `G.edgeLengthOrZero σ (u, u + 1)`. -/
lemma seamAdlCost_eq_edgeLengthOrZero [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    {u : Fin n} (hu : u.val + 1 < n) (hadl : G.adlGraph.Adj u ⟨u.val + 1, hu⟩)
    (hnF : ¬ F.Adj u ⟨u.val + 1, hu⟩) (σ : G.ChartStacking) :
    G.seamAdlCost F u (G.rightAdlPos F σ u) (G.leftAdlPos F σ ⟨u.val + 1, hu⟩) =
      G.edgeLengthOrZero σ (u, ⟨u.val + 1, hu⟩) := by
  have hnf : G.IsNonFAdl F u := ⟨hu, hadl, hnF⟩
  have hnfl : G.IsNonFAdlLeft F ⟨u.val + 1, hu⟩ := ⟨by simp, by simpa using hnf⟩
  have hadj : G.graph.Adj u ⟨u.val + 1, hu⟩ := G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1
  have hlt : u < ⟨u.val + 1, hu⟩ := by change u.val < u.val + 1; omega
  rw [G.seamAdlCost_pos hu hadl hnF, G.edgeLengthOrZero_eq_depEdgeLambda σ hlt hadj]
  have hr : G.rightAdlPos F σ u = ((σ u).posR (G.rightIdx u ⟨u.val + 1, hu⟩ hlt hadj)).val := by
    unfold rightAdlPos
    rw [dite_eq_left hnf]
    obtain ⟨hlen, hget⟩ := G.getElem_rightNeighbors_zero_of_succ hadj
    have h0 : G.rightIdx u ⟨u.val + 1, hu⟩ hlt hadj = ⟨0, hlen⟩ := by
      have hget' := G.getElem_rightIdx u ⟨u.val + 1, hu⟩ hlt hadj
      exact (List.nodup_iff_injective_getElem.1 (G.nodup_rightNeighbors u))
        (hget'.trans hget.symm : (G.rightNeighbors u)[(G.rightIdx u ⟨u.val + 1, hu⟩ hlt hadj).val] =
          (G.rightNeighbors u)[(⟨0, hlen⟩ : Fin _).val])
    rw [h0]
  have hl : G.leftAdlPos F σ ⟨u.val + 1, hu⟩ =
      ((σ ⟨u.val + 1, hu⟩).posL (G.leftIdx u ⟨u.val + 1, hu⟩ hlt hadj)).val := by
    unfold leftAdlPos
    rw [dite_eq_left hnfl]
    obtain ⟨hlen, hget⟩ := G.getElem_leftNeighbors_zero_of_succ hadj
    have h0 : G.leftIdx u ⟨u.val + 1, hu⟩ hlt hadj = ⟨0, hlen⟩ := by
      have hget' := G.getElem_leftIdx u ⟨u.val + 1, hu⟩ hlt hadj
      exact (List.nodup_iff_injective_getElem.1 (G.nodup_leftNeighbors _))
        (hget'.trans hget.symm :
          (G.leftNeighbors ⟨u.val + 1, hu⟩)[(G.leftIdx u ⟨u.val + 1, hu⟩ hlt hadj).val] =
          (G.leftNeighbors ⟨u.val + 1, hu⟩)[(⟨0, hlen⟩ : Fin _).val])
    rw [h0]
  rw [hr, hl]

/-- Leftmost bar in `rf.subtreeVerts v`. -/
def minSubtree {F : SimpleGraph (Fin n)} (rf : RootedForest F) (v : Fin n) : Fin n :=
  (rf.subtreeVerts v).min' ⟨v, rf.self_mem_subtreeVerts v⟩

/-- Rightmost bar in `rf.subtreeVerts v`. -/
def maxSubtree {F : SimpleGraph (Fin n)} (rf : RootedForest F) (v : Fin n) : Fin n :=
  (rf.subtreeVerts v).max' ⟨v, rf.self_mem_subtreeVerts v⟩

/-- Definitional equation for `minSubtree`. -/
lemma minSubtree_eq {F : SimpleGraph (Fin n)} (rf : RootedForest F) (v : Fin n) :
    minSubtree rf v = (rf.subtreeVerts v).min' ⟨v, rf.self_mem_subtreeVerts v⟩ := by
  unfold minSubtree; rfl

/-- Definitional equation for `maxSubtree`. -/
lemma maxSubtree_eq {F : SimpleGraph (Fin n)} (rf : RootedForest F) (v : Fin n) :
    maxSubtree rf v = (rf.subtreeVerts v).max' ⟨v, rf.self_mem_subtreeVerts v⟩ := by
  unfold maxSubtree; rfl

/-- `minSubtree rf v` belongs to `rf.subtreeVerts v`. -/
lemma minSubtree_mem {F : SimpleGraph (Fin n)} (rf : RootedForest F) (v : Fin n) :
    minSubtree rf v ∈ rf.subtreeVerts v :=
  Finset.min'_mem _ _

/-- `maxSubtree rf v` belongs to `rf.subtreeVerts v`. -/
lemma maxSubtree_mem {F : SimpleGraph (Fin n)} (rf : RootedForest F) (v : Fin n) :
    maxSubtree rf v ∈ rf.subtreeVerts v :=
  Finset.max'_mem _ _

/-- `minSubtree rf v ≤ x` for all `x ∈ rf.subtreeVerts v`. -/
lemma minSubtree_le {F : SimpleGraph (Fin n)} (rf : RootedForest F) {v x : Fin n}
    (hx : x ∈ rf.subtreeVerts v) : minSubtree rf v ≤ x :=
  Finset.min'_le _ x hx

/-- `x ≤ maxSubtree rf v` for all `x ∈ rf.subtreeVerts v`. -/
lemma le_maxSubtree {F : SimpleGraph (Fin n)} (rf : RootedForest F) {v x : Fin n}
    (hx : x ∈ rf.subtreeVerts v) : x ≤ maxSubtree rf v :=
  Finset.le_max' _ x hx

/-- No non-`F` ADL crosses out of a root component `rf.subtreeVerts r` on the left. -/
lemma not_isNonFAdlLeft_minSubtree_root [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) {r : Fin n} (hr : rf.parent r = none) :
    ¬ G.IsNonFAdlLeft F (minSubtree rf r) := by
  rintro ⟨hpos, hu, hadl, _⟩
  let u : Fin n := ⟨(minSubtree rf r).val - 1, by omega⟩
  have heq : (⟨u.val + 1, hu⟩ : Fin n) = minSubtree rf r := Fin.ext (by simp [u]; omega)
  rw [heq] at hadl
  have hru : F.Reachable r u :=
    (reachable_of_mem_subtreeVerts rf (minSubtree_mem rf r)).trans
      (hF_reach _ _ (G.adlGraph_adj_iff.1 hadl).1.symm)
  have hmin_r : minSubtree rf r = r :=
    le_antisymm (minSubtree_le rf (rf.self_mem_subtreeVerts r))
      (rf.root_le_of_reachable hr (reachable_of_mem_subtreeVerts rf (minSubtree_mem rf r)))
  have hr_le_u : r ≤ u := rf.root_le_of_reachable hr hru
  have hu_lt : u.val < (minSubtree rf r).val := by simp [u]; omega
  rw [hmin_r] at hu_lt
  have : r.val ≤ u.val := hr_le_u
  omega

/-- No non-`F` ADL crosses out of a root component `rf.subtreeVerts r` on the right. -/
lemma not_isNonFAdl_maxSubtree_root [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) {r : Fin n} (hr : rf.parent r = none) :
    ¬ G.IsNonFAdl F (maxSubtree rf r) := by
  rintro ⟨hu, hadl, _⟩
  let w : Fin n := ⟨(maxSubtree rf r).val + 1, hu⟩
  have hrw : F.Reachable r w :=
    (reachable_of_mem_subtreeVerts rf (maxSubtree_mem rf r)).trans
      (hF_reach _ _ (G.adlGraph_adj_iff.1 hadl).1)
  obtain ⟨r', hr'_mem, hwr'⟩ := rf.exists_root_mem_subtreeVerts w
  have hr'_none : rf.parent r' = none := rf.mem_roots.1 hr'_mem
  have hrr' : F.Reachable r r' := hrw.trans (reachable_of_mem_subtreeVerts rf hwr').symm
  have hreq : r = r' :=
    le_antisymm (rf.root_le_of_reachable hr hrr') (rf.root_le_of_reachable hr'_none hrr'.symm)
  subst hreq
  have hle : w ≤ maxSubtree rf r := le_maxSubtree rf hwr'
  have : (maxSubtree rf r).val + 1 ≤ (maxSubtree rf r).val := hle
  omega

/-! ### 2. Subtree Cost, Boundary-Parameterized Optimum `P(B, k, l, r)`, and Root Sum -/

/-- Set of all directed dependent edges with both endpoints inside `S : Finset (Fin n)`. -/
noncomputable def depEdgesIn [DecidableRel G.graph.Adj] (S : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  G.depDirectedEdges.filter fun e => e.1 ∈ S ∧ e.2 ∈ S

/-- Membership characterization for `depEdgesIn`. -/
lemma mem_depEdgesIn [DecidableRel G.graph.Adj] {S : Finset (Fin n)} {e : Fin n × Fin n} :
    e ∈ G.depEdgesIn S ↔ e ∈ G.depDirectedEdges ∧ e.1 ∈ S ∧ e.2 ∈ S := by
  unfold depEdgesIn; exact Finset.mem_filter

/-- `depEdgesIn ∅ = ∅`. -/
lemma depEdgesIn_empty [DecidableRel G.graph.Adj] : G.depEdgesIn ∅ = ∅ := by
  ext e; simp [G.mem_depEdgesIn]

/-- Total vertical link cost contributed by all independent blocks in `rf.subtreeVerts v` and all
dependent links (both `F`-edges and non-`F` ADLs) with both endpoints in `rf.subtreeVerts v`. -/
noncomputable def subtreeCostPlus [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (v : Fin n) (σ : G.ChartStacking) : ℝ :=
  (∑ u ∈ rf.subtreeVerts v, G.barIndepCost u (σ u)) +
  ∑ e ∈ G.depEdgesIn (rf.subtreeVerts v), G.edgeLengthOrZero σ e

/-- Formula for `subtreeCostPlus`. -/
lemma subtreeCostPlus_eq [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (v : Fin n) (σ : G.ChartStacking) :
    G.subtreeCostPlus rf v σ =
      (∑ u ∈ rf.subtreeVerts v, G.barIndepCost u (σ u)) +
      ∑ e ∈ G.depEdgesIn (rf.subtreeVerts v), G.edgeLengthOrZero σ e := by
  unfold subtreeCostPlus; rfl

/-- `subtreeCostPlus` depends only on the bar stackings inside `rf.subtreeVerts v`. -/
lemma subtreeCostPlus_eq_of_eq_on [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (v : Fin n) {σ₁ σ₂ : G.ChartStacking}
    (heq : ∀ u ∈ rf.subtreeVerts v, σ₁ u = σ₂ u) :
    G.subtreeCostPlus rf v σ₁ = G.subtreeCostPlus rf v σ₂ := by
  unfold subtreeCostPlus
  congr 1
  · exact Finset.sum_congr rfl fun u hu => by rw [heq u hu]
  · refine Finset.sum_congr rfl fun e he => ?_
    have hmem := Finset.mem_filter.1 he
    have hm := G.mem_depDirectedEdges.1 hmem.1
    rw [G.edgeLengthOrZero_eq_depEdgeLambda σ₁ hm.1 (G.dependentGraph_le hm.2),
      G.edgeLengthOrZero_eq_depEdgeLambda σ₂ hm.1 (G.dependentGraph_le hm.2),
      heq e.1 hmem.2.1, heq e.2 hmem.2.2]

/-- Total vertical length equals the sum of `subtreeCostPlus` over all root components of `F`. -/
theorem totalVerticalLength_eq_sum_roots_plus [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) (σ : G.ChartStacking) :
    G.totalVerticalLength σ = ∑ r ∈ rf.roots, G.subtreeCostPlus rf r σ := by
  rw [G.totalVerticalLength_eq_indep_add_dep σ]
  simp only [subtreeCostPlus, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_biUnion (fun r₁ hr₁ r₂ hr₂ hne =>
        rf.disjoint_subtreeVerts_roots hr₁ hr₂ hne),
      rf.biUnion_roots_subtreeVerts]
  · have hpart : G.depDirectedEdges =
        rf.roots.biUnion fun r => G.depEdgesIn (rf.subtreeVerts r) := by
      ext e
      simp only [Finset.mem_biUnion, depEdgesIn, Finset.mem_filter]
      constructor
      · intro he
        have hdep := (G.mem_depDirectedEdges.1 he).2
        obtain ⟨r, hr, he1⟩ := rf.exists_root_mem_subtreeVerts e.1
        obtain ⟨r', hr', he2⟩ := rf.exists_root_mem_subtreeVerts e.2
        have hr_reach : F.Reachable r r' :=
          (reachable_of_mem_subtreeVerts rf he1).trans
            ((hF_reach e.1 e.2 hdep).trans (reachable_of_mem_subtreeVerts rf he2).symm)
        have hreq : r = r' :=
          le_antisymm (rf.root_le_of_reachable (rf.mem_roots.1 hr) hr_reach)
            (rf.root_le_of_reachable (rf.mem_roots.1 hr') hr_reach.symm)
        exact ⟨r, hr, he, he1, hreq ▸ he2⟩
      · rintro ⟨_, _, he, _, _⟩; exact he
    have hdisj : Set.PairwiseDisjoint (rf.roots : Set (Fin n))
        (fun r => G.depEdgesIn (rf.subtreeVerts r)) := by
      intro r₁ hr₁ r₂ hr₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact Finset.disjoint_left.1 (rf.disjoint_subtreeVerts_roots hr₁ hr₂ hne)
        (Finset.mem_filter.1 he1).2.1 (Finset.mem_filter.1 he2).2.1
    rw [hpart, Finset.sum_biUnion hdisj]

/-- Position bound for the parent block of `v` with parent `par`: `|R_v|` if `par < v`, `|L_v|`
if `v < par`. -/
def parentPosBoundPlus [DecidableRel G.graph.Adj] (v par : Fin n) : ℕ :=
  if par < v then (G.rightNeighbors v).length else (G.leftNeighbors v).length

/-- Position of the parent link `{par, v}` inside bar `v` under stacking `s`. -/
def parentBlockPosPlus [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F) (v par : Fin n)
    (hp : rf.parent v = some par)
    (s : BarStacking (G.leftNeighbors v).length (G.rightNeighbors v).length) : ℕ :=
  have hadj : G.graph.Adj par v := G.dependentGraph_le (hF_dep (rf.adj_of_parent hp))
  if hlt : par < v then
    (s.posL (G.leftIdx par v hlt hadj)).val
  else
    have hgt : v < par := lt_of_le_of_ne (not_lt.1 hlt) (G.graph.ne_of_adj hadj.symm)
    (s.posR (G.rightIdx v par hgt hadj.symm)).val

/-- `parentBlockPosPlus` is always `≤ parentPosBoundPlus`. -/
lemma parentBlockPosPlus_le [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F) (v par : Fin n)
    (hp : rf.parent v = some par)
    (s : BarStacking (G.leftNeighbors v).length (G.rightNeighbors v).length) :
    G.parentBlockPosPlus hF_dep rf v par hp s ≤ G.parentPosBoundPlus v par := by
  unfold parentBlockPosPlus parentPosBoundPlus
  split_ifs with hlt
  · exact Nat.le_of_lt_succ (s.posL _).isLt
  · exact Nat.le_of_lt_succ (s.posR _).isLt

/-- `parentPosBoundPlus` when `par < v`. -/
lemma parentPosBoundPlus_of_lt [DecidableRel G.graph.Adj] {v par : Fin n} (hlt : par < v) :
    G.parentPosBoundPlus v par = (G.rightNeighbors v).length := by
  unfold parentPosBoundPlus; exact ite_eq_left hlt

/-- `parentPosBoundPlus` when `v < par`. -/
lemma parentPosBoundPlus_of_gt [DecidableRel G.graph.Adj] {v par : Fin n} (hgt : v < par) :
    G.parentPosBoundPlus v par = (G.leftNeighbors v).length := by
  unfold parentPosBoundPlus; exact ite_eq_right (not_lt.2 hgt.le)

/-- `parentBlockPosPlus` when `par < v`. -/
lemma parentBlockPosPlus_of_lt [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F) {v par : Fin n}
    (hp : rf.parent v = some par) (hlt : par < v)
    (hadj : G.graph.Adj par v)
    (s : BarStacking (G.leftNeighbors v).length (G.rightNeighbors v).length) :
    G.parentBlockPosPlus hF_dep rf v par hp s = (s.posL (G.leftIdx par v hlt hadj)).val := by
  unfold parentBlockPosPlus; rw [dite_eq_left hlt]

/-- `parentBlockPosPlus` when `v < par`. -/
lemma parentBlockPosPlus_of_gt [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F) {v par : Fin n}
    (hp : rf.parent v = some par) (hgt : v < par)
    (hadj : G.graph.Adj v par)
    (s : BarStacking (G.leftNeighbors v).length (G.rightNeighbors v).length) :
    G.parentBlockPosPlus hF_dep rf v par hp s = (s.posR (G.rightIdx v par hgt hadj)).val := by
  unfold parentBlockPosPlus; rw [dite_eq_right (not_lt.2 hgt.le)]

/-- Semantic boundary-parameterized optimal subtree cost `P(B, k, l, r)` in `WithTop ℝ`. -/
noncomputable def subtreeOptPlus [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (v : Fin n) (k : ℕ) (l r : Fin (G.maxDegree + 1)) : WithTop ℝ :=
  match hp : rf.parent v with
  | none =>
    finsetInfTop
      (Finset.univ.filter fun σ : G.ChartStacking =>
        G.leftAdlPos F σ (minSubtree rf v) = l.val ∧
        G.rightAdlPos F σ (maxSubtree rf v) = r.val)
      (fun σ => (G.subtreeCostPlus rf v σ : WithTop ℝ))
  | some par =>
    finsetInfTop
      (Finset.univ.filter fun σ : G.ChartStacking =>
        G.parentBlockPosPlus hF_dep rf v par hp (σ v) = k ∧
        G.leftAdlPos F σ (minSubtree rf v) = l.val ∧
        G.rightAdlPos F σ (maxSubtree rf v) = r.val)
      (fun σ => (G.subtreeCostPlus rf v σ : WithTop ℝ))

/-- At a root `r`, `subtreeOptPlus ... r 0 0 0` equals the finite unconstrained minimum subtree
cost over all chart stackings. -/
theorem subtreeOptPlus_root_zero [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) {r : Fin n} (hr : rf.parent r = none) :
    G.subtreeOptPlus hF_dep rf r 0 ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
      ((Finset.inf' Finset.univ Finset.univ_nonempty (G.subtreeCostPlus rf r) : ℝ) :
        WithTop ℝ) := by
  unfold subtreeOptPlus
  split
  · have hflt : (Finset.univ.filter fun σ : G.ChartStacking =>
        G.leftAdlPos F σ (minSubtree rf r) = 0 ∧
        G.rightAdlPos F σ (maxSubtree rf r) = 0) = Finset.univ := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      constructor
      · unfold leftAdlPos
        exact dite_eq_right (G.not_isNonFAdlLeft_minSubtree_root hF_reach rf hr)
      · unfold rightAdlPos
        exact dite_eq_right (G.not_isNonFAdl_maxSubtree_root hF_reach rf hr)
    rw [hflt, finsetInfTop_coe Finset.univ_nonempty]
  · rename_i par heq; rw [hr] at heq; cases heq

/-- Helper lemma unfolding `subtreeOptPlus` at a non-root vertex `v` with `rf.parent v = some par`.
-/
lemma subtreeOptPlus_child [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    {v par : Fin n} (hp : rf.parent v = some par) (k : ℕ) (l r : Fin (G.maxDegree + 1)) :
    G.subtreeOptPlus hF_dep rf v k l r =
      finsetInfTop
        (Finset.univ.filter fun σ : G.ChartStacking =>
          G.parentBlockPosPlus hF_dep rf v par hp (σ v) = k ∧
          G.leftAdlPos F σ (minSubtree rf v) = l.val ∧
          G.rightAdlPos F σ (maxSubtree rf v) = r.val)
        (fun σ => (G.subtreeCostPlus rf v σ : WithTop ℝ)) := by
  unfold subtreeOptPlus
  split
  · rename_i heq; rw [hp] at heq; cases heq
  · rename_i par' heq
    rw [hp] at heq
    have hpeq : par = par' := Option.some.inj heq
    subst hpeq
    rfl

/-- Global minimum vertical length equals the finite sum of root `subtreeOptPlus` values. -/
theorem minVerticalLength_eq_sum_roots_plus [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) :
    (G.minVerticalLength : WithTop ℝ) =
      ∑ r ∈ rf.roots, G.subtreeOptPlus hF_dep rf r 0 ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ := by
  have hreal : G.minVerticalLength =
      ∑ r ∈ rf.roots, Finset.inf' Finset.univ Finset.univ_nonempty (G.subtreeCostPlus rf r) := by
    apply le_antisymm
    · have hex : ∀ r : Fin n, ∃ σr : G.ChartStacking,
          G.subtreeCostPlus rf r σr =
            Finset.inf' Finset.univ Finset.univ_nonempty (G.subtreeCostPlus rf r) := fun r => by
        obtain ⟨σr, _, hσr⟩ :=
          Finset.exists_mem_eq_inf' Finset.univ_nonempty (G.subtreeCostPlus rf r)
        exact ⟨σr, hσr.symm⟩
      choose σr hσr using hex
      let σ : G.ChartStacking := fun u =>
        σr (Classical.choose (rf.exists_root_mem_subtreeVerts u)) u
      have hσ_on : ∀ r ∈ rf.roots, ∀ u ∈ rf.subtreeVerts r, σ u = σr r u := by
        intro r hr u hu
        have hspec := Classical.choose_spec (rf.exists_root_mem_subtreeVerts u)
        have hreq : Classical.choose (rf.exists_root_mem_subtreeVerts u) = r := by
          by_contra hne
          exact Finset.disjoint_left.1 (rf.disjoint_subtreeVerts_roots hspec.1 hr hne) hspec.2 hu
        simp only [σ, hreq]
      calc
        G.minVerticalLength ≤ G.totalVerticalLength σ := G.minVerticalLength_le σ
        _ = ∑ r ∈ rf.roots, G.subtreeCostPlus rf r σ :=
          G.totalVerticalLength_eq_sum_roots_plus hF_reach rf σ
        _ = ∑ r ∈ rf.roots, G.subtreeCostPlus rf r (σr r) :=
          Finset.sum_congr rfl fun r hr => G.subtreeCostPlus_eq_of_eq_on rf r (hσ_on r hr)
        _ = ∑ r ∈ rf.roots,
            Finset.inf' Finset.univ Finset.univ_nonempty (G.subtreeCostPlus rf r) :=
          Finset.sum_congr rfl fun r _ => hσr r
    · obtain ⟨σ, hσ⟩ := G.exists_minVerticalLength
      rw [← hσ, G.totalVerticalLength_eq_sum_roots_plus hF_reach rf σ]
      exact Finset.sum_le_sum fun r _ =>
        Finset.inf'_le (G.subtreeCostPlus rf r) (Finset.mem_univ σ)
  rw [hreal]
  trans ∑ r ∈ rf.roots,
      ((Finset.inf' Finset.univ Finset.univ_nonempty (G.subtreeCostPlus rf r) : ℝ) : WithTop ℝ)
  · exact map_sum (WithTop.addHom : ℝ →+ WithTop ℝ) _ _
  · exact Finset.sum_congr rfl fun r hr =>
      (G.subtreeOptPlus_root_zero hF_dep hF_reach rf (rf.mem_roots.1 hr)).symm

end LinkedBarChart

end Papers.arxiv_2511_16812
