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

public import Papers.arxiv_2511_16812.ForestPlusDP
public import Papers.arxiv_2511_16812.ForestPlusSem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower Subproblem Cost and Step Identities for Theorem 2 (`ForestPlusLowerCost`)

Defines the exact lower subproblem cost `lowerCostPlus` and boundary ADL positions
`lowerLeftPos`/`lowerRightPos` for Section 4 of `arXiv:2511.16812`, together with their
structural `pushL`/`pushR` step decompositions.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2511_16812

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-! ### 1. Lower Subproblem Cost, Boundary Positions, and Semantic Optimum `D_↓` -/

/-- Exact vertical-link cost of the lower block set `⇓_B(p, q)` under chart stacking `σ` and
lower bar stacking `s : BarStacking p q`. -/
noncomputable def lowerCostPlus [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) (p q : ℕ) (hp : p ≤ (G.leftNeighbors B).length)
    (hq : q ≤ (G.rightNeighbors B).length)
    (σ : G.ChartStacking) (s : BarStacking p q) : ℝ :=
  (∑ u ∈ G.leftChildVerts rf B p ∪ G.rightChildVerts rf B q, G.barIndepCost u (σ u)) +
  (∑ e ∈ G.depEdgesIn (G.leftChildVerts rf B p ∪ G.rightChildVerts rf B q),
    G.edgeLengthOrZero σ e) +
  (∑ i : Fin p,
    let w := (G.leftNeighbors B)[i.val]'(lt_of_lt_of_le i.isLt hp)
    if hpar : rf.parent w = some B then
      have hmem : w ∈ G.leftNeighbors B := List.getElem_mem _
      have hwB := G.mem_leftNeighbors.1 hmem
      G.depEdgeLambda w B hwB.1 hwB.2
        (G.parentBlockPosPlus hF_dep rf w B hpar (σ w)) (s.posL i).val
    else
      G.indepBlockCostL B ⟨i.val, lt_of_lt_of_le i.isLt hp⟩ (s.posL i).val) +
  (∑ j : Fin q,
    let w := (G.rightNeighbors B)[j.val]'(lt_of_lt_of_le j.isLt hq)
    if hpar : rf.parent w = some B then
      have hmem : w ∈ G.rightNeighbors B := List.getElem_mem _
      have hBw := G.mem_rightNeighbors.1 hmem
      G.depEdgeLambda B w hBw.1 hBw.2
        (s.posR j).val (G.parentBlockPosPlus hF_dep rf w B hpar (σ w))
    else
      G.indepBlockCostR B ⟨j.val, lt_of_lt_of_le j.isLt hq⟩ (s.posR j).val) +
  (@dite _ (0 < p ∧ G.IsNonFAdlLeft F B ∧
      ∃ h0 : 0 < B.val, (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B p)
    (Classical.propDecidable _)
    (fun h =>
      G.seamAdlCost F ⟨B.val - 1, by omega⟩
        (G.rightAdlPos F σ ⟨B.val - 1, by omega⟩) (s.posL ⟨0, h.1⟩).val)
    (fun _ => 0)) +
  (@dite _ (0 < q ∧ G.IsNonFAdl F B ∧
      ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B q)
    (Classical.propDecidable _)
    (fun h =>
      G.seamAdlCost F B (s.posR ⟨0, h.1⟩).val
        (G.leftAdlPos F σ ⟨B.val + 1, h.2.2.choose⟩))
    (fun _ => 0))

/-- Left boundary ADL position of `⇓_B(p, q)` (`0` when no non-`F` ADL crosses on the left). -/
noncomputable def lowerLeftPos [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n))
    (rf : RootedForest F) (B : Fin n) (p q : ℕ) (σ : G.ChartStacking) (s : BarStacking p q) : ℕ :=
  if hne : (G.leftChildVerts rf B p).Nonempty then
    G.leftAdlPos F σ ((G.leftChildVerts rf B p).min' hne)
  else
    @dite _ (0 < p ∧ G.IsNonFAdlLeft F B) (Classical.propDecidable _)
      (fun h => (s.posL ⟨0, h.1⟩).val) (fun _ => 0)

/-- Right boundary ADL position of `⇓_B(p, q)` (`0` when no non-`F` ADL crosses on the right). -/
noncomputable def lowerRightPos [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n))
    (rf : RootedForest F) (B : Fin n) (p q : ℕ) (σ : G.ChartStacking) (s : BarStacking p q) : ℕ :=
  if hne : (G.rightChildVerts rf B q).Nonempty then
    G.rightAdlPos F σ ((G.rightChildVerts rf B q).max' hne)
  else
    @dite _ (0 < q ∧ G.IsNonFAdl F B) (Classical.propDecidable _)
      (fun h => (s.posR ⟨0, h.1⟩).val) (fun _ => 0)

/-- `lowerLeftPos` is always strictly less than `G.maxDegree + 1`. -/
lemma lowerLeftPos_lt [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)} (rf : RootedForest F)
    (B : Fin n) (p q : ℕ) (hq : q ≤ (G.rightNeighbors B).length)
    (σ : G.ChartStacking) (s : BarStacking p q) :
    G.lowerLeftPos F rf B p q σ s < G.maxDegree + 1 := by
  unfold lowerLeftPos
  split_ifs with hne h
  · exact G.leftAdlPos_lt F σ _
  · have hlt := (s.posL ⟨0, h.1⟩).isLt
    have hdeg := G.length_left_add_right B
    have hmax := G.degree_le_maxDegree B
    omega
  · omega

/-- `lowerRightPos` is always strictly less than `G.maxDegree + 1`. -/
lemma lowerRightPos_lt [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)} (rf : RootedForest F)
    (B : Fin n) (p q : ℕ) (hp : p ≤ (G.leftNeighbors B).length)
    (σ : G.ChartStacking) (s : BarStacking p q) :
    G.lowerRightPos F rf B p q σ s < G.maxDegree + 1 := by
  unfold lowerRightPos
  split_ifs with hne h
  · exact G.rightAdlPos_lt F σ _
  · have hlt := (s.posR ⟨0, h.1⟩).isLt
    have hdeg := G.length_left_add_right B
    have hmax := G.degree_le_maxDegree B
    omega
  · omega

/-- `lowerCostPlus` depends on `σ` only through vertices in `leftChildVerts B p ∪ rightChildVerts B
q`. -/
lemma lowerCostPlus_eq_of_eq_on [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) (p q : ℕ) (hp : p ≤ (G.leftNeighbors B).length)
    (hq : q ≤ (G.rightNeighbors B).length)
    {σ₁ σ₂ : G.ChartStacking} (s : BarStacking p q)
    (heq : ∀ u ∈ G.leftChildVerts rf B p ∪ G.rightChildVerts rf B q, σ₁ u = σ₂ u) :
    G.lowerCostPlus hF_dep rf B p q hp hq σ₁ s = G.lowerCostPlus hF_dep rf B p q hp hq σ₂ s := by
  unfold lowerCostPlus
  congr 1
  · congr 1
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
        · refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only
          split_ifs with hpar
          · have hw_mem : (G.leftNeighbors B)[i.val]'(lt_of_lt_of_le i.isLt hp) ∈
                G.leftChildVerts rf B p ∪ G.rightChildVerts rf B q :=
              Finset.mem_union_left _ ((G.mem_leftChildVerts rf B p).2
                ⟨⟨i.val, lt_of_lt_of_le i.isLt hp⟩, ⟨i.isLt, hpar⟩, rf.self_mem_subtreeVerts _⟩)
            rw [heq _ hw_mem]
          · rfl
      · refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only
        split_ifs with hpar
        · have hw_mem : (G.rightNeighbors B)[j.val]'(lt_of_lt_of_le j.isLt hq) ∈
              G.leftChildVerts rf B p ∪ G.rightChildVerts rf B q :=
            Finset.mem_union_right _ ((G.mem_rightChildVerts rf B q).2
              ⟨⟨j.val, lt_of_lt_of_le j.isLt hq⟩, ⟨j.isLt, hpar⟩, rf.self_mem_subtreeVerts _⟩)
          rw [heq _ hw_mem]
        · rfl
    · split_ifs with h1
      · have hbm : (⟨B.val - 1, by have := h1.2.2.choose; omega⟩ : Fin n) ∈
            G.leftChildVerts rf B p ∪ G.rightChildVerts rf B q :=
          Finset.mem_union_left _ h1.2.2.choose_spec
        rw [G.rightAdlPos_eq_of_eq F (heq _ hbm)]
      · rfl
  · split_ifs with h2
    · have hbm : (⟨B.val + 1, h2.2.2.choose⟩ : Fin n) ∈
          G.leftChildVerts rf B p ∪ G.rightChildVerts rf B q :=
        Finset.mem_union_right _ h2.2.2.choose_spec
      rw [G.leftAdlPos_eq_of_eq F (heq _ hbm)]
    · rfl

/-- `lowerLeftPos` depends on `σ` only on `leftChildVerts rf B p`. -/
lemma lowerLeftPos_eq_of_eq_on [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) (p q : ℕ) {σ₁ σ₂ : G.ChartStacking} (s : BarStacking p q)
    (heq : ∀ u ∈ G.leftChildVerts rf B p, σ₁ u = σ₂ u) :
    G.lowerLeftPos F rf B p q σ₁ s = G.lowerLeftPos F rf B p q σ₂ s := by
  unfold lowerLeftPos
  split_ifs with hne
  · exact G.leftAdlPos_eq_of_eq F (heq _ (Finset.min'_mem _ hne))
  · rfl
  · rfl

/-- `lowerRightPos` depends on `σ` only on `rightChildVerts rf B q`. -/
lemma lowerRightPos_eq_of_eq_on [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) (p q : ℕ) {σ₁ σ₂ : G.ChartStacking} (s : BarStacking p q)
    (heq : ∀ u ∈ G.rightChildVerts rf B q, σ₁ u = σ₂ u) :
    G.lowerRightPos F rf B p q σ₁ s = G.lowerRightPos F rf B p q σ₂ s := by
  unfold lowerRightPos
  split_ifs with hne
  · exact G.rightAdlPos_eq_of_eq F (heq _ (Finset.max'_mem _ hne))
  · rfl
  · rfl

/-- Definitional equation for `lowerCostPlus`. -/
lemma lowerCostPlus_eq [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) (p q : ℕ) (hp : p ≤ (G.leftNeighbors B).length)
    (hq : q ≤ (G.rightNeighbors B).length)
    (σ : G.ChartStacking) (s : BarStacking p q) :
    G.lowerCostPlus hF_dep rf B p q hp hq σ s =
      (∑ u ∈ G.leftChildVerts rf B p ∪ G.rightChildVerts rf B q, G.barIndepCost u (σ u)) +
      (∑ e ∈ G.depEdgesIn (G.leftChildVerts rf B p ∪ G.rightChildVerts rf B q),
        G.edgeLengthOrZero σ e) +
      (∑ i : Fin p,
        let w := (G.leftNeighbors B)[i.val]'(lt_of_lt_of_le i.isLt hp)
        if hpar : rf.parent w = some B then
          have hmem : w ∈ G.leftNeighbors B := List.getElem_mem _
          have hwB := G.mem_leftNeighbors.1 hmem
          G.depEdgeLambda w B hwB.1 hwB.2
            (G.parentBlockPosPlus hF_dep rf w B hpar (σ w)) (s.posL i).val
        else
          G.indepBlockCostL B ⟨i.val, lt_of_lt_of_le i.isLt hp⟩ (s.posL i).val) +
      (∑ j : Fin q,
        let w := (G.rightNeighbors B)[j.val]'(lt_of_lt_of_le j.isLt hq)
        if hpar : rf.parent w = some B then
          have hmem : w ∈ G.rightNeighbors B := List.getElem_mem _
          have hBw := G.mem_rightNeighbors.1 hmem
          G.depEdgeLambda B w hBw.1 hBw.2
            (s.posR j).val (G.parentBlockPosPlus hF_dep rf w B hpar (σ w))
        else
          G.indepBlockCostR B ⟨j.val, lt_of_lt_of_le j.isLt hq⟩ (s.posR j).val) +
      (@dite _ (0 < p ∧ G.IsNonFAdlLeft F B ∧
          ∃ h0 : 0 < B.val, (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B p)
        (Classical.propDecidable _)
        (fun h =>
          G.seamAdlCost F ⟨B.val - 1, by omega⟩
            (G.rightAdlPos F σ ⟨B.val - 1, by omega⟩) (s.posL ⟨0, h.1⟩).val)
        (fun _ => 0)) +
      (@dite _ (0 < q ∧ G.IsNonFAdl F B ∧
          ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B q)
        (Classical.propDecidable _)
        (fun h =>
          G.seamAdlCost F B (s.posR ⟨0, h.1⟩).val
            (G.leftAdlPos F σ ⟨B.val + 1, h.2.2.choose⟩))
        (fun _ => 0)) := by
  unfold lowerCostPlus; rfl

/-- Definitional equation for `lowerLeftPos`. -/
lemma lowerLeftPos_eq [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n))
    (rf : RootedForest F) (B : Fin n) (p q : ℕ) (σ : G.ChartStacking) (s : BarStacking p q) :
    G.lowerLeftPos F rf B p q σ s =
      if hne : (G.leftChildVerts rf B p).Nonempty then
        G.leftAdlPos F σ ((G.leftChildVerts rf B p).min' hne)
      else
        @dite _ (0 < p ∧ G.IsNonFAdlLeft F B) (Classical.propDecidable _)
          (fun h => (s.posL ⟨0, h.1⟩).val) (fun _ => 0) := by
  unfold lowerLeftPos; rfl

/-- Definitional equation for `lowerRightPos`. -/
lemma lowerRightPos_eq [DecidableRel G.graph.Adj] (F : SimpleGraph (Fin n))
    (rf : RootedForest F) (B : Fin n) (p q : ℕ) (σ : G.ChartStacking) (s : BarStacking p q) :
    G.lowerRightPos F rf B p q σ s =
      if hne : (G.rightChildVerts rf B q).Nonempty then
        G.rightAdlPos F σ ((G.rightChildVerts rf B q).max' hne)
      else
        @dite _ (0 < q ∧ G.IsNonFAdl F B) (Classical.propDecidable _)
          (fun h => (s.posR ⟨0, h.1⟩).val) (fun _ => 0) := by
  unfold lowerRightPos; rfl

/-! ### 2. Structural Lemmas for `leftChildVerts` / `rightChildVerts` Steps -/

/-- Step update of `leftChildVerts` when `l_p` is an `F`-child of `B`. -/
lemma leftChildVerts_succ_of_child [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) {p : ℕ} (hp : p < (G.leftNeighbors B).length)
    (hpar : rf.parent (G.leftNeighbors B)[p] = some B) :
    G.leftChildVerts rf B (p + 1) =
      rf.subtreeVerts (G.leftNeighbors B)[p] ∪ G.leftChildVerts rf B p := by
  ext u
  simp only [G.mem_leftChildVerts, Finset.mem_union]
  constructor
  · rintro ⟨i, ⟨hi, hpi⟩, hui⟩
    by_cases hip : i.val < p
    · exact Or.inr ⟨i, ⟨hip, hpi⟩, hui⟩
    · have hieq : i.val = p := by omega
      exact Or.inl (hieq ▸ hui)
  · rintro (hu | ⟨i, ⟨hi, hpi⟩, hui⟩)
    · exact ⟨⟨p, hp⟩, ⟨Nat.lt_succ_self p, hpar⟩, hu⟩
    · exact ⟨i, ⟨Nat.lt_succ_of_lt hi, hpi⟩, hui⟩

/-- Step update of `leftChildVerts` when `l_p` is not an `F`-child of `B`. -/
lemma leftChildVerts_succ_of_not_child [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) {p : ℕ} (hp : p < (G.leftNeighbors B).length)
    (hpar : rf.parent (G.leftNeighbors B)[p] ≠ some B) :
    G.leftChildVerts rf B (p + 1) = G.leftChildVerts rf B p := by
  ext u
  simp only [G.mem_leftChildVerts]
  constructor
  · rintro ⟨i, ⟨hi, hpi⟩, hui⟩
    by_cases hip : i.val < p
    · exact ⟨i, ⟨hip, hpi⟩, hui⟩
    · have hieq : i.val = p := by omega
      exact (hpar (hieq ▸ hpi)).elim
  · rintro ⟨i, ⟨hi, hpi⟩, hui⟩
    exact ⟨i, ⟨Nat.lt_succ_of_lt hi, hpi⟩, hui⟩

/-- Step update of `rightChildVerts` when `r_q` is an `F`-child of `B`. -/
lemma rightChildVerts_succ_of_child [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) {q : ℕ} (hq : q < (G.rightNeighbors B).length)
    (hpar : rf.parent (G.rightNeighbors B)[q] = some B) :
    G.rightChildVerts rf B (q + 1) =
      G.rightChildVerts rf B q ∪ rf.subtreeVerts (G.rightNeighbors B)[q] := by
  ext u
  simp only [G.mem_rightChildVerts, Finset.mem_union]
  constructor
  · rintro ⟨j, ⟨hj, hpj⟩, huj⟩
    by_cases hjq : j.val < q
    · exact Or.inl ⟨j, ⟨hjq, hpj⟩, huj⟩
    · have hjeq : j.val = q := by omega
      exact Or.inr (hjeq ▸ huj)
  · rintro (⟨j, ⟨hj, hpj⟩, huj⟩ | hu)
    · exact ⟨j, ⟨Nat.lt_succ_of_lt hj, hpj⟩, huj⟩
    · exact ⟨⟨q, hq⟩, ⟨Nat.lt_succ_self q, hpar⟩, hu⟩

/-- Step update of `rightChildVerts` when `r_q` is not an `F`-child of `B`. -/
lemma rightChildVerts_succ_of_not_child [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (rf : RootedForest F) (B : Fin n) {q : ℕ} (hq : q < (G.rightNeighbors B).length)
    (hpar : rf.parent (G.rightNeighbors B)[q] ≠ some B) :
    G.rightChildVerts rf B (q + 1) = G.rightChildVerts rf B q := by
  ext u
  simp only [G.mem_rightChildVerts]
  constructor
  · rintro ⟨j, ⟨hj, hpj⟩, huj⟩
    by_cases hjq : j.val < q
    · exact ⟨j, ⟨hjq, hpj⟩, huj⟩
    · have hjeq : j.val = q := by omega
      exact (hpar (hjeq ▸ hpj)).elim
  · rintro ⟨j, ⟨hj, hpj⟩, huj⟩
    exact ⟨j, ⟨Nat.lt_succ_of_lt hj, hpj⟩, huj⟩

/-- Every vertex in the subtree of left child `l_p` lies strictly left of earlier child subtrees.
-/
lemma leftChild_lt_prev [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {p q : ℕ} (hp : p < (G.leftNeighbors B).length)
    (hpar : rf.parent (G.leftNeighbors B)[p] = some B)
    {x y : Fin n} (hx : x ∈ rf.subtreeVerts (G.leftNeighbors B)[p])
    (hy : y ∈ G.leftChildVerts rf B p ∪ G.rightChildVerts rf B q) :
    x < y := by
  set c := (G.leftNeighbors B)[p]
  have hc_ch : c ∈ rf.children B := (rf.mem_children_iff B c).2 hpar
  have hcB : c < B := (G.mem_leftNeighbors.1 (List.getElem_mem hp)).1
  rcases Finset.mem_union.1 hy with hyL | hyR
  · rw [G.mem_leftChildVerts] at hyL
    obtain ⟨i, ⟨hip, hpi⟩, hyi⟩ := hyL
    have hlt : c < (G.leftNeighbors B)[i.val] :=
      (List.pairwise_iff_getElem.1 (G.pairwise_gt_leftNeighbors B)) i.val p i.isLt hp hip
    exact G.disjoint_subtreeVerts_lt hF_dep rf hc_ch ((rf.mem_children_iff B _).2 hpi) hlt hx hyi
  · rw [G.mem_rightChildVerts] at hyR
    obtain ⟨j, ⟨_, hpj⟩, hyj⟩ := hyR
    have hBj : B < (G.rightNeighbors B)[j.val] :=
      (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1
    exact (G.child_subtreeVerts_lt hF_dep rf hc_ch hcB hx).trans
      (G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpj) hBj hyj)

/-- Every vertex in earlier child subtrees lies strictly left of the subtree of right child `r_q`.
-/
lemma prev_lt_rightChild [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {p q : ℕ} (hq : q < (G.rightNeighbors B).length)
    (hpar : rf.parent (G.rightNeighbors B)[q] = some B)
    {x y : Fin n} (hx : x ∈ G.leftChildVerts rf B p ∪ G.rightChildVerts rf B q)
    (hy : y ∈ rf.subtreeVerts (G.rightNeighbors B)[q]) :
    x < y := by
  set d := (G.rightNeighbors B)[q]
  have hd_ch : d ∈ rf.children B := (rf.mem_children_iff B d).2 hpar
  have hBd : B < d := (G.mem_rightNeighbors.1 (List.getElem_mem hq)).1
  rcases Finset.mem_union.1 hx with hxL | hxR
  · rw [G.mem_leftChildVerts] at hxL
    obtain ⟨i, ⟨_, hpi⟩, hxi⟩ := hxL
    have hiB : (G.leftNeighbors B)[i.val] < B := (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1
    exact (G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpi) hiB hxi).trans
      (G.child_subtreeVerts_gt hF_dep rf hd_ch hBd hy)
  · rw [G.mem_rightChildVerts] at hxR
    obtain ⟨j, ⟨hjq, hpj⟩, hxj⟩ := hxR
    have hlt : (G.rightNeighbors B)[j.val] < d :=
      (List.pairwise_iff_getElem.1 (G.pairwise_lt_rightNeighbors B)) j.val q j.isLt hq hjq
    exact G.disjoint_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpj) hd_ch hlt hxj hy

/-- Disjointness of `subtreeVerts (leftNeighbors B)[p]` from earlier child subtrees. -/
lemma disjoint_leftChild_prev [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {p q : ℕ} (hp : p < (G.leftNeighbors B).length)
    (hpar : rf.parent (G.leftNeighbors B)[p] = some B) :
    Disjoint (rf.subtreeVerts (G.leftNeighbors B)[p])
      (G.leftChildVerts rf B p ∪ G.rightChildVerts rf B q) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact lt_irrefl x (G.leftChild_lt_prev hF_dep rf B hp hpar hx hy)

/-- Disjointness of earlier child subtrees from `subtreeVerts (rightNeighbors B)[q]`. -/
lemma disjoint_prev_rightChild [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (B : Fin n) {p q : ℕ} (hq : q < (G.rightNeighbors B).length)
    (hpar : rf.parent (G.rightNeighbors B)[q] = some B) :
    Disjoint (G.leftChildVerts rf B p ∪ G.rightChildVerts rf B q)
      (rf.subtreeVerts (G.rightNeighbors B)[q]) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact lt_irrefl x (G.prev_lt_rightChild hF_dep rf B hq hpar hx hy)

/-- Union decomposition of `depEdgesIn` when `S₁` lies strictly left of `S₂`. -/
lemma depEdgesIn_union_of_lt [DecidableRel G.graph.Adj]
    {S₁ S₂ : Finset (Fin n)} (hlt : ∀ x ∈ S₁, ∀ y ∈ S₂, x < y) :
    G.depEdgesIn (S₁ ∪ S₂) =
      G.depEdgesIn S₁ ∪ G.depEdgesIn S₂ ∪
        G.depDirectedEdges.filter (fun e => e.1 ∈ S₁ ∧ e.2 ∈ S₂) := by
  ext e
  simp only [G.mem_depEdgesIn, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨he, h1 | h1, h2 | h2⟩
    · exact Or.inl (Or.inl ⟨he, h1, h2⟩)
    · exact Or.inr ⟨he, h1, h2⟩
    · exact (lt_asymm (G.mem_depDirectedEdges.1 he).1 (hlt e.2 h2 e.1 h1)).elim
    · exact Or.inl (Or.inr ⟨he, h1, h2⟩)
  · rintro ((⟨he, h1, h2⟩ | ⟨he, h1, h2⟩) | ⟨he, h1, h2⟩)
    · exact ⟨he, Or.inl h1, Or.inl h2⟩
    · exact ⟨he, Or.inr h1, Or.inr h2⟩
    · exact ⟨he, Or.inl h1, Or.inr h2⟩

/-- Sum decomposition of `depEdgesIn` when `S₁` lies strictly left of `S₂`. -/
lemma sum_depEdgesIn_union_of_lt [DecidableRel G.graph.Adj]
    {S₁ S₂ : Finset (Fin n)} (hlt : ∀ x ∈ S₁, ∀ y ∈ S₂, x < y) (σ : G.ChartStacking) :
    ∑ e ∈ G.depEdgesIn (S₁ ∪ S₂), G.edgeLengthOrZero σ e =
      (∑ e ∈ G.depEdgesIn S₁, G.edgeLengthOrZero σ e) +
      (∑ e ∈ G.depEdgesIn S₂, G.edgeLengthOrZero σ e) +
      ∑ e ∈ G.depDirectedEdges.filter (fun e => e.1 ∈ S₁ ∧ e.2 ∈ S₂),
        G.edgeLengthOrZero σ e := by
  have hdisjS : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; exact lt_irrefl x (hlt x hx1 x hx2)
  have hd12 : Disjoint (G.depEdgesIn S₁) (G.depEdgesIn S₂) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact Finset.disjoint_left.1 hdisjS (G.mem_depEdgesIn.1 h1).2.1 (G.mem_depEdgesIn.1 h2).2.1
  have hd123 : Disjoint (G.depEdgesIn S₁ ∪ G.depEdgesIn S₂)
      (G.depDirectedEdges.filter fun e => e.1 ∈ S₁ ∧ e.2 ∈ S₂) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have hm2 := (Finset.mem_filter.1 h2).2
    rcases Finset.mem_union.1 h1 with h | h
    · exact Finset.disjoint_left.1 hdisjS (G.mem_depEdgesIn.1 h).2.2 hm2.2
    · exact Finset.disjoint_left.1 hdisjS hm2.1 (G.mem_depEdgesIn.1 h).2.1
  rw [G.depEdgesIn_union_of_lt hlt, Finset.sum_union hd123, Finset.sum_union hd12]

private lemma cross_edges_leftChild_eq [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) (B : Fin n) {p q : ℕ} (hp : p < (G.leftNeighbors B).length)
    (hpar : rf.parent (G.leftNeighbors B)[p] = some B)
    (σ : G.ChartStacking) (s : BarStacking p q) :
    let c := (G.leftNeighbors B)[p]
    let uc := maxSubtree rf c
    let U := G.leftChildVerts rf B p ∪ G.rightChildVerts rf B q
    (∑ e ∈ G.depDirectedEdges.filter (fun e => e.1 ∈ rf.subtreeVerts c ∧ e.2 ∈ U),
      G.edgeLengthOrZero σ e) +
    (@dite _ (0 < p + 1 ∧ G.IsNonFAdlLeft F B ∧
        ∃ h0 : 0 < B.val, (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B (p + 1))
      (Classical.propDecidable _)
      (fun h => G.seamAdlCost F ⟨B.val - 1, by omega⟩
        (G.rightAdlPos F σ ⟨B.val - 1, by omega⟩) (s.pushL.posL ⟨0, h.1⟩).val)
      (fun _ => 0)) =
    (@dite _ (0 < p ∧ G.IsNonFAdlLeft F B ∧
        ∃ h0 : 0 < B.val, (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B p)
      (Classical.propDecidable _)
      (fun h => G.seamAdlCost F ⟨B.val - 1, by omega⟩
        (G.rightAdlPos F σ ⟨B.val - 1, by omega⟩) (s.posL ⟨0, h.1⟩).val)
      (fun _ => 0)) +
    G.seamAdlCost F uc (G.rightAdlPos F σ uc) (G.lowerLeftPos F rf B p q σ s) := by
  intro c uc U
  have hc_ch : c ∈ rf.children B := (rf.mem_children_iff B c).2 hpar
  have hcB : c < B := (G.mem_leftNeighbors.1 (List.getElem_mem hp)).1
  have huc_lt_B : uc < B := G.child_subtreeVerts_lt hF_dep rf hc_ch hcB (maxSubtree_mem rf c)
  have huc_lt_n : uc.val + 1 < n := by have : uc.val < B.val := huc_lt_B; omega
  let w : Fin n := ⟨uc.val + 1, huc_lt_n⟩
  have hcross_sub : ∀ e ∈ G.depDirectedEdges.filter (fun e => e.1 ∈ rf.subtreeVerts c ∧ e.2 ∈ U),
      e = (uc, w) ∧ G.IsNonFAdl F uc := by
    intro e he
    obtain ⟨hdep_e, he1, he2⟩ := Finset.mem_filter.1 he
    obtain ⟨hlt, hdep⟩ := G.mem_depDirectedEdges.1 hdep_e
    have he2_not : e.2 ∉ rf.subtreeVerts c :=
      Finset.disjoint_right.1 (G.disjoint_leftChild_prev hF_dep rf B hp hpar) he2
    have hnF : ¬ F.Adj e.1 e.2 := by
      intro hF
      rcases Finset.mem_union.1 he2 with h2 | h2
      · rw [G.mem_leftChildVerts] at h2
        obtain ⟨i, ⟨hip, hpi⟩, hei⟩ := h2
        have hne : c ≠ (G.leftNeighbors B)[i.val] := fun h => by
          have := (List.nodup_iff_injective_getElem.1 (G.nodup_leftNeighbors B))
            (show (G.leftNeighbors B)[(⟨p, hp⟩ : Fin _).val] = (G.leftNeighbors B)[i.val] from h)
          have hv := congrArg Fin.val this; simp at hv; omega
        exact rf.not_adj_between_distinct_children hc_ch ((rf.mem_children_iff B _).2 hpi) hne
          he1 hei hF
      · rw [G.mem_rightChildVerts] at h2
        obtain ⟨j, ⟨_, hpj⟩, hej⟩ := h2
        have hne : c ≠ (G.rightNeighbors B)[j.val] := ne_of_lt
          (hcB.trans (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1)
        exact rf.not_adj_between_distinct_children hc_ch ((rf.mem_children_iff B _).2 hpj) hne
          he1 hej hF
    have hbd := G.boundary_nonFAdl_of_convex hF_nadl hF_reach
      ⟨c, rf.self_mem_subtreeVerts c⟩
      (fun u hu => reachable_of_mem_subtreeVerts rf hu)
      (fun u hu v hv z hz h1 h2 => G.subtreeVerts_convex hF_dep rf hu hv hz h1 h2)
      he1 he2_not hdep hnF
    rcases hbd with ⟨_, hdn⟩ | ⟨he1_eq, hup⟩
    · have : e.1.val < e.2.val := hlt; omega
    · have he1_uc : e.1 = uc := he1_eq.trans (maxSubtree_eq rf c).symm
      have he2_w : e.2 = w := Fin.ext (by simp [w, ← he1_uc, hup])
      refine ⟨Prod.ext he1_uc he2_w, (G.isNonFAdl_iff F uc).2 ⟨huc_lt_n, ?_, ?_⟩⟩
      · refine G.adlGraph_adj_iff.2 ⟨?_, Or.inl rfl⟩
        change G.dependentGraph.Adj uc w; rw [← he1_uc, ← he2_w]; exact hdep
      · change ¬ F.Adj uc w; rw [← he1_uc, ← he2_w]; exact hnF
  have hU_succ := G.leftChildVerts_succ_of_child rf B hp hpar
  by_cases hnf : G.IsNonFAdl F uc
  · obtain ⟨hu_lt, hadl, hnF⟩ := (G.isNonFAdl_iff F uc).1 hnf
    have hw_reach : F.Reachable B w :=
      (reachable_of_mem_subtreeVerts rf
        (rf.subtreeVerts_subset_of_parent hpar (maxSubtree_mem rf c))).trans
        (hF_reach uc w (G.adlGraph_adj_iff.1 hadl).1)
    have hw_sub : w ∈ rf.subtreeVerts B :=
      G.subtreeVerts_convex hF_dep rf
        (rf.subtreeVerts_subset_of_parent hpar (maxSubtree_mem rf c))
        (rf.self_mem_subtreeVerts B) hw_reach
        (by change uc.val ≤ uc.val + 1; omega)
        (by change uc.val + 1 ≤ B.val; have : uc.val < B.val := huc_lt_B; omega)
    by_cases hwB : w = B
    · have hwB_val : uc.val + 1 = B.val := by
        have h := congrArg Fin.val hwB; dsimp [w] at h; exact h
      have huc_pred : uc = ⟨B.val - 1, by omega⟩ := Fin.ext (by change uc.val = B.val - 1; omega)
      have hB_pos : 0 < B.val := by omega
      have hL_empty : G.leftChildVerts rf B p = ∅ := by
        ext z
        simp only [Finset.notMem_empty, iff_false]
        intro hz
        have huc_lt_z : uc < z := G.leftChild_lt_prev hF_dep rf B (q := q) hp hpar
          (maxSubtree_mem rf c) (Finset.mem_union_left _ hz)
        rw [G.mem_leftChildVerts] at hz
        obtain ⟨i, ⟨_, hpi⟩, hzi⟩ := hz
        have hzB : z < B := G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpi)
          (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hzi
        have h1 : uc.val < z.val := huc_lt_z
        have h2 : z.val < B.val := hzB
        omega
      have hcross_emp :
          G.depDirectedEdges.filter (fun e => e.1 ∈ rf.subtreeVerts c ∧ e.2 ∈ U) = ∅ := by
        ext e
        simp only [Finset.notMem_empty, iff_false]
        intro he
        have ⟨heq, _⟩ := hcross_sub e he
        have he2 : e.2 ∈ U := (Finset.mem_filter.1 he).2.2
        rw [heq] at he2
        change w ∈ U at he2
        rw [hwB] at he2
        rcases Finset.mem_union.1 he2 with h | h
        · rw [hL_empty] at h; exact Finset.notMem_empty _ h
        · rw [G.mem_rightChildVerts] at h
          obtain ⟨j, ⟨_, hpj⟩, hBj⟩ := h
          exact lt_irrefl B (G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpj)
            (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 hBj)
      have hnflB : G.IsNonFAdlLeft F B := (G.isNonFAdlLeft_iff F B).2 ⟨hB_pos, by rwa [← huc_pred]⟩
      have hp_pos : 0 < p := by
        by_contra hp0
        have hp_eq : p = 0 := by omega
        obtain ⟨hlen, hget⟩ := G.getElem_leftNeighbors_zero_of_succ
          (G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1)
        have hlen' : 0 < (G.leftNeighbors B).length := by rw [← hwB]; exact hlen
        have hget' : (G.leftNeighbors B)[0]'hlen' = uc := by
          have : (G.leftNeighbors w)[0]'hlen = uc := hget
          simpa [hwB] using this
        have hc_eq : c = uc := by
          have : c = (G.leftNeighbors B)[0]'hlen' := by simp only [c, hp_eq]
          rw [this, hget']
        exact hnF (by change F.Adj uc w; rw [hwB, ← hc_eq]; exact (rf.adj_of_parent hpar).symm)
      have hmem_succ : (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B (p + 1) := by
        rw [hU_succ]
        exact Finset.mem_union_left _ (huc_pred ▸ maxSubtree_mem rf c)
      have hmem_prev : ¬ (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B p := by
        rw [hL_empty]; exact Finset.notMem_empty _
      have hlp_eq : G.lowerLeftPos F rf B p q σ s = (s.posL ⟨0, hp_pos⟩).val := by
        unfold lowerLeftPos
        rw [hL_empty, dite_eq_right Finset.not_nonempty_empty, dite_eq_left ⟨hp_pos, hnflB⟩]
      have hpos_push : (s.pushL.posL ⟨0, Nat.succ_pos p⟩).val = (s.posL ⟨0, hp_pos⟩).val := by
        have h0 : (⟨0, Nat.succ_pos p⟩ : Fin (p + 1)) = (⟨0, hp_pos⟩ : Fin p).castSucc :=
          Fin.ext rfl
        rw [h0, BarStacking.posL_pushL_castSucc]
      rw [hcross_emp, Finset.sum_empty, zero_add,
        dite_eq_left ⟨Nat.succ_pos p, hnflB, hB_pos, hmem_succ⟩,
        dite_eq_right (fun h => hmem_prev h.2.2.choose_spec), zero_add, hlp_eq, hpos_push,
        ← huc_pred]
    · have hw_lt_B : w < B := lt_of_le_of_ne
        (by change uc.val + 1 ≤ B.val; have : uc.val < B.val := huc_lt_B; omega) hwB
      have hw_mem_L : w ∈ G.leftChildVerts rf B p := by
        rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hw_sub with heq | ⟨c', hc', hwc'⟩
        · exact (hwB heq).elim
        · have hpc' : rf.parent c' = some B := (rf.mem_children_iff B c').1 hc'
          have hadj' : G.graph.Adj B c' := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpc'))
          have hc'B : c' < B := by
            rcases lt_trichotomy c' B with h1 | h1 | h1
            · exact h1
            · exact (G.graph.ne_of_adj hadj' h1.symm).elim
            · exact (lt_asymm hw_lt_B (G.child_subtreeVerts_gt hF_dep rf hc' h1 hwc')).elim
          have hc_lt_c' : c < c' := by
            by_contra hge
            push Not at hge
            by_cases heqc : c = c'
            · subst heqc
              have hle := le_maxSubtree rf hwc'
              have : uc.val + 1 ≤ uc.val := hle
              omega
            · have hlt' : c' < c := lt_of_le_of_ne hge (Ne.symm heqc)
              have hwc := G.disjoint_subtreeVerts_lt hF_dep rf hc' hc_ch hlt' hwc'
                (maxSubtree_mem rf c)
              have : uc.val + 1 < uc.val := hwc
              omega
          let i' := G.leftIdx c' B hc'B hadj'.symm
          have hi'_lt_p : i'.val < p := by
            by_contra hge
            push Not at hge
            by_cases heqi : i'.val = p
            · have : c' = c := by rw [← G.getElem_leftIdx c' B hc'B hadj'.symm]; simp [i', c, heqi]
              exact lt_irrefl c (this ▸ hc_lt_c')
            · have hdec := (List.pairwise_iff_getElem.1 (G.pairwise_gt_leftNeighbors B)) p i'.val hp
                i'.isLt (by omega)
              rw [G.getElem_leftIdx c' B hc'B hadj'.symm] at hdec
              exact lt_asymm hc_lt_c' hdec
          refine (G.mem_leftChildVerts rf B p).2 ⟨i', ⟨hi'_lt_p, ?_⟩, ?_⟩
          · simpa [i', G.getElem_leftIdx] using hpc'
          · simpa [i', G.getElem_leftIdx] using hwc'
      have hL_ne : (G.leftChildVerts rf B p).Nonempty := ⟨w, hw_mem_L⟩
      have hw_min : (G.leftChildVerts rf B p).min' hL_ne = w := by
        apply le_antisymm (Finset.min'_le _ w hw_mem_L)
        have hlt_min := G.leftChild_lt_prev hF_dep rf B (q := q) hp hpar (maxSubtree_mem rf c)
          (Finset.mem_union_left _ (Finset.min'_mem _ hL_ne))
        change uc.val + 1 ≤ ((G.leftChildVerts rf B p).min' hL_ne).val
        have : uc.val < ((G.leftChildVerts rf B p).min' hL_ne).val := hlt_min
        omega
      have hcross_eq : G.depDirectedEdges.filter (fun e => e.1 ∈ rf.subtreeVerts c ∧ e.2 ∈ U) =
          {(uc, w)} := by
        ext e
        simp only [Finset.mem_singleton]
        constructor
        · intro he; exact (hcross_sub e he).1
        · rintro rfl
          refine Finset.mem_filter.2 ⟨G.mem_depDirectedEdges.2
            ⟨by change uc.val < uc.val + 1; omega, (G.adlGraph_adj_iff.1 hadl).1⟩,
            maxSubtree_mem rf c, Finset.mem_union_left _ hw_mem_L⟩
      have hlp_eq : G.lowerLeftPos F rf B p q σ s = G.leftAdlPos F σ w := by
        unfold lowerLeftPos
        rw [dite_eq_left hL_ne, hw_min]
      have hBm1_iff : ∀ h0 : 0 < B.val,
          ((⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B (p + 1)) ↔
          ((⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B p) := by
        intro h0
        rw [hU_succ, Finset.mem_union]
        constructor
        · rintro (hc_in | h)
          · have hle := le_maxSubtree rf hc_in
            have h1 : B.val - 1 ≤ uc.val := hle
            have h2 : uc.val + 1 < B.val := hw_lt_B
            omega
          · exact h
        · exact Or.inr
      have hBm1_term :
          (@dite _ (0 < p + 1 ∧ G.IsNonFAdlLeft F B ∧
              ∃ h0 : 0 < B.val, (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B (p + 1))
            (Classical.propDecidable _)
            (fun h => G.seamAdlCost F ⟨B.val - 1, by omega⟩
              (G.rightAdlPos F σ ⟨B.val - 1, by omega⟩) (s.pushL.posL ⟨0, h.1⟩).val)
            (fun _ => 0)) =
          (@dite _ (0 < p ∧ G.IsNonFAdlLeft F B ∧
              ∃ h0 : 0 < B.val, (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B p)
            (Classical.propDecidable _)
            (fun h => G.seamAdlCost F ⟨B.val - 1, by omega⟩
              (G.rightAdlPos F σ ⟨B.val - 1, by omega⟩) (s.posL ⟨0, h.1⟩).val)
            (fun _ => 0)) := by
        by_cases h1 : 0 < p ∧ G.IsNonFAdlLeft F B ∧
            ∃ h0 : 0 < B.val, (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B p
        · have h2 : 0 < p + 1 ∧ G.IsNonFAdlLeft F B ∧
              ∃ h0 : 0 < B.val, (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B (p + 1) :=
            ⟨Nat.succ_pos p, h1.2.1, h1.2.2.choose, (hBm1_iff h1.2.2.choose).2 h1.2.2.choose_spec⟩
          rw [dite_eq_left h2, dite_eq_left h1]
          have h0 : (⟨0, h2.1⟩ : Fin (p + 1)) = (⟨0, h1.1⟩ : Fin p).castSucc := Fin.ext rfl
          rw [h0, BarStacking.posL_pushL_castSucc]
        · have h2 : ¬ (0 < p + 1 ∧ G.IsNonFAdlLeft F B ∧
              ∃ h0 : 0 < B.val,
                (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B (p + 1)) := by
            rintro ⟨_, hnfl, h0, hmem⟩
            have hmem_p := (hBm1_iff h0).1 hmem
            have hp_pos : 0 < p := by
              rw [G.mem_leftChildVerts] at hmem_p
              obtain ⟨i, ⟨hip, _⟩, _⟩ := hmem_p; omega
            exact h1 ⟨hp_pos, hnfl, h0, hmem_p⟩
          rw [dite_eq_right h2, dite_eq_right h1]
      rw [hcross_eq, Finset.sum_singleton, hBm1_term, hlp_eq,
        ← G.seamAdlCost_eq_edgeLengthOrZero huc_lt_n hadl hnF σ, add_comm]
  · have hcross_emp :
        G.depDirectedEdges.filter (fun e => e.1 ∈ rf.subtreeVerts c ∧ e.2 ∈ U) = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]; intro he
      exact hnf (hcross_sub e he).2
    have hBm1_term :
        (@dite _ (0 < p + 1 ∧ G.IsNonFAdlLeft F B ∧
            ∃ h0 : 0 < B.val, (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B (p + 1))
          (Classical.propDecidable _)
          (fun h => G.seamAdlCost F ⟨B.val - 1, by omega⟩
            (G.rightAdlPos F σ ⟨B.val - 1, by omega⟩) (s.pushL.posL ⟨0, h.1⟩).val)
          (fun _ => 0)) =
        (@dite _ (0 < p ∧ G.IsNonFAdlLeft F B ∧
            ∃ h0 : 0 < B.val, (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B p)
          (Classical.propDecidable _)
          (fun h => G.seamAdlCost F ⟨B.val - 1, by omega⟩
            (G.rightAdlPos F σ ⟨B.val - 1, by omega⟩) (s.posL ⟨0, h.1⟩).val)
          (fun _ => 0)) := by
      by_cases h1 : 0 < p ∧ G.IsNonFAdlLeft F B ∧
          ∃ h0 : 0 < B.val, (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B p
      · have h2 : 0 < p + 1 ∧ G.IsNonFAdlLeft F B ∧
            ∃ h0 : 0 < B.val, (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B (p + 1) :=
          ⟨Nat.succ_pos p, h1.2.1, h1.2.2.choose,
            by rw [hU_succ]; exact Finset.mem_union_right _ h1.2.2.choose_spec⟩
        rw [dite_eq_left h2, dite_eq_left h1]
        have h0 : (⟨0, h2.1⟩ : Fin (p + 1)) = (⟨0, h1.1⟩ : Fin p).castSucc := Fin.ext rfl
        rw [h0, BarStacking.posL_pushL_castSucc]
      · have h2 : ¬ (0 < p + 1 ∧ G.IsNonFAdlLeft F B ∧
            ∃ h0 : 0 < B.val, (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B (p + 1)) := by
          rintro ⟨_, hnfl, h0, hmem⟩
          rw [hU_succ, Finset.mem_union] at hmem
          rcases hmem with hmem_c | hmem_p
          · have hle := le_maxSubtree rf hmem_c
            have huc_eq : uc = ⟨B.val - 1, by omega⟩ := Fin.ext (by
              have h1' : B.val - 1 ≤ uc.val := Fin.le_def.1 hle
              have h2' : uc.val < B.val := huc_lt_B
              change uc.val = B.val - 1; omega)
            exact hnf (huc_eq ▸ ((G.isNonFAdlLeft_iff F B).1 hnfl).choose_spec)
          · have hp_pos : 0 < p := by
              rw [G.mem_leftChildVerts] at hmem_p
              obtain ⟨i, ⟨hip, _⟩, _⟩ := hmem_p; omega
            exact h1 ⟨hp_pos, hnfl, h0, hmem_p⟩
        rw [dite_eq_right h2, dite_eq_right h1]
    rw [hcross_emp, Finset.sum_empty, zero_add, hBm1_term, G.seamAdlCost_neg hnf, add_zero]

private lemma cross_edges_rightChild_eq [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) (B : Fin n) {p q : ℕ} (hq : q < (G.rightNeighbors B).length)
    (hpar : rf.parent (G.rightNeighbors B)[q] = some B)
    (σ : G.ChartStacking) (s : BarStacking p q) :
    let d := (G.rightNeighbors B)[q]
    let wd := minSubtree rf d
    have hwd_pos : 0 < wd.val := by
      have := G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B d).2 hpar)
        (G.mem_rightNeighbors.1 (List.getElem_mem hq)).1 (minSubtree_mem rf d)
      have : B.val < wd.val := this; omega
    let ud : Fin n := ⟨wd.val - 1, by omega⟩
    let U := G.leftChildVerts rf B p ∪ G.rightChildVerts rf B q
    (∑ e ∈ G.depDirectedEdges.filter (fun e => e.1 ∈ U ∧ e.2 ∈ rf.subtreeVerts d),
      G.edgeLengthOrZero σ e) +
    (@dite _ (0 < q + 1 ∧ G.IsNonFAdl F B ∧
        ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B (q + 1))
      (Classical.propDecidable _)
      (fun h => G.seamAdlCost F B (s.pushR.posR ⟨0, h.1⟩).val
        (G.leftAdlPos F σ ⟨B.val + 1, h.2.2.choose⟩))
      (fun _ => 0)) =
    (@dite _ (0 < q ∧ G.IsNonFAdl F B ∧
        ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B q)
      (Classical.propDecidable _)
      (fun h => G.seamAdlCost F B (s.posR ⟨0, h.1⟩).val
        (G.leftAdlPos F σ ⟨B.val + 1, h.2.2.choose⟩))
      (fun _ => 0)) +
    G.seamAdlCost F ud (G.lowerRightPos F rf B p q σ s) (G.leftAdlPos F σ wd) := by
  intro d wd hwd_pos ud U
  have hd_ch : d ∈ rf.children B := (rf.mem_children_iff B d).2 hpar
  have hBd : B < d := (G.mem_rightNeighbors.1 (List.getElem_mem hq)).1
  have hB_lt_wd : B < wd := G.child_subtreeVerts_gt hF_dep rf hd_ch hBd (minSubtree_mem rf d)
  have hud_lt_n : ud.val + 1 < n := by simp [ud]; omega
  have hud_succ : (⟨ud.val + 1, hud_lt_n⟩ : Fin n) = wd := Fin.ext (by simp [ud]; omega)
  have hcross_sub : ∀ e ∈ G.depDirectedEdges.filter (fun e => e.1 ∈ U ∧ e.2 ∈ rf.subtreeVerts d),
      e = (ud, wd) ∧ G.IsNonFAdl F ud := by
    intro e he
    obtain ⟨hdep_e, he1, he2⟩ := Finset.mem_filter.1 he
    obtain ⟨hlt, hdep⟩ := G.mem_depDirectedEdges.1 hdep_e
    have he1_not : e.1 ∉ rf.subtreeVerts d :=
      Finset.disjoint_left.1 (G.disjoint_prev_rightChild hF_dep rf B hq hpar) he1
    have hnF : ¬ F.Adj e.2 e.1 := by
      intro hF
      rcases Finset.mem_union.1 he1 with h1 | h1
      · rw [G.mem_leftChildVerts] at h1
        obtain ⟨i, ⟨_, hpi⟩, hei⟩ := h1
        have hne : d ≠ (G.leftNeighbors B)[i.val] := ne_of_gt
          ((G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1.trans hBd)
        exact rf.not_adj_between_distinct_children hd_ch ((rf.mem_children_iff B _).2 hpi) hne
          he2 hei hF
      · rw [G.mem_rightChildVerts] at h1
        obtain ⟨j, ⟨hjq, hpj⟩, hej⟩ := h1
        have hne : d ≠ (G.rightNeighbors B)[j.val] := fun h => by
          have := (List.nodup_iff_injective_getElem.1 (G.nodup_rightNeighbors B))
            (show (G.rightNeighbors B)[(⟨q, hq⟩ : Fin _).val] = (G.rightNeighbors B)[j.val] from h)
          have hv := congrArg Fin.val this; simp at hv; omega
        exact rf.not_adj_between_distinct_children hd_ch ((rf.mem_children_iff B _).2 hpj) hne
          he2 hej hF
    have hbd := G.boundary_nonFAdl_of_convex hF_nadl hF_reach
      ⟨d, rf.self_mem_subtreeVerts d⟩
      (fun u hu => reachable_of_mem_subtreeVerts rf hu)
      (fun u hu v hv z hz h1 h2 => G.subtreeVerts_convex hF_dep rf hu hv hz h1 h2)
      he2 he1_not hdep.symm hnF
    rcases hbd with ⟨he2_eq, hdn⟩ | ⟨_, hup⟩
    · have he2_wd : e.2 = wd := he2_eq.trans (minSubtree_eq rf d).symm
      have he1_ud : e.1 = ud := Fin.ext (by simp [ud, ← he2_wd]; omega)
      refine ⟨Prod.ext he1_ud he2_wd, (G.isNonFAdl_iff F ud).2 ⟨hud_lt_n, ?_, ?_⟩⟩
      · exact G.adlGraph_adj_iff.2 ⟨by rw [hud_succ, ← he1_ud, ← he2_wd]; exact hdep, Or.inl rfl⟩
      · intro hF; rw [hud_succ, ← he1_ud, ← he2_wd] at hF; exact hnF hF.symm
    · have : e.1.val < e.2.val := hlt; omega
  have hU_succ := G.rightChildVerts_succ_of_child rf B hq hpar
  by_cases hnf : G.IsNonFAdl F ud
  · obtain ⟨_, hadl, hnF⟩ := (G.isNonFAdl_iff F ud).1 hnf
    have hadl' : G.adlGraph.Adj ud wd := hud_succ ▸ hadl
    have hnF' : ¬ F.Adj ud wd := hud_succ ▸ hnF
    have hud_reach : F.Reachable B ud :=
      (reachable_of_mem_subtreeVerts rf
        (rf.subtreeVerts_subset_of_parent hpar (minSubtree_mem rf d))).trans
        (hF_reach wd ud (G.adlGraph_adj_iff.1 hadl').1.symm)
    have hud_sub : ud ∈ rf.subtreeVerts B :=
      G.subtreeVerts_convex hF_dep rf (rf.self_mem_subtreeVerts B)
        (rf.subtreeVerts_subset_of_parent hpar (minSubtree_mem rf d)) hud_reach
        (by change B.val ≤ wd.val - 1; have : B.val < wd.val := hB_lt_wd; omega)
        (by change wd.val - 1 ≤ wd.val; omega)
    by_cases hudB : ud = B
    · have hudB_val : wd.val - 1 = B.val := by
        have h := congrArg Fin.val hudB; dsimp [ud] at h; exact h
      have hB_lt_n : B.val + 1 < n := hudB ▸ hud_lt_n
      have hwd_succ : wd = ⟨B.val + 1, hB_lt_n⟩ := Fin.ext (by
        change wd.val = B.val + 1; omega)
      have hR_empty : G.rightChildVerts rf B q = ∅ := by
        ext z
        simp only [Finset.notMem_empty, iff_false]
        intro hz
        have hz_lt_wd : z < wd := G.prev_lt_rightChild hF_dep rf B (p := p) hq hpar
          (Finset.mem_union_right _ hz) (minSubtree_mem rf d)
        rw [G.mem_rightChildVerts] at hz
        obtain ⟨j, ⟨_, hpj⟩, hzj⟩ := hz
        have hBz : B < z := G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B _).2 hpj)
          (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1 hzj
        have h1 : B.val < z.val := hBz
        have h2 : z.val < wd.val := hz_lt_wd
        have h3 : wd.val = B.val + 1 := by have := congrArg Fin.val hwd_succ; simpa using this
        omega
      have hcross_emp :
          G.depDirectedEdges.filter (fun e => e.1 ∈ U ∧ e.2 ∈ rf.subtreeVerts d) = ∅ := by
        ext e; simp only [Finset.notMem_empty, iff_false]; intro he
        have ⟨heq, _⟩ := hcross_sub e he
        have he1 : e.1 ∈ U := (Finset.mem_filter.1 he).2.1
        rw [heq] at he1; change ud ∈ U at he1; rw [hudB] at he1
        rcases Finset.mem_union.1 he1 with h | h
        · rw [G.mem_leftChildVerts] at h
          obtain ⟨i, ⟨_, hpi⟩, hBi⟩ := h
          exact lt_irrefl B (G.child_subtreeVerts_lt hF_dep rf ((rf.mem_children_iff B _).2 hpi)
            (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1 hBi)
        · rw [hR_empty] at h; exact Finset.notMem_empty _ h
      have hnfB : G.IsNonFAdl F B := hudB ▸ hnf
      have hq_pos : 0 < q := by
        by_contra hq0
        have hq_eq : q = 0 := by omega
        obtain ⟨hlen, hget⟩ := G.getElem_rightNeighbors_zero_of_succ
          (G.dependentGraph_le (G.adlGraph_adj_iff.1 (hudB ▸ hwd_succ ▸ hadl')).1)
        have hd_eq : d = wd := by
          have : d = (G.rightNeighbors B)[0]'hlen := by simp only [d, hq_eq]
          rw [this, hget, ← hwd_succ]
        exact hnF' (hudB.symm ▸ hd_eq ▸ rf.adj_of_parent hpar)
      have hmem_succ : (⟨B.val + 1, hB_lt_n⟩ : Fin n) ∈ G.rightChildVerts rf B (q + 1) := by
        rw [hU_succ]; exact Finset.mem_union_right _ (hwd_succ ▸ minSubtree_mem rf d)
      have hmem_prev : ¬ (⟨B.val + 1, hB_lt_n⟩ : Fin n) ∈ G.rightChildVerts rf B q := by
        rw [hR_empty]; exact Finset.notMem_empty _
      have hrp_eq : G.lowerRightPos F rf B p q σ s = (s.posR ⟨0, hq_pos⟩).val := by
        unfold lowerRightPos
        rw [hR_empty, dite_eq_right Finset.not_nonempty_empty, dite_eq_left ⟨hq_pos, hnfB⟩]
      have hpos_push : (s.pushR.posR ⟨0, Nat.succ_pos q⟩).val = (s.posR ⟨0, hq_pos⟩).val := by
        have h0 : (⟨0, Nat.succ_pos q⟩ : Fin (q + 1)) = (⟨0, hq_pos⟩ : Fin q).castSucc :=
          Fin.ext rfl
        rw [h0, BarStacking.posR_pushR_castSucc]
      rw [hcross_emp, Finset.sum_empty, zero_add,
        dite_eq_left ⟨Nat.succ_pos q, hnfB, hB_lt_n, hmem_succ⟩,
        dite_eq_right (fun h => hmem_prev h.2.2.choose_spec), zero_add, hrp_eq, hpos_push,
        hudB, ← hwd_succ]
    · have hB_lt_ud : B < ud := lt_of_le_of_ne
        (by change B.val ≤ wd.val - 1; have : B.val < wd.val := hB_lt_wd; omega) (Ne.symm hudB)
      have hud_mem_R : ud ∈ G.rightChildVerts rf B q := by
        rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hud_sub with heq | ⟨d', hd', hud'⟩
        · exact (hudB heq).elim
        · have hpd' : rf.parent d' = some B := (rf.mem_children_iff B d').1 hd'
          have hadj' : G.graph.Adj B d' := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpd'))
          have hBd' : B < d' := by
            rcases lt_trichotomy d' B with h1 | h1 | h1
            · exact (lt_asymm hB_lt_ud (G.child_subtreeVerts_lt hF_dep rf hd' h1 hud')).elim
            · exact (G.graph.ne_of_adj hadj' h1.symm).elim
            · exact h1
          have hd'_lt_d : d' < d := by
            by_contra hge
            push Not at hge
            by_cases heqd : d' = d
            · subst heqd
              have hle := minSubtree_le rf hud'
              have : wd.val ≤ wd.val - 1 := hle
              omega
            · have hlt' : d < d' := lt_of_le_of_ne hge (Ne.symm heqd)
              have hwd := G.disjoint_subtreeVerts_lt hF_dep rf hd_ch hd' hlt'
                (minSubtree_mem rf d) hud'
              have : wd.val < wd.val - 1 := hwd
              omega
          let j' := G.rightIdx B d' hBd' hadj'
          have hj'_lt_q : j'.val < q := by
            by_contra hge
            push Not at hge
            by_cases heqj : j'.val = q
            · have : d' = d := by rw [← G.getElem_rightIdx B d' hBd' hadj']; simp [j', d, heqj]
              exact lt_irrefl d (this ▸ hd'_lt_d)
            · have hinc := (List.pairwise_iff_getElem.1 (G.pairwise_lt_rightNeighbors B))
                q j'.val hq j'.isLt (by omega)
              rw [G.getElem_rightIdx B d' hBd' hadj'] at hinc
              exact lt_asymm hd'_lt_d hinc
          refine (G.mem_rightChildVerts rf B q).2 ⟨j', ⟨hj'_lt_q, ?_⟩, ?_⟩
          · simpa [j', G.getElem_rightIdx] using hpd'
          · simpa [j', G.getElem_rightIdx] using hud'
      have hR_ne : (G.rightChildVerts rf B q).Nonempty := ⟨ud, hud_mem_R⟩
      have hud_max : (G.rightChildVerts rf B q).max' hR_ne = ud := by
        apply le_antisymm _ (Finset.le_max' _ ud hud_mem_R)
        have hmax_lt := G.prev_lt_rightChild hF_dep rf B (p := p) hq hpar
          (Finset.mem_union_right _ (Finset.max'_mem _ hR_ne)) (minSubtree_mem rf d)
        change ((G.rightChildVerts rf B q).max' hR_ne).val ≤ wd.val - 1
        have : ((G.rightChildVerts rf B q).max' hR_ne).val < wd.val := hmax_lt
        omega
      have hcross_eq : G.depDirectedEdges.filter (fun e => e.1 ∈ U ∧ e.2 ∈ rf.subtreeVerts d) =
          {(ud, wd)} := by
        ext e; simp only [Finset.mem_singleton]
        constructor
        · intro he; exact (hcross_sub e he).1
        · rintro rfl
          refine Finset.mem_filter.2 ⟨G.mem_depDirectedEdges.2
            ⟨by change ud.val < wd.val; simp [ud]; omega, (G.adlGraph_adj_iff.1 hadl').1⟩,
            Finset.mem_union_right _ hud_mem_R, minSubtree_mem rf d⟩
      have hrp_eq : G.lowerRightPos F rf B p q σ s = G.rightAdlPos F σ ud := by
        unfold lowerRightPos; rw [dite_eq_left hR_ne, hud_max]
      have hBp1_iff : ∀ hB : B.val + 1 < n,
          ((⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B (q + 1)) ↔
          ((⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B q) := by
        intro hB
        rw [hU_succ, Finset.mem_union]
        constructor
        · rintro (h | hd_in)
          · exact h
          · have hle := minSubtree_le rf hd_in
            have h1 : wd.val ≤ B.val + 1 := hle
            have h2 : B.val < wd.val - 1 := hB_lt_ud
            omega
        · exact Or.inl
      have hBp1_term :
          (@dite _ (0 < q + 1 ∧ G.IsNonFAdl F B ∧
              ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B (q + 1))
            (Classical.propDecidable _)
            (fun h => G.seamAdlCost F B (s.pushR.posR ⟨0, h.1⟩).val
              (G.leftAdlPos F σ ⟨B.val + 1, h.2.2.choose⟩))
            (fun _ => 0)) =
          (@dite _ (0 < q ∧ G.IsNonFAdl F B ∧
              ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B q)
            (Classical.propDecidable _)
            (fun h => G.seamAdlCost F B (s.posR ⟨0, h.1⟩).val
              (G.leftAdlPos F σ ⟨B.val + 1, h.2.2.choose⟩))
            (fun _ => 0)) := by
        by_cases h1 : 0 < q ∧ G.IsNonFAdl F B ∧
            ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B q
        · have h2 : 0 < q + 1 ∧ G.IsNonFAdl F B ∧
              ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B (q + 1) :=
            ⟨Nat.succ_pos q, h1.2.1, h1.2.2.choose, (hBp1_iff h1.2.2.choose).2 h1.2.2.choose_spec⟩
          rw [dite_eq_left h2, dite_eq_left h1]
          have h0 : (⟨0, h2.1⟩ : Fin (q + 1)) = (⟨0, h1.1⟩ : Fin q).castSucc := Fin.ext rfl
          rw [h0, BarStacking.posR_pushR_castSucc]
        · have h2 : ¬ (0 < q + 1 ∧ G.IsNonFAdl F B ∧
              ∃ hB : B.val + 1 < n,
                (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B (q + 1)) := by
            rintro ⟨_, hnfB, hB, hmem⟩
            have hmem_q := (hBp1_iff hB).1 hmem
            have hq_pos : 0 < q := by
              rw [G.mem_rightChildVerts] at hmem_q
              obtain ⟨j, ⟨hjq, _⟩, _⟩ := hmem_q; omega
            exact h1 ⟨hq_pos, hnfB, hB, hmem_q⟩
          rw [dite_eq_right h2, dite_eq_right h1]
      rw [hcross_eq, Finset.sum_singleton, hBp1_term, hrp_eq, ← hud_succ,
        ← G.seamAdlCost_eq_edgeLengthOrZero hud_lt_n hadl hnF σ, add_comm]
  · have hcross_emp :
        G.depDirectedEdges.filter (fun e => e.1 ∈ U ∧ e.2 ∈ rf.subtreeVerts d) = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]; intro he
      exact hnf (hcross_sub e he).2
    have hBp1_term :
        (@dite _ (0 < q + 1 ∧ G.IsNonFAdl F B ∧
            ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B (q + 1))
          (Classical.propDecidable _)
          (fun h => G.seamAdlCost F B (s.pushR.posR ⟨0, h.1⟩).val
            (G.leftAdlPos F σ ⟨B.val + 1, h.2.2.choose⟩))
          (fun _ => 0)) =
        (@dite _ (0 < q ∧ G.IsNonFAdl F B ∧
            ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B q)
          (Classical.propDecidable _)
          (fun h => G.seamAdlCost F B (s.posR ⟨0, h.1⟩).val
            (G.leftAdlPos F σ ⟨B.val + 1, h.2.2.choose⟩))
          (fun _ => 0)) := by
      by_cases h1 : 0 < q ∧ G.IsNonFAdl F B ∧
          ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B q
      · have h2 : 0 < q + 1 ∧ G.IsNonFAdl F B ∧
            ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B (q + 1) :=
          ⟨Nat.succ_pos q, h1.2.1, h1.2.2.choose,
            by rw [hU_succ]; exact Finset.mem_union_left _ h1.2.2.choose_spec⟩
        rw [dite_eq_left h2, dite_eq_left h1]
        have h0 : (⟨0, h2.1⟩ : Fin (q + 1)) = (⟨0, h1.1⟩ : Fin q).castSucc := Fin.ext rfl
        rw [h0, BarStacking.posR_pushR_castSucc]
      · have h2 : ¬ (0 < q + 1 ∧ G.IsNonFAdl F B ∧
            ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B (q + 1)) := by
          rintro ⟨_, hnfB, hB, hmem⟩
          rw [hU_succ, Finset.mem_union] at hmem
          rcases hmem with hmem_q | hmem_d
          · have hq_pos : 0 < q := by
              rw [G.mem_rightChildVerts] at hmem_q
              obtain ⟨j, ⟨hjq, _⟩, _⟩ := hmem_q; omega
            exact h1 ⟨hq_pos, hnfB, hB, hmem_q⟩
          · have hle := minSubtree_le rf hmem_d
            have hud_eq : ud = B := Fin.ext (by
              have h1' : wd.val ≤ B.val + 1 := Fin.le_def.1 hle
              have h2' : B.val < wd.val := hB_lt_wd
              change wd.val - 1 = B.val; omega)
            exact hnf (hud_eq ▸ hnfB)
        rw [dite_eq_right h2, dite_eq_right h1]
    rw [hcross_emp, Finset.sum_empty, zero_add, hBp1_term, G.seamAdlCost_neg hnf, add_zero]

/-! ### 3. Step Identities for `lowerOptPlus` (`pushL` and `pushR`) -/

/-- Exact left-step `pushL` cost decomposition for a child block `l_p`. -/
lemma lowerCostPlus_pushL_child [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) (B : Fin n) {p q : ℕ}
    (hp1 : p + 1 ≤ (G.leftNeighbors B).length) (hq : q ≤ (G.rightNeighbors B).length)
    (hpar : rf.parent (G.leftNeighbors B)[p] = some B)
    (σ : G.ChartStacking) (s : BarStacking p q) :
    let c := (G.leftNeighbors B)[p]
    have hcB := G.mem_leftNeighbors.1 (List.getElem_mem hp1)
    G.lowerCostPlus hF_dep rf B (p + 1) q hp1 hq σ s.pushL =
      G.lowerCostPlus hF_dep rf B p q (Nat.le_of_succ_le hp1) hq σ s +
      G.subtreeCostPlus rf c σ +
      G.depEdgeLambda c B hcB.1 hcB.2 (G.parentBlockPosPlus hF_dep rf c B hpar (σ c)) q +
      G.seamAdlCost F (maxSubtree rf c) (G.rightAdlPos F σ (maxSubtree rf c))
        (G.lowerLeftPos F rf B p q σ s) := by
  intro c hcB
  have hU_eq : G.leftChildVerts rf B (p + 1) ∪ G.rightChildVerts rf B q =
      rf.subtreeVerts c ∪ (G.leftChildVerts rf B p ∪ G.rightChildVerts rf B q) := by
    rw [G.leftChildVerts_succ_of_child rf B hp1 hpar, Finset.union_assoc]
  have hlt : ∀ x ∈ rf.subtreeVerts c,
      ∀ y ∈ G.leftChildVerts rf B p ∪ G.rightChildVerts rf B q, x < y :=
    fun _ hx _ hy => G.leftChild_lt_prev hF_dep rf B hp1 hpar hx hy
  have hdisj := G.disjoint_leftChild_prev hF_dep rf B hp1 hpar (q := q)
  have hcross := G.cross_edges_leftChild_eq hF_nadl hF_dep hF_reach rf B hp1 hpar σ s
  rw [G.subtreeCostPlus_eq]; unfold lowerCostPlus
  rw [hU_eq, Finset.sum_union hdisj, G.sum_depEdgesIn_union_of_lt hlt σ, Fin.sum_univ_castSucc]
  simp only [BarStacking.posL_pushL_castSucc, BarStacking.posR_pushL, BarStacking.posL_pushL_last,
    Fin.val_castSucc, Fin.val_last, dite_eq_left hpar]
  linarith [hcross]

/-- Exact right-step `pushR` cost decomposition for a child block `r_q`. -/
lemma lowerCostPlus_pushR_child [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_nadl : G.nadlGraph ≤ F) (hF_dep : F ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b → F.Reachable a b)
    (rf : RootedForest F) (B : Fin n) {p q : ℕ}
    (hp : p ≤ (G.leftNeighbors B).length) (hq1 : q + 1 ≤ (G.rightNeighbors B).length)
    (hpar : rf.parent (G.rightNeighbors B)[q] = some B)
    (σ : G.ChartStacking) (s : BarStacking p q) :
    let d := (G.rightNeighbors B)[q]
    have hBd := G.mem_rightNeighbors.1 (List.getElem_mem hq1)
    have hwd_pos : 0 < (minSubtree rf d).val := by
      have := G.child_subtreeVerts_gt hF_dep rf ((rf.mem_children_iff B d).2 hpar) hBd.1
        (minSubtree_mem rf d)
      have : B.val < (minSubtree rf d).val := this; omega
    G.lowerCostPlus hF_dep rf B p (q + 1) hp hq1 σ s.pushR =
      G.lowerCostPlus hF_dep rf B p q hp (Nat.le_of_succ_le hq1) σ s +
      G.subtreeCostPlus rf d σ +
      G.depEdgeLambda B d hBd.1 hBd.2 p (G.parentBlockPosPlus hF_dep rf d B hpar (σ d)) +
      G.seamAdlCost F ⟨(minSubtree rf d).val - 1, by omega⟩
        (G.lowerRightPos F rf B p q σ s) (G.leftAdlPos F σ (minSubtree rf d)) := by
  intro d hBd hwd_pos
  have hU_eq : G.leftChildVerts rf B p ∪ G.rightChildVerts rf B (q + 1) =
      (G.leftChildVerts rf B p ∪ G.rightChildVerts rf B q) ∪ rf.subtreeVerts d := by
    rw [G.rightChildVerts_succ_of_child rf B hq1 hpar, ← Finset.union_assoc]
  have hlt : ∀ x ∈ G.leftChildVerts rf B p ∪ G.rightChildVerts rf B q,
      ∀ y ∈ rf.subtreeVerts d, x < y :=
    fun _ hx _ hy => G.prev_lt_rightChild hF_dep rf B hq1 hpar hx hy
  have hdisj := G.disjoint_prev_rightChild hF_dep rf B hq1 hpar (p := p)
  have hcross := G.cross_edges_rightChild_eq hF_nadl hF_dep hF_reach rf B hq1 hpar σ s
  rw [G.subtreeCostPlus_eq]; unfold lowerCostPlus
  rw [hU_eq, Finset.sum_union hdisj, G.sum_depEdgesIn_union_of_lt hlt σ, Fin.sum_univ_castSucc]
  simp only [BarStacking.posL_pushR, BarStacking.posR_pushR_castSucc, BarStacking.posR_pushR_last,
    Fin.val_castSucc, Fin.val_last, dite_eq_left hpar]
  linarith [hcross]

/-- Exact left-step `pushL` cost for a non-child block `l_p`. -/
lemma lowerCostPlus_pushL_not_child [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F) (B : Fin n) {p q : ℕ}
    (hp1 : p + 1 ≤ (G.leftNeighbors B).length) (hq : q ≤ (G.rightNeighbors B).length)
    (hpar : rf.parent (G.leftNeighbors B)[p] ≠ some B)
    (σ : G.ChartStacking) (s : BarStacking p q) :
    G.lowerCostPlus hF_dep rf B (p + 1) q hp1 hq σ s.pushL =
      G.lowerCostPlus hF_dep rf B p q (Nat.le_of_succ_le hp1) hq σ s +
      G.indepBlockCostL B ⟨p, hp1⟩ q := by
  have hU_eq := G.leftChildVerts_succ_of_not_child rf B hp1 hpar
  unfold lowerCostPlus
  have hL_adl :
      (@dite _ (0 < p + 1 ∧ G.IsNonFAdlLeft F B ∧
          ∃ h0 : 0 < B.val, (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B (p + 1))
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F ⟨B.val - 1, by omega⟩
          (G.rightAdlPos F σ ⟨B.val - 1, by omega⟩) (s.pushL.posL ⟨0, h.1⟩).val)
        (fun _ => 0)) =
      (@dite _ (0 < p ∧ G.IsNonFAdlLeft F B ∧
          ∃ h0 : 0 < B.val, (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B p)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F ⟨B.val - 1, by omega⟩
          (G.rightAdlPos F σ ⟨B.val - 1, by omega⟩) (s.posL ⟨0, h.1⟩).val)
        (fun _ => 0)) := by
    by_cases h1 : 0 < p ∧ G.IsNonFAdlLeft F B ∧
        ∃ h0 : 0 < B.val, (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B p
    · have h2 : 0 < p + 1 ∧ G.IsNonFAdlLeft F B ∧
          ∃ h0 : 0 < B.val, (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B (p + 1) :=
        ⟨Nat.succ_pos p, h1.2.1, h1.2.2.choose, by rw [hU_eq]; exact h1.2.2.choose_spec⟩
      rw [dite_eq_left h2, dite_eq_left h1]
      have h0 : (⟨0, h2.1⟩ : Fin (p + 1)) = (⟨0, h1.1⟩ : Fin p).castSucc := Fin.ext rfl
      rw [h0, BarStacking.posL_pushL_castSucc]
    · have h2 : ¬ (0 < p + 1 ∧ G.IsNonFAdlLeft F B ∧
          ∃ h0 : 0 < B.val, (⟨B.val - 1, by omega⟩ : Fin n) ∈ G.leftChildVerts rf B (p + 1)) := by
        rintro ⟨_, hnfl, h0, hmem⟩
        rw [hU_eq] at hmem
        have hp_pos : 0 < p := by
          rw [G.mem_leftChildVerts] at hmem
          obtain ⟨i, ⟨hip, _⟩, _⟩ := hmem; omega
        exact h1 ⟨hp_pos, hnfl, h0, hmem⟩
      rw [dite_eq_right h2, dite_eq_right h1]
  rw [hL_adl, Fin.sum_univ_castSucc]
  simp only [hU_eq, BarStacking.posL_pushL_castSucc, BarStacking.posR_pushL,
    BarStacking.posL_pushL_last, Fin.val_castSucc, Fin.val_last, dite_eq_right hpar]
  ring

/-- Exact right-step `pushR` cost for a non-child block `r_q`. -/
lemma lowerCostPlus_pushR_not_child [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F) (B : Fin n) {p q : ℕ}
    (hp : p ≤ (G.leftNeighbors B).length) (hq1 : q + 1 ≤ (G.rightNeighbors B).length)
    (hpar : rf.parent (G.rightNeighbors B)[q] ≠ some B)
    (σ : G.ChartStacking) (s : BarStacking p q) :
    G.lowerCostPlus hF_dep rf B p (q + 1) hp hq1 σ s.pushR =
      G.lowerCostPlus hF_dep rf B p q hp (Nat.le_of_succ_le hq1) σ s +
      G.indepBlockCostR B ⟨q, hq1⟩ p := by
  have hU_eq := G.rightChildVerts_succ_of_not_child rf B hq1 hpar
  unfold lowerCostPlus
  have hR_adl :
      (@dite _ (0 < q + 1 ∧ G.IsNonFAdl F B ∧
          ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B (q + 1))
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F B (s.pushR.posR ⟨0, h.1⟩).val
          (G.leftAdlPos F σ ⟨B.val + 1, h.2.2.choose⟩))
        (fun _ => 0)) =
      (@dite _ (0 < q ∧ G.IsNonFAdl F B ∧
          ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B q)
        (Classical.propDecidable _)
        (fun h => G.seamAdlCost F B (s.posR ⟨0, h.1⟩).val
          (G.leftAdlPos F σ ⟨B.val + 1, h.2.2.choose⟩))
        (fun _ => 0)) := by
    by_cases h1 : 0 < q ∧ G.IsNonFAdl F B ∧
        ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B q
    · have h2 : 0 < q + 1 ∧ G.IsNonFAdl F B ∧
          ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B (q + 1) :=
        ⟨Nat.succ_pos q, h1.2.1, h1.2.2.choose, by rw [hU_eq]; exact h1.2.2.choose_spec⟩
      rw [dite_eq_left h2, dite_eq_left h1]
      have h0 : (⟨0, h2.1⟩ : Fin (q + 1)) = (⟨0, h1.1⟩ : Fin q).castSucc := Fin.ext rfl
      rw [h0, BarStacking.posR_pushR_castSucc]
    · have h2 : ¬ (0 < q + 1 ∧ G.IsNonFAdl F B ∧
          ∃ hB : B.val + 1 < n, (⟨B.val + 1, hB⟩ : Fin n) ∈ G.rightChildVerts rf B (q + 1)) := by
        rintro ⟨_, hnfB, hB, hmem⟩
        rw [hU_eq] at hmem
        have hq_pos : 0 < q := by
          rw [G.mem_rightChildVerts] at hmem
          obtain ⟨j, ⟨hjq, _⟩, _⟩ := hmem; omega
        exact h1 ⟨hq_pos, hnfB, hB, hmem⟩
      rw [dite_eq_right h2, dite_eq_right h1]
  rw [hR_adl, Fin.sum_univ_castSucc]
  simp only [hU_eq, BarStacking.posL_pushR, BarStacking.posR_pushR_castSucc,
    BarStacking.posR_pushR_last, Fin.val_castSucc, Fin.val_last, dite_eq_right hpar]
  ring

end LinkedBarChart

end Papers.arxiv_2511_16812
