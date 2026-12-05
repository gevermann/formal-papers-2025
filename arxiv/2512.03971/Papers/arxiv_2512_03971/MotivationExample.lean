module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zunchen Huang, Chenglu Jin, "Approximate
   Optimal Active Learning of Decision Trees", arXiv:2512.03971,
   https://arxiv.org/abs/2512.03971. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03971.ActiveLearning
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Motivation Example, Table 1, Table 2, and Non-Vacuity Witnesses

This module formalizes the worked motivation example from Section 5 (Table 1), the
hypothesis-space sizes from Section 6 (Table 2), the non-attainability of exact 50% halving
discussed in Section 6, and
intended-domain non-vacuity witnesses for the main theorems of Zunchen Huang and Chenglu Jin,
*Approximate Optimal Active Learning of Decision Trees* (`arXiv:2512.03971`).

## Main definitions

* `Papers.arxiv_2512_03971.hiddenTree`: the true hidden depth-2 decision tree over 3 Boolean
  features from Section 5.1 (Node 1 tests `x_3`, Node 2 tests `x_1`, Node 3 tests `x_2`, leaves
  `[1, 0, 1, 0]`).
* `Papers.arxiv_2512_03971.table1Queries`: the 7 queried input-output pairs from Table 1.
* `Papers.arxiv_2512_03971.depth2Count`: exact factored formula computing
  `|treeVersionSpace 2 3 qs|` by summing independent leaf-choice products over the `3 ^ 3 = 27`
  internal-node assignments.

## Main results

* `Papers.arxiv_2512_03971.hiddenTree_eval` and `hiddenTree_table1_outputs`: exact oracle
  evaluations matching Table 1.
* `Papers.arxiv_2512_03971.table1_versionSpace_cards`: proves all 8 exact version-space sizes
  `432, 216, 108, 72, 35, 17, 9, 1` across Steps 0–7 of Table 1.
* `Papers.arxiv_2512_03971.table1_unique_hiddenTree`: after the 7 queries (without querying
  `(1, 1, 0)`), `hiddenTree` is the unique remaining hypothesis in `V_7`.
* `Papers.arxiv_2512_03971.table1_queries_exact_optimal` and
  `table1_step3_halving_strictly_lt_half`: every query in Table 1 achieves the exact maximum
  halving score over unqueried inputs, and at Step 3 (`|V_2| = 108`) the maximum achievable score
  is `36 < 54 = 108 / 2`.
* `Papers.arxiv_2512_03971.table2_hypothesis_sizes`: verifies all 9 hypothesis-space sizes from
  Table 2 via Lemma 1 (`card_fullDecisionTree`).
-/

public section

namespace Papers.arxiv_2512_03971

/-- Helper constructor for a 3-feature Boolean input `(x₁, x₂, x₃)`. -/
@[expose] def mkInput3 (b₁ b₂ b₃ : Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => b₁
  | ⟨1, _⟩ => b₂
  | ⟨2, _⟩ => b₃

/-- The 7 queried inputs from Table 1 (`\label{tab:approx-results}`, Section 5.2). -/
def table1Inputs : List (Fin 3 → Bool) :=
  [mkInput3 false false false,
   mkInput3 true true true,
   mkInput3 false false true,
   mkInput3 false true true,
   mkInput3 true false false,
   mkInput3 true false true,
   mkInput3 false true false]

/-- The 7 `(x*, y*)` query-response pairs from Table 1. -/
def table1Queries : List ((Fin 3 → Bool) × Bool) :=
  [(mkInput3 false false false, false),
   (mkInput3 true true true, true),
   (mkInput3 false false true, false),
   (mkInput3 false true true, false),
   (mkInput3 true false false, false),
   (mkInput3 true false true, true),
   (mkInput3 false true false, true)]

/-- The unqueried 8th input `(1, 1, 0)` noted in Section 5.2 as unnecessary to uniquely identify
`hiddenTree`. -/
def unqueriedInput : Fin 3 → Bool := mkInput3 true true false

/-- Feature assignment of the true hidden tree (Section 5.1):
Node 1 tests `x_3` (`2`), Node 2 tests `x_1` (`0`), Node 3 tests `x_2` (`1`). -/
def hiddenFeatures : InternalNode 2 → Fin 3
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

/-- Leaf label assignment of the true hidden tree (Section 5.1): `[1, 0, 1, 0]`. -/
def hiddenLeaves : Leaf 2 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => false

/-- The true hidden depth-2 decision tree over 3 Boolean features (Section 5.1). -/
def hiddenTree : FullDecisionTree 2 (Fin 3) Bool :=
  FullDecisionTree.ofAssignments hiddenFeatures hiddenLeaves

/-! ### Exact depth-2 evaluation and factored version-space counting -/

/-- Reached leaf index `0..3` in a depth-2 tree with root feature `f₁`, left-child feature `f₂`,
and right-child feature `f₃` on input `x : Fin 3 → Bool`. -/
@[expose] def leafIdx2 (f₁ f₂ f₃ : Fin 3) (x : Fin 3 → Bool) : Fin 4 :=
  if x f₁ then
    if x f₂ then 0 else 1
  else
    if x f₃ then 2 else 3

/-- Convert a triple `(f₁, f₂, f₃)` into an `InternalNode 2 → Fin 3` feature assignment. -/
@[expose] def tripleToFeatures (f₁ f₂ f₃ : Fin 3) : InternalNode 2 → Fin 3
  | ⟨0, _⟩ => f₁
  | ⟨1, _⟩ => f₂
  | ⟨2, _⟩ => f₃

private theorem evalLeaf_depth2 (t : FullDecisionTree 2 (Fin 3) Bool) (x : Fin 3 → Bool) :
    t.evalLeaf x = leafIdx2 (t.featureAt ⟨0, by decide⟩) (t.featureAt ⟨1, by decide⟩)
      (t.featureAt ⟨2, by decide⟩) x := by
  have hroot : t.reaches x (rootNode 2) = true := t.reaches_root x
  have h1 := t.reaches_leftChild x ⟨0, by decide⟩
  have h2 := t.reaches_rightChild x ⟨0, by decide⟩
  have h1l := t.reaches_leftChild x ⟨1, by decide⟩
  have h1r := t.reaches_rightChild x ⟨1, by decide⟩
  have h2l := t.reaches_leftChild x ⟨2, by decide⟩
  have h2r := t.reaches_rightChild x ⟨2, by decide⟩
  have h0eq : internalToNode (⟨0, by decide⟩ : InternalNode 2) = rootNode 2 := rfl
  have h1eq : leftChild (⟨0, by decide⟩ : InternalNode 2) = internalToNode ⟨1, by decide⟩ := rfl
  have h2eq : rightChild (⟨0, by decide⟩ : InternalNode 2) = internalToNode ⟨2, by decide⟩ := rfl
  rw [h0eq, hroot, Bool.true_and] at h1 h2
  rw [h1eq] at h1
  rw [h2eq] at h2
  cases hx0 : x (t.featureAt ⟨0, by decide⟩)
  · rw [hx0] at h2
    simp only [Bool.not_false] at h2
    cases hx2 : x (t.featureAt ⟨2, by decide⟩)
    · rw [h2, hx2] at h2r
      have hleaf : rightChild (⟨2, by decide⟩ : InternalNode 2) = leafToNode ⟨3, by decide⟩ := rfl
      rw [hleaf] at h2r
      have heq := (t.reaches_leafToNode_iff x ⟨3, by decide⟩).mp h2r
      dsimp only [leafIdx2]
      rw [hx0, hx2]
      exact heq.symm
    · rw [h2, hx2] at h2l
      have hleaf : leftChild (⟨2, by decide⟩ : InternalNode 2) = leafToNode ⟨2, by decide⟩ := rfl
      rw [hleaf] at h2l
      have heq := (t.reaches_leafToNode_iff x ⟨2, by decide⟩).mp h2l
      dsimp only [leafIdx2]
      rw [hx0, hx2]
      exact heq.symm
  · rw [hx0] at h1
    cases hx1 : x (t.featureAt ⟨1, by decide⟩)
    · rw [h1, hx1] at h1r
      have hleaf : rightChild (⟨1, by decide⟩ : InternalNode 2) = leafToNode ⟨1, by decide⟩ := rfl
      rw [hleaf] at h1r
      have heq := (t.reaches_leafToNode_iff x ⟨1, by decide⟩).mp h1r
      dsimp only [leafIdx2]
      rw [hx0, hx1]
      exact heq.symm
    · rw [h1, hx1] at h1l
      have hleaf : leftChild (⟨1, by decide⟩ : InternalNode 2) = leafToNode ⟨0, by decide⟩ := rfl
      rw [hleaf] at h1l
      have heq := (t.reaches_leafToNode_iff x ⟨0, by decide⟩).mp h1l
      dsimp only [leafIdx2]
      rw [hx0, hx1]
      exact heq.symm

theorem eval_depth2 (t : FullDecisionTree 2 (Fin 3) Bool) (x : Fin 3 → Bool) :
    t.eval x = t.leafAt (leafIdx2 (t.featureAt ⟨0, by decide⟩) (t.featureAt ⟨1, by decide⟩)
      (t.featureAt ⟨2, by decide⟩) x) := by
  rw [t.eval_eq_leafAt_evalLeaf, evalLeaf_depth2]

/-- Exact Boolean formula computed by `hiddenTree`: the multiplexer `if x 2 then x 0 else x 1`. -/
theorem hiddenTree_eval (x : Fin 3 → Bool) :
    hiddenTree.eval x = if x 2 then x 0 else x 1 := by
  rw [eval_depth2]
  simp only [hiddenTree, FullDecisionTree.featureAt_ofAssignments,
    FullDecisionTree.leafAt_ofAssignments, hiddenFeatures, leafIdx2]
  cases x 2 <;> cases x 0 <;> cases x 1 <;> rfl

/-- All 7 oracle evaluations in Table 1 match `hiddenTree.eval`. -/
theorem hiddenTree_table1_outputs :
    ∀ p ∈ table1Queries, hiddenTree.eval p.1 = p.2 := by
  intro p hp
  simp only [table1Queries, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [hiddenTree_eval, mkInput3]

/-- Number of Boolean labels `{false, true}` at leaf `v : Fin 4` compatible with `qs` under
internal feature choices `(f₁, f₂, f₃)`. -/
@[expose] def leafChoices2 (f₁ f₂ f₃ : Fin 3) (qs : List ((Fin 3 → Bool) × Bool)) (v : Fin 4) : ℕ :=
  let needFalse := qs.any fun p => leafIdx2 f₁ f₂ f₃ p.1 == v && p.2 == false
  let needTrue := qs.any fun p => leafIdx2 f₁ f₂ f₃ p.1 == v && p.2 == true
  if needFalse && needTrue then 0
  else if needFalse || needTrue then 1
  else 2

/-- Factored count of consistent depth-2 trees over 3 Boolean features: sum over the `27` internal
feature triples of the product of independent leaf choices over the `4` leaves. -/
@[expose] def depth2Count (qs : List ((Fin 3 → Bool) × Bool)) : ℕ :=
  ∑ f₁ : Fin 3, ∑ f₂ : Fin 3, ∑ f₃ : Fin 3, ∏ v : Fin 4, leafChoices2 f₁ f₂ f₃ qs v

private theorem card_compatible_leaf_bit (f₁ f₂ f₃ : Fin 3) (qs : List ((Fin 3 → Bool) × Bool))
    (v : Fin 4) :
    (Finset.univ.filter fun b : Bool =>
        ∀ p ∈ qs, leafIdx2 f₁ f₂ f₃ p.1 = v → b = p.2).card =
      leafChoices2 f₁ f₂ f₃ qs v := by
  let P : Bool → Prop := fun b => ∀ p ∈ qs, leafIdx2 f₁ f₂ f₃ p.1 = v → b = p.2
  have hPfalse : P false ↔
      ¬ (qs.any fun p => leafIdx2 f₁ f₂ f₃ p.1 == v && p.2 == true) = true := by
    simp only [P, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, not_exists, not_and]
    constructor
    · intro h p hp hleaf htrue
      exact Bool.false_ne_true ((h p hp hleaf).trans htrue)
    · intro h p hp hleaf
      cases hy : p.2
      · rfl
      · exact False.elim (h p hp hleaf hy)
  have hPtrue : P true ↔
      ¬ (qs.any fun p => leafIdx2 f₁ f₂ f₃ p.1 == v && p.2 == false) = true := by
    simp only [P, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, not_exists, not_and]
    constructor
    · intro h p hp hleaf hfalse
      exact Bool.false_ne_true.symm ((h p hp hleaf).trans hfalse)
    · intro h p hp hleaf
      cases hy : p.2
      · exact False.elim (h p hp hleaf hy)
      · rfl
  have hsum : (Finset.univ.filter fun b : Bool => P b).card =
      (if P false then 1 else 0) + (if P true then 1 else 0) := by
    have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [Finset.card_filter, huniv, Finset.sum_pair Bool.false_ne_true]
  rw [hsum]
  dsimp only [leafChoices2]
  cases hf : qs.any fun p => leafIdx2 f₁ f₂ f₃ p.1 == v && p.2 == false <;>
    cases ht : qs.any fun p => leafIdx2 f₁ f₂ f₃ p.1 == v && p.2 == true
  · have hpf : P false := hPfalse.mpr (by rw [ht]; exact Bool.false_ne_true)
    have hpt : P true := hPtrue.mpr (by rw [hf]; exact Bool.false_ne_true)
    simp [hpf, hpt]
  · have hpf : ¬ P false := fun h => hPfalse.mp h ht
    have hpt : P true := hPtrue.mpr (by rw [hf]; exact Bool.false_ne_true)
    simp [hpf, hpt]
  · have hpf : P false := hPfalse.mpr (by rw [ht]; exact Bool.false_ne_true)
    have hpt : ¬ P true := fun h => hPtrue.mp h hf
    simp [hpf, hpt]
  · have hpf : ¬ P false := fun h => hPfalse.mp h ht
    have hpt : ¬ P true := fun h => hPtrue.mp h hf
    simp [hpf, hpt]

private theorem card_compatible_leaves (f₁ f₂ f₃ : Fin 3) (qs : List ((Fin 3 → Bool) × Bool)) :
    (Finset.univ.filter fun l : Leaf 2 → Bool =>
        ∀ p ∈ qs, l (leafIdx2 f₁ f₂ f₃ p.1) = p.2).card =
      ∏ v : Fin 4, leafChoices2 f₁ f₂ f₃ qs v := by
  let S : Fin 4 → Finset Bool := fun v =>
    Finset.univ.filter fun b : Bool => ∀ p ∈ qs, leafIdx2 f₁ f₂ f₃ p.1 = v → b = p.2
  have hpi : (Finset.univ.filter fun l : Fin 4 → Bool =>
        ∀ p ∈ qs, l (leafIdx2 f₁ f₂ f₃ p.1) = p.2) = Fintype.piFinset S := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
    constructor
    · intro h v p hp hv
      rw [← hv]
      exact h p hp
    · intro h p hp
      exact h (leafIdx2 f₁ f₂ f₃ p.1) p hp rfl
  change (Finset.univ.filter fun l : Fin 4 → Bool =>
      ∀ p ∈ qs, l (leafIdx2 f₁ f₂ f₃ p.1) = p.2).card = _
  rw [hpi, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact card_compatible_leaf_bit f₁ f₂ f₃ qs v

/-- Exact identity `|treeVersionSpace 2 3 qs| = depth2Count qs` for any query list `qs`. -/
theorem card_treeVersionSpace_depth2 (qs : List ((Fin 3 → Bool) × Bool)) :
    (treeVersionSpace 2 3 qs).card = depth2Count qs := by
  let toCoord : FullDecisionTree 2 (Fin 3) Bool → (Fin 3 × Fin 3 × Fin 3) × (Leaf 2 → Bool) :=
    fun t => ((t.featureAt ⟨0, by decide⟩, t.featureAt ⟨1, by decide⟩,
      t.featureAt ⟨2, by decide⟩), t.leafAt)
  let fromCoord : (Fin 3 × Fin 3 × Fin 3) × (Leaf 2 → Bool) → FullDecisionTree 2 (Fin 3) Bool :=
    fun p => FullDecisionTree.ofAssignments (tripleToFeatures p.1.1 p.1.2.1 p.1.2.2) p.2
  have hleft : ∀ t, fromCoord (toCoord t) = t := by
    intro t
    apply FullDecisionTree.ext_assignments
    · intro u
      rw [FullDecisionTree.featureAt_ofAssignments]
      fin_cases u <;> rfl
    · intro v
      exact FullDecisionTree.leafAt_ofAssignments _ _ v
  have hright : ∀ p, toCoord (fromCoord p) = p := by
    rintro ⟨⟨f₁, f₂, f₃⟩, l⟩
    ext
    · simp [toCoord, fromCoord, tripleToFeatures]
    · simp [toCoord, fromCoord, tripleToFeatures]
    · simp [toCoord, fromCoord, tripleToFeatures]
    · simp [toCoord, fromCoord]
  have hcard : (treeVersionSpace 2 3 qs).card =
      (Finset.univ.filter fun p : (Fin 3 × Fin 3 × Fin 3) × (Leaf 2 → Bool) =>
        ∀ q ∈ qs, p.2 (leafIdx2 p.1.1 p.1.2.1 p.1.2.2 q.1) = q.2).card := by
    refine Finset.card_bij (fun t _ => toCoord t) ?_ ?_ ?_
    · intro t ht
      rw [mem_treeVersionSpace_iff] at ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro q hq
      have h := ht q hq
      rw [eval_depth2] at h
      exact h
    · intro t₁ _ t₂ _ h
      rw [← hleft t₁, ← hleft t₂, h]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨fromCoord p, ?_, hright p⟩
      rw [mem_treeVersionSpace_iff]
      intro q hq
      rw [eval_depth2]
      simp only [fromCoord, FullDecisionTree.featureAt_ofAssignments,
        FullDecisionTree.leafAt_ofAssignments, tripleToFeatures]
      exact hp q hq
  rw [hcard]
  have hsum :
      (Finset.univ.filter fun p : (Fin 3 × Fin 3 × Fin 3) × (Leaf 2 → Bool) =>
        ∀ q ∈ qs, p.2 (leafIdx2 p.1.1 p.1.2.1 p.1.2.2 q.1) = q.2).card =
      ∑ f : Fin 3 × Fin 3 × Fin 3,
        (Finset.univ.filter fun l : Leaf 2 → Bool =>
          ∀ q ∈ qs, l (leafIdx2 f.1 f.2.1 f.2.2 q.1) = q.2).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.card_filter]
  rw [hsum]
  have hprod :
      (∑ f : Fin 3 × Fin 3 × Fin 3,
        (Finset.univ.filter fun l : Leaf 2 → Bool =>
          ∀ q ∈ qs, l (leafIdx2 f.1 f.2.1 f.2.2 q.1) = q.2).card) =
      ∑ f₁ : Fin 3, ∑ f₂ : Fin 3, ∑ f₃ : Fin 3,
        (Finset.univ.filter fun l : Leaf 2 → Bool =>
          ∀ q ∈ qs, l (leafIdx2 f₁ f₂ f₃ q.1) = q.2).card := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f₁ _ => ?_
    rw [Fintype.sum_prod_type]
  rw [hprod]
  unfold depth2Count
  refine Finset.sum_congr rfl fun f₁ _ =>
    Finset.sum_congr rfl fun f₂ _ =>
      Finset.sum_congr rfl fun f₃ _ => card_compatible_leaves f₁ f₂ f₃ qs

private theorem exactScore_depth2_eq (qs : List ((Fin 3 → Bool) × Bool)) (x : Fin 3 → Bool) :
    exactScore (treeVersionSpace 2 3 qs) x =
      min (depth2Count (qs ++ [(x, false)])) (depth2Count (qs ++ [(x, true)])) := by
  rw [exactScore_treeVersionSpace_eq, card_treeVersionSpace_depth2, card_treeVersionSpace_depth2]

/-! ### Table 1 (`\label{tab:approx-results}`, Section 5.2) exact verification -/

/-- **Table 1 (`\label{tab:approx-results}`, Section 5.2)**:
the exact version-space cardinalities after Steps 0 through 7 of the motivation example are
`432, 216, 108, 72, 35, 17, 9, 1`. -/
theorem table1_versionSpace_cards :
    (treeVersionSpace 2 3 (table1Queries.take 0)).card = 432 ∧
    (treeVersionSpace 2 3 (table1Queries.take 1)).card = 216 ∧
    (treeVersionSpace 2 3 (table1Queries.take 2)).card = 108 ∧
    (treeVersionSpace 2 3 (table1Queries.take 3)).card = 72 ∧
    (treeVersionSpace 2 3 (table1Queries.take 4)).card = 35 ∧
    (treeVersionSpace 2 3 (table1Queries.take 5)).card = 17 ∧
    (treeVersionSpace 2 3 (table1Queries.take 6)).card = 9 ∧
    (treeVersionSpace 2 3 (table1Queries.take 7)).card = 1 := by
  simp only [card_treeVersionSpace_depth2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **Unique Identification Without Querying `(1, 1, 0)` (Section 5.2)**:
after the 7 queries of Table 1, `hiddenTree` is the unique tree in `treeVersionSpace 2 3`, and
`(1, 1, 0)` was never queried. -/
theorem table1_unique_hiddenTree :
    treeVersionSpace 2 3 table1Queries = {hiddenTree} ∧
    unqueriedInput ∉ table1Queries.map Prod.fst := by
  have hmem : hiddenTree ∈ treeVersionSpace 2 3 table1Queries := by
    rw [mem_treeVersionSpace_iff]
    exact hiddenTree_table1_outputs
  have hcard : (treeVersionSpace 2 3 table1Queries).card = 1 := by
    have htake : table1Queries.take 7 = table1Queries := rfl
    rw [← htake]
    exact table1_versionSpace_cards.2.2.2.2.2.2.2
  have huniq : treeVersionSpace 2 3 table1Queries = {hiddenTree} := by
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hcard
    rw [ht, Finset.mem_singleton] at hmem
    subst hmem
    exact ht
  refine ⟨huniq, ?_⟩
  intro h
  simp only [table1Queries, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with h | h | h | h | h | h | h
  · exact Bool.false_ne_true.symm (congrFun h 0)
  · exact Bool.false_ne_true (congrFun h 2)
  · exact Bool.false_ne_true.symm (congrFun h 0)
  · exact Bool.false_ne_true.symm (congrFun h 0)
  · exact Bool.false_ne_true.symm (congrFun h 1)
  · exact Bool.false_ne_true.symm (congrFun h 1)
  · exact Bool.false_ne_true.symm (congrFun h 0)

/-- Every 3-bit Boolean vector equals `mkInput3 (x 0) (x 1) (x 2)`. -/
private theorem eq_mkInput3 (x : Fin 3 → Bool) : x = mkInput3 (x 0) (x 1) (x 2) := by
  funext i
  fin_cases i <;> rfl

/-- **Exact Halving Optimality of All 7 Queries in Table 1**:
at every step `k ∈ {0, ..., 6}`, the query `x_k` in Table 1 achieves the exact maximum halving
score `exactScore (treeVersionSpace 2 3 (table1Queries.take k))` over all inputs `x ∈ {0, 1}^3`
(with exact scores `216, 108, 36, 35, 17, 8, 1`). -/
theorem table1_queries_exact_optimal :
    ∀ k : Fin 7, ∀ x : Fin 3 → Bool,
      exactScore (treeVersionSpace 2 3 (table1Queries.take k.val)) x ≤
        exactScore (treeVersionSpace 2 3 (table1Queries.take k.val))
          (table1Queries[k.val]'(by simp [table1Queries])).1 := by
  intro k x
  rw [eq_mkInput3 x]
  generalize x 0 = b₁, x 1 = b₂, x 2 = b₃
  simp only [exactScore_depth2_eq]
  rcases k with ⟨k, hk⟩
  dsimp only
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · have hq : ∀ h, (table1Queries[0]'h).1 = mkInput3 false false false := fun _ => rfl
    rw [hq]
    have hm : min (depth2Count (table1Queries.take 0 ++ [(mkInput3 false false false, false)]))
        (depth2Count (table1Queries.take 0 ++ [(mkInput3 false false false, true)])) = 216 := by
      decide
    rw [hm]; cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
  · have hq : ∀ h, (table1Queries[1]'h).1 = mkInput3 true true true := fun _ => rfl
    rw [hq]
    have hm : min (depth2Count (table1Queries.take 1 ++ [(mkInput3 true true true, false)]))
        (depth2Count (table1Queries.take 1 ++ [(mkInput3 true true true, true)])) = 108 := by
      decide
    rw [hm]; cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
  · have hq : ∀ h, (table1Queries[2]'h).1 = mkInput3 false false true := fun _ => rfl
    rw [hq]
    have hm : min (depth2Count (table1Queries.take 2 ++ [(mkInput3 false false true, false)]))
        (depth2Count (table1Queries.take 2 ++ [(mkInput3 false false true, true)])) = 36 := by
      decide
    rw [hm]; cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
  · have hq : ∀ h, (table1Queries[3]'h).1 = mkInput3 false true true := fun _ => rfl
    rw [hq]
    have hm : min (depth2Count (table1Queries.take 3 ++ [(mkInput3 false true true, false)]))
        (depth2Count (table1Queries.take 3 ++ [(mkInput3 false true true, true)])) = 35 := by
      decide
    rw [hm]; cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
  · have hq : ∀ h, (table1Queries[4]'h).1 = mkInput3 true false false := fun _ => rfl
    rw [hq]
    have hm : min (depth2Count (table1Queries.take 4 ++ [(mkInput3 true false false, false)]))
        (depth2Count (table1Queries.take 4 ++ [(mkInput3 true false false, true)])) = 17 := by
      decide
    rw [hm]; cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
  · have hq : ∀ h, (table1Queries[5]'h).1 = mkInput3 true false true := fun _ => rfl
    rw [hq]
    have hm : min (depth2Count (table1Queries.take 5 ++ [(mkInput3 true false true, false)]))
        (depth2Count (table1Queries.take 5 ++ [(mkInput3 true false true, true)])) = 8 := by
      decide
    rw [hm]; cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
  · have hq : ∀ h, (table1Queries[6]'h).1 = mkInput3 false true false := fun _ => rfl
    rw [hq]
    have hm : min (depth2Count (table1Queries.take 6 ++ [(mkInput3 false true false, false)]))
        (depth2Count (table1Queries.take 6 ++ [(mkInput3 false true false, true)])) = 1 := by
      decide
    rw [hm]; cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
  · omega

/-- **Section 6 Discussion (Non-Attainability of Exact 50% Halving)**:
after Step 2 of Table 1 (`|V_2| = 108`), no input in `{0, 1}^3` eliminates half of the remaining
hypotheses: the maximum achievable score over all inputs is `36 < 54 = 108 / 2`. -/
theorem table1_step3_halving_strictly_lt_half :
    (treeVersionSpace 2 3 (table1Queries.take 2)).card = 108 ∧
    exactScore (treeVersionSpace 2 3 (table1Queries.take 2)) (mkInput3 false false true) = 36 ∧
    ∀ x : Fin 3 → Bool,
      exactScore (treeVersionSpace 2 3 (table1Queries.take 2)) x ≤ 36 := by
  refine ⟨table1_versionSpace_cards.2.2.1, ?_, ?_⟩
  · rw [exactScore_depth2_eq]
    decide
  · intro x
    rw [eq_mkInput3 x, exactScore_depth2_eq]
    generalize x 0 = b₁, x 1 = b₂, x 2 = b₃
    cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

/-! ### Table 2 (`\label{tab:cnf-size}`, Section 6) hypothesis-space sizes -/

/-- **Table 2 (`\label{tab:cnf-size}`, Section 6)**:
exact hypothesis-space cardinalities `|ℋ_{d,n}| = n ^ (2 ^ d - 1) * 2 ^ (2 ^ d)` for all nine
experimental configurations `(n, d) ∈ {3, 4, 5} × {2, 3, 4}`. -/
theorem table2_hypothesis_sizes :
    Fintype.card (FullDecisionTree 2 (Fin 3) Bool) = 432 ∧
    Fintype.card (FullDecisionTree 3 (Fin 3) Bool) = 559872 ∧
    Fintype.card (FullDecisionTree 4 (Fin 3) Bool) = 940369969152 ∧
    Fintype.card (FullDecisionTree 2 (Fin 4) Bool) = 1024 ∧
    Fintype.card (FullDecisionTree 3 (Fin 4) Bool) = 4194304 ∧
    Fintype.card (FullDecisionTree 4 (Fin 4) Bool) = 70368744177664 ∧
    Fintype.card (FullDecisionTree 2 (Fin 5) Bool) = 2000 ∧
    Fintype.card (FullDecisionTree 3 (Fin 5) Bool) = 20000000 ∧
    Fintype.card (FullDecisionTree 4 (Fin 5) Bool) = 2000000000000000 := by
  simp only [card_fullDecisionTree]
  norm_num

/-! ### Intended-domain joint-hypothesis non-vacuity witness -/

/-- Non-degenerate intended-domain witness inhabiting all hypotheses of `samcal_uniqueTree_sound`,
`samcal_funcEquivTree_sound`, `approx_optimal_query_ratio`, and
`computes_oracle_of_phiEquivCheck_unsat` on the depth-2, 3-feature decision-tree domain
(`hiddenTree`, `ε = 1 / 2`, exact model count, and `exactEquivCheckUnsat`). -/
theorem intended_domain_nonvacuity_witness :
    ∃ (hStar : FullDecisionTree 2 (Fin 3) Bool)
      (ε : ℝ)
      (approxCount : List ((Fin 3 → Bool) × Bool) → ℝ)
      (checker : List ((Fin 3 → Bool) × Bool) → Bool),
      hStar.Computes hiddenTree.eval ∧
      0 ≤ ε ∧ ε < 1 ∧
      (∀ qs, IsEpsApprox ε ((treeVersionSpace 2 3 qs).card : ℝ) (approxCount qs)) ∧
      IsSoundEquivChecker 2 3 checker ∧
      (∀ x : Fin 3 → Bool,
        ¬ (phiEquivCheck 2 3 Bool (listToSample table1Queries) x).Satisfiable) ∧
      (∀ t ∈ treeVersionSpace 2 3 table1Queries, t = hStar ∧ t.Computes hiddenTree.eval) := by
  refine ⟨hiddenTree, 1 / 2, fun qs => ((treeVersionSpace 2 3 qs).card : ℝ),
    exactEquivCheckUnsat 2 3, fun _ => rfl, by norm_num, by norm_num, ?_,
    exactEquivCheckUnsat_isSound 2 3, ?_, ?_⟩
  · intro qs
    exact isEpsApprox_self (by norm_num) (Nat.cast_nonneg _)
  · rw [phiEquivCheck_unsat_iff_functionalEquiv]
    intro t₁ ht₁ t₂ ht₂ x
    rw [← treeVersionSpace_eq_versionSpaceFinset, table1_unique_hiddenTree.1,
      Finset.mem_singleton] at ht₁ ht₂
    rw [ht₁, ht₂]
  · intro t ht
    rw [table1_unique_hiddenTree.1, Finset.mem_singleton] at ht
    subst ht
    exact ⟨rfl, fun _ => rfl⟩

end Papers.arxiv_2512_03971
