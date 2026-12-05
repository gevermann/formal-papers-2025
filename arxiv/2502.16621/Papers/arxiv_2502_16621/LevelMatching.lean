module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Matthias Pfretzschner, Peter
   Stumpf, "Segment Intersection Representations, Level Planarity and Constrained Ordering
   Problems", arXiv:2502.16621, https://arxiv.org/abs/2502.16621. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16621.LaminarExt

import Mathlib.Tactic.Linarith

/-!
# Linear-Time Reduction from Proper `𝒯`-Level Planarity to Matchings (`lem:level-monotone`)

This module formalizes Lemma `lem:level-monotone` (`main.tex:263-266`): given any concrete
`TLevelFin` instance `I`, `tlpToMatching I` produces in linear time an equivalent `TLevelFin`
instance whose underlying level graph is a matching (every vertex has degree exact `1`, indexed
as the `2 * |E|` half-edges of `I.edges`).
-/

public section

namespace Papers.arxiv_2502_16621

open scoped BigOperators

/-! ### Helper Lemmas on `LaminarTree` and Half-Edges (Darts) -/

/-- Flattening `leavesList` over a list of leaf nodes recovers the list itself. -/
theorem flatMap_leavesList_map_leaf {α : Type*} (l : List α) :
    (l.map LaminarTree.leaf).flatMap LaminarTree.leavesList = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.flatMap_cons, LaminarTree.leavesList_leaf,
      List.singleton_append, ih]

/-- Sum of `nodeCount` over a list of leaf nodes equals the list length. -/
theorem sum_nodeCount_map_leaf {α : Type*} (l : List α) :
    ((l.map LaminarTree.leaf).map LaminarTree.nodeCount).sum = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, LaminarTree.nodeCount_leaf, List.length_cons]
    omega

/-- Sum of a `flatMap` of `ℕ`-lists equals the sum of the individual sums. -/
private theorem sum_flatMap_nat {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

/-- Every leaf occurring in `t.leavesList` has its singleton in `t.constraintSets`. -/
theorem LaminarTree.singleton_mem_constraintSets {α : Type*} [DecidableEq α]
    (t : LaminarTree α) (v : α) (hv : v ∈ t.leavesList) :
    {v} ∈ t.constraintSets := by
  match t with
  | .empty => simp at hv
  | .leaf u =>
    rw [leavesList_leaf, List.mem_singleton] at hv
    subst hv
    rw [constraintSets_leaf]
    exact Finset.mem_singleton_self _
  | .node cs =>
    rw [leavesList_node, List.mem_flatMap] at hv
    obtain ⟨c, hc, hvc⟩ := hv
    rw [mem_constraintSets_node]
    exact Or.inr ⟨c, hc, singleton_mem_constraintSets c v hvc⟩
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp only [LaminarTree.node.sizeOf_spec]
  omega

/-- The original vertex `u : Fin I.numVerts` that half-edge `d : Fin (2 * I.edges.length)` stems
from (`e.1` for even `2 * idx`, `e.2` for odd `2 * idx + 1`). -/
def dartOwner (I : TLevelFin) (d : Fin (2 * I.edges.length)) : Fin I.numVerts :=
  let e := I.edges[d.val / 2]'(by omega)
  if d.val % 2 = 0 then e.1 else e.2

/-- The opposite endpoint in `I` of the edge carrying half-edge `d`. -/
def dartPartner (I : TLevelFin) (d : Fin (2 * I.edges.length)) : Fin I.numVerts :=
  let e := I.edges[d.val / 2]'(by omega)
  if d.val % 2 = 0 then e.2 else e.1

/-- Evaluation of `dartOwner` and `dartPartner` on even half-edges. -/
theorem dartOwner_partner_even (I : TLevelFin) (d : Fin (2 * I.edges.length))
    (hm : d.val % 2 = 0) :
    dartOwner I d = (I.edges[d.val / 2]'(by omega)).1 ∧
    dartPartner I d = (I.edges[d.val / 2]'(by omega)).2 := by
  exact ⟨by unfold dartOwner; simp only [hm, ↓reduceIte],
    by unfold dartPartner; simp only [hm, ↓reduceIte]⟩

/-- Evaluation of `dartOwner` and `dartPartner` on odd half-edges. -/
theorem dartOwner_partner_odd (I : TLevelFin) (d : Fin (2 * I.edges.length))
    (hm : d.val % 2 ≠ 0) :
    dartOwner I d = (I.edges[d.val / 2]'(by omega)).2 ∧
    dartPartner I d = (I.edges[d.val / 2]'(by omega)).1 := by
  exact ⟨by unfold dartOwner; simp only [hm, ↓reduceIte],
    by unfold dartPartner; simp only [hm, ↓reduceIte]⟩

/-- List of all half-edges `d : Fin (2 * I.edges.length)` stemming from vertex `v`. -/
def incidentDarts (I : TLevelFin) (v : Fin I.numVerts) : List (Fin (2 * I.edges.length)) :=
  (List.finRange (2 * I.edges.length)).filter fun d ↦ decide (dartOwner I d = v)

/-- Membership in `incidentDarts I v`. -/
theorem mem_incidentDarts_iff (I : TLevelFin) (v : Fin I.numVerts)
    (d : Fin (2 * I.edges.length)) :
    d ∈ incidentDarts I v ↔ dartOwner I d = v := by
  simp only [incidentDarts, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]

/-- `incidentDarts I v` has no duplicates. -/
theorem nodup_incidentDarts (I : TLevelFin) (v : Fin I.numVerts) :
    (incidentDarts I v).Nodup :=
  (List.nodup_finRange _).filter _

/-- Sum of lengths of `incidentDarts I v` over all `v : Fin I.numVerts` equals
`2 * I.edges.length`. -/
theorem sum_length_incidentDarts (I : TLevelFin) :
    ∑ v : Fin I.numVerts, (incidentDarts I v).length = 2 * I.edges.length := by
  have hcard : ∀ v : Fin I.numVerts,
      (incidentDarts I v).length =
        (Finset.univ.filter fun d : Fin (2 * I.edges.length) ↦ dartOwner I d = v).card := by
    intro v
    have hnd := nodup_incidentDarts I v
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext d
    simp only [List.mem_toFinset, mem_incidentDarts_iff, Finset.mem_filter, Finset.mem_univ,
      true_and]
  simp_rw [hcard]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := dartOwner I) (s := (Finset.univ : Finset (Fin (2 * I.edges.length))))
    (t := (Finset.univ : Finset (Fin I.numVerts))) (fun _ _ ↦ Finset.mem_univ _)
  rw [← hpart, Finset.card_univ, Fintype.card_fin]

/-! ### Exploding Laminar Trees and Building the Matching Instance -/

/-- Explode every leaf `v` of a `LaminarTree` into a node of its incident half-edges (or `.empty`
if `v` is isolated). -/
def explodeLaminarTree (I : TLevelFin) :
    LaminarTree (Fin I.numVerts) → LaminarTree (Fin (2 * I.edges.length))
  | .empty => .empty
  | .leaf v =>
    match incidentDarts I v with
    | [] => .empty
    | ds => .node (ds.map .leaf)
  | .node cs => .node (cs.attach.map fun ⟨c, _⟩ ↦ explodeLaminarTree I c)
termination_by t => sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem ‹_›
  simp only [LaminarTree.node.sizeOf_spec]
  omega

/-- Equation lemma for `explodeLaminarTree` on `.empty`. -/
theorem explodeLaminarTree_empty (I : TLevelFin) :
    explodeLaminarTree I .empty = .empty := by rw [explodeLaminarTree]

/-- Equation lemma for `explodeLaminarTree` on `.leaf`. -/
theorem explodeLaminarTree_leaf (I : TLevelFin) (v : Fin I.numVerts) :
    explodeLaminarTree I (.leaf v) =
      match incidentDarts I v with | [] => .empty | ds => .node (ds.map .leaf) := by
  rw [explodeLaminarTree]
  cases incidentDarts I v <;> rfl

/-- Equation lemma for `explodeLaminarTree` on `.node`. -/
theorem explodeLaminarTree_node (I : TLevelFin) (cs : List (LaminarTree (Fin I.numVerts))) :
    explodeLaminarTree I (.node cs) = .node (cs.map (explodeLaminarTree I)) := by
  rw [explodeLaminarTree]
  congr 1
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    congr 1

/-- `leavesList` of `explodeLaminarTree I t` equals `t.leavesList.flatMap (incidentDarts I)`. -/
theorem leavesList_explodeLaminarTree (I : TLevelFin) (t : LaminarTree (Fin I.numVerts)) :
    (explodeLaminarTree I t).leavesList = t.leavesList.flatMap (incidentDarts I) := by
  match t with
  | .empty =>
    rw [explodeLaminarTree_empty, LaminarTree.leavesList_empty, LaminarTree.leavesList_empty,
      List.flatMap_nil]
  | .leaf v =>
    rw [explodeLaminarTree_leaf, LaminarTree.leavesList_leaf, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    cases h : incidentDarts I v with
    | nil => simp only [LaminarTree.leavesList_empty]
    | cons d ds =>
      rw [LaminarTree.leavesList_node, flatMap_leavesList_map_leaf]
  | .node cs =>
    rw [explodeLaminarTree_node, LaminarTree.leavesList_node, LaminarTree.leavesList_node,
      List.flatMap_map, List.flatMap_assoc]
    refine List.flatMap_congr fun c hc ↦ ?_
    exact leavesList_explodeLaminarTree I c
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp only [LaminarTree.node.sizeOf_spec]
  omega

/-- `nodeCount` bound for `explodeLaminarTree I t`: at most `t.nodeCount` plus the sum of
`incidentDarts` lengths over `t.leavesList`. -/
theorem nodeCount_explodeLaminarTree_le (I : TLevelFin) (t : LaminarTree (Fin I.numVerts)) :
    (explodeLaminarTree I t).nodeCount ≤
      t.nodeCount + (t.leavesList.map fun v ↦ (incidentDarts I v).length).sum := by
  match t with
  | .empty => simp [explodeLaminarTree_empty]
  | .leaf v =>
    rw [explodeLaminarTree_leaf, LaminarTree.nodeCount_leaf, LaminarTree.leavesList_leaf,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    cases h : incidentDarts I v with
    | nil => simp only [LaminarTree.nodeCount_empty, List.length_nil]; omega
    | cons d ds =>
      rw [LaminarTree.nodeCount_node, sum_nodeCount_map_leaf]
  | .node cs =>
    rw [explodeLaminarTree_node, LaminarTree.nodeCount_node, LaminarTree.nodeCount_node,
      LaminarTree.leavesList_node, List.map_map, List.map_flatMap, sum_flatMap_nat]
    have hrec : ∀ l : List (LaminarTree (Fin I.numVerts)),
        (∀ c ∈ l, (explodeLaminarTree I c).nodeCount ≤
          c.nodeCount + (c.leavesList.map fun v ↦ (incidentDarts I v).length).sum) →
        (l.map fun c ↦ (explodeLaminarTree I c).nodeCount).sum ≤
          (l.map LaminarTree.nodeCount).sum +
          (l.map fun c ↦ (c.leavesList.map fun v ↦ (incidentDarts I v).length).sum).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := hl a List.mem_cons_self
        have h2 := ih fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)
        omega
    have hbound := hrec cs fun c hc ↦ nodeCount_explodeLaminarTree_le I c
    change 1 + (cs.map fun c ↦ (explodeLaminarTree I c).nodeCount).sum ≤
      1 + (cs.map LaminarTree.nodeCount).sum +
        (cs.map fun c ↦ (c.leavesList.map fun v ↦ (incidentDarts I v).length).sum).sum
    omega
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp only [LaminarTree.node.sizeOf_spec]
  omega

/-- Augment `I.trees i` with any level-`i` vertices not already present in `(I.trees i).leavesList`
so that every vertex on level `i` appears in the augmented tree before exploding. -/
def fullLevelTree (I : TLevelFin) (i : Fin I.numLevels) : LaminarTree (Fin I.numVerts) :=
  let missing := (List.finRange I.numVerts).filter fun v ↦
    decide (I.level v = i ∧ v ∉ (I.trees i).leavesList)
  .node (I.trees i :: missing.map .leaf)

/-- `leavesList` of `fullLevelTree I i` contains every level-`i` vertex exactly once. -/
theorem fullLevelTree_spec (I : TLevelFin) (i : Fin I.numLevels) :
    (fullLevelTree I i).WellFormed ∧
    (∀ v : Fin I.numVerts, v ∈ (fullLevelTree I i).leavesList ↔ I.level v = i) := by
  let missing := (List.finRange I.numVerts).filter fun v ↦
    decide (I.level v = i ∧ v ∉ (I.trees i).leavesList)
  have hflat : (fullLevelTree I i).leavesList = (I.trees i).leavesList ++ missing := by
    unfold fullLevelTree
    rw [LaminarTree.leavesList_node, List.flatMap_cons, flatMap_leavesList_map_leaf]
  have hmiss_nd : missing.Nodup := (List.nodup_finRange _).filter _
  have hdisj : ∀ u ∈ (I.trees i).leavesList, u ∉ missing := by
    intro u hu hm
    have hmem := (List.mem_filter.mp hm).2
    simp only [decide_eq_true_eq] at hmem
    exact hmem.2 hu
  constructor
  · rw [LaminarTree.wellFormed_iff, hflat, List.nodup_append]
    exact ⟨(LaminarTree.wellFormed_iff _).mp (I.trees_wf i), hmiss_nd,
      fun u hu v hv heq ↦ hdisj u hu (heq ▸ hv)⟩
  · intro v
    rw [hflat, List.mem_append]
    constructor
    · rintro (hv | hv)
      · exact I.trees_level i v hv
      · exact (decide_eq_true_eq.mp (List.mem_filter.mp hv).2).1
    · intro hlv
      by_cases hv : v ∈ (I.trees i).leavesList
      · exact Or.inl hv
      · exact Or.inr (List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true ⟨hlv, hv⟩⟩)

/-- Every constraint set of `explodeLaminarTree I t` is either a singleton `{d}`, or the union of
`incidentDarts I v` over all `v ∈ A` for some `A ∈ t.constraintSets`. -/
theorem mem_constraintSets_explode (I : TLevelFin) (t : LaminarTree (Fin I.numVerts))
    (B : Finset (Fin (2 * I.edges.length)))
    (hB : B ∈ (explodeLaminarTree I t).constraintSets) :
    B.card ≤ 1 ∨
      ∃ A ∈ t.constraintSets, B = Finset.univ.filter fun d ↦ dartOwner I d ∈ A := by
  match t with
  | .empty =>
    rw [explodeLaminarTree_empty, LaminarTree.constraintSets_empty] at hB
    exact False.elim (Finset.notMem_empty _ hB)
  | .leaf v =>
    rw [explodeLaminarTree_leaf] at hB
    cases hds : incidentDarts I v with
    | nil =>
      rw [hds, LaminarTree.constraintSets_empty] at hB
      exact False.elim (Finset.notMem_empty _ hB)
    | cons d ds =>
      rw [hds, LaminarTree.mem_constraintSets_node] at hB
      rcases hB with rfl | ⟨c, hc, hBc⟩
      · right
        refine ⟨{v}, by rw [LaminarTree.constraintSets_leaf]; exact Finset.mem_singleton_self _, ?_⟩
        ext x
        rw [LaminarTree.mem_leaves, LaminarTree.leavesList_node, flatMap_leavesList_map_leaf,
          ← hds, mem_incidentDarts_iff]
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
      · left
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
        rw [LaminarTree.constraintSets_leaf, Finset.mem_singleton] at hBc
        subst hBc; simp
  | .node cs =>
    rw [explodeLaminarTree_node, LaminarTree.mem_constraintSets_node] at hB
    rcases hB with rfl | ⟨c', hc', hBc'⟩
    · right
      refine ⟨(LaminarTree.node cs).leaves,
        by rw [LaminarTree.mem_constraintSets_node]; exact Or.inl rfl, ?_⟩
      ext x
      rw [LaminarTree.mem_leaves, ← explodeLaminarTree_node, leavesList_explodeLaminarTree,
        List.mem_flatMap]
      simp only [Finset.mem_filter, Finset.mem_univ, LaminarTree.mem_leaves, true_and]
      constructor
      · rintro ⟨v, hv, hxv⟩
        rw [mem_incidentDarts_iff] at hxv
        rwa [hxv]
      · intro hmem
        exact ⟨dartOwner I x, hmem, (mem_incidentDarts_iff I _ x).mpr rfl⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      rcases mem_constraintSets_explode I c B hBc' with hcard | ⟨A, hAc, rfl⟩
      · exact Or.inl hcard
      · right
        exact ⟨A, by rw [LaminarTree.mem_constraintSets_node]; exact Or.inr ⟨c, hc, hAc⟩, rfl⟩
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp only [LaminarTree.node.sizeOf_spec]
  omega

/-- Conversely, for every `A ∈ t.constraintSets`, the set of darts whose owner is in `A`
belongs to `(explodeLaminarTree I t).constraintSets` whenever it is nonempty. -/
theorem filter_dartOwner_mem_constraintSets_explode (I : TLevelFin)
    (t : LaminarTree (Fin I.numVerts)) (A : Finset (Fin I.numVerts))
    (hA : A ∈ t.constraintSets)
    (hne : (Finset.univ.filter fun d : Fin (2 * I.edges.length) ↦ dartOwner I d ∈ A).Nonempty) :
    (Finset.univ.filter fun d : Fin (2 * I.edges.length) ↦ dartOwner I d ∈ A) ∈
      (explodeLaminarTree I t).constraintSets := by
  match t with
  | .empty =>
    rw [LaminarTree.constraintSets_empty] at hA
    exact False.elim (Finset.notMem_empty _ hA)
  | .leaf v =>
    rw [LaminarTree.constraintSets_leaf, Finset.mem_singleton] at hA
    subst hA
    rw [explodeLaminarTree_leaf]
    cases hds : incidentDarts I v with
    | nil =>
      exfalso
      obtain ⟨d, hd⟩ := hne
      have hown : dartOwner I d = v := Finset.mem_singleton.mp (Finset.mem_filter.mp hd).2
      have hm : d ∈ incidentDarts I v := (mem_incidentDarts_iff I v d).mpr hown
      rw [hds] at hm
      exact List.not_mem_nil hm
    | cons d0 ds =>
      rw [LaminarTree.mem_constraintSets_node]
      left
      ext x
      rw [LaminarTree.mem_leaves, LaminarTree.leavesList_node, flatMap_leavesList_map_leaf,
        ← hds, mem_incidentDarts_iff]
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
  | .node cs =>
    rw [LaminarTree.mem_constraintSets_node] at hA
    rw [explodeLaminarTree_node, LaminarTree.mem_constraintSets_node]
    rcases hA with rfl | ⟨c, hc, hAc⟩
    · left
      ext x
      rw [LaminarTree.mem_leaves, ← explodeLaminarTree_node, leavesList_explodeLaminarTree,
        List.mem_flatMap]
      simp only [Finset.mem_filter, Finset.mem_univ, LaminarTree.mem_leaves, true_and]
      constructor
      · intro hmem
        exact ⟨dartOwner I x, hmem, (mem_incidentDarts_iff I _ x).mpr rfl⟩
      · rintro ⟨v, hv, hxv⟩
        rw [mem_incidentDarts_iff] at hxv
        rwa [hxv]
    · right
      exact ⟨explodeLaminarTree I c, List.mem_map.mpr ⟨c, hc, rfl⟩,
        filter_dartOwner_mem_constraintSets_explode I c A hAc hne⟩
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp only [LaminarTree.node.sizeOf_spec]
  omega

/-- Matching edges `[(2 * idx, 2 * idx + 1) | idx ∈ Fin I.edges.length]`. -/
def matchingEdges (I : TLevelFin) :
    List (Fin (2 * I.edges.length) × Fin (2 * I.edges.length)) :=
  (List.finRange I.edges.length).map fun idx ↦
    (⟨2 * idx.val, by omega⟩, ⟨2 * idx.val + 1, by omega⟩)

/-- Exact characterization of pairs in `matchingEdges I`. -/
theorem mem_matchingEdges_iff (I : TLevelFin) (a b : Fin (2 * I.edges.length)) :
    (a, b) ∈ matchingEdges I ↔ a.val % 2 = 0 ∧ b.val = a.val + 1 := by
  unfold matchingEdges
  rw [List.mem_map]
  constructor
  · rintro ⟨idx, _, hpair⟩
    have ha : 2 * idx.val = a.val := congrArg (fun p ↦ p.1.val) hpair
    have hb : 2 * idx.val + 1 = b.val := congrArg (fun p ↦ p.2.val) hpair
    omega
  · rintro ⟨hmod, hsucc⟩
    refine ⟨⟨a.val / 2, by omega⟩, List.mem_finRange _, ?_⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega

/-- Construct the matching `TLevelFin` instance for `lem:level-monotone` (`main.tex:263-277`). -/
@[expose] def tlpToMatchingVal (I : TLevelFin) : TLevelFin where
  numVerts := 2 * I.edges.length
  numLevels := I.numLevels
  level := fun d ↦ I.level (dartOwner I d)
  edges := matchingEdges I
  edges_proper := fun e he ↦ by
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp he
    have h1 := (dartOwner_partner_even I ⟨2 * idx.val, by omega⟩ (Nat.mul_mod_right 2 idx.val)).1
    have hd1 : 2 * idx.val / 2 = idx.val := Nat.mul_div_right _ (by omega)
    simp only [hd1] at h1
    have h2 := (dartOwner_partner_odd I ⟨2 * idx.val + 1, by omega⟩ (by dsimp only; omega)).1
    have hd2 : (2 * idx.val + 1) / 2 = idx.val := by omega
    simp only [hd2] at h2
    dsimp only
    rw [h1, h2]
    exact I.edges_proper _ (List.getElem_mem idx.isLt)
  trees := fun i ↦ explodeLaminarTree I (fullLevelTree I i)
  trees_wf := fun i ↦ by
    rw [LaminarTree.wellFormed_iff, leavesList_explodeLaminarTree, List.nodup_flatMap]
    refine ⟨fun v _ ↦ nodup_incidentDarts I v, ?_⟩
    have hnd := (LaminarTree.wellFormed_iff _).mp (fullLevelTree_spec I i).1
    refine hnd.imp fun hne _ hdu hdv ↦ ?_
    rw [mem_incidentDarts_iff] at hdu hdv
    exact hne (hdu.symm.trans hdv)
  trees_level := fun i d hd ↦ by
    rw [leavesList_explodeLaminarTree, List.mem_flatMap] at hd
    obtain ⟨v, hv, hdv⟩ := hd
    rw [mem_incidentDarts_iff] at hdv
    rw [hdv]
    exact (fullLevelTree_spec I i).2 v |>.mp hv

/-- Number of vertices of `tlpToMatchingVal I`. -/
theorem tlpToMatchingVal_numVerts (I : TLevelFin) :
    (tlpToMatchingVal I).numVerts = 2 * I.edges.length := rfl

/-- Number of levels of `tlpToMatchingVal I`. -/
theorem tlpToMatchingVal_numLevels (I : TLevelFin) :
    (tlpToMatchingVal I).numLevels = I.numLevels := rfl

/-- Level map of `tlpToMatchingVal I`. -/
theorem tlpToMatchingVal_level (I : TLevelFin) (d : Fin (2 * I.edges.length)) :
    (tlpToMatchingVal I).level d = I.level (dartOwner I d) := rfl

/-- Edge list of `tlpToMatchingVal I`. -/
theorem tlpToMatchingVal_edges (I : TLevelFin) :
    (tlpToMatchingVal I).edges = matchingEdges I := rfl

/-- Constraint tree of `tlpToMatchingVal I` at level `i`. -/
theorem tlpToMatchingVal_trees (I : TLevelFin) (i : Fin I.numLevels) :
    (tlpToMatchingVal I).trees i = explodeLaminarTree I (fullLevelTree I i) := rfl

/-- Time-tracked linear-time reduction from proper `𝒯`-Level Planarity to a matching instance
(`lem:level-monotone`, `main.tex:263-266`). -/
def tlpToMatching (I : TLevelFin) : Cslib.Algorithms.Lean.TimeM ℕ TLevelFin := do
  let _ ← stepTicks (I.numVerts + 2 * I.edges.length)
  let _ ← stepTicks I.edges.length
  let _ ← stepTicks ((∑ i : Fin I.numLevels, (I.trees i).nodeCount) +
    I.numVerts + 2 * I.edges.length + I.numLevels)
  pure (tlpToMatchingVal I)

/-- Return value of `tlpToMatching`. -/
theorem tlpToMatching_ret (I : TLevelFin) : (tlpToMatching I).ret = tlpToMatchingVal I := by
  simp only [tlpToMatching, Cslib.Algorithms.Lean.TimeM.ret_bind,
    Cslib.Algorithms.Lean.TimeM.ret_pure]

/-- `tlpToMatchingVal I` is a matching (every vertex has degree exact `1`). -/
theorem tlpToMatching_isMatching (I : TLevelFin) :
    (tlpToMatchingVal I).toLevelGraph.IsMatching := by
  rw [LevelGraph.isMatching_iff]
  intro u v₁ v₂ h1 h2
  have h1' : (u, v₁) ∈ matchingEdges I ∨ (v₁, u) ∈ matchingEdges I := h1
  have h2' : (u, v₂) ∈ matchingEdges I ∨ (v₂, u) ∈ matchingEdges I := h2
  rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
  · have a1 := (mem_matchingEdges_iff I u v₁).mp h1'
    have a2 := (mem_matchingEdges_iff I u v₂).mp h2'
    exact Fin.ext (by omega)
  · have a1 := (mem_matchingEdges_iff I u v₁).mp h1'
    have a2 := (mem_matchingEdges_iff I v₂ u).mp h2'
    omega
  · have a1 := (mem_matchingEdges_iff I v₁ u).mp h1'
    have a2 := (mem_matchingEdges_iff I u v₂).mp h2'
    omega
  · have a1 := (mem_matchingEdges_iff I v₁ u).mp h1'
    have a2 := (mem_matchingEdges_iff I v₂ u).mp h2'
    exact Fin.ext (by omega)

/-- Time bound for `tlpToMatching`: at most `5 * I.size`. -/
theorem tlpToMatching_time_le (I : TLevelFin) : (tlpToMatching I).time ≤ 5 * I.size := by
  have ht : (tlpToMatching I).time =
      (I.numVerts + 2 * I.edges.length) + I.edges.length +
      ((∑ i : Fin I.numLevels, (I.trees i).nodeCount) +
        I.numVerts + 2 * I.edges.length + I.numLevels) := by
    simp only [tlpToMatching, Cslib.Algorithms.Lean.TimeM.time_bind,
      Cslib.Algorithms.Lean.TimeM.time_pure, stepTicks_time]
    omega
  rw [ht, TLevelFin.size_eq]
  omega

/-- Output size bound for `tlpToMatching`: at most `7 * I.size`. -/
theorem tlpToMatching_size_le (I : TLevelFin) : (tlpToMatchingVal I).size ≤ 7 * I.size := by
  have hsz : (tlpToMatchingVal I).size =
      2 * I.edges.length + I.numLevels + (matchingEdges I).length +
        ∑ i : Fin I.numLevels, (explodeLaminarTree I (fullLevelTree I i)).nodeCount := rfl
  rw [hsz, TLevelFin.size_eq]
  have he : (matchingEdges I).length = I.edges.length := by
    unfold matchingEdges; rw [List.length_map, List.length_finRange]
  have htree_le : ∀ i : Fin I.numLevels,
      (explodeLaminarTree I (fullLevelTree I i)).nodeCount ≤
        (I.trees i).nodeCount + 1 +
        (Finset.univ.filter fun v : Fin I.numVerts ↦ I.level v = i).card +
        ∑ v ∈ Finset.univ.filter fun v : Fin I.numVerts ↦ I.level v = i,
          (incidentDarts I v).length := by
    intro i
    have h1 := nodeCount_explodeLaminarTree_le I (fullLevelTree I i)
    have hfull_nc : (fullLevelTree I i).nodeCount ≤
        1 + (I.trees i).nodeCount +
        (Finset.univ.filter fun v : Fin I.numVerts ↦ I.level v = i).card := by
      unfold fullLevelTree
      rw [LaminarTree.nodeCount_node, List.map_cons, List.sum_cons, sum_nodeCount_map_leaf]
      set miss := (List.finRange I.numVerts).filter fun v ↦
        decide (I.level v = i ∧ v ∉ (I.trees i).leavesList)
      have hmiss_nd : miss.Nodup := (List.nodup_finRange _).filter _
      have hmiss_sub : miss.toFinset ⊆
          Finset.univ.filter fun v : Fin I.numVerts ↦ I.level v = i := by
        intro v hv
        rw [List.mem_toFinset] at hv
        have hf := decide_eq_true_eq.mp (List.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.1⟩
      have hmiss_le : miss.length ≤
          (Finset.univ.filter fun v : Fin I.numVerts ↦ I.level v = i).card := by
        rw [← List.toFinset_card_of_nodup hmiss_nd]
        exact Finset.card_le_card hmiss_sub
      omega
    have hsum_eq :
        ((fullLevelTree I i).leavesList.map fun v ↦ (incidentDarts I v).length).sum =
        ∑ v ∈ Finset.univ.filter fun v : Fin I.numVerts ↦ I.level v = i,
          (incidentDarts I v).length := by
      have hnd := (LaminarTree.wellFormed_iff _).mp (fullLevelTree_spec I i).1
      rw [← List.sum_toFinset _ hnd]
      congr 1; ext v
      simp only [List.mem_toFinset, (fullLevelTree_spec I i).2, Finset.mem_filter, Finset.mem_univ,
        true_and]
    omega
  have hsum_trees : ∑ i : Fin I.numLevels, (explodeLaminarTree I (fullLevelTree I i)).nodeCount ≤
      (∑ i : Fin I.numLevels, (I.trees i).nodeCount) + I.numLevels +
      I.numVerts + 2 * I.edges.length := by
    calc ∑ i : Fin I.numLevels, (explodeLaminarTree I (fullLevelTree I i)).nodeCount
        ≤ ∑ i : Fin I.numLevels, ((I.trees i).nodeCount + 1 +
            (Finset.univ.filter fun v : Fin I.numVerts ↦ I.level v = i).card +
            ∑ v ∈ Finset.univ.filter fun v : Fin I.numVerts ↦ I.level v = i,
              (incidentDarts I v).length) := Finset.sum_le_sum fun i _ ↦ htree_le i
      _ = (∑ i : Fin I.numLevels, (I.trees i).nodeCount) + I.numLevels +
          (∑ i : Fin I.numLevels,
            (Finset.univ.filter fun v : Fin I.numVerts ↦ I.level v = i).card) +
          (∑ i : Fin I.numLevels,
            ∑ v ∈ Finset.univ.filter fun v : Fin I.numVerts ↦ I.level v = i,
              (incidentDarts I v).length) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
      _ = (∑ i : Fin I.numLevels, (I.trees i).nodeCount) + I.numLevels +
          I.numVerts + 2 * I.edges.length := by
            have h1 : ∑ i : Fin I.numLevels,
                (Finset.univ.filter fun v : Fin I.numVerts ↦ I.level v = i).card = I.numVerts := by
              have hp := Finset.card_eq_sum_card_fiberwise
                (f := I.level) (s := (Finset.univ : Finset (Fin I.numVerts)))
                (t := (Finset.univ : Finset (Fin I.numLevels))) (fun _ _ ↦ Finset.mem_univ _)
              rw [← hp, Finset.card_univ, Fintype.card_fin]
            have h2 : ∑ i : Fin I.numLevels,
                ∑ v ∈ Finset.univ.filter fun v : Fin I.numVerts ↦ I.level v = i,
                  (incidentDarts I v).length = 2 * I.edges.length := by
              exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                (g := I.level) (f := fun v ↦ (incidentDarts I v).length)
                (fun _ _ ↦ Finset.mem_univ _)).trans (sum_length_incidentDarts I)
            rw [h1, h2]
  omega

private theorem mem_filter_dartOwner_iff (I : TLevelFin) (A : Finset (Fin I.numVerts))
    (d : Fin (2 * I.edges.length)) :
    d ∈ Finset.univ.filter (fun x : Fin (2 * I.edges.length) ↦ dartOwner I x ∈ A) ↔
      dartOwner I d ∈ A := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Equivalence of `tlpToMatchingVal I` and `I` (`lem:level-monotone`, `main.tex:268-277`). -/
theorem tlpToMatching_isYes_iff (I : TLevelFin) : (tlpToMatchingVal I).IsYes ↔ I.IsYes := by
  rw [TLevelFin.isYes_iff, TLevelFin.isYes_iff, tLevelYes_iff_consistent_orders,
    tLevelYes_iff_consistent_orders]
  constructor
  · -- Backward direction: matching solution `τ` ↦ original solution `σ`
    rintro ⟨τ, hcons_τ, hsat_τ⟩
    rw [consistentLevelOrders_iff] at hcons_τ
    rw [levelOrdersSatisfyConstraints_iff] at hsat_τ
    have hlevel_order : ∀ i : Fin I.numLevels,
        ∃ σi : LinearOrder {v : Fin I.numVerts // I.toInstance.lg.level v = i.val},
          (∀ (d₁ d₂ : {d : Fin (2 * I.edges.length) //
              (tlpToMatchingVal I).toInstance.lg.level d = i.val}),
            dartOwner I d₁.1 ≠ dartOwner I d₂.1 →
            ((τ i).lt d₁ d₂ ↔ σi.lt ⟨dartOwner I d₁.1, d₁.2⟩ ⟨dartOwner I d₂.1, d₂.2⟩)) ∧
          (∀ A ∈ I.toInstance.constraints i,
            ∀ (x y z : {v : Fin I.numVerts // I.toInstance.lg.level v = i.val}),
              x.1 ∈ A → y.1 ∈ A → σi.le x z → σi.le z y → z.1 ∈ A) := by
      intro i
      let L : Finset (Fin I.numVerts) := Finset.univ.filter fun v ↦ (I.level v).val = i.val
      let S : Finset (Fin I.numVerts) := L.filter fun v ↦ incidentDarts I v ≠ []
      have hSL : S ⊆ L := Finset.filter_subset _ _
      have hdart_in_block : ∀ (v : Fin I.numVerts) (hv : v ∈ S),
          ∃ d : {d : Fin (2 * I.edges.length) //
            (tlpToMatchingVal I).toInstance.lg.level d = i.val}, dartOwner I d.1 = v := by
        intro v hv
        have hne : incidentDarts I v ≠ [] := (Finset.mem_filter.mp hv).2
        obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hne
        have hown : dartOwner I d = v := (mem_incidentDarts_iff I v d).mp hd
        have hlv : (I.level (dartOwner I d)).val = i.val := by
          rw [hown]; exact (Finset.mem_filter.mp (hSL hv)).2
        exact ⟨⟨d, hlv⟩, hown⟩
      let rep : {v : Fin I.numVerts // v ∈ S} →
          {d : Fin (2 * I.edges.length) // (tlpToMatchingVal I).toInstance.lg.level d = i.val} :=
        fun v ↦ (hdart_in_block v.1 v.2).choose
      have hrep_own : ∀ v : {v : Fin I.numVerts // v ∈ S}, dartOwner I (rep v).1 = v.1 :=
        fun v ↦ (hdart_in_block v.1 v.2).choose_spec
      have hrep_inj : Function.Injective rep := by
        intro v₁ v₂ h
        have := congrArg (fun d ↦ dartOwner I d.1) h
        rw [hrep_own v₁, hrep_own v₂] at this
        exact Subtype.ext this
      let σS : LinearOrder {v : Fin I.numVerts // v ∈ S} :=
        @linearOrderOfInj _ _ (τ i) rep hrep_inj
      have hblock_cons : ∀ (v : Fin I.numVerts),
          v ∈ S →
          ∀ (d₁ d₂ d₃ : {d : Fin (2 * I.edges.length) //
              (tlpToMatchingVal I).toInstance.lg.level d = i.val}),
            dartOwner I d₁.1 = v → dartOwner I d₂.1 = v →
            (τ i).le d₁ d₃ → (τ i).le d₃ d₂ → dartOwner I d₃.1 = v := by
        intro v hv d₁ d₂ d₃ h1 h2 hle1 hle2
        have hlv : I.level v = i := Fin.ext (Finset.mem_filter.mp (hSL hv)).2
        have hv_full : v ∈ (fullLevelTree I i).leavesList :=
          (fullLevelTree_spec I i).2 v |>.mpr hlv
        have hsing_full : {v} ∈ (fullLevelTree I i).constraintSets :=
          LaminarTree.singleton_mem_constraintSets (fullLevelTree I i) v hv_full
        have hA_in : (Finset.univ.filter fun d : Fin (2 * I.edges.length) ↦
            dartOwner I d ∈ ({v} : Finset (Fin I.numVerts))) ∈
            (tlpToMatchingVal I).toInstance.constraints i := by
          change _ ∈ (explodeLaminarTree I (fullLevelTree I i)).constraintSets
          exact filter_dartOwner_mem_constraintSets_explode I (fullLevelTree I i) {v} hsing_full
            ⟨d₁.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mpr h1⟩⟩
        have hd3 := hsat_τ i _ hA_in d₁ d₂ d₃
          ((mem_filter_dartOwner_iff I {v} d₁.1).mpr (Finset.mem_singleton.mpr h1))
          ((mem_filter_dartOwner_iff I {v} d₂.1).mpr (Finset.mem_singleton.mpr h2))
          hle1 hle2
        exact Finset.mem_singleton.mp ((mem_filter_dartOwner_iff I {v} d₃.1).mp hd3)
      have hdart_lt_iff : ∀ (d₁ d₂ : {d : Fin (2 * I.edges.length) //
            (tlpToMatchingVal I).toInstance.lg.level d = i.val})
          (hv₁ : dartOwner I d₁.1 ∈ S) (hv₂ : dartOwner I d₂.1 ∈ S),
          dartOwner I d₁.1 ≠ dartOwner I d₂.1 →
          ((τ i).lt d₁ d₂ ↔ σS.lt ⟨dartOwner I d₁.1, hv₁⟩ ⟨dartOwner I d₂.1, hv₂⟩) := by
        intro d₁ d₂ hv₁ hv₂ hne
        have hlt_rep : σS.lt ⟨dartOwner I d₁.1, hv₁⟩ ⟨dartOwner I d₂.1, hv₂⟩ ↔
            (τ i).lt (rep ⟨dartOwner I d₁.1, hv₁⟩) (rep ⟨dartOwner I d₂.1, hv₂⟩) :=
          @linearOrderOfInj_lt_iff _ _ (τ i) rep hrep_inj
            ⟨dartOwner I d₁.1, hv₁⟩ ⟨dartOwner I d₂.1, hv₂⟩
        rw [hlt_rep]
        have hstep1 : ∀ (a b c : {d : Fin (2 * I.edges.length) //
              (tlpToMatchingVal I).toInstance.lg.level d = i.val})
            (ha : dartOwner I a.1 ∈ S),
            dartOwner I a.1 = dartOwner I b.1 → dartOwner I a.1 ≠ dartOwner I c.1 →
            ((τ i).lt a c ↔ (τ i).lt b c) := by
          intro a b c ha hab hac
          constructor
          · intro hlt
            by_contra hnot
            have hcb : (τ i).le c b := (@not_lt _ (τ i) _ _).mp hnot
            have hc_own := hblock_cons (dartOwner I a.1) ha a b c rfl hab.symm
              (@le_of_lt _ (τ i).toPreorder _ _ hlt) hcb
            exact hac hc_own.symm
          · intro hlt
            by_contra hnot
            have hca : (τ i).le c a := (@not_lt _ (τ i) _ _).mp hnot
            have hc_own := hblock_cons (dartOwner I a.1) ha b a c hab.symm rfl
              (@le_of_lt _ (τ i).toPreorder _ _ hlt) hca
            exact hac hc_own.symm
        have hstep2 : ∀ (a b c : {d : Fin (2 * I.edges.length) //
              (tlpToMatchingVal I).toInstance.lg.level d = i.val})
            (hb : dartOwner I b.1 ∈ S),
            dartOwner I b.1 = dartOwner I c.1 → dartOwner I a.1 ≠ dartOwner I b.1 →
            ((τ i).lt a b ↔ (τ i).lt a c) := by
          intro a b c hb hbc hab
          constructor
          · intro hlt
            by_contra hnot
            have hca : (τ i).le c a := (@not_lt _ (τ i) _ _).mp hnot
            have ha_own := hblock_cons (dartOwner I b.1) hb c b a hbc.symm rfl
              hca (@le_of_lt _ (τ i).toPreorder _ _ hlt)
            exact hab ha_own
          · intro hlt
            by_contra hnot
            have hba : (τ i).le b a := (@not_lt _ (τ i) _ _).mp hnot
            have ha_own := hblock_cons (dartOwner I b.1) hb b c a rfl hbc.symm
              hba (@le_of_lt _ (τ i).toPreorder _ _ hlt)
            exact hab ha_own
        have h1 := hstep1 d₁ (rep ⟨dartOwner I d₁.1, hv₁⟩) d₂ hv₁
          (hrep_own ⟨dartOwner I d₁.1, hv₁⟩).symm hne
        have h2 := hstep2 (rep ⟨dartOwner I d₁.1, hv₁⟩) d₂ (rep ⟨dartOwner I d₂.1, hv₂⟩) hv₂
          (hrep_own ⟨dartOwner I d₂.1, hv₂⟩).symm (by rw [hrep_own]; exact hne)
        exact h1.trans h2
      have hsat_S : ∀ A ∈ I.toInstance.constraints i,
          ∀ (x y z : {u : Fin I.numVerts // u ∈ S}),
            x.1 ∈ A → y.1 ∈ A → σS.le x z → σS.le z y → z.1 ∈ A := by
        intro A hA x y z hxA hyA hxz hzy
        have hA_full : A ∈ (fullLevelTree I i).constraintSets := by
          unfold fullLevelTree
          rw [LaminarTree.mem_constraintSets_node]
          exact Or.inr ⟨I.trees i, List.mem_cons_self, hA⟩
        have hA_in : (Finset.univ.filter fun d : Fin (2 * I.edges.length) ↦ dartOwner I d ∈ A) ∈
            (tlpToMatchingVal I).toInstance.constraints i := by
          change _ ∈ (explodeLaminarTree I (fullLevelTree I i)).constraintSets
          exact filter_dartOwner_mem_constraintSets_explode I (fullLevelTree I i) A hA_full
            ⟨(rep x).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hrep_own]; exact hxA⟩⟩
        have hxz' : (τ i).le (rep x) (rep z) :=
          (@linearOrderOfInj_le_iff _ _ (τ i) rep hrep_inj x z).mp hxz
        have hzy' : (τ i).le (rep z) (rep y) :=
          (@linearOrderOfInj_le_iff _ _ (τ i) rep hrep_inj z y).mp hzy
        have hz_mem := hsat_τ i _ hA_in (rep x) (rep y) (rep z)
          ((mem_filter_dartOwner_iff I A (rep x).1).mpr (by rw [hrep_own]; exact hxA))
          ((mem_filter_dartOwner_iff I A (rep y).1).mpr (by rw [hrep_own]; exact hyA))
          hxz' hzy'
        have hz_own := (mem_filter_dartOwner_iff I A (rep z).1).mp hz_mem
        rwa [hrep_own] at hz_own
      have hsub_L : ∀ A ∈ I.toInstance.constraints i, A ⊆ L := by
        intro A hA v hv
        have hlv := (LevelGraph.mem_levelSet I.toInstance.lg i v).mp
          (I.toInstance.subset_level i A hA hv)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlv⟩
      obtain ⟨σL, hσL_ext, hσL_sat⟩ :=
        extend_laminar_order (L \ S).card L S hSL rfl (I.toInstance.laminar i) hsub_L σS hsat_S
      let toL : {v : Fin I.numVerts // I.toInstance.lg.level v = i.val} →
          {v : Fin I.numVerts // v ∈ L} :=
        fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      have htoL_inj : Function.Injective toL :=
        fun _ _ h ↦ Subtype.ext (congrArg (fun p : {v : Fin I.numVerts // v ∈ L} ↦ p.1) h)
      let σi : LinearOrder {v : Fin I.numVerts // I.toInstance.lg.level v = i.val} :=
        @linearOrderOfInj _ _ σL toL htoL_inj
      refine ⟨σi, ?_, ?_⟩
      · intro d₁ d₂ hne
        have hv₁ : dartOwner I d₁.1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, d₁.2⟩,
            List.ne_nil_of_mem ((mem_incidentDarts_iff I _ d₁.1).mpr rfl)⟩
        have hv₂ : dartOwner I d₂.1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, d₂.2⟩,
            List.ne_nil_of_mem ((mem_incidentDarts_iff I _ d₂.1).mpr rfl)⟩
        rw [hdart_lt_iff d₁ d₂ hv₁ hv₂ hne]
        have hlt_toL := @linearOrderOfInj_lt_iff _ _ σL toL htoL_inj
          ⟨dartOwner I d₁.1, d₁.2⟩ ⟨dartOwner I d₂.1, d₂.2⟩
        refine Iff.trans ?_ hlt_toL.symm
        have hle1 := hσL_ext ⟨dartOwner I d₁.1, hv₁⟩ ⟨dartOwner I d₂.1, hv₂⟩
        have hle2 := hσL_ext ⟨dartOwner I d₂.1, hv₂⟩ ⟨dartOwner I d₁.1, hv₁⟩
        rw [@lt_iff_le_not_ge _ σS.toPreorder, @lt_iff_le_not_ge _ σL.toPreorder]
        exact and_congr hle1.symm (not_congr hle2.symm)
      · intro A hA x y z hxA hyA hxz hzy
        have hxz' : σL.le (toL x) (toL z) :=
          (@linearOrderOfInj_le_iff _ _ σL toL htoL_inj x z).mp hxz
        have hzy' : σL.le (toL z) (toL y) :=
          (@linearOrderOfInj_le_iff _ _ σL toL htoL_inj z y).mp hzy
        exact hσL_sat A hA (toL x) (toL y) (toL z) hxA hyA hxz' hzy'
    let σ : (i : Fin I.toInstance.lg.numLevels) →
        LinearOrder {v : Fin I.numVerts // I.toInstance.lg.level v = i.val} :=
      fun i ↦ (hlevel_order i).choose
    refine ⟨σ, ?_, ?_⟩
    · rw [consistentLevelOrders_iff]
      intro i hi a u b v hab huv hau hbv
      have hau' : a.1 ≠ u.1 := fun h ↦ hau (Subtype.ext h)
      have hbv' : b.1 ≠ v.1 := fun h ↦ hbv (Subtype.ext h)
      have get_idx : ∀ (x : {w : Fin I.numVerts // I.toInstance.lg.level w = i.val})
          (y : {w : Fin I.numVerts // I.toInstance.lg.level w = i.val + 1}),
          I.toInstance.lg.graph.Adj x.1 y.1 →
          ∃ idx : Fin I.edges.length,
            (I.edges[idx.val]'idx.isLt).1 = x.1 ∧ (I.edges[idx.val]'idx.isLt).2 = y.1 := by
        intro x y hxy
        change (x.1, y.1) ∈ I.edges ∨ (y.1, x.1) ∈ I.edges at hxy
        rcases hxy with hxy | hyx
        · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hxy
          exact ⟨⟨idx, hidx⟩, congrArg Prod.fst hget, congrArg Prod.snd hget⟩
        · have hp := I.edges_proper _ hyx
          dsimp only at hp
          have hx : (I.level x.1).val = i.val := x.2
          have hy : (I.level y.1).val = i.val + 1 := y.2
          omega
      obtain ⟨idx1, h1a, h1b⟩ := get_idx a b hab
      obtain ⟨idx2, h2u, h2v⟩ := get_idx u v huv
      let da : {d : Fin (2 * I.edges.length) //
          (tlpToMatchingVal I).toInstance.lg.level d = i.val} :=
        ⟨⟨2 * idx1.val, by omega⟩, by
          change (I.level (dartOwner I ⟨2 * idx1.val, by omega⟩)).val = i.val
          have h :=
            (dartOwner_partner_even I ⟨2 * idx1.val, by omega⟩ (Nat.mul_mod_right 2 idx1.val)).1
          have hd : 2 * idx1.val / 2 = idx1.val := Nat.mul_div_right _ (by omega)
          simp only [hd] at h; rw [h, h1a]; exact a.2⟩
      let du : {d : Fin (2 * I.edges.length) //
          (tlpToMatchingVal I).toInstance.lg.level d = i.val} :=
        ⟨⟨2 * idx2.val, by omega⟩, by
          change (I.level (dartOwner I ⟨2 * idx2.val, by omega⟩)).val = i.val
          have h :=
            (dartOwner_partner_even I ⟨2 * idx2.val, by omega⟩ (Nat.mul_mod_right 2 idx2.val)).1
          have hd : 2 * idx2.val / 2 = idx2.val := Nat.mul_div_right _ (by omega)
          simp only [hd] at h; rw [h, h2u]; exact u.2⟩
      let db : {d : Fin (2 * I.edges.length) //
          (tlpToMatchingVal I).toInstance.lg.level d = i.val + 1} :=
        ⟨⟨2 * idx1.val + 1, by omega⟩, by
          change (I.level (dartOwner I ⟨2 * idx1.val + 1, by omega⟩)).val = i.val + 1
          have h := (dartOwner_partner_odd I ⟨2 * idx1.val + 1, by omega⟩ (by dsimp only; omega)).1
          have hd : (2 * idx1.val + 1) / 2 = idx1.val := by omega
          simp only [hd] at h; rw [h, h1b]; exact b.2⟩
      let dv : {d : Fin (2 * I.edges.length) //
          (tlpToMatchingVal I).toInstance.lg.level d = i.val + 1} :=
        ⟨⟨2 * idx2.val + 1, by omega⟩, by
          change (I.level (dartOwner I ⟨2 * idx2.val + 1, by omega⟩)).val = i.val + 1
          have h := (dartOwner_partner_odd I ⟨2 * idx2.val + 1, by omega⟩ (by dsimp only; omega)).1
          have hd : (2 * idx2.val + 1) / 2 = idx2.val := by omega
          simp only [hd] at h; rw [h, h2v]; exact v.2⟩
      have hda_own : dartOwner I da.1 = a.1 := by
        have h := (dartOwner_partner_even I da.1 (Nat.mul_mod_right 2 idx1.val)).1
        have hd : 2 * idx1.val / 2 = idx1.val := Nat.mul_div_right _ (by omega)
        dsimp only [da] at h ⊢; simp only [hd] at h; rw [h, h1a]
      have hdu_own : dartOwner I du.1 = u.1 := by
        have h := (dartOwner_partner_even I du.1 (Nat.mul_mod_right 2 idx2.val)).1
        have hd : 2 * idx2.val / 2 = idx2.val := Nat.mul_div_right _ (by omega)
        dsimp only [du] at h ⊢; simp only [hd] at h; rw [h, h2u]
      have hdb_own : dartOwner I db.1 = b.1 := by
        have h := (dartOwner_partner_odd I db.1 (by dsimp only [db]; omega)).1
        have hd : (2 * idx1.val + 1) / 2 = idx1.val := by omega
        dsimp only [db] at h ⊢; simp only [hd] at h; rw [h, h1b]
      have hdv_own : dartOwner I dv.1 = v.1 := by
        have h := (dartOwner_partner_odd I dv.1 (by dsimp only [dv]; omega)).1
        have hd : (2 * idx2.val + 1) / 2 = idx2.val := by omega
        dsimp only [dv] at h ⊢; simp only [hd] at h; rw [h, h2v]
      have hedg1 : (tlpToMatchingVal I).toInstance.lg.graph.Adj da.1 db.1 := by
        change (da.1, db.1) ∈ matchingEdges I ∨ _
        left; rw [mem_matchingEdges_iff]; dsimp only [da, db]; omega
      have hedg2 : (tlpToMatchingVal I).toInstance.lg.graph.Adj du.1 dv.1 := by
        change (du.1, dv.1) ∈ matchingEdges I ∨ _
        left; rw [mem_matchingEdges_iff]; dsimp only [du, dv]; omega
      have hne_au : da ≠ du := fun h ↦
        hau' (hda_own.symm.trans ((congrArg (fun x ↦ dartOwner I x.1) h).trans hdu_own))
      have hne_bv : db ≠ dv := fun h ↦
        hbv' (hdb_own.symm.trans ((congrArg (fun x ↦ dartOwner I x.1) h).trans hdv_own))
      have h1 := (hlevel_order i).choose_spec.1 da du (by rw [hda_own, hdu_own]; exact hau')
      have h2 := (hlevel_order ⟨i.val + 1, hi⟩).choose_spec.1 db dv
        (by rw [hdb_own, hdv_own]; exact hbv')
      have h3 := hcons_τ i hi da du db dv hedg1 hedg2 hne_au hne_bv
      have ha_sub : (⟨dartOwner I da.1, da.2⟩ : {w // I.toInstance.lg.level w = i.val}) = a :=
        Subtype.ext hda_own
      have hu_sub : (⟨dartOwner I du.1, du.2⟩ : {w // I.toInstance.lg.level w = i.val}) = u :=
        Subtype.ext hdu_own
      have hb_sub : (⟨dartOwner I db.1, db.2⟩ : {w // I.toInstance.lg.level w = i.val + 1}) = b :=
        Subtype.ext hdb_own
      have hv_sub : (⟨dartOwner I dv.1, dv.2⟩ : {w // I.toInstance.lg.level w = i.val + 1}) = v :=
        Subtype.ext hdv_own
      rw [ha_sub, hu_sub] at h1
      rw [hb_sub, hv_sub] at h2
      exact h1.symm.trans (h3.trans h2)
    · rw [levelOrdersSatisfyConstraints_iff]
      intro i
      exact (hlevel_order i).choose_spec.2
  · -- Forward direction: original solution `σ` ↦ matching solution `τ`
    rintro ⟨σ, hcons_σ, hsat_σ⟩
    rw [consistentLevelOrders_iff] at hcons_σ
    rw [levelOrdersSatisfyConstraints_iff] at hsat_σ
    let B : ℕ := I.numVerts + I.edges.length + 2
    let dartKey (i : Fin I.numLevels)
        (d : {d : Fin (2 * I.edges.length) //
          (tlpToMatchingVal I).toInstance.lg.level d = i.val}) : ℕ :=
      let rOwn := orderRank (σ i) ⟨dartOwner I d.1, d.2⟩
      let side := if d.1.val % 2 = 0 then 1 else 0
      let rPart :=
        if hm : d.1.val % 2 = 0 then
          have hp := I.edges_proper _ (List.getElem_mem (by omega : d.1.val / 2 < I.edges.length))
          have hown := (dartOwner_partner_even I d.1 hm).1
          have hpart := (dartOwner_partner_even I d.1 hm).2
          have hlv : (I.level (dartPartner I d.1)).val = i.val + 1 := by
            have hd2 : (I.level (dartOwner I d.1)).val = i.val := d.2
            rw [hown] at hd2; rw [hpart]; omega
          have hi1 : i.val + 1 < I.numLevels := by
            have := (I.level (dartPartner I d.1)).isLt; omega
          orderRank (σ ⟨i.val + 1, hi1⟩) ⟨dartPartner I d.1, hlv⟩
        else
          have hp := I.edges_proper _ (List.getElem_mem (by omega : d.1.val / 2 < I.edges.length))
          have hown := (dartOwner_partner_odd I d.1 hm).1
          have hpart := (dartOwner_partner_odd I d.1 hm).2
          have hlv : (I.level (dartPartner I d.1)).val = i.val - 1 := by
            have hd2 : (I.level (dartOwner I d.1)).val = i.val := d.2
            rw [hown] at hd2; rw [hpart]; omega
          have hi0 : i.val - 1 < I.numLevels := by omega
          orderRank (σ ⟨i.val - 1, hi0⟩) ⟨dartPartner I d.1, hlv⟩
      let eIdx := d.1.val / 2
      B * (B * (2 * rOwn + side) + rPart) + eIdx
    have hrOwn_lt : ∀ (i : Fin I.numLevels)
        (d : {d : Fin (2 * I.edges.length) //
          (tlpToMatchingVal I).toInstance.lg.level d = i.val}),
        orderRank (σ i) ⟨dartOwner I d.1, d.2⟩ < B := by
      intro i d
      have h1 := orderRank_lt_card (σ i) ⟨dartOwner I d.1, d.2⟩
      have h2 : Fintype.card {v : Fin I.numVerts // I.toInstance.lg.level v = i.val} ≤ I.numVerts :=
        (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin])
      dsimp only [B]; omega
    have hrPart_lt : ∀ (i : Fin I.numLevels)
        (d : {d : Fin (2 * I.edges.length) //
          (tlpToMatchingVal I).toInstance.lg.level d = i.val}),
        (if hm : d.1.val % 2 = 0 then
          have hp := I.edges_proper _ (List.getElem_mem (by omega : d.1.val / 2 < I.edges.length))
          have hown := (dartOwner_partner_even I d.1 hm).1
          have hpart := (dartOwner_partner_even I d.1 hm).2
          have hlv : (I.level (dartPartner I d.1)).val = i.val + 1 := by
            have hd2 : (I.level (dartOwner I d.1)).val = i.val := d.2
            rw [hown] at hd2; rw [hpart]; omega
          have hi1 : i.val + 1 < I.numLevels := by
            have := (I.level (dartPartner I d.1)).isLt; omega
          orderRank (σ ⟨i.val + 1, hi1⟩) ⟨dartPartner I d.1, hlv⟩
        else
          have hp := I.edges_proper _ (List.getElem_mem (by omega : d.1.val / 2 < I.edges.length))
          have hown := (dartOwner_partner_odd I d.1 hm).1
          have hpart := (dartOwner_partner_odd I d.1 hm).2
          have hlv : (I.level (dartPartner I d.1)).val = i.val - 1 := by
            have hd2 : (I.level (dartOwner I d.1)).val = i.val := d.2
            rw [hown] at hd2; rw [hpart]; omega
          have hi0 : i.val - 1 < I.numLevels := by omega
          orderRank (σ ⟨i.val - 1, hi0⟩) ⟨dartPartner I d.1, hlv⟩) < B := by
      intro i d
      split_ifs with hm
      · refine lt_of_lt_of_le (orderRank_lt_card _ _) ?_
        have h2 : Fintype.card {v : Fin I.numVerts // I.toInstance.lg.level v = i.val + 1} ≤
            I.numVerts := (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin])
        dsimp only [B]; omega
      · refine lt_of_lt_of_le (orderRank_lt_card _ _) ?_
        have h2 : Fintype.card {v : Fin I.numVerts // I.toInstance.lg.level v = i.val - 1} ≤
            I.numVerts := (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin])
        dsimp only [B]; omega
    have hkey_inj : ∀ i, Function.Injective (dartKey i) := by
      intro i d₁ d₂ hEq
      have hBpos : 0 < B := by dsimp only [B]; omega
      have he1 : d₁.1.val / 2 < B := by have := d₁.1.isLt; dsimp only [B]; omega
      have he2 : d₂.1.val / 2 < B := by have := d₂.1.isLt; dsimp only [B]; omega
      have hp1 := hrPart_lt i d₁
      have hp2 := hrPart_lt i d₂
      have hbase : ∀ (q₁ q₂ p₁ p₂ e₁ e₂ : ℕ),
          p₁ < B → p₂ < B → e₁ < B → e₂ < B →
          B * (B * q₁ + p₁) + e₁ = B * (B * q₂ + p₂) + e₂ →
          q₁ = q₂ ∧ p₁ = p₂ ∧ e₁ = e₂ := by
        intro q₁ q₂ p₁ p₂ e₁ e₂ hp₁ hp₂ he₁ he₂ h
        have he : e₁ = e₂ := by
          have := congrArg (· % B) h
          rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt he₁, Nat.mul_add_mod, Nat.mod_eq_of_lt he₂] at this
        have h1 : B * q₁ + p₁ = B * q₂ + p₂ := by
          have := congrArg (· / B) h
          rwa [Nat.mul_add_div hBpos, Nat.div_eq_of_lt he₁, Nat.add_zero,
            Nat.mul_add_div hBpos, Nat.div_eq_of_lt he₂, Nat.add_zero] at this
        have hp : p₁ = p₂ := by
          have := congrArg (· % B) h1
          rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt hp₁, Nat.mul_add_mod, Nat.mod_eq_of_lt hp₂] at this
        have hq : q₁ = q₂ := by
          have := congrArg (· / B) h1
          rwa [Nat.mul_add_div hBpos, Nat.div_eq_of_lt hp₁, Nat.add_zero,
            Nat.mul_add_div hBpos, Nat.div_eq_of_lt hp₂, Nat.add_zero] at this
        exact ⟨hq, hp, he⟩
      have ⟨hq, _, he⟩ := hbase _ _ _ _ _ _ hp1 hp2 he1 he2 hEq
      by_cases h1 : d₁.1.val % 2 = 0 <;> by_cases h2 : d₂.1.val % 2 = 0 <;>
        simp only [h1, h2, ↓reduceIte] at hq
      · exact Subtype.ext (Fin.ext (by omega))
      · omega
      · omega
      · exact Subtype.ext (Fin.ext (by omega))
    let τ : (i : Fin (tlpToMatchingVal I).toInstance.lg.numLevels) →
        LinearOrder {d : Fin (tlpToMatchingVal I).numVerts //
          (tlpToMatchingVal I).toInstance.lg.level d = i.val} :=
      fun i ↦ linearOrderOfInj (dartKey i) (hkey_inj i)
    have hkey_lt_of_lex : ∀ (q₁ q₂ p₁ p₂ e₁ e₂ : ℕ),
        p₁ < B → p₂ < B → e₁ < B → e₂ < B →
        (q₁ < q₂ ∨ (q₁ = q₂ ∧ p₁ < p₂) ∨ (q₁ = q₂ ∧ p₁ = p₂ ∧ e₁ < e₂)) →
        B * (B * q₁ + p₁) + e₁ < B * (B * q₂ + p₂) + e₂ := by
      intro q₁ q₂ p₁ p₂ e₁ e₂ hp1 hp2 he1 he2 h
      rcases h with h1 | ⟨rfl, h2⟩ | ⟨rfl, rfl, h3⟩
      · have hm1 := Nat.mul_le_mul_left B (show q₁ + 1 ≤ q₂ by omega)
        rw [Nat.mul_add, Nat.mul_one] at hm1
        have hs : B * q₁ + p₁ + 1 ≤ B * q₂ + p₂ := by omega
        have hm2 := Nat.mul_le_mul_left B hs
        rw [Nat.mul_add, Nat.mul_one] at hm2
        omega
      · have hm := Nat.mul_le_mul_left B
          (show B * q₁ + p₁ + 1 ≤ B * q₁ + p₂ by omega)
        rw [Nat.mul_add, Nat.mul_one] at hm
        omega
      · omega
    have hkey_le_mono : ∀ i d₁ d₂,
        dartKey i d₁ ≤ dartKey i d₂ →
        orderRank (σ i) ⟨dartOwner I d₁.1, d₁.2⟩ ≤ orderRank (σ i) ⟨dartOwner I d₂.1, d₂.2⟩ := by
      intro i d₁ d₂ hle
      have hp1 := hrPart_lt i d₁
      have hp2 := hrPart_lt i d₂
      have he1 : d₁.1.val / 2 < B := by have := d₁.1.isLt; dsimp only [B]; omega
      have he2 : d₂.1.val / 2 < B := by have := d₂.1.isLt; dsimp only [B]; omega
      by_contra hnot
      have hq : 2 * orderRank (σ i) ⟨dartOwner I d₂.1, d₂.2⟩ +
          (if d₂.1.val % 2 = 0 then 1 else 0) <
          2 * orderRank (σ i) ⟨dartOwner I d₁.1, d₁.2⟩ +
          (if d₁.1.val % 2 = 0 then 1 else 0) := by split_ifs <;> omega
      have hlt : dartKey i d₂ < dartKey i d₁ :=
        hkey_lt_of_lex _ _ _ _ _ _ hp2 hp1 he2 he1 (Or.inl hq)
      omega
    refine ⟨τ, ?_, ?_⟩
    · rw [consistentLevelOrders_iff]
      intro i hi a u b v hab huv _ _
      change (a.1, b.1) ∈ matchingEdges I ∨ (b.1, a.1) ∈ matchingEdges I at hab
      change (u.1, v.1) ∈ matchingEdges I ∨ (v.1, u.1) ∈ matchingEdges I at huv
      have hab' : a.1.val % 2 = 0 ∧ b.1.val = a.1.val + 1 := by
        rcases hab with h | h
        · exact (mem_matchingEdges_iff I a.1 b.1).mp h
        · exfalso
          have hc := (mem_matchingEdges_iff I b.1 a.1).mp h
          have hb_even := (dartOwner_partner_even I b.1 hc.1).1
          have ha_odd := (dartOwner_partner_odd I a.1 (by omega)).1
          have hdiv : a.1.val / 2 = b.1.val / 2 := by omega
          have hp := I.edges_proper _ (List.getElem_mem (by omega : b.1.val / 2 < I.edges.length))
          have ha2 := a.2; have hb2 := b.2
          change (I.level (dartOwner I a.1)).val = i.val at ha2
          change (I.level (dartOwner I b.1)).val = i.val + 1 at hb2
          rw [ha_odd] at ha2; simp only [hdiv] at ha2; rw [hb_even] at hb2; omega
      have huv' : u.1.val % 2 = 0 ∧ v.1.val = u.1.val + 1 := by
        rcases huv with h | h
        · exact (mem_matchingEdges_iff I u.1 v.1).mp h
        · exfalso
          have hc := (mem_matchingEdges_iff I v.1 u.1).mp h
          have hv_even := (dartOwner_partner_even I v.1 hc.1).1
          have hu_odd := (dartOwner_partner_odd I u.1 (by omega)).1
          have hdiv : u.1.val / 2 = v.1.val / 2 := by omega
          have hp := I.edges_proper _ (List.getElem_mem (by omega : v.1.val / 2 < I.edges.length))
          have hu2 := u.2; have hv2 := v.2
          change (I.level (dartOwner I u.1)).val = i.val at hu2
          change (I.level (dartOwner I v.1)).val = i.val + 1 at hv2
          rw [hu_odd] at hu2; simp only [hdiv] at hu2; rw [hv_even] at hv2; omega
      have hdiv_ab : b.1.val / 2 = a.1.val / 2 := by omega
      have hdiv_uv : v.1.val / 2 = u.1.val / 2 := by omega
      have hpart_a : dartPartner I a.1 = dartOwner I b.1 := by
        rw [(dartOwner_partner_even I a.1 hab'.1).2, (dartOwner_partner_odd I b.1 (by omega)).1]
        simp only [hdiv_ab]
      have hpart_b : dartPartner I b.1 = dartOwner I a.1 := by
        rw [(dartOwner_partner_odd I b.1 (by omega)).2, (dartOwner_partner_even I a.1 hab'.1).1]
        simp only [hdiv_ab]
      have hpart_u : dartPartner I u.1 = dartOwner I v.1 := by
        rw [(dartOwner_partner_even I u.1 huv'.1).2, (dartOwner_partner_odd I v.1 (by omega)).1]
        simp only [hdiv_uv]
      have hpart_v : dartPartner I v.1 = dartOwner I u.1 := by
        rw [(dartOwner_partner_odd I v.1 (by omega)).2, (dartOwner_partner_even I u.1 huv'.1).1]
        simp only [hdiv_uv]
      refine Iff.trans (linearOrderOfInj_lt_iff (hkey_inj i) a u)
        (Iff.trans ?_ (linearOrderOfInj_lt_iff (hkey_inj ⟨i.val + 1, hi⟩) b v).symm)
      let ra := orderRank (σ i) ⟨dartOwner I a.1, a.2⟩
      let ru := orderRank (σ i) ⟨dartOwner I u.1, u.2⟩
      let rb := orderRank (σ ⟨i.val + 1, hi⟩) ⟨dartOwner I b.1, b.2⟩
      let rv := orderRank (σ ⟨i.val + 1, hi⟩) ⟨dartOwner I v.1, v.2⟩
      have hda_eq : dartKey i a = B * (B * (2 * ra + 1) + rb) + a.1.val / 2 := by
        dsimp only [dartKey, ra, rb]
        simp only [hab'.1, ↓reduceIte, ↓reduceDIte]
        congr 3; apply congrArg; apply Subtype.ext; exact hpart_a
      have hdu_eq : dartKey i u = B * (B * (2 * ru + 1) + rv) + u.1.val / 2 := by
        dsimp only [dartKey, ru, rv]
        simp only [huv'.1, ↓reduceIte, ↓reduceDIte]
        congr 3; apply congrArg; apply Subtype.ext; exact hpart_u
      have hb_odd : ¬ b.1.val % 2 = 0 := by omega
      have hv_odd : ¬ v.1.val % 2 = 0 := by omega
      have hdb_eq : dartKey ⟨i.val + 1, hi⟩ b = B * (B * (2 * rb + 0) + ra) + a.1.val / 2 := by
        dsimp only [dartKey, ra, rb]
        simp only [hb_odd, ↓reduceIte, ↓reduceDIte, hdiv_ab]
        congr 3
        cases i with | mk iv hi' =>
        dsimp only at hpart_b ⊢
        congr 1; exact Subtype.ext hpart_b
      have hdv_eq : dartKey ⟨i.val + 1, hi⟩ v = B * (B * (2 * rv + 0) + ru) + u.1.val / 2 := by
        dsimp only [dartKey, ru, rv]
        simp only [hv_odd, ↓reduceIte, ↓reduceDIte, hdiv_uv]
        congr 3
        cases i with | mk iv hi' =>
        dsimp only at hpart_v ⊢
        congr 1; exact Subtype.ext hpart_v
      rw [hda_eq, hdu_eq, hdb_eq, hdv_eq]
      have hra_lt : ra < B := hrOwn_lt i a
      have hru_lt : ru < B := hrOwn_lt i u
      have hrb_lt : rb < B := hrOwn_lt ⟨i.val + 1, hi⟩ b
      have hrv_lt : rv < B := hrOwn_lt ⟨i.val + 1, hi⟩ v
      have hea_lt : a.1.val / 2 < B := by
        have ha_lt : a.1.val < 2 * I.edges.length := a.1.isLt; dsimp only [B]; omega
      have heu_lt : u.1.val / 2 < B := by
        have hu_lt : u.1.val < 2 * I.edges.length := u.1.isLt; dsimp only [B]; omega
      have hedge_ab_orig : I.toInstance.lg.graph.Adj (dartOwner I a.1) (dartOwner I b.1) := by
        change (dartOwner I a.1, dartOwner I b.1) ∈ I.edges ∨ _
        left
        rw [(dartOwner_partner_even I a.1 hab'.1).1, (dartOwner_partner_odd I b.1 hb_odd).1]
        simp only [hdiv_ab]
        exact List.getElem_mem (by have : a.1.val < 2 * I.edges.length := a.1.isLt; omega)
      have hedge_uv_orig : I.toInstance.lg.graph.Adj (dartOwner I u.1) (dartOwner I v.1) := by
        change (dartOwner I u.1, dartOwner I v.1) ∈ I.edges ∨ _
        left
        rw [(dartOwner_partner_even I u.1 huv'.1).1, (dartOwner_partner_odd I v.1 hv_odd).1]
        simp only [hdiv_uv]
        exact List.getElem_mem (by have : u.1.val < 2 * I.edges.length := u.1.isLt; omega)
      by_cases hau_own : dartOwner I a.1 = dartOwner I u.1
      · have hra_eq : ra = ru :=
          congrArg (orderRank (σ i)) (Subtype.ext hau_own)
        rw [hra_eq]
        by_cases hbv_own : dartOwner I b.1 = dartOwner I v.1
        · have hrb_eq : rb = rv :=
            congrArg (orderRank (σ ⟨i.val + 1, hi⟩)) (Subtype.ext hbv_own)
          rw [hrb_eq]
          constructor <;> intro h <;> omega
        · have hrb_ne : rb ≠ rv := fun h ↦ hbv_own
            (congrArg Subtype.val (orderRank_injective (σ ⟨i.val + 1, hi⟩) h))
          constructor
          · intro hlt
            have hrb_lt_rv : rb < rv := by
              by_contra hnot
              have hgt : rv < rb := by omega
              have := hkey_lt_of_lex (2 * ru + 1) (2 * ru + 1) rv rb (u.1.val / 2) (a.1.val / 2)
                hrv_lt hrb_lt heu_lt hea_lt (Or.inr (Or.inl ⟨rfl, hgt⟩))
              omega
            exact hkey_lt_of_lex (2 * rb + 0) (2 * rv + 0) ru ru (a.1.val / 2) (u.1.val / 2)
              hru_lt hru_lt hea_lt heu_lt (Or.inl (by omega))
          · intro hlt
            have hrb_lt_rv : rb < rv := by
              by_contra hnot
              have hgt : rv < rb := by omega
              have := hkey_lt_of_lex (2 * rv + 0) (2 * rb + 0) ru ru (u.1.val / 2) (a.1.val / 2)
                hru_lt hru_lt heu_lt hea_lt (Or.inl (by omega))
              omega
            exact hkey_lt_of_lex (2 * ru + 1) (2 * ru + 1) rb rv (a.1.val / 2) (u.1.val / 2)
              hrb_lt hrv_lt hea_lt heu_lt (Or.inr (Or.inl ⟨rfl, hrb_lt_rv⟩))
      · have hra_ne : ra ≠ ru := fun h ↦ hau_own
          (congrArg Subtype.val (orderRank_injective (σ i) h))
        by_cases hbv_own : dartOwner I b.1 = dartOwner I v.1
        · have hrb_eq : rb = rv :=
            congrArg (orderRank (σ ⟨i.val + 1, hi⟩)) (Subtype.ext hbv_own)
          rw [hrb_eq]
          constructor
          · intro hlt
            have hra_lt_ru : ra < ru := by
              by_contra hnot
              have hgt : ru < ra := by omega
              have := hkey_lt_of_lex (2 * ru + 1) (2 * ra + 1) rv rv (u.1.val / 2) (a.1.val / 2)
                hrv_lt hrv_lt heu_lt hea_lt (Or.inl (by omega))
              omega
            exact hkey_lt_of_lex (2 * rv + 0) (2 * rv + 0) ra ru (a.1.val / 2) (u.1.val / 2)
              hra_lt hru_lt hea_lt heu_lt (Or.inr (Or.inl ⟨rfl, hra_lt_ru⟩))
          · intro hlt
            have hra_lt_ru : ra < ru := by
              by_contra hnot
              have hgt : ru < ra := by omega
              have := hkey_lt_of_lex (2 * rv + 0) (2 * rv + 0) ru ra (u.1.val / 2) (a.1.val / 2)
                hru_lt hra_lt heu_lt hea_lt (Or.inr (Or.inl ⟨rfl, hgt⟩))
              omega
            exact hkey_lt_of_lex (2 * ra + 1) (2 * ru + 1) rv rv (a.1.val / 2) (u.1.val / 2)
              hrv_lt hrv_lt hea_lt heu_lt (Or.inl (by omega))
        · have hrb_ne : rb ≠ rv := fun h ↦ hbv_own
            (congrArg Subtype.val (orderRank_injective (σ ⟨i.val + 1, hi⟩) h))
          have hcons_abuv := hcons_σ i hi ⟨dartOwner I a.1, a.2⟩ ⟨dartOwner I u.1, u.2⟩
            ⟨dartOwner I b.1, b.2⟩ ⟨dartOwner I v.1, v.2⟩ hedge_ab_orig hedge_uv_orig
            (fun h ↦ hau_own (congrArg Subtype.val h))
            (fun h ↦ hbv_own (congrArg Subtype.val h))
          rw [← orderRank_lt_iff (σ i), ← orderRank_lt_iff (σ ⟨i.val + 1, hi⟩)] at hcons_abuv
          change ra < ru ↔ rb < rv at hcons_abuv
          constructor
          · intro hlt
            have hra_lt_ru : ra < ru := by
              by_contra hnot
              have hgt : ru < ra := by omega
              have := hkey_lt_of_lex (2 * ru + 1) (2 * ra + 1) rv rb (u.1.val / 2) (a.1.val / 2)
                hrv_lt hrb_lt heu_lt hea_lt (Or.inl (by omega))
              omega
            exact hkey_lt_of_lex (2 * rb + 0) (2 * rv + 0) ra ru (a.1.val / 2) (u.1.val / 2)
              hra_lt hru_lt hea_lt heu_lt (Or.inl (by have := hcons_abuv.mp hra_lt_ru; omega))
          · intro hlt
            have hrb_lt_rv : rb < rv := by
              by_contra hnot
              have hgt : rv < rb := by omega
              have := hkey_lt_of_lex (2 * rv + 0) (2 * rb + 0) ru ra (u.1.val / 2) (a.1.val / 2)
                hru_lt hra_lt heu_lt hea_lt (Or.inl (by omega))
              omega
            exact hkey_lt_of_lex (2 * ra + 1) (2 * ru + 1) rb rv (a.1.val / 2) (u.1.val / 2)
              hrb_lt hrv_lt hea_lt heu_lt (Or.inl (by have := hcons_abuv.mpr hrb_lt_rv; omega))
    · rw [levelOrdersSatisfyConstraints_iff]
      intro i B hB x y z hxB hyB hxz hzy
      have hxz' : dartKey i x ≤ dartKey i z :=
        (linearOrderOfInj_le_iff (hkey_inj i) x z).mp hxz
      have hzy' : dartKey i z ≤ dartKey i y :=
        (linearOrderOfInj_le_iff (hkey_inj i) z y).mp hzy
      change B ∈ (explodeLaminarTree I (fullLevelTree I i)).constraintSets at hB
      rcases mem_constraintSets_explode I (fullLevelTree I i) B hB with hcard | ⟨A, hAF, rfl⟩
      · have hxy : x.1 = y.1 := Finset.card_le_one.mp hcard x.1 hxB y.1 hyB
        have hxy' : x = y := Subtype.ext hxy
        subst hxy'
        have hzx : z = x := (τ i).le_antisymm _ _ hzy hxz
        rwa [hzx]
      · have hle1 : (σ i).le ⟨dartOwner I x.1, x.2⟩ ⟨dartOwner I z.1, z.2⟩ :=
          (orderRank_le_iff (σ i) _ _).mp (hkey_le_mono i x z hxz')
        have hle2 : (σ i).le ⟨dartOwner I z.1, z.2⟩ ⟨dartOwner I y.1, y.2⟩ :=
          (orderRank_le_iff (σ i) _ _).mp (hkey_le_mono i z y hzy')
        have hxA : dartOwner I x.1 ∈ A := (mem_filter_dartOwner_iff I A x.1).mp hxB
        have hyA : dartOwner I y.1 ∈ A := (mem_filter_dartOwner_iff I A y.1).mp hyB
        refine (mem_filter_dartOwner_iff I A z.1).mpr ?_
        unfold fullLevelTree at hAF
        rw [LaminarTree.mem_constraintSets_node] at hAF
        rcases hAF with rfl | ⟨c, hc, hAc⟩
        · rw [LaminarTree.mem_leaves]
          exact (fullLevelTree_spec I i).2 (dartOwner I z.1) |>.mpr (Fin.ext z.2)
        · rcases List.mem_cons.mp hc with rfl | hc'
          · exact hsat_σ i A hAc ⟨dartOwner I x.1, x.2⟩ ⟨dartOwner I y.1, y.2⟩
              ⟨dartOwner I z.1, z.2⟩ hxA hyA hle1 hle2
          · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hc'
            rw [LaminarTree.constraintSets_leaf, Finset.mem_singleton] at hAc
            subst hAc
            have hxu : dartOwner I x.1 = u := Finset.mem_singleton.mp hxA
            have hyu : dartOwner I y.1 = u := Finset.mem_singleton.mp hyA
            have hxy_sub : (⟨dartOwner I x.1, x.2⟩ : {v // I.toInstance.lg.level v = i.val}) =
                ⟨dartOwner I y.1, y.2⟩ := Subtype.ext (hxu.trans hyu.symm)
            rw [← hxy_sub] at hle2
            have hzx := (σ i).le_antisymm _ _ hle2 hle1
            exact Finset.mem_singleton.mpr ((congrArg Subtype.val hzx).trans hxu)

/-- **Lemma (`lem:level-monotone`, `main.tex:263-266`)**: Every proper `𝒯`-Level Planarity
instance can be reduced in linear time to an equivalent instance whose graph is a matching. -/
theorem lem_level_monotone (I : TLevelFin) :
    ((tlpToMatching I).ret.IsYes ↔ I.IsYes) ∧
    (tlpToMatching I).ret.toLevelGraph.IsMatching ∧
    (tlpToMatching I).ret.size ≤ 7 * I.size ∧
    (tlpToMatching I).time ≤ 5 * I.size := by
  rw [tlpToMatching_ret]
  exact ⟨tlpToMatching_isYes_iff I, tlpToMatching_isMatching I,
    tlpToMatching_size_le I, tlpToMatching_time_le I⟩

end Papers.arxiv_2502_16621
