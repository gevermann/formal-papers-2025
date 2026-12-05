module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, "Exploring Temporal Graphs
   with Frequent and Regular Edges", arXiv:2505.14046, https://arxiv.org/abs/2505.14046.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Tree Exploration Walks and Spanning Tree Geometry

This module formalizes Lemma `lem:explorling_trees` (Folklore) of Duncan Adamson, *"Exploring
Temporal Graphs with Frequent and Regular Edges"* (`arXiv:2505.14046`), together with the dart
multiplicity, edge-weight sum, leaf-distance, and bridge-or-spanning-tree lemmas used in Sections 3
and 4.

## Main results

- `exists_tree_exploring_walk_to`: on a finite tree `T` with `n` vertices, for any `v, w : V`
  there exists a walk `p : T.Walk v w` visiting all vertices with `p.darts.Nodup`, exact length
  `2 * (n - 1) - T.dist v w`, and visiting `w` only at step `p.length` whenever `w ≠ v` is a leaf.
- `exists_tree_exploring_walk` (Lemma `lem:explorling_trees`): on a finite tree `T` with `n`
  vertices, starting from any vertex `v : V`, there exists a walk exploring `T` of length at most
  `2 * n - 3` with `p.darts.Nodup`.
- `walk_edges_weight_sum_le_two_mul`: any walk with `p.darts.Nodup` satisfies
  `(p.edges.map f).sum ≤ 2 * T.edgeWeightSum f`.
- `tree_dist_leaf_bound`: leaf-target distance invariant `i + T.dist v (p.getVert i) ≤ 2 * n - 4`
  for `i < p.length`.
- `exists_spanningTree_dist_ge_two_or_bridge`: for `v ≠ w` in a connected finite graph `G`,
  either some spanning tree separates `v` and `w` by distance at least `2`, or `s(v, w)` is a
  bridge of `G`.
-/

public section

namespace Papers.arxiv_2505_14046

section TreeHelpers

variable {V : Type*}

/-- Triangle inequality for graph distance in a connected graph. -/
theorem dist_triangle_of_connected {G : SimpleGraph V} (hconn : G.Connected) (u v w : V) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist v w
  calc G.dist u w ≤ (p.append q).length := G.dist_le (p.append q)
    _ = p.length + q.length := SimpleGraph.Walk.length_append p q
    _ = G.dist u v + G.dist v w := by rw [hp, hq]

/-- A vertex `u` is a leaf of `G` if it has a unique neighbor in `G`. -/
@[expose] def IsLeaf (G : SimpleGraph V) (u : V) : Prop :=
  ∃! z : V, G.Adj u z

/-- Characterization of `IsLeaf` in terms of `SimpleGraph.degree`. -/
theorem isLeaf_iff_degree_eq_one (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u : V) :
    IsLeaf G u ↔ G.degree u = 1 := by
  rw [IsLeaf, ← G.card_neighborFinset_eq_degree, Finset.card_eq_one]
  constructor
  · rintro ⟨z, hz, huniq⟩
    refine ⟨z, ?_⟩
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun hx => huniq x hx, fun hx => hx ▸ hz⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_, fun y hy => ?_⟩
    · have : z ∈ G.neighborFinset u := by rw [hz]; exact Finset.mem_singleton_self z
      exact (G.mem_neighborFinset u z).mp this
    · have : y ∈ G.neighborFinset u := (G.mem_neighborFinset u y).mpr hy
      rw [hz, Finset.mem_singleton] at this
      exact this

/-- In a connected graph, the distance from `v ≠ w` to a leaf `w` with neighbor `z` equals
`G.dist v z + 1`. -/
theorem dist_leaf_eq_add_one {G : SimpleGraph V} (hconn : G.Connected) {v w z : V}
    (hne : v ≠ w) (hleaf : ∀ y, G.Adj w y → y = z) (hadj : G.Adj w z) :
    G.dist v w = G.dist v z + 1 := by
  have hle : G.dist v w ≤ G.dist v z + 1 := by
    calc G.dist v w ≤ G.dist v z + G.dist z w := dist_triangle_of_connected hconn v z w
    _ = G.dist v z + 1 := by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm]
  have hge : G.dist v z + 1 ≤ G.dist v w := by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v w
    cases p with
    | nil => exact absurd rfl hne
    | cons h q =>
      obtain ⟨y, r, hyw, hEq⟩ := SimpleGraph.Walk.exists_cons_eq_concat h q
      have hyz : y = z := hleaf y hyw.symm
      subst hyz
      have hlen : r.length + 1 = G.dist v w := by
        have h1 : (r.concat hyw).length = (SimpleGraph.Walk.cons h q).length := by rw [hEq]
        simp only [SimpleGraph.Walk.length_concat] at h1
        omega
      have hr : G.dist v y ≤ r.length := G.dist_le r
      omega
  omega

/-- A leaf `u` cannot appear as an interior vertex of any simple path `p` between vertices distinct
from `u`. -/
private theorem not_mem_support_of_isLeaf_of_isPath {G : SimpleGraph V} {u a b : V}
    (hleaf : IsLeaf G u) (ha : a ≠ u) (hb : b ≠ u) {p : G.Walk a b} (hp : p.IsPath) :
    u ∉ p.support := by
  intro hu
  obtain ⟨z, _, huniq⟩ := hleaf
  have hprev : ∀ {x y : V} (r : G.Walk x y), r.IsPath → x ≠ u → y ≠ u → u ∉ r.support := by
    intro x y r
    induction r with
    | nil =>
      intro _ hx _ hmem
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
      exact hx hmem.symm
    | @cons x₁ x₂ y₁ h₁ r₁ ih =>
      intro hr₁ hx₁ hy₁ hmem
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact hx₁ rfl
      · by_cases hx₂ : x₂ = u
        · subst hx₂
          cases r₁ with
          | nil => exact hy₁ rfl
          | @cons _ x₃ _ h₂ r₂ =>
            have hx₁z : x₁ = z := huniq x₁ h₁.symm
            have hx₃z : x₃ = z := huniq x₃ h₂
            have hnd := hr₁.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
            exact hnd.1 (Or.inr ((hx₁z.trans hx₃z.symm) ▸ r₂.start_mem_support))
        · exact ih hr₁.of_cons hx₂ hy₁ hmem'
  exact hprev p hp ha hb hu

/-- Lifting a walk `p : G.Walk a b` avoiding `u` to the induced subgraph `G.induce {x | x ≠ u}`. -/
private def liftWalkInduce {G : SimpleGraph V} {u : V} :
    ∀ {a b : V} (p : G.Walk a b) (ha : a ≠ u) (hb : b ≠ u) (_havoid : u ∉ p.support),
      (G.induce {x : V | x ≠ u}).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons (v := c) h q, ha, hb, havoid =>
    have hc : c ≠ u := by
      intro hcu
      apply havoid
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
      exact Or.inr (hcu ▸ q.start_mem_support)
    have hqavoid : u ∉ q.support := fun hm =>
      havoid (by simp only [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr hm)
    SimpleGraph.Walk.cons (G := G.induce {x : V | x ≠ u}) (v := ⟨c, hc⟩) h
      (liftWalkInduce q hc hb hqavoid)

private theorem liftWalkInduce_length {G : SimpleGraph V} {u : V} :
    ∀ {a b : V} (p : G.Walk a b) (ha : a ≠ u) (hb : b ≠ u) (havoid : u ∉ p.support),
      (liftWalkInduce p ha hb havoid).length = p.length
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ q, _, hb, _ => by
    unfold liftWalkInduce
    exact congrArg (· + 1) (liftWalkInduce_length q _ hb _)

/-- Deleting a leaf `u` from a tree yields a tree on `{x | x ≠ u}` with identical distances. -/
private theorem isTree_induce_ne_of_isLeaf {T : SimpleGraph V} (hT : T.IsTree) {u : V}
    (hleaf : IsLeaf T u) (hcard : ∃ x : V, x ≠ u) :
    (T.induce {x : V | x ≠ u}).IsTree ∧
      ∀ a b : {x : V | x ≠ u}, (T.induce {x : V | x ≠ u}).dist a b = T.dist a.val b.val := by
  classical
  have : Nonempty {x : V | x ≠ u} := ⟨⟨hcard.choose, hcard.choose_spec⟩⟩
  have hpre : (T.induce {x : V | x ≠ u}).Preconnected := by
    intro a b
    obtain ⟨p, hp⟩ := (hT.connected a.val b.val).exists_isPath
    have havoid : u ∉ p.support := not_mem_support_of_isLeaf_of_isPath hleaf a.2 b.2 hp
    exact ⟨liftWalkInduce p a.2 b.2 havoid⟩
  have htree' : (T.induce {x : V | x ≠ u}).IsTree :=
    ⟨⟨hpre⟩, hT.isAcyclic.induce _⟩
  refine ⟨htree', fun a b => le_antisymm ?_ ?_⟩
  · obtain ⟨p, hplen⟩ := hT.connected.exists_walk_length_eq_dist a.val b.val
    let q : T.Walk a.val b.val := p.bypass
    have hq_path : q.IsPath := p.bypass_isPath
    have havoid : u ∉ q.support := not_mem_support_of_isLeaf_of_isPath hleaf a.2 b.2 hq_path
    let hlift := liftWalkInduce q a.2 b.2 havoid
    calc (T.induce {x : V | x ≠ u}).dist a b ≤ hlift.length := (T.induce _).dist_le hlift
    _ = q.length := liftWalkInduce_length q a.2 b.2 havoid
    _ ≤ p.length := SimpleGraph.Walk.length_bypass_le_length p
    _ = T.dist a.val b.val := hplen
  · obtain ⟨p, hplen⟩ := htree'.connected.exists_walk_length_eq_dist a b
    let emb : T.induce {x : V | x ≠ u} ↪g T := SimpleGraph.Embedding.induce _
    let hmap : T.Walk a.val b.val := p.map emb.toHom
    calc T.dist a.val b.val ≤ hmap.length := T.dist_le hmap
    _ = p.length := SimpleGraph.Walk.length_map emb.toHom p
    _ = (T.induce {x : V | x ≠ u}).dist a b := hplen

/-- In a connected graph with at least `3` vertices, two leaves cannot be adjacent. -/
private theorem not_adj_of_isLeaf_of_isLeaf {G : SimpleGraph V} [Fintype V]
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) {u w : V}
    (hu : IsLeaf G u) (hw : IsLeaf G w) : ¬ G.Adj u w := by
  intro hadj
  obtain ⟨zu, hzu, hu_uniq⟩ := hu
  obtain ⟨zw, hzw, hw_uniq⟩ := hw
  have h1 : w = zu := hu_uniq w hadj
  have h2 : u = zw := hw_uniq u hadj.symm
  have hex : ∃ x : V, x ≠ u ∧ x ≠ w := by
    classical
    have hlt : ({u, w} : Finset V).card < (Finset.univ : Finset V).card := by
      have : ({u, w} : Finset V).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ]
      omega
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact ⟨x, hx.1, hx.2⟩
  obtain ⟨x, hxu, hxw⟩ := hex
  obtain ⟨p, hp⟩ := (hconn u x).exists_isPath
  cases p with
  | nil => exact hxu rfl
  | @cons _ y _ h_uy q =>
    have hyw : y = w := (hu_uniq y h_uy).trans h1.symm
    subst hyw
    cases q with
    | nil => exact hxw rfl
    | @cons _ y₂ _ h_wy₂ r =>
      have hy₂u : y₂ = u := (hw_uniq y₂ h_wy₂).trans h2.symm
      subst hy₂u
      have hnd := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
      exact hnd.1 (Or.inr r.start_mem_support)

/-- Map a walk in `G.induce {x | x ≠ u}` directly to a walk in `G` without `copy` casts. -/
private def mapInduceWalk {G : SimpleGraph V} {u : V} :
    ∀ {a b : {x : V | x ≠ u}}, (G.induce {x : V | x ≠ u}).Walk a b → G.Walk a.val b.val
  | _, _, .nil => .nil
  | _, _, .cons h q => .cons h (mapInduceWalk q)

private theorem mapInduceWalk_length {G : SimpleGraph V} {u : V} :
    ∀ {a b : {x : V | x ≠ u}} (p : (G.induce {x : V | x ≠ u}).Walk a b),
      (mapInduceWalk p).length = p.length
  | _, _, .nil => rfl
  | _, _, .cons _ q => congrArg (· + 1) (mapInduceWalk_length q)

private theorem mapInduceWalk_support {G : SimpleGraph V} {u : V} :
    ∀ {a b : {x : V | x ≠ u}} (p : (G.induce {x : V | x ≠ u}).Walk a b),
      (mapInduceWalk p).support = p.support.map Subtype.val
  | _, _, .nil => rfl
  | _, _, .cons _ q => congrArg (_ :: ·) (mapInduceWalk_support q)

private theorem mapInduceWalk_getVert {G : SimpleGraph V} {u : V} :
    ∀ {a b : {x : V | x ≠ u}} (p : (G.induce {x : V | x ≠ u}).Walk a b) (i : ℕ),
      (mapInduceWalk p).getVert i = (p.getVert i).val
  | _, _, .nil, _ => rfl
  | _, _, .cons _ _, 0 => rfl
  | _, _, .cons _ q, i + 1 => mapInduceWalk_getVert q i

private theorem mapInduceWalk_darts {G : SimpleGraph V} {u : V} :
    ∀ {a b : {x : V | x ≠ u}} (p : (G.induce {x : V | x ≠ u}).Walk a b),
      (mapInduceWalk p).darts =
        p.darts.map (fun d => ⟨(d.fst.val, d.snd.val), d.adj⟩)
  | _, _, .nil => rfl
  | _, _, .cons _ q => congrArg (_ :: ·) (mapInduceWalk_darts q)

/-- Helper: darts of `mapInduceWalk p` never have `u` as an endpoint. -/
private theorem dart_endpoints_ne_of_mem_mapInduceWalk {T : SimpleGraph V} {u : V}
    {a b : {x : V | x ≠ u}} (p : (T.induce {x : V | x ≠ u}).Walk a b)
    {d : T.Dart} (hd : d ∈ (mapInduceWalk p).darts) :
    d.fst ≠ u ∧ d.snd ≠ u := by
  rw [mapInduceWalk_darts, List.mem_map] at hd
  obtain ⟨d', _, rfl⟩ := hd
  exact ⟨d'.fst.2, d'.snd.2⟩

/-- Helper: `mapInduceWalk` preserves `darts.Nodup`. -/
private theorem nodup_darts_mapInduceWalk {T : SimpleGraph V} {u : V}
    {a b : {x : V | x ≠ u}} {p : (T.induce {x : V | x ≠ u}).Walk a b}
    (hnd : p.darts.Nodup) : (mapInduceWalk p).darts.Nodup := by
  rw [mapInduceWalk_darts]
  refine hnd.map ?_
  intro d₁ d₂ hEq
  ext
  · exact congrArg (fun d : T.Dart => d.fst) hEq
  · exact congrArg (fun d : T.Dart => d.snd) hEq

/-- Strong inductive core for `exists_tree_exploring_walk_to`. -/
private theorem exists_tree_exploring_walk_to_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (T : SimpleGraph V),
      Fintype.card V = n → T.IsTree → ∀ (v w : V),
        ∃ p : T.Walk v w,
          (∀ x : V, x ∈ p.support) ∧
          p.darts.Nodup ∧
          p.length = 2 * (n - 1) - T.dist v w ∧
          (v ≠ w → IsLeaf T w → ∀ i < p.length, p.getVert i ≠ w) := by
  intro n
  induction n with
  | zero =>
    intro V _ T hcard _ v
    exact absurd (Fintype.card_pos_iff.mpr ⟨v⟩) (by omega)
  | succ m ih =>
    intro V _ T hcard hT v w
    classical
    cases m with
    | zero =>
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hvw : v = w := Subsingleton.elim v w
      subst hvw
      refine ⟨.nil, fun x => ?_, by simp, by simp, fun h => absurd rfl h⟩
      rw [Subsingleton.elim x v]
      simp
    | succ k =>
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      -- Every finite tree on `≥ 2` vertices has at least two distinct leaves.
      obtain ⟨l₁, l₂, hlne, hdeg₁, hdeg₂⟩ := hT.exists_ne_and_degree_eq_one
      have hleaf₁ : IsLeaf T l₁ := (isLeaf_iff_degree_eq_one T l₁).mpr hdeg₁
      have hleaf₂ : IsLeaf T l₂ := (isLeaf_iff_degree_eq_one T l₂).mpr hdeg₂
      -- Case 1: there exists a leaf `u` distinct from both `v` and `w`.
      by_cases hexLeaf : ∃ u : V, IsLeaf T u ∧ u ≠ v ∧ u ≠ w
      · obtain ⟨u, hleafu, huv, huw⟩ := hexLeaf
        have ⟨z, hzu, _⟩ := hleafu
        have hzu_ne : z ≠ u := hzu.ne.symm
        have hcard' : Fintype.card {x : V | x ≠ u} = k + 1 := by
          change Fintype.card {x : V // ¬ x = u} = k + 1
          rw [Fintype.card_subtype_compl, show Fintype.card {x : V // x = u} = 1 from
            Fintype.card_unique]
          omega
        obtain ⟨hT', hdist'⟩ := isTree_induce_ne_of_isLeaf hT hleafu ⟨v, huv.symm⟩
        let v' : {x : V | x ≠ u} := ⟨v, huv.symm⟩
        let w' : {x : V | x ≠ u} := ⟨w, huw.symm⟩
        let z' : {x : V | x ≠ u} := ⟨z, hzu_ne⟩
        obtain ⟨p', hsupp', hnd', hlen', hleaf_w'⟩ := ih _ hcard' hT' v' w'
        let q : T.Walk v w := mapInduceWalk p'
        have hq_len : q.length = 2 * k - T.dist v w := by
          have hl : q.length = p'.length := mapInduceWalk_length p'
          rw [hl, hlen', hdist' v' w']
          simp [v', w']
        have hq_nd : q.darts.Nodup := nodup_darts_mapInduceWalk hnd'
        have hz_mem : z ∈ q.support := by
          have hs : q.support = p'.support.map Subtype.val := mapInduceWalk_support p'
          rw [hs, List.mem_map]
          exact ⟨z', hsupp' z', rfl⟩
        -- Split `q` at `z` and splice the 2-step detour `z → u → z`.
        let q₁ : T.Walk v z := q.takeUntil z hz_mem
        let q₂ : T.Walk z w := q.dropUntil z hz_mem
        have hsplit : q₁.append q₂ = q := SimpleGraph.Walk.take_spec q hz_mem
        let detour : T.Walk z z := .cons hzu.symm (.cons hzu .nil)
        let p : T.Walk v w := q₁.append (detour.append q₂)
        have hlen_split : q₁.length + q₂.length = q.length := by
          rw [← SimpleGraph.Walk.length_append, hsplit]
        have hp_len : p.length = 2 * (k + 1) - T.dist v w := by
          have hdist_le : T.dist v w ≤ 2 * k := by
            have hq_le : T.dist v w ≤ q.length := T.dist_le q
            omega
          simp only [p, detour, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.length_nil]
          omega
        refine ⟨p, ?_, ?_, hp_len, ?_⟩
        · -- Support covers every `x : V`.
          intro x
          by_cases hxu : x = u
          · subst hxu
            simp [p, detour, SimpleGraph.Walk.support_append, SimpleGraph.Walk.cons_append,
              SimpleGraph.Walk.nil_append]
          · have hx_q : x ∈ q.support := by
              have hs : q.support = p'.support.map Subtype.val := mapInduceWalk_support p'
              rw [hs, List.mem_map]
              exact ⟨⟨x, hxu⟩, hsupp' ⟨x, hxu⟩, rfl⟩
            rw [← hsplit, SimpleGraph.Walk.support_append, List.mem_append] at hx_q
            simp only [p, detour, SimpleGraph.Walk.support_append, SimpleGraph.Walk.cons_append,
              SimpleGraph.Walk.nil_append, SimpleGraph.Walk.support_cons, List.tail_cons,
              List.mem_append, List.mem_cons]
            rcases hx_q with hx₁ | hx₂
            · exact Or.inl hx₁
            · exact Or.inr (Or.inr (List.mem_of_mem_tail hx₂))
        · -- `p.darts.Nodup`.
          have hdarts_split : q₁.darts ++ q₂.darts = q.darts := by
            rw [← SimpleGraph.Walk.darts_append, hsplit]
          have hnd_split : (q₁.darts ++ q₂.darts).Nodup := hdarts_split ▸ hq_nd
          have hno_u : ∀ d ∈ q₁.darts ++ q₂.darts, d.fst ≠ u ∧ d.snd ≠ u := by
            intro d hd
            rw [hdarts_split] at hd
            exact dart_endpoints_ne_of_mem_mapInduceWalk p' hd
          let d₁ : T.Dart := ⟨(z, u), hzu.symm⟩
          let d₂ : T.Dart := ⟨(u, z), hzu⟩
          have hd12 : d₁ ≠ d₂ := by
            intro heq
            exact hzu_ne (congrArg (fun d : T.Dart => d.fst) heq)
          have hd1_not : d₁ ∉ q₁.darts ++ q₂.darts := fun hm => (hno_u d₁ hm).2 rfl
          have hd2_not : d₂ ∉ q₁.darts ++ q₂.darts := fun hm => (hno_u d₂ hm).1 rfl
          have hdarts_p : p.darts = q₁.darts ++ (d₁ :: d₂ :: q₂.darts) := by
            simp [p, detour, d₁, d₂, SimpleGraph.Walk.darts_append, SimpleGraph.Walk.cons_append,
              SimpleGraph.Walk.nil_append]
          rw [hdarts_p]
          have hperm :
              (q₁.darts ++ (d₁ :: d₂ :: q₂.darts)).Perm (d₁ :: d₂ :: (q₁.darts ++ q₂.darts)) :=
            List.perm_append_comm.trans
              (List.Perm.cons d₁ (List.Perm.cons d₂ List.perm_append_comm))
          exact hperm.nodup_iff.mpr (by simp [hd12, hd1_not, hd2_not, hnd_split])
        · -- Leaf-target property: if `w` is a leaf and `v ≠ w`, `w` appears only at `p.length`.
          intro hvw hleafw i hi
          have hcard3 : 3 ≤ Fintype.card V := by
            have h3 : ({u, v, w} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hvw]
              · simp [huv, huw]
            exact h3 ▸ Finset.card_le_univ _
          have hnot_adj_uw : ¬ T.Adj u w :=
            not_adj_of_isLeaf_of_isLeaf hT.connected hcard3 hleafu hleafw
          have hzw : z ≠ w := fun h => hnot_adj_uw (h ▸ hzu)
          have hleafw' : IsLeaf (T.induce {x : V | x ≠ u}) w' := by
            obtain ⟨yw, hyw, hyw_uniq⟩ := hleafw
            have hyw_ne : yw ≠ u := fun h => hnot_adj_uw (h ▸ hyw.symm)
            refine ⟨⟨yw, hyw_ne⟩, hyw, fun y hy => ?_⟩
            ext
            exact hyw_uniq y.val hy
          have hvw' : v' ≠ w' := fun h => hvw (congrArg Subtype.val h)
          have hq_ne_w : ∀ j < q.length, q.getVert j ≠ w := by
            intro j hj
            have hl : q.length = p'.length := mapInduceWalk_length p'
            have hv : q.getVert j = (p'.getVert j).val := mapInduceWalk_getVert p' j
            rw [hl] at hj
            rw [hv]
            intro hEq
            exact hleaf_w' hvw' hleafw' j hj (Subtype.ext hEq)
          have hq1_lt : q₁.length < q.length := by
            have hq2_ne : q₂.length ≠ 0 := by
              intro h0
              exact hzw (SimpleGraph.Walk.eq_of_length_eq_zero h0)
            omega
          simp only [p, detour, SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append] at hi ⊢
          rw [SimpleGraph.Walk.getVert_append]
          split_ifs with hlt1
          · have h1 : q₁.getVert i = q.getVert i := by
              have := SimpleGraph.Walk.getVert_append q₁ q₂ i
              rw [hsplit, ite_eq_left_iff.mpr (fun h => absurd hlt1 h)] at this
              exact this.symm
            rw [h1]
            exact hq_ne_w i (lt_trans hlt1 hq1_lt)
          · have hrem : i - q₁.length < 2 + q₂.length := by
              simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons] at hi
              omega
            rcases eq_or_lt_of_le (Nat.zero_le (i - q₁.length)) with h0 | hpos1
            · rw [← h0, SimpleGraph.Walk.getVert_zero]
              exact hzw
            · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos1) with h1 | hgt1
              · rw [← h1]
                simp [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero, huw]
              · have hge2 : 2 ≤ i - q₁.length := hgt1
                obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hge2
                rw [hr]
                simp only [SimpleGraph.Walk.getVert_cons_succ]
                have h2 : q₂.getVert r = q.getVert (q₁.length + r) := by
                  have := SimpleGraph.Walk.getVert_append q₁ q₂ (q₁.length + r)
                  rw [hsplit, ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
                    Nat.add_sub_cancel_left] at this
                  exact this.symm
                rw [h2]
                exact hq_ne_w (q₁.length + r) (by omega)
      · -- Case 2: every leaf of `T` belongs to `{v, w}`.
        -- Since `l₁ ≠ l₂` are two distinct leaves, `v ≠ w` and `w` is a leaf of `T`.
        push Not at hexLeaf
        have hvw : v ≠ w := by
          intro hEq
          subst hEq
          have h1 : l₁ = v := by
            by_contra h
            exact h (hexLeaf l₁ hleaf₁ h)
          have h2 : l₂ = v := by
            by_contra h
            exact h (hexLeaf l₂ hleaf₂ h)
          exact hlne (h1.trans h2.symm)
        have hleafw : IsLeaf T w := by
          by_cases h1 : l₁ = w
          · exact h1 ▸ hleaf₁
          · have h1v : l₁ = v := by
              by_contra hv
              exact h1 (hexLeaf l₁ hleaf₁ hv)
            have h2v : l₂ ≠ v := h1v ▸ hlne.symm
            have h2w : l₂ = w := hexLeaf l₂ hleaf₂ h2v
            exact h2w ▸ hleaf₂
        have ⟨z, hzw, hz_uniq⟩ := hleafw
        have hzw_ne : z ≠ w := hzw.ne.symm
        have hcard' : Fintype.card {x : V | x ≠ w} = k + 1 := by
          change Fintype.card {x : V // ¬ x = w} = k + 1
          rw [Fintype.card_subtype_compl, show Fintype.card {x : V // x = w} = 1 from
            Fintype.card_unique]
          omega
        obtain ⟨hT', hdist'⟩ := isTree_induce_ne_of_isLeaf hT hleafw ⟨v, hvw⟩
        let v' : {x : V | x ≠ w} := ⟨v, hvw⟩
        let z' : {x : V | x ≠ w} := ⟨z, hzw_ne⟩
        obtain ⟨p', hsupp', hnd', hlen', _⟩ := ih _ hcard' hT' v' z'
        let q : T.Walk v z := mapInduceWalk p'
        let p : T.Walk v w := q.concat hzw.symm
        have hdist_vw : T.dist v w = T.dist v z + 1 :=
          dist_leaf_eq_add_one hT.connected hvw hz_uniq hzw
        have hq_len : q.length = 2 * k - T.dist v z := by
          have hl : q.length = p'.length := mapInduceWalk_length p'
          rw [hl, hlen', hdist' v' z']
          simp [v', z']
        have hdist_le : T.dist v z ≤ 2 * k := by
          have : T.dist v z ≤ q.length := T.dist_le q
          omega
        have hp_len : p.length = 2 * (k + 1) - T.dist v w := by
          simp only [p, SimpleGraph.Walk.length_concat, hq_len, hdist_vw]
          omega
        refine ⟨p, ?_, ?_, hp_len, ?_⟩
        · -- Support covers every `x : V`.
          intro x
          by_cases hxw : x = w
          · subst hxw
            exact p.end_mem_support
          · have hx_q : x ∈ q.support := by
              have hs : q.support = p'.support.map Subtype.val := mapInduceWalk_support p'
              rw [hs, List.mem_map]
              exact ⟨⟨x, hxw⟩, hsupp' ⟨x, hxw⟩, rfl⟩
            simp only [p, SimpleGraph.Walk.support_concat, List.mem_append]
            exact Or.inl hx_q
        · -- `p.darts.Nodup`.
          have hq_nd : q.darts.Nodup := nodup_darts_mapInduceWalk hnd'
          rw [show p.darts = q.darts ++ [⟨(z, w), hzw.symm⟩] by
            simp [p, SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.darts_append]]
          rw [List.nodup_append]
          refine ⟨hq_nd, List.nodup_singleton _, fun d hd d' hd' heq => ?_⟩
          rw [List.mem_singleton] at hd'
          subst hd'
          have hne_w := (dart_endpoints_ne_of_mem_mapInduceWalk p' hd).2
          exact hne_w (congrArg (fun x : T.Dart => x.snd) heq)
        · -- `w` appears only at `p.length`.
          intro _ _ i hi
          simp only [p, SimpleGraph.Walk.length_concat] at hi
          simp only [p, SimpleGraph.Walk.concat_eq_append]
          rw [SimpleGraph.Walk.getVert_append]
          split_ifs with hlt
          · rw [show q.getVert i = (p'.getVert i).val from mapInduceWalk_getVert p' i]
            exact (p'.getVert i).2
          · have heq : i - q.length = 0 := by omega
            rw [heq, SimpleGraph.Walk.getVert_zero]
            exact hzw_ne

/-- **Master Tree Exploration Walk Theorem**: Given a finite tree `T` with `n` vertices and any
pair of vertices `v, w : V`, there exists a walk `p : T.Walk v w` visiting all vertices of `V`
with `p.darts.Nodup` (so every undirected edge is traversed at most twice), exact length
`2 * (n - 1) - T.dist v w`, and visiting `w` only at the final step whenever `v ≠ w` and `w` is a
leaf of `T`. -/
theorem exists_tree_exploring_walk_to [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (v w : V) :
    ∃ p : T.Walk v w,
      (∀ x : V, x ∈ p.support) ∧
      p.darts.Nodup ∧
      p.length = 2 * (Fintype.card V - 1) - T.dist v w ∧
      (v ≠ w → IsLeaf T w → ∀ i < p.length, p.getVert i ≠ w) :=
  exists_tree_exploring_walk_to_aux (Fintype.card V) T rfl hT v w

/-- **Lemma `lem:explorling_trees` (Folklore)**: Given a finite tree `T` with `n` vertices, there
exists a walk exploring `T` starting at any vertex `v : V` of length at most `2 * n - 3` whose
darts are pairwise distinct (hence every edge of `T` is used at most twice). -/
theorem exists_tree_exploring_walk [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (v : V) :
    ∃ (w : V) (p : T.Walk v w),
      (∀ x : V, x ∈ p.support) ∧
      p.darts.Nodup ∧
      p.length ≤ 2 * Fintype.card V - 3 := by
  by_cases h1 : Fintype.card V ≤ 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1
    refine ⟨v, .nil, fun x => ?_, by simp, by simp⟩
    rw [Subsingleton.elim x v]
    simp
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hvw⟩ := exists_ne v
    obtain ⟨p, hsupp, hnd, hlen, _⟩ := exists_tree_exploring_walk_to hT v w
    have hdist_pos : 1 ≤ T.dist v w := by
      have hne0 : T.dist v w ≠ 0 := by
        intro h0
        have hrc := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable).mp h0
        rcases hrc with rfl | hnr
        · exact hvw rfl
        · exact hnr (hT.connected v w)
      omega
    exact ⟨w, p, hsupp, hnd, by omega⟩

/-! ### Edge-Weight and Directed-Weight Sums Along Dart-Nodup Walks -/

private theorem walk_edges_eq_darts_map_edge {G : SimpleGraph V} {v w : V} (p : G.Walk v w) :
    p.edges = p.darts.map SimpleGraph.Dart.edge := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.darts_cons, List.map_cons, ih]
    rfl

/-- For any finite graph `G` and undirected edge weight `f : Sym2 V → ℕ`, the sum of `f d.edge`
over all darts `d : G.Dart` equals `2 * G.edgeWeightSum f`. -/
theorem sum_dart_edge_weight_eq_two_mul [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Sym2 V → ℕ) :
    (∑ d : G.Dart, f d.edge) = 2 * G.edgeWeightSum f := by
  classical
  rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  have hmaps : ∀ d ∈ (Finset.univ : Finset G.Dart), d.edge ∈ G.edgeFinset := by
    intro d _
    rw [SimpleGraph.mem_edgeFinset]
    exact d.edge_mem
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun d : G.Dart => f d.edge)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := (SimpleGraph.mem_edgeSet G).mp he
    let d₁ : G.Dart := ⟨(a, b), hab⟩
    let d₂ : G.Dart := ⟨(b, a), hab.symm⟩
    have hd12 : d₁ ≠ d₂ := fun h => hab.ne (congrArg (fun d : G.Dart => d.fst) h)
    have hfib : (Finset.univ.filter (fun d : G.Dart => d.edge = s(a, b))) = {d₁, d₂} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hde
        have hpair := Sym2.eq_iff.mp hde
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; ext <;> assumption
        · right; ext <;> assumption
      · rintro (rfl | rfl)
        · rfl
        · exact Sym2.eq_swap
    rw [hfib, Finset.sum_pair hd12]
    have h1 : d₁.edge = s(a, b) := rfl
    have h2 : d₂.edge = s(a, b) := Sym2.eq_swap
    rw [h1, h2]
    omega

/-- Any walk `p` with `p.darts.Nodup` has total edge weight at most `2 * G.edgeWeightSum f`. -/
theorem walk_edges_weight_sum_le_two_mul [Finite V] {G : SimpleGraph V} {v w : V}
    {p : G.Walk v w} (hnd : p.darts.Nodup) (f : Sym2 V → ℕ) :
    (p.edges.map f).sum ≤ 2 * G.edgeWeightSum f := by
  classical
  have := Fintype.ofFinite V
  rw [walk_edges_eq_darts_map_edge, List.map_map]
  have hsum : (p.darts.map (f ∘ SimpleGraph.Dart.edge)).sum =
      ∑ d ∈ p.darts.toFinset, f d.edge := by
    rw [← List.sum_toFinset _ hnd]
    rfl
  rw [hsum, ← sum_dart_edge_weight_eq_two_mul G f]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-- Any walk `p` with `p.darts.Nodup` has directed destination-weight sum at most
`∑ x : V, G.degree x * g x`. -/
theorem walk_darts_snd_weight_sum_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v w : V} {p : G.Walk v w} (hnd : p.darts.Nodup) (g : V → ℕ) :
    (p.darts.map (fun d => g d.snd)).sum ≤ ∑ x : V, G.degree x * g x := by
  classical
  have hsum : (p.darts.map (fun d => g d.snd)).sum = ∑ d ∈ p.darts.toFinset, g d.snd := by
    rw [← List.sum_toFinset _ hnd]
  rw [hsum]
  calc ∑ d ∈ p.darts.toFinset, g d.snd
      ≤ ∑ d : G.Dart, g d.snd := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = ∑ x : V, ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.snd = x), g d.snd := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := fun d : G.Dart => d.snd) (fun _ _ => Finset.mem_univ _)]
    _ = ∑ x : V, G.degree x * g x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hconst : ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.snd = x), g d.snd =
            (Finset.univ.filter (fun d : G.Dart => d.snd = x)).card * g x := by
          rw [Finset.sum_congr rfl (fun d hd => by
            rw [(Finset.mem_filter.mp hd).2]), Finset.sum_const, smul_eq_mul]
        rw [hconst]
        congr 1
        rw [← G.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun d _ => d.fst) ?_ ?_ ?_
        · intro d hd
          rw [SimpleGraph.mem_neighborFinset]
          have hdx := (Finset.mem_filter.mp hd).2
          exact hdx ▸ d.adj.symm
        · intro d₁ hd₁ d₂ hd₂ hfst
          ext
          · exact hfst
          · exact (Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          exact ⟨⟨(y, x), hy.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

/-! ### Metric Invariants for Tree Walks and Bridge-or-Spanning-Tree Dichotomy -/

/-- Along any walk `p : G.Walk v w`, every index `i ≤ p.length` satisfies
`i + G.dist (p.getVert i) w ≤ p.length`. -/
theorem walk_index_add_dist_target_le {G : SimpleGraph V} :
    ∀ {v w : V} (p : G.Walk v w) {i : ℕ}, i ≤ p.length →
      i + G.dist (p.getVert i) w ≤ p.length
  | _, _, .nil, i, hi => by
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simp
  | _, _, .cons h q, 0, _ => by
    simp only [Nat.zero_add, SimpleGraph.Walk.getVert_zero]
    exact G.dist_le (.cons h q)
  | _, _, .cons _ q, i + 1, hi => by
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.getVert_cons_succ] at hi ⊢
    have ih := walk_index_add_dist_target_le q (Nat.le_of_succ_le_succ hi)
    omega

/-- **Leaf-Target Distance Invariant**: On a finite tree `T` with `n` vertices, if `w ≠ v` is a leaf
of `T` and `p : T.Walk v w` has length `2 * (n - 1) - T.dist v w` and never visits `w` before
step `p.length`, then for every `i < p.length`, `i + T.dist v (p.getVert i) ≤ 2 * n - 4`. -/
theorem tree_dist_leaf_bound [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {v w : V}
    (hvw : v ≠ w) (hleaf : IsLeaf T w) {p : T.Walk v w}
    (hlen : p.length = 2 * (Fintype.card V - 1) - T.dist v w)
    (hno_early : ∀ i < p.length, p.getVert i ≠ w) {i : ℕ} (hi : i < p.length) :
    i + T.dist v (p.getVert i) ≤ 2 * Fintype.card V - 4 := by
  obtain ⟨z, hzw, hz_uniq⟩ := hleaf
  have hne_w : p.getVert i ≠ w := hno_early i hi
  have hdv : T.dist v w = T.dist v z + 1 := dist_leaf_eq_add_one hT.connected hvw hz_uniq hzw
  have hdx : T.dist (p.getVert i) w = T.dist (p.getVert i) z + 1 :=
    dist_leaf_eq_add_one hT.connected hne_w hz_uniq hzw
  have htri : T.dist v (p.getVert i) ≤ T.dist v z + T.dist z (p.getVert i) :=
    dist_triangle_of_connected hT.connected v z (p.getVert i)
  have hsymm : T.dist z (p.getVert i) = T.dist (p.getVert i) z := SimpleGraph.dist_comm
  have hsuf : i + T.dist (p.getVert i) w ≤ p.length := walk_index_add_dist_target_le p (le_of_lt hi)
  have hcard2 : 2 ≤ Fintype.card V := by
    have : Nontrivial V := ⟨⟨v, w, hvw⟩⟩
    exact Fintype.one_lt_card
  omega

/-- **Bridge-or-Spanning-Tree Dichotomy**: Given a finite connected graph `G` and distinct vertices
`v ≠ w`, either there exists a spanning tree `T` of `G` with `2 ≤ T.dist v w`, or `s(v, w)` is an
edge and a bridge of `G`. -/
theorem exists_spanningTree_dist_ge_two_or_bridge [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {v w : V} (hvw : v ≠ w) :
    (∃ T : SimpleGraph V, G.IsSpanningTree T ∧ 2 ≤ T.dist v w) ∨
      (G.Adj v w ∧ G.IsBridge s(v, w)) := by
  by_cases hadj : G.Adj v w
  · by_cases hbr : G.IsBridge s(v, w)
    · exact Or.inr ⟨hadj, hbr⟩
    · left
      have hreach : (G.deleteEdges {s(v, w)}).Reachable v w := by
        rwa [SimpleGraph.isBridge_iff, not_not] at hbr
      have : Nonempty V := ⟨v⟩
      have hconn' : (G.deleteEdges {s(v, w)}).Connected := by
        refine ⟨fun a b => ?_⟩
        obtain ⟨p⟩ := hconn a b
        have hstep : ∀ {x y : V}, G.Adj x y → (G.deleteEdges {s(v, w)}).Reachable x y := by
          intro x y hxy
          by_cases he : s(x, y) = s(v, w)
          · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hreach
            · exact hreach.symm
          · exact SimpleGraph.Adj.reachable ⟨hxy, by simp [he]⟩
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons h _ ih => exact (hstep h).trans ih
      obtain ⟨T, hT_mst⟩ := SimpleGraph.exists_isMST hconn' (fun _ => (0 : ℕ))
      have hT_le_del : T ≤ G.deleteEdges {s(v, w)} := hT_mst.1.1
      have hT_le_G : T ≤ G := le_trans hT_le_del (SimpleGraph.deleteEdges_le _)
      have hT_tree : T.IsTree := hT_mst.1.2
      have hnot_adj : ¬ T.Adj v w := fun h => (hT_le_del h).2 ⟨Set.mem_singleton _, hvw⟩
      have hdist_ne0 : T.dist v w ≠ 0 := by
        intro h0
        rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with rfl | hnr
        · exact hvw rfl
        · exact hnr (hT_tree.connected v w)
      have hdist_ne1 : T.dist v w ≠ 1 := by
        intro h1
        exact hnot_adj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
      exact ⟨T, ⟨hT_le_G, hT_tree⟩, by omega⟩
  · left
    obtain ⟨T, hT_mst⟩ := SimpleGraph.exists_isMST hconn (fun _ => (0 : ℕ))
    have hnot_adj : ¬ T.Adj v w := fun h => hadj (hT_mst.1.1 h)
    have hdist_ne0 : T.dist v w ≠ 0 := by
      intro h0
      rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with rfl | hnr
      · exact hvw rfl
      · exact hnr (hT_mst.1.2.connected v w)
    have hdist_ne1 : T.dist v w ≠ 1 := by
      intro h1
      exact hnot_adj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
    exact ⟨T, hT_mst.1, by omega⟩

end TreeHelpers

end Papers.arxiv_2505_14046
