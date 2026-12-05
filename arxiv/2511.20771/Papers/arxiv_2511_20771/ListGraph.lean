module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bruchhold, Mathias Weller,
   "Exploiting Low Scanwidth to Resolve Soft Polytomies", arXiv:2511.20771,
   https://arxiv.org/abs/2511.20771, DOI: https://doi.org/10.1007/978-3-032-17801-5_25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Papers.arxiv_2511_20771.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Papers.arxiv_2511_20771.DAGBasics

/-!
# Polynomial-Time List Primitives on Encoded Directed Graphs

This module bridges `Cslib.Complexity.Graph` (encoded by `Cslib.Complexity.encGraph`) and
`FinDigraph ℕ`, providing executable list-based predicates and graph parameters together with
multi-tape Turing-machine `ComputableInPolyTime` certificates:

* `IsValidDigraph`, `graphToFinDigraph`: well-formed loopless directed graph interpretation.
* `distinctArcs`, `outNeighborsList`, `inNeighborsList`, `outArcsList`, `inArcsList`, `leavesList`.
* `reachList`, `reachesBool`, `undirReachList`, `isWeaklyConnInduceBool`: reachability and weak
  connectivity via `Nat.iterate` over vertex-list sublists.
* `isDAGBool`, `isRootedBool`, `rootList`, `isOutTreeBool`, `isNetworkBool`, `isBinaryBool`,
  `isTreeBool`, `isTreeExtensionBool`, `isCanonicalTreeExtensionBool`.
* `gwList`, `scanwidthList`, `maxOutDegList`, `freshVert`: polynomial-time scanwidth, maximum
  out-degree, and fresh vertex allocation.
-/

public section

namespace Papers.arxiv_2511_20771

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime FinDigraph

/-! ### Interpretation of `Cslib.Complexity.Graph` as `FinDigraph ℕ` -/

/-- A `Cslib.Complexity.Graph` is a valid loopless directed graph encoding when every edge pair has
both endpoints among its declared vertices and no self-loops. -/
@[expose] def IsValidDigraph (G : Graph) : Prop :=
  ∀ e ∈ G.edges, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2

/-- Executable validity test for `IsValidDigraph`. -/
@[expose] def isValidDigraphBool (G : Graph) : Bool :=
  G.edges.all fun e => G.vertices.contains e.1 && G.vertices.contains e.2 && !(e.1 == e.2)

theorem isValidDigraphBool_eq_true_iff (G : Graph) :
    isValidDigraphBool G = true ↔ IsValidDigraph G := by
  simp only [isValidDigraphBool, IsValidDigraph, List.all_eq_true, Bool.and_eq_true,
    List.contains_iff_mem, Bool.not_eq_true', beq_eq_false_iff_ne, and_assoc]

/-- Interpret any `Cslib.Complexity.Graph` as a `FinDigraph ℕ` by keeping all declared vertices
and all loopless edges whose endpoints are declared vertices. -/
@[expose] def graphToFinDigraph (G : Graph) : FinDigraph ℕ where
  verts := G.vertices.toFinset
  arcs := (G.edges.filter fun e =>
    G.vertices.contains e.1 && G.vertices.contains e.2 && !(e.1 == e.2)).toFinset
  fst_mem_verts h := by
    simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem] at h ⊢
    exact h.2.1.1
  snd_mem_verts h := by
    simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem] at h ⊢
    exact h.2.1.2
  loopless h := by
    simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne] at h
    exact h.2.2

theorem mem_graphToFinDigraph_verts {G : Graph} {v : ℕ} :
    v ∈ (graphToFinDigraph G).verts ↔ v ∈ G.vertices := by
  simp [graphToFinDigraph]

/-- Vertex set of `graphToFinDigraph G`. -/
theorem graphToFinDigraph_verts (G : Graph) :
    (graphToFinDigraph G).verts = G.vertices.toFinset :=
  rfl

theorem mem_graphToFinDigraph_arcs {G : Graph} {e : ℕ × ℕ} :
    e ∈ (graphToFinDigraph G).arcs ↔
      e ∈ G.edges ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 := by
  simp only [graphToFinDigraph, List.mem_toFinset, List.mem_filter, Bool.and_eq_true,
    List.contains_iff_mem, Bool.not_eq_true', beq_eq_false_iff_ne, and_assoc]

theorem mem_graphToFinDigraph_arcs_of_valid {G : Graph} (hG : IsValidDigraph G) {e : ℕ × ℕ} :
    e ∈ (graphToFinDigraph G).arcs ↔ e ∈ G.edges := by
  rw [mem_graphToFinDigraph_arcs]
  exact ⟨fun h => h.1, fun h => ⟨h, hG e h⟩⟩

/-! ### Polynomial-time helpers for `allWithInput` and list maxima -/

/-- Test whether every list element satisfies an input-dependent Boolean predicate. -/
theorem poly_allWithInput {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {test : γ → α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime (fun p : γ × α => test p.1 p.2)
      (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).all (test x)) encIn encBool :=
  allWith htest id' hlist

/-- Maximum of a list of unary natural numbers (`foldl max 0`). -/
@[expose] def listMax (l : List ℕ) : ℕ :=
  l.foldl max 0

theorem listMax_eq_finset_sup (l : List ℕ) :
    listMax l = l.toFinset.sup id := by
  suffices h : ∀ (l : List ℕ) (acc : ℕ), l.foldl max acc = max acc (l.toFinset.sup id) by
    simpa [listMax] using h l 0
  intro l
  induction l with
  | nil => intro acc; simp
  | cons a l ih =>
    intro acc
    simp only [List.foldl_cons, ih, List.toFinset_cons, Finset.sup_insert, id_eq]
    exact Nat.max_assoc acc a _

theorem le_listMax_of_mem {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ listMax l := by
  rw [listMax_eq_finset_sup]
  exact Finset.le_sup (f := id) (List.mem_toFinset.mpr ha)

theorem listMax_le_iff {l : List ℕ} {k : ℕ} :
    listMax l ≤ k ↔ ∀ a ∈ l, a ≤ k := by
  rw [listMax_eq_finset_sup, Finset.sup_le_iff]
  simp

private theorem unary_max_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2) (encPair encUnary encUnary) encUnary := by
  have heq : (fun p : ℕ × ℕ => max p.1 p.2) = fun p => if p.1 ≤ p.2 then p.2 else p.1 := by
    funext ⟨a, b⟩; exact max_def a b
  rw [heq]; fun_prop

@[fun_prop]
theorem computableInPolyTime_listMax :
    ComputableInPolyTime listMax (encList encUnary) encUnary := by
  unfold listMax
  refine foldl' (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    id' (const 0) unary_max_poly (B := fun l => (encList encUnary l).length) .self ?_
  intro l i _
  simp only [encUnary_apply, List.length_replicate]
  have h1 : ∀ a ∈ l.take i, a ≤ (encList encUnary l).length := fun a ha => by
    have hm := List.mem_of_mem_take ha
    have := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary) l a hm
    simpa only [encUnary_apply, List.length_replicate] using this
  exact listMax_le_iff.mpr h1

theorem computableInPolyTime_isValidDigraphBool :
    ComputableInPolyTime isValidDigraphBool encGraph encBool := by
  unfold isValidDigraphBool
  have hE : ComputableInPolyTime Graph.edges encGraph (encList (encPair encNat encNat)) :=
    encGraph_edges_polyTime id'
  have hV : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.1.vertices)
      (encPair encGraph (encPair encNat encNat)) (encList encNat) :=
    encGraph_vertices_polyTime (fst _ _)
  have he1 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.2.1)
      (encPair encGraph (encPair encNat encNat)) encNat := (snd _ _).fst'
  have he2 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.2.2)
      (encPair encGraph (encPair encNat encNat)) encNat := (snd _ _).snd'
  exact poly_allWithInput hE
    (bool_and' (bool_and' (contains hV he1) (contains hV he2)) (bool_not.comp (beq he1 he2)))

/-! ### Distinct arcs, neighbors, leaves, and fresh vertices -/

/-- Duplicate-free list of valid loopless arcs of `G`. -/
@[expose] def distinctArcs (G : Graph) : List (ℕ × ℕ) :=
  (G.edges.filter fun e =>
    G.vertices.contains e.1 && G.vertices.contains e.2 && !(e.1 == e.2)).eraseDupsBy
      fun a b => decide (a = b)

theorem mem_distinctArcs {G : Graph} {e : ℕ × ℕ} :
    e ∈ distinctArcs G ↔ e ∈ (graphToFinDigraph G).arcs := by
  rw [distinctArcs, List.mem_eraseDupsBy_eq, List.mem_filter, mem_graphToFinDigraph_arcs]
  simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', beq_eq_false_iff_ne,
    and_assoc]

theorem nodup_distinctArcs (G : Graph) : (distinctArcs G).Nodup :=
  List.nodup_eraseDupsBy_eq _

theorem distinctArcs_toFinset (G : Graph) :
    (distinctArcs G).toFinset = (graphToFinDigraph G).arcs := by
  ext e; rw [List.mem_toFinset, mem_distinctArcs]

theorem computableInPolyTime_distinctArcs :
    ComputableInPolyTime distinctArcs encGraph (encList (encPair encNat encNat)) := by
  unfold distinctArcs
  have hE : ComputableInPolyTime Graph.edges encGraph (encList (encPair encNat encNat)) :=
    encGraph_edges_polyTime id'
  have hV : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.1.vertices)
      (encPair encGraph (encPair encNat encNat)) (encList encNat) :=
    encGraph_vertices_polyTime (fst _ _)
  have he1 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.2.1)
      (encPair encGraph (encPair encNat encNat)) encNat := (snd _ _).fst'
  have he2 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.2.2)
      (encPair encGraph (encPair encNat encNat)) encNat := (snd _ _).snd'
  exact eraseDupsByWithInput
    (filterWithInput hE
      (bool_and' (bool_and' (contains hV he1) (contains hV he2)) (bool_not.comp (beq he1 he2))))
    (decide_eq' (fst _ _).snd' (snd _ _))

/-- Duplicate-free list of outgoing arcs from `v` in `G`. -/
@[expose] def outArcsList (G : Graph) (v : ℕ) : List (ℕ × ℕ) :=
  (distinctArcs G).filter fun e => e.1 == v

/-- Outgoing arcs of `v` as a filter of `distinctArcs G`. -/
theorem outArcsList_eq_filter (G : Graph) (v : ℕ) :
    outArcsList G v = (distinctArcs G).filter fun e => e.1 == v :=
  rfl

/-- Duplicate-free list of incoming arcs to `v` in `G`. -/
@[expose] def inArcsList (G : Graph) (v : ℕ) : List (ℕ × ℕ) :=
  (distinctArcs G).filter fun e => e.2 == v

/-- Duplicate-free list of out-neighbors of `v` in `G`. -/
@[expose] def outNeighborsList (G : Graph) (v : ℕ) : List ℕ :=
  (outArcsList G v).map Prod.snd

/-- Out-neighbors of `v` as the targets of `outArcsList G v`. -/
theorem outNeighborsList_eq_map (G : Graph) (v : ℕ) :
    outNeighborsList G v = (outArcsList G v).map Prod.snd :=
  rfl

/-- Duplicate-free list of in-neighbors of `v` in `G`. -/
@[expose] def inNeighborsList (G : Graph) (v : ℕ) : List ℕ :=
  (inArcsList G v).map Prod.fst

theorem mem_outArcsList {G : Graph} {v : ℕ} {e : ℕ × ℕ} :
    e ∈ outArcsList G v ↔ e ∈ (graphToFinDigraph G).outArcs v := by
  simp only [outArcsList, List.mem_filter, mem_distinctArcs, beq_iff_eq, mem_outArcs]

theorem mem_inArcsList {G : Graph} {v : ℕ} {e : ℕ × ℕ} :
    e ∈ inArcsList G v ↔ e ∈ (graphToFinDigraph G).inArcs v := by
  simp only [inArcsList, List.mem_filter, mem_distinctArcs, beq_iff_eq, mem_inArcs]

theorem nodup_outNeighborsList (G : Graph) (v : ℕ) : (outNeighborsList G v).Nodup := by
  refine List.Nodup.map_on ?_ ((nodup_distinctArcs G).filter _)
  intro a ha b hb h2
  rw [outArcsList, List.mem_filter] at ha hb
  exact Prod.ext ((beq_iff_eq.mp ha.2).trans (beq_iff_eq.mp hb.2).symm) h2

theorem nodup_inNeighborsList (G : Graph) (v : ℕ) : (inNeighborsList G v).Nodup := by
  refine List.Nodup.map_on ?_ ((nodup_distinctArcs G).filter _)
  intro a ha b hb h1
  rw [inArcsList, List.mem_filter] at ha hb
  exact Prod.ext h1 ((beq_iff_eq.mp ha.2).trans (beq_iff_eq.mp hb.2).symm)

theorem mem_outNeighborsList {G : Graph} {v w : ℕ} :
    w ∈ outNeighborsList G v ↔ w ∈ (graphToFinDigraph G).outNeighbors v := by
  simp only [outNeighborsList, List.mem_map, mem_outArcsList, mem_outArcs, mem_outNeighbors]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, rfl⟩, rfl⟩; exact hab
  · intro h; exact ⟨(v, w), ⟨h, rfl⟩, rfl⟩

theorem mem_inNeighborsList {G : Graph} {v u : ℕ} :
    u ∈ inNeighborsList G v ↔ u ∈ (graphToFinDigraph G).inNeighbors v := by
  simp only [inNeighborsList, List.mem_map, mem_inArcsList, mem_inArcs, mem_inNeighbors]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, rfl⟩, rfl⟩; exact hab
  · intro h; exact ⟨(u, v), ⟨h, rfl⟩, rfl⟩

theorem length_outNeighborsList (G : Graph) (v : ℕ) :
    (outNeighborsList G v).length = (graphToFinDigraph G).outDeg v := by
  rw [← List.toFinset_card_of_nodup (nodup_outNeighborsList G v), outDeg]
  congr 1; ext w; rw [List.mem_toFinset, mem_outNeighborsList]

theorem length_inNeighborsList (G : Graph) (v : ℕ) :
    (inNeighborsList G v).length = (graphToFinDigraph G).inDeg v := by
  rw [← List.toFinset_card_of_nodup (nodup_inNeighborsList G v), inDeg]
  congr 1; ext u; rw [List.mem_toFinset, mem_inNeighborsList]

theorem computableInPolyTime_outArcsList :
    ComputableInPolyTime (fun p : Graph × ℕ => outArcsList p.1 p.2)
      (encPair encGraph encNat) (encList (encPair encNat encNat)) := by
  unfold outArcsList
  exact filterWithInput (computableInPolyTime_distinctArcs.comp (fst _ _))
    (beq (snd _ _).fst' (fst _ _).snd')

theorem computableInPolyTime_outArcsList_comp {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Graph} {v : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encGraph) (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => outArcsList (g x) (v x)) encIn
      (encList (encPair encNat encNat)) :=
  computableInPolyTime_outArcsList.comp (hg.prod hv)

theorem computableInPolyTime_inArcsList :
    ComputableInPolyTime (fun p : Graph × ℕ => inArcsList p.1 p.2)
      (encPair encGraph encNat) (encList (encPair encNat encNat)) := by
  unfold inArcsList
  exact filterWithInput (computableInPolyTime_distinctArcs.comp (fst _ _))
    (beq (snd _ _).snd' (fst _ _).snd')

theorem computableInPolyTime_inArcsList_comp {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Graph} {v : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encGraph) (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => inArcsList (g x) (v x)) encIn
      (encList (encPair encNat encNat)) :=
  computableInPolyTime_inArcsList.comp (hg.prod hv)

theorem computableInPolyTime_outNeighborsList :
    ComputableInPolyTime (fun p : Graph × ℕ => outNeighborsList p.1 p.2)
      (encPair encGraph encNat) (encList encNat) := by
  unfold outNeighborsList
  exact mapWith (snd _ _).snd' id' computableInPolyTime_outArcsList

theorem computableInPolyTime_outNeighborsList_comp {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Graph} {v : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encGraph) (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => outNeighborsList (g x) (v x)) encIn (encList encNat) :=
  computableInPolyTime_outNeighborsList.comp (hg.prod hv)

theorem computableInPolyTime_inNeighborsList :
    ComputableInPolyTime (fun p : Graph × ℕ => inNeighborsList p.1 p.2)
      (encPair encGraph encNat) (encList encNat) := by
  unfold inNeighborsList
  exact mapWith (snd _ _).fst' id' computableInPolyTime_inArcsList

theorem computableInPolyTime_inNeighborsList_comp {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Graph} {v : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encGraph) (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => inNeighborsList (g x) (v x)) encIn (encList encNat) :=
  computableInPolyTime_inNeighborsList.comp (hg.prod hv)

/-- Duplicate-free list of leaves of `G`. -/
@[expose] def leavesList (G : Graph) : List ℕ :=
  G.distinctVertices.filter fun v => (outNeighborsList G v).isEmpty

theorem mem_leavesList {G : Graph} {v : ℕ} :
    v ∈ leavesList G ↔ v ∈ (graphToFinDigraph G).leaves := by
  rw [leavesList, List.mem_filter, Graph.mem_distinctVertices, mem_leaves,
    mem_graphToFinDigraph_verts, List.isEmpty_iff, ← List.length_eq_zero_iff,
    length_outNeighborsList]

theorem computableInPolyTime_leavesList :
    ComputableInPolyTime leavesList encGraph (encList encNat) := by
  unfold leavesList
  exact filterWithInput Graph.computableInPolyTime_distinctVertices
    ((listIsEmpty (encA := encNat)).comp computableInPolyTime_outNeighborsList)

/-- A fresh natural-number vertex identifier strictly greater than every declared vertex of `G`. -/
@[expose] def freshVert (G : Graph) : ℕ :=
  G.vertices.sum + 1

/-- `freshVert G` equals `G.vertices.sum + 1`. -/
theorem freshVert_eq_sum_succ (G : Graph) : freshVert G = G.vertices.sum + 1 :=
  rfl

theorem freshVert_notMem (G : Graph) : freshVert G ∉ G.vertices := fun h => by
  have hle := List.le_sum_of_mem h
  unfold freshVert at hle
  omega

theorem freshVert_add_notMem (G : Graph) (k : ℕ) : freshVert G + k ∉ G.vertices := fun h => by
  have hle := List.le_sum_of_mem h
  unfold freshVert at hle
  omega

@[fun_prop]
theorem computableInPolyTime_freshVert :
    ComputableInPolyTime freshVert encGraph encNat := by
  unfold freshVert; fun_prop

/-! ### Directed and Undirected Reachability -/

/-- One breadth-first relaxation step keeping a sublist of `verts`. -/
@[expose] def reachStep (verts : List ℕ) (arcs : List (ℕ × ℕ)) (cur : List ℕ) : List ℕ :=
  verts.filter fun w => cur.contains w || arcs.any fun e => cur.contains e.1 && e.2 == w

/-- Vertices reachable from `a` in `G`, computed by `|V(G)|` iterations of `reachStep`. -/
@[expose] def reachList (G : Graph) (a : ℕ) : List ℕ :=
  (reachStep G.distinctVertices (distinctArcs G))^[G.distinctVertices.length]
    (G.distinctVertices.filter fun v => v == a)

/-- Executable directed reachability test in `G`. -/
@[expose] def reachesBool (G : Graph) (a b : ℕ) : Bool :=
  (reachList G a).contains b

private theorem reachStep_sublist (vs : List ℕ) (es : List (ℕ × ℕ)) (cur : List ℕ) :
    (reachStep vs es cur).Sublist vs :=
  List.filter_sublist

private theorem reachList_iter_sublist (vs : List ℕ) (es : List (ℕ × ℕ)) (a : ℕ) :
    ∀ k, ((reachStep vs es)^[k] (vs.filter fun v => v == a)).Sublist vs
  | 0 => List.filter_sublist
  | k + 1 => by rw [Function.iterate_succ_apply']; exact reachStep_sublist vs es _

private theorem mem_reachList_iter_sound {G : Graph} {a : ℕ} :
    ∀ k {b}, b ∈ (reachStep G.distinctVertices (distinctArcs G))^[k]
        (G.distinctVertices.filter fun v => v == a) →
      (graphToFinDigraph G).Reaches a b
  | 0, b, hb => by
    simp only [Function.iterate_zero, id_eq, List.mem_filter, Graph.mem_distinctVertices,
      beq_iff_eq] at hb
    rcases hb with ⟨hbV, rfl⟩
    exact reaches_refl (mem_graphToFinDigraph_verts.mpr hbV)
  | k + 1, b, hb => by
    rw [Function.iterate_succ_apply', reachStep, List.mem_filter, Bool.or_eq_true,
      List.contains_iff_mem, List.any_eq_true] at hb
    rcases hb.2 with hcur | ⟨e, he, hstep⟩
    · exact mem_reachList_iter_sound k hcur
    · rw [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hstep
      have h1 := mem_reachList_iter_sound k hstep.1
      have harc : (e.1, b) ∈ (graphToFinDigraph G).arcs := hstep.2 ▸ mem_distinctArcs.mp he
      exact reaches_trans h1 (reaches_of_arc harc)

private theorem mem_reachList_iter_mono (vs : List ℕ) (es : List (ℕ × ℕ)) (a : ℕ) :
    ∀ {k₁ k₂ b}, k₁ ≤ k₂ →
      b ∈ (reachStep vs es)^[k₁] (vs.filter fun v => v == a) →
      b ∈ (reachStep vs es)^[k₂] (vs.filter fun v => v == a) := by
  intro k₁ k₂ b hle hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact hb
  | succ d ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply', reachStep, List.mem_filter]
    exact ⟨(reachList_iter_sublist vs es a _).subset ih,
      Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr ih))⟩

private theorem mem_reachList_iter_step {G : Graph} {a x y : ℕ} {k : ℕ}
    (hx : x ∈ (reachStep G.distinctVertices (distinctArcs G))^[k]
      (G.distinctVertices.filter fun v => v == a))
    (hxy : (x, y) ∈ (graphToFinDigraph G).arcs) :
    y ∈ (reachStep G.distinctVertices (distinctArcs G))^[k + 1]
      (G.distinctVertices.filter fun v => v == a) := by
  rw [Function.iterate_succ_apply', reachStep, List.mem_filter]
  refine ⟨Graph.mem_distinctVertices.mpr
    (mem_graphToFinDigraph_verts.mp ((graphToFinDigraph G).snd_mem_verts hxy)),
    Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
      ⟨(x, y), mem_distinctArcs.mpr hxy, ?_⟩))⟩
  rw [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq]
  exact ⟨hx, rfl⟩

private theorem reachList_iter_fixpoint {G : Graph} {a : ℕ} :
    ∀ {k}, G.distinctVertices.length ≤ k →
      ∀ x y, x ∈ (reachStep G.distinctVertices (distinctArcs G))^[k]
          (G.distinctVertices.filter fun v => v == a) →
        (x, y) ∈ (graphToFinDigraph G).arcs →
        y ∈ (reachStep G.distinctVertices (distinctArcs G))^[k]
          (G.distinctVertices.filter fun v => v == a) := by
  let f := fun j => ((reachStep G.distinctVertices (distinctArcs G))^[j]
    (G.distinctVertices.filter fun v => v == a)).toFinset
  have hsub : ∀ j, f j ⊆ G.distinctVertices.toFinset := fun j x hx =>
    List.mem_toFinset.mpr ((reachList_iter_sublist _ _ a j).subset (List.mem_toFinset.mp hx))
  have hmono : ∀ j, f j ⊆ f (j + 1) := fun j x hx =>
    List.mem_toFinset.mpr (mem_reachList_iter_mono _ _ a (Nat.le_succ j) (List.mem_toFinset.mp hx))
  have hfix : ∀ j, f j = f (j + 1) → ∀ d, f (j + d) = f j := by
    intro j heq d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Nat.add_succ]
      have hsame : ∀ s t : List ℕ, s.toFinset = t.toFinset →
          (reachStep G.distinctVertices (distinctArcs G) s).toFinset =
            (reachStep G.distinctVertices (distinctArcs G) t).toFinset := by
        intro s t hst; ext w
        simp only [reachStep, List.mem_toFinset, List.mem_filter, Bool.or_eq_true,
          List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true]
        have hmem : ∀ u, u ∈ s ↔ u ∈ t := fun u => by
          rw [← List.mem_toFinset, ← List.mem_toFinset, hst]
        simp_rw [hmem]
      have hstep : f (j + d + 1) = f (j + 1) := by
        dsimp only [f] at ih ⊢
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hsame _ _ ih
      rw [hstep, heq]
  have hex : ∃ j ≤ G.distinctVertices.length, f j = f (j + 1) := by
    by_contra hall
    push Not at hall
    have hstrict : ∀ j ≤ G.distinctVertices.length + 1, j ≤ (f j).card := by
      intro j
      induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ j ih =>
        intro hj
        have hlt : (f j).card < (f (j + 1)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hmono j, hall j (by omega)⟩)
        have := ih (by omega); omega
    have h1 := hstrict (G.distinctVertices.length + 1) le_rfl
    have h2 : (f (G.distinctVertices.length + 1)).card ≤ G.distinctVertices.length :=
      (Finset.card_le_card (hsub _)).trans (List.toFinset_card_le _)
    omega
  obtain ⟨j₀, hj₀, heq⟩ := hex
  intro k hk x y hx hxy
  have h1 : f k = f j₀ := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hj₀.trans hk); rw [hd]; exact hfix j₀ heq d
  have h2 : f (k + 1) = f j₀ := by
    have hle : j₀ ≤ k + 1 := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd]; exact hfix j₀ heq d
  have hy1 : y ∈ f (k + 1) := List.mem_toFinset.mpr (mem_reachList_iter_step hx hxy)
  rw [h2, ← h1] at hy1
  exact List.mem_toFinset.mp hy1

theorem mem_reachList {G : Graph} {a b : ℕ} :
    b ∈ reachList G a ↔ (graphToFinDigraph G).Reaches a b := by
  constructor
  · exact mem_reachList_iter_sound _
  · intro h
    have hp := h.path
    have ha : a ∈ reachList G a := by
      apply mem_reachList_iter_mono _ _ a (Nat.zero_le _)
      simp [Graph.mem_distinctVertices, mem_graphToFinDigraph_verts.mp h.src_mem]
    clear h
    induction hp with
    | refl => exact ha
    | tail _ hxy ih => exact reachList_iter_fixpoint le_rfl _ _ ih hxy

theorem reachesBool_eq_true_iff (G : Graph) (a b : ℕ) :
    reachesBool G a b = true ↔ (graphToFinDigraph G).Reaches a b := by
  rw [reachesBool, List.contains_iff_mem, mem_reachList]

private theorem computableInPolyTime_reachStep :
    ComputableInPolyTime
      (fun q : (List ℕ × List (ℕ × ℕ)) × List ℕ => reachStep q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat))) (encList encNat))
      (encList encNat) := by
  unfold reachStep
  let encQ := encPair (encPair (encList encNat) (encList (encPair encNat encNat))) (encList encNat)
  have hverts : ComputableInPolyTime (fun q : (List ℕ × List (ℕ × ℕ)) × List ℕ => q.1.1)
      encQ (encList encNat) := (fst _ _).fst'
  have harcs : ComputableInPolyTime
      (fun p : ((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => p.1.1.2)
      (encPair encQ encNat) (encList (encPair encNat encNat)) := (fst _ _).fst'.snd'
  have htest_edge : ComputableInPolyTime
      (fun r : (((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × (ℕ × ℕ) =>
        r.1.1.2.contains r.2.1 && r.2.2 == r.1.2)
      (encPair (encPair encQ encNat) (encPair encNat encNat)) encBool :=
    bool_and'
      (contains (fst _ _).fst'.snd' (snd _ _).fst')
      (beq (snd _ _).snd' (fst _ _).snd')
  have htest : ComputableInPolyTime
      (fun p : ((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ =>
        p.1.2.contains p.2 || p.1.1.2.any fun e => p.1.2.contains e.1 && e.2 == p.2)
      (encPair encQ encNat) encBool :=
    bool_or.comp ((contains (fst _ _).snd' (snd _ _)).prod (anyWithInput harcs htest_edge))
  exact filterWithInput hverts htest

theorem computableInPolyTime_reachList :
    ComputableInPolyTime (fun p : Graph × ℕ => reachList p.1 p.2)
      (encPair encGraph encNat) (encList encNat) := by
  unfold reachList
  have hV : ComputableInPolyTime (fun p : Graph × ℕ => p.1.distinctVertices)
      (encPair encGraph encNat) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp (fst _ _)
  have hpar : ComputableInPolyTime
      (fun p : Graph × ℕ => (p.1.distinctVertices, distinctArcs p.1))
      (encPair encGraph encNat)
      (encPair (encList encNat) (encList (encPair encNat encNat))) :=
    hV.prod (computableInPolyTime_distinctArcs.comp (fst _ _))
  have hcnt : ComputableInPolyTime (fun p : Graph × ℕ => p.1.distinctVertices.length)
      (encPair encGraph encNat) encUnary :=
    (length_list encNat).comp hV
  have hinit : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.distinctVertices.filter fun v => v == p.2)
      (encPair encGraph encNat) (encList encNat) :=
    filterWithInput hV (beq (snd _ _) (fst _ _).snd')
  exact iterateWith (step := fun q cur => reachStep q.1 q.2 cur)
    hpar hcnt hinit computableInPolyTime_reachStep hV.polyBounded_length
    fun p i _ => length_encList_sublist encNat (reachList_iter_sublist _ _ p.2 i)

theorem computableInPolyTime_reachList_comp {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Graph} {a : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encGraph) (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime (fun x => reachList (g x) (a x)) encIn (encList encNat) :=
  computableInPolyTime_reachList.comp (hg.prod ha)

theorem computableInPolyTime_reachesBool :
    ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => reachesBool p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encBool := by
  unfold reachesBool
  exact contains (computableInPolyTime_reachList.comp (fst _ _)) (snd _ _)

theorem computableInPolyTime_reachesBool_comp {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Graph} {a b : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encGraph)
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => reachesBool (g x) (a x) (b x)) encIn encBool :=
  computableInPolyTime_reachesBool.comp ((hg.prod ha).prod hb)

/-- One undirected BFS step inside vertex subset `sub` for arcs `arcs`. -/
@[expose] def undirReachStep (sub : List ℕ) (arcs : List (ℕ × ℕ)) (cur : List ℕ) : List ℕ :=
  sub.filter fun w => cur.contains w ||
    arcs.any fun e => sub.contains e.1 && sub.contains e.2 &&
      ((cur.contains e.1 && e.2 == w) || (cur.contains e.2 && e.1 == w))

/-- Vertices weakly connected to `a` in `(graphToFinDigraph G).induce sub.toFinset`. -/
@[expose] def undirReachList (G : Graph) (sub : List ℕ) (a : ℕ) : List ℕ :=
  let verts := G.distinctVertices.filter fun v => sub.contains v
  (undirReachStep verts (distinctArcs G))^[verts.length] (verts.filter fun v => v == a)

private theorem undirReachList_iter_sublist (vs : List ℕ) (es : List (ℕ × ℕ)) (a : ℕ) :
    ∀ k, ((undirReachStep vs es)^[k] (vs.filter fun v => v == a)).Sublist vs
  | 0 => List.filter_sublist
  | k + 1 => by rw [Function.iterate_succ_apply']; exact List.filter_sublist

theorem mem_undirReachList {G : Graph} {sub : List ℕ} {a b : ℕ} :
    b ∈ undirReachList G sub a ↔
      let D := (graphToFinDigraph G).induce sub.toFinset
      a ∈ D.verts ∧ b ∈ D.verts ∧
        Relation.ReflTransGen (fun x y => (x, y) ∈ D.arcs ∨ (y, x) ∈ D.arcs) a b := by
  dsimp only
  set verts := G.distinctVertices.filter fun v => sub.contains v
  set D := (graphToFinDigraph G).induce sub.toFinset
  have hverts : ∀ x, x ∈ verts ↔ x ∈ D.verts := fun x => by
    simp only [verts, D, induce, List.mem_filter, Graph.mem_distinctVertices, List.contains_iff_mem,
      Finset.mem_inter, mem_graphToFinDigraph_verts, List.mem_toFinset]
  have hstep_sound : ∀ k {x},
      x ∈ (undirReachStep verts (distinctArcs G))^[k] (verts.filter fun v => v == a) →
        a ∈ D.verts ∧ x ∈ D.verts ∧
          Relation.ReflTransGen (fun u w => (u, w) ∈ D.arcs ∨ (w, u) ∈ D.arcs) a x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp only [Function.iterate_zero, id_eq, List.mem_filter, beq_iff_eq] at hx
      rcases hx with ⟨hxV, rfl⟩
      exact ⟨(hverts _).mp hxV, (hverts _).mp hxV, .refl⟩
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply', undirReachStep, List.mem_filter, Bool.or_eq_true,
        List.contains_iff_mem, List.any_eq_true] at hx
      rcases hx.2 with hcur | ⟨e, he, hcond⟩
      · exact ih hcur
      · simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at hcond
        have heD : e ∈ D.arcs := by
          simp only [D, induce, Finset.mem_filter]
          exact ⟨mem_distinctArcs.mp he,
            (Finset.mem_inter.mp ((hverts _).mp hcond.1.1)).2,
            (Finset.mem_inter.mp ((hverts _).mp hcond.1.2)).2⟩
        rcases hcond.2 with ⟨h1, rfl⟩ | ⟨h2, rfl⟩
        · obtain ⟨ha, _, hp⟩ := ih h1
          exact ⟨ha, (hverts _).mp hx.1, hp.tail (Or.inl heD)⟩
        · obtain ⟨ha, _, hp⟩ := ih h2
          exact ⟨ha, (hverts _).mp hx.1, hp.tail (Or.inr heD)⟩
  constructor
  · exact hstep_sound _
  · rintro ⟨ha, _, hp⟩
    have hmono : ∀ {k₁ k₂ x}, k₁ ≤ k₂ →
        x ∈ (undirReachStep verts (distinctArcs G))^[k₁] (verts.filter fun v => v == a) →
        x ∈ (undirReachStep verts (distinctArcs G))^[k₂] (verts.filter fun v => v == a) := by
      intro k₁ k₂ x hle hx
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction d with
      | zero => exact hx
      | succ d ih =>
        rw [Nat.add_succ, Function.iterate_succ_apply', undirReachStep, List.mem_filter]
        exact ⟨(undirReachList_iter_sublist _ _ a _).subset ih,
          Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr ih))⟩
    have hstep_fwd : ∀ {k x y},
        x ∈ (undirReachStep verts (distinctArcs G))^[k] (verts.filter fun v => v == a) →
        ((x, y) ∈ D.arcs ∨ (y, x) ∈ D.arcs) →
        y ∈ (undirReachStep verts (distinctArcs G))^[k + 1] (verts.filter fun v => v == a) := by
      intro k x y hx hxy
      rw [Function.iterate_succ_apply', undirReachStep, List.mem_filter]
      rcases hxy with h1 | h2
      · have hyV : y ∈ verts := (hverts _).mpr (D.snd_mem_verts h1)
        have hxV : x ∈ verts := (hverts _).mpr (D.fst_mem_verts h1)
        have harc : (x, y) ∈ distinctArcs G :=
          mem_distinctArcs.mpr (Finset.mem_filter.mp h1).1
        refine ⟨hyV, Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨(x, y), harc, ?_⟩))⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq]
        exact ⟨⟨hxV, hyV⟩, Or.inl ⟨hx, trivial⟩⟩
      · have hyV : y ∈ verts := (hverts _).mpr (D.fst_mem_verts h2)
        have hxV : x ∈ verts := (hverts _).mpr (D.snd_mem_verts h2)
        have harc : (y, x) ∈ distinctArcs G :=
          mem_distinctArcs.mpr (Finset.mem_filter.mp h2).1
        refine ⟨hyV, Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨(y, x), harc, ?_⟩))⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq]
        exact ⟨⟨hyV, hxV⟩, Or.inr ⟨hx, trivial⟩⟩
    let f := fun j => ((undirReachStep verts (distinctArcs G))^[j]
      (verts.filter fun v => v == a)).toFinset
    have hsub_f : ∀ j, f j ⊆ verts.toFinset := fun j x hx =>
      List.mem_toFinset.mpr ((undirReachList_iter_sublist _ _ a j).subset (List.mem_toFinset.mp hx))
    have hmono_f : ∀ j, f j ⊆ f (j + 1) := fun j x hx =>
      List.mem_toFinset.mpr (hmono (Nat.le_succ j) (List.mem_toFinset.mp hx))
    have hfix : ∀ j, f j = f (j + 1) → ∀ d, f (j + d) = f j := by
      intro j heq d
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [Nat.add_succ]
        have hsame : ∀ s t : List ℕ, s.toFinset = t.toFinset →
            (undirReachStep verts (distinctArcs G) s).toFinset =
              (undirReachStep verts (distinctArcs G) t).toFinset := by
          intro s t hst; ext w
          simp only [undirReachStep, List.mem_toFinset, List.mem_filter, Bool.or_eq_true,
            List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true]
          have hmem : ∀ u, u ∈ s ↔ u ∈ t := fun u => by
            rw [← List.mem_toFinset, ← List.mem_toFinset, hst]
          simp_rw [hmem]
        have hst : f (j + d + 1) = f (j + 1) := by
          dsimp only [f] at ih ⊢
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact hsame _ _ ih
        rw [hst, heq]
    have hex : ∃ j ≤ verts.length, f j = f (j + 1) := by
      by_contra hall; push Not at hall
      have hstrict : ∀ j ≤ verts.length + 1, j ≤ (f j).card := by
        intro j
        induction j with
        | zero => intro _; exact Nat.zero_le _
        | succ j ih =>
          intro hj
          have hlt := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hmono_f j, hall j (by omega)⟩)
          have := ih (by omega); omega
      have h1 := hstrict (verts.length + 1) le_rfl
      have h2 := (Finset.card_le_card (hsub_f (verts.length + 1))).trans (List.toFinset_card_le _)
      omega
    obtain ⟨j₀, hj₀, heq⟩ := hex
    have hclosed : ∀ x y, x ∈ undirReachList G sub a → ((x, y) ∈ D.arcs ∨ (y, x) ∈ D.arcs) →
        y ∈ undirReachList G sub a := by
      intro x y hx hxy
      have h1 : f verts.length = f j₀ := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj₀; rw [hd]; exact hfix j₀ heq d
      have h2 : f (verts.length + 1) = f j₀ := by
        have hle : j₀ ≤ verts.length + 1 := by omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        rw [hd]; exact hfix j₀ heq d
      have hy1 : y ∈ f (verts.length + 1) := List.mem_toFinset.mpr (hstep_fwd hx hxy)
      rw [h2, ← h1] at hy1
      exact List.mem_toFinset.mp hy1
    have ha0 : a ∈ undirReachList G sub a := by
      apply hmono (Nat.zero_le _)
      simp [(hverts a).mpr ha]
    have hp' := hp
    clear ‹b ∈ D.verts› hp
    induction hp' with
    | refl => exact ha0
    | tail _ hxy ih => exact hclosed _ _ ih hxy

private theorem computableInPolyTime_undirReachStep :
    ComputableInPolyTime
      (fun q : (List ℕ × List (ℕ × ℕ)) × List ℕ => undirReachStep q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat))) (encList encNat))
      (encList encNat) := by
  unfold undirReachStep
  let encQ := encPair (encPair (encList encNat) (encList (encPair encNat encNat))) (encList encNat)
  have hsub : ComputableInPolyTime (fun q : (List ℕ × List (ℕ × ℕ)) × List ℕ => q.1.1)
      encQ (encList encNat) := (fst _ _).fst'
  have harcs : ComputableInPolyTime
      (fun p : ((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => p.1.1.2)
      (encPair encQ encNat) (encList (encPair encNat encNat)) := (fst _ _).fst'.snd'
  have hsubR : ComputableInPolyTime
      (fun r : (((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × (ℕ × ℕ) => r.1.1.1.1)
      (encPair (encPair encQ encNat) (encPair encNat encNat)) (encList encNat) :=
    (fst _ _).fst'.fst'.fst'
  have hcurR : ComputableInPolyTime
      (fun r : (((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × (ℕ × ℕ) => r.1.1.2)
      (encPair (encPair encQ encNat) (encPair encNat encNat)) (encList encNat) :=
    (fst _ _).fst'.snd'
  have hwR : ComputableInPolyTime
      (fun r : (((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × (ℕ × ℕ) => r.1.2)
      (encPair (encPair encQ encNat) (encPair encNat encNat)) encNat := (fst _ _).snd'
  have he1 : ComputableInPolyTime
      (fun r : (((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × (ℕ × ℕ) => r.2.1)
      (encPair (encPair encQ encNat) (encPair encNat encNat)) encNat := (snd _ _).fst'
  have he2 : ComputableInPolyTime
      (fun r : (((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × (ℕ × ℕ) => r.2.2)
      (encPair (encPair encQ encNat) (encPair encNat encNat)) encNat := (snd _ _).snd'
  have htest_edge : ComputableInPolyTime
      (fun r : (((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × (ℕ × ℕ) =>
        r.1.1.1.1.contains r.2.1 && r.1.1.1.1.contains r.2.2 &&
          ((r.1.1.2.contains r.2.1 && r.2.2 == r.1.2) ||
            (r.1.1.2.contains r.2.2 && r.2.1 == r.1.2)))
      (encPair (encPair encQ encNat) (encPair encNat encNat)) encBool :=
    bool_and' (bool_and' (contains hsubR he1) (contains hsubR he2))
      (bool_or.comp ((bool_and' (contains hcurR he1) (beq he2 hwR)).prod
        (bool_and' (contains hcurR he2) (beq he1 hwR))))
  have htest : ComputableInPolyTime
      (fun p : ((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ =>
        p.1.2.contains p.2 || p.1.1.2.any fun e =>
          p.1.1.1.contains e.1 && p.1.1.1.contains e.2 &&
            ((p.1.2.contains e.1 && e.2 == p.2) || (p.1.2.contains e.2 && e.1 == p.2)))
      (encPair encQ encNat) encBool :=
    bool_or.comp ((contains (fst _ _).snd' (snd _ _)).prod (anyWithInput harcs htest_edge))
  exact filterWithInput hsub htest

theorem computableInPolyTime_undirReachList :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => undirReachList p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
  unfold undirReachList
  have hverts : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ => p.1.1.distinctVertices.filter fun v => p.1.2.contains v)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) :=
    filterWithInput (Graph.computableInPolyTime_distinctVertices.comp (fst _ _).fst')
      (contains (fst _ _).fst'.snd' (snd _ _))
  have hpar : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        (p.1.1.distinctVertices.filter fun v => p.1.2.contains v, distinctArcs p.1.1))
      (encPair (encPair encGraph (encList encNat)) encNat)
      (encPair (encList encNat) (encList (encPair encNat encNat))) :=
    hverts.prod (computableInPolyTime_distinctArcs.comp (fst _ _).fst')
  have hcnt : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        (p.1.1.distinctVertices.filter fun v => p.1.2.contains v).length)
      (encPair (encPair encGraph (encList encNat)) encNat) encUnary :=
    (length_list encNat).comp hverts
  have hinit : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        (p.1.1.distinctVertices.filter fun v => p.1.2.contains v).filter fun v => v == p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) :=
    filterWithInput hverts (beq (snd _ _) (fst _ _).snd')
  exact iterateWith (step := fun q cur => undirReachStep q.1 q.2 cur)
    hpar hcnt hinit computableInPolyTime_undirReachStep hverts.polyBounded_length
    fun p i _ => length_encList_sublist encNat (undirReachList_iter_sublist _ _ p.2 i)

theorem computableInPolyTime_undirReachList_comp {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Graph} {sub : γ → List ℕ} {a : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encGraph)
    (hsub : ComputableInPolyTime sub encIn (encList encNat))
    (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime (fun x => undirReachList (g x) (sub x) (a x)) encIn (encList encNat) :=
  computableInPolyTime_undirReachList.comp ((hg.prod hsub).prod ha)

/-- Executable test for whether `(graphToFinDigraph G).induce sub.toFinset` is weakly connected. -/
@[expose] def isWeaklyConnInduceBool (G : Graph) (sub : List ℕ) : Bool :=
  let verts := G.distinctVertices.filter fun v => sub.contains v
  Option.elim verts.head? false fun s =>
    verts.all fun v => (undirReachList G sub s).contains v

theorem isWeaklyConnInduceBool_eq_true_iff (G : Graph) (sub : List ℕ) :
    isWeaklyConnInduceBool G sub = true ↔
      ((graphToFinDigraph G).induce sub.toFinset).IsWeaklyConnected := by
  set verts := G.distinctVertices.filter fun v => sub.contains v
  set D := (graphToFinDigraph G).induce sub.toFinset
  have hverts : ∀ x, x ∈ verts ↔ x ∈ D.verts := fun x => by
    simp only [verts, D, induce, List.mem_filter, Graph.mem_distinctVertices, List.contains_iff_mem,
      Finset.mem_inter, mem_graphToFinDigraph_verts, List.mem_toFinset]
  unfold isWeaklyConnInduceBool
  dsimp only
  cases hhd : verts.head? with
  | none =>
    have hempty : verts = [] := List.head?_eq_none_iff.mp hhd
    simp only [Option.elim_none, Bool.false_eq_true, false_iff]
    rintro ⟨⟨x, hx⟩, _⟩
    have := (hverts x).mpr hx; rw [hempty] at this; simp at this
  | some s =>
    have hsV : s ∈ verts := List.mem_of_head? hhd
    simp only [Option.elim_some, List.all_eq_true, List.contains_iff_mem, mem_undirReachList]
    constructor
    · intro hall
      refine ⟨⟨s, (hverts s).mp hsV⟩, fun u hu v hv => ?_⟩
      have hsu := (hall u ((hverts u).mpr hu)).2.2
      have hsv := (hall v ((hverts v).mpr hv)).2.2
      have hus : Relation.ReflTransGen (fun x y => (x, y) ∈ D.arcs ∨ (y, x) ∈ D.arcs) u s := by
        clear hu
        induction hsu with
        | refl => exact .refl
        | tail _ h ih => exact Relation.ReflTransGen.head h.symm ih
      exact hus.trans hsv
    · rintro ⟨_, hconn⟩ v hv
      exact ⟨(hverts s).mp hsV, (hverts v).mp hv, hconn s ((hverts s).mp hsV) v ((hverts v).mp hv)⟩

theorem computableInPolyTime_isWeaklyConnInduceBool :
    ComputableInPolyTime (fun p : Graph × List ℕ => isWeaklyConnInduceBool p.1 p.2)
      (encPair encGraph (encList encNat)) encBool := by
  unfold isWeaklyConnInduceBool
  have hverts : ComputableInPolyTime
      (fun p : Graph × List ℕ => p.1.distinctVertices.filter fun v => p.2.contains v)
      (encPair encGraph (encList encNat)) (encList encNat) :=
    filterWithInput (Graph.computableInPolyTime_distinctVertices.comp (fst _ _))
      (contains (fst _ _).snd' (snd _ _))
  exact optionElimWithInput ((head? encNat).comp hverts) (const false)
    (poly_allWithInput (hverts.comp (fst _ _))
      (contains (computableInPolyTime_undirReachList_comp (fst _ _).fst'.fst'
        (fst _ _).fst'.snd' (fst _ _).snd') (snd _ _)))

theorem computableInPolyTime_isWeaklyConnInduceBool_comp {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Graph} {sub : γ → List ℕ}
    (hg : ComputableInPolyTime g encIn encGraph)
    (hsub : ComputableInPolyTime sub encIn (encList encNat)) :
    ComputableInPolyTime (fun x => isWeaklyConnInduceBool (g x) (sub x)) encIn encBool :=
  computableInPolyTime_isWeaklyConnInduceBool.comp (hg.prod hsub)

/-! ### Graph Class Predicates (`IsDAG`, `IsRooted`, `IsNetwork`, `IsTree`, `IsTreeExtension`) -/

/-- Executable DAG test (`IsDAG`). -/
@[expose] def isDAGBool (G : Graph) : Bool :=
  !G.distinctVertices.isEmpty &&
    G.distinctVertices.all fun v =>
      !((outNeighborsList G v).any fun w => reachesBool G w v)

theorem isDAGBool_eq_true_iff (G : Graph) :
    isDAGBool G = true ↔ (graphToFinDigraph G).IsDAG := by
  simp only [isDAGBool, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.any_eq_false, reachesBool_eq_true_iff, mem_outNeighborsList,
    mem_outNeighbors]
  constructor
  · rintro ⟨hne, hno⟩
    obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil _ hne
    refine ⟨⟨v₀, mem_graphToFinDigraph_verts.mpr (Graph.mem_distinctVertices.mp hv₀)⟩,
      fun v hv => ?_⟩
    rcases Relation.TransGen.head'_iff.mp hv with ⟨w, hvw, hwv⟩
    have hvV := Graph.mem_distinctVertices.mpr
      (mem_graphToFinDigraph_verts.mp ((graphToFinDigraph G).fst_mem_verts hvw))
    have hwV := (graphToFinDigraph G).snd_mem_verts hvw
    exact hno v hvV w hvw ⟨hwV, (graphToFinDigraph G).fst_mem_verts hvw, hwv⟩
  · rintro ⟨⟨v₀, hv₀⟩, hacyc⟩
    refine ⟨List.ne_nil_of_mem
      (Graph.mem_distinctVertices.mpr (mem_graphToFinDigraph_verts.mp hv₀)),
      fun v _ w hvw hwv => hacyc v (Relation.TransGen.head' hvw hwv.path)⟩

theorem computableInPolyTime_isDAGBool :
    ComputableInPolyTime isDAGBool encGraph encBool := by
  unfold isDAGBool
  exact bool_and'
    (bool_not.comp
      ((listIsEmpty (encA := encNat)).comp Graph.computableInPolyTime_distinctVertices))
    (poly_allWithInput Graph.computableInPolyTime_distinctVertices
      (bool_not.comp (anyWithInput computableInPolyTime_outNeighborsList
        (computableInPolyTime_reachesBool_comp (fst _ _).fst' (snd _ _) (fst _ _).snd'))))

/-- Executable rootedness test (`IsRooted`). -/
@[expose] def isRootedBool (G : Graph) : Bool :=
  (G.distinctVertices.countP fun v => (inNeighborsList G v).isEmpty) == 1

/-- Compute the unique root of a rooted graph `G` (default `0`). -/
@[expose] def rootList (G : Graph) : ℕ :=
  (G.distinctVertices.find? fun v => (inNeighborsList G v).isEmpty).getD 0

theorem isRootedBool_eq_true_iff (G : Graph) :
    isRootedBool G = true ↔ (graphToFinDigraph G).IsRooted := by
  rw [isRootedBool, beq_iff_eq]
  have hcount : (G.distinctVertices.countP fun v => (inNeighborsList G v).isEmpty) =
      ((graphToFinDigraph G).verts.filter fun v => (graphToFinDigraph G).inDeg v = 0).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
      (G.nodup_distinctVertices.filter _)]
    congr 1; ext v
    simp only [List.mem_toFinset, List.mem_filter, Graph.mem_distinctVertices,
      Finset.mem_filter, mem_graphToFinDigraph_verts, List.isEmpty_iff,
      ← List.length_eq_zero_iff, length_inNeighborsList]
  rw [hcount, Finset.card_eq_one]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_, fun z ⟨hz1, hz2⟩ => ?_⟩
    · have hrm : r ∈ (graphToFinDigraph G).verts.filter fun v =>
          (graphToFinDigraph G).inDeg v = 0 := by rw [hr]; exact Finset.mem_singleton_self r
      have ⟨h1, h2⟩ := Finset.mem_filter.mp hrm
      exact ⟨h1, h2⟩
    · have hzm : z ∈ (graphToFinDigraph G).verts.filter fun v =>
          (graphToFinDigraph G).inDeg v = 0 := Finset.mem_filter.mpr ⟨hz1, hz2⟩
      rw [hr] at hzm; exact Finset.mem_singleton.mp hzm
  · rintro ⟨r, ⟨hr1, hr2⟩, huniq⟩
    refine ⟨r, ?_⟩
    ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => huniq z ⟨h1, h2⟩, fun h => h ▸ ⟨hr1, hr2⟩⟩

theorem rootList_eq_root {G : Graph} (hR : (graphToFinDigraph G).IsRooted) :
    rootList G = (graphToFinDigraph G).root hR := by
  unfold rootList
  cases hf : G.distinctVertices.find? (fun v => (inNeighborsList G v).isEmpty) with
  | none =>
    exfalso
    have hmem := Graph.mem_distinctVertices.mpr
      (mem_graphToFinDigraph_verts.mp ((graphToFinDigraph G).root_mem_verts hR))
    have hall := List.find?_eq_none.mp hf _ hmem
    have hin0 : (inNeighborsList G ((graphToFinDigraph G).root hR)).length = 0 := by
      rw [length_inNeighborsList]; exact (graphToFinDigraph G).inDeg_root hR
    exact hall (List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp hin0))
  | some r =>
    simp only [Option.getD_some]
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    rw [List.isEmpty_iff, ← List.length_eq_zero_iff, length_inNeighborsList] at hp
    exact (graphToFinDigraph G).eq_root_of_isRoot hR
      ⟨mem_graphToFinDigraph_verts.mpr (Graph.mem_distinctVertices.mp hm), hp⟩

theorem computableInPolyTime_isRootedBool :
    ComputableInPolyTime isRootedBool encGraph encBool := by
  unfold isRootedBool
  exact beq (countPWithInput Graph.computableInPolyTime_distinctVertices
    ((listIsEmpty (encA := encNat)).comp computableInPolyTime_inNeighborsList)) (const 1)

theorem computableInPolyTime_rootList :
    ComputableInPolyTime rootList encGraph encNat := by
  unfold rootList
  exact optionGetDWithInput
    (findWithInput Graph.computableInPolyTime_distinctVertices
      ((listIsEmpty (encA := encNat)).comp computableInPolyTime_inNeighborsList))
    (const 0)

/-- Executable out-tree test (`IsOutTree`). -/
@[expose] def isOutTreeBool (G : Graph) : Bool :=
  isDAGBool G && isRootedBool G &&
    G.distinctVertices.all fun v => decide ((inNeighborsList G v).length ≤ 1)

theorem isOutTreeBool_eq_true_iff (G : Graph) :
    isOutTreeBool G = true ↔ (graphToFinDigraph G).IsOutTree := by
  simp only [isOutTreeBool, Bool.and_eq_true, isDAGBool_eq_true_iff, isRootedBool_eq_true_iff,
    List.all_eq_true, decide_eq_true_eq, length_inNeighborsList, Graph.mem_distinctVertices,
    ← mem_graphToFinDigraph_verts]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

theorem computableInPolyTime_isOutTreeBool :
    ComputableInPolyTime isOutTreeBool encGraph encBool := by
  unfold isOutTreeBool
  exact bool_and' (bool_and' computableInPolyTime_isDAGBool computableInPolyTime_isRootedBool)
    (poly_allWithInput Graph.computableInPolyTime_distinctVertices
      (unary_le' ((length_list encNat).comp computableInPolyTime_inNeighborsList) (const 1)))

/-- Executable phylogenetic network test (`IsNetwork`). -/
@[expose] def isNetworkBool (G : Graph) : Bool :=
  isDAGBool G && isRootedBool G &&
    decide (2 ≤ (outNeighborsList G (rootList G)).length) &&
    G.distinctVertices.all fun v =>
      (v == rootList G) ||
        ((inNeighborsList G v).length == 1 && !((outNeighborsList G v).length == 1)) ||
        ((outNeighborsList G v).length == 1 && !((inNeighborsList G v).length == 1))

theorem isNetworkBool_eq_true_iff (G : Graph) :
    isNetworkBool G = true ↔ (graphToFinDigraph G).IsNetwork := by
  simp only [isNetworkBool, Bool.and_eq_true, isDAGBool_eq_true_iff, isRootedBool_eq_true_iff,
    decide_eq_true_eq, length_outNeighborsList, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne, length_inNeighborsList, Graph.mem_distinctVertices,
    ← mem_graphToFinDigraph_verts]
  constructor
  · rintro ⟨⟨⟨hD, hR⟩, hro⟩, hall⟩
    have hr := rootList_eq_root hR
    rw [hr] at hro
    refine ⟨hD, hR, hro, fun v hv hvr => ?_⟩
    have h := hall v hv
    rw [hr] at h
    rcases h with (h1 | h2) | h3
    · exact absurd h1 hvr
    · exact Or.inl h2
    · exact Or.inr h3
  · rintro ⟨hD, hR, hro, hall⟩
    have hr := rootList_eq_root hR
    refine ⟨⟨⟨hD, hR⟩, hr.symm ▸ hro⟩, fun v hv => ?_⟩
    rw [hr]
    by_cases hvr : v = (graphToFinDigraph G).root hR
    · exact Or.inl (Or.inl hvr)
    · rcases hall v hv hvr with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2

theorem computableInPolyTime_isNetworkBool :
    ComputableInPolyTime isNetworkBool encGraph encBool := by
  unfold isNetworkBool
  have hinLen := (length_list encNat).comp computableInPolyTime_inNeighborsList
  have houtLen := (length_list encNat).comp computableInPolyTime_outNeighborsList
  have hin1 := beq hinLen (const 1)
  have hout1 := beq houtLen (const 1)
  exact bool_and'
    (bool_and' (bool_and' computableInPolyTime_isDAGBool computableInPolyTime_isRootedBool)
      (unary_le' (const 2)
        ((length_list encNat).comp
          (computableInPolyTime_outNeighborsList_comp id' computableInPolyTime_rootList))))
    (poly_allWithInput Graph.computableInPolyTime_distinctVertices
      (bool_or.comp
        ((bool_or.comp
          ((beq (snd _ _) (computableInPolyTime_rootList.comp (fst _ _))).prod
            (bool_and' hin1 (bool_not.comp hout1)))).prod
          (bool_and' hout1 (bool_not.comp hin1)))))

/-- Executable binary digraph test (`IsBinary`). -/
@[expose] def isBinaryBool (G : Graph) : Bool :=
  G.distinctVertices.all fun v =>
    decide ((inNeighborsList G v).length ≤ 2) && decide ((outNeighborsList G v).length ≤ 2)

theorem isBinaryBool_eq_true_iff (G : Graph) :
    isBinaryBool G = true ↔ (graphToFinDigraph G).IsBinary := by
  simp only [isBinaryBool, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    length_inNeighborsList, length_outNeighborsList, Graph.mem_distinctVertices,
    ← mem_graphToFinDigraph_verts]
  constructor
  · intro hall
    exact ⟨Finset.sup_le fun v hv => (hall v hv).1, Finset.sup_le fun v hv => (hall v hv).2⟩
  · intro hbin v hv
    exact ⟨(inDeg_le_maxInDeg hv).trans hbin.maxInDeg_le,
      (outDeg_le_maxOutDeg hv).trans hbin.maxOutDeg_le⟩

theorem computableInPolyTime_isBinaryBool :
    ComputableInPolyTime isBinaryBool encGraph encBool := by
  unfold isBinaryBool
  exact poly_allWithInput Graph.computableInPolyTime_distinctVertices
    (bool_and'
      (unary_le' ((length_list encNat).comp computableInPolyTime_inNeighborsList) (const 2))
      (unary_le' ((length_list encNat).comp computableInPolyTime_outNeighborsList) (const 2)))

/-- Executable phylogenetic tree test (`IsTree`). -/
@[expose] def isTreeBool (G : Graph) : Bool :=
  isNetworkBool G && isOutTreeBool G

theorem isTreeBool_eq_true_iff (G : Graph) :
    isTreeBool G = true ↔ (graphToFinDigraph G).IsTree := by
  simp only [isTreeBool, Bool.and_eq_true, isNetworkBool_eq_true_iff, isOutTreeBool_eq_true_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

theorem computableInPolyTime_isTreeBool :
    ComputableInPolyTime isTreeBool encGraph encBool := by
  unfold isTreeBool
  exact bool_and' computableInPolyTime_isNetworkBool computableInPolyTime_isOutTreeBool

/-- Executable tree-extension test (`IsTreeExtension`). -/
@[expose] def isTreeExtensionBool (N Γ : Graph) : Bool :=
  isOutTreeBool Γ &&
    (Γ.distinctVertices.all fun v => N.vertices.contains v) &&
    (N.distinctVertices.all fun v => Γ.vertices.contains v) &&
    ((distinctArcs N).all fun e => reachesBool Γ e.1 e.2 && !(e.1 == e.2))

theorem isTreeExtensionBool_eq_true_iff (N Γ : Graph) :
    isTreeExtensionBool N Γ = true ↔
      IsTreeExtension (graphToFinDigraph N) (graphToFinDigraph Γ) := by
  simp only [isTreeExtensionBool, Bool.and_eq_true, isOutTreeBool_eq_true_iff, List.all_eq_true,
    Graph.mem_distinctVertices, List.contains_iff_mem, mem_distinctArcs, reachesBool_eq_true_iff,
    Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · rintro ⟨⟨⟨hot, h1⟩, h2⟩, harcs⟩
    refine ⟨hot, ?_, fun e he => ⟨(harcs e he).1, (harcs e he).2⟩⟩
    ext v; simp only [mem_graphToFinDigraph_verts]; exact ⟨h1 v, h2 v⟩
  · rintro ⟨hot, hveq, harcs⟩
    have hiff : ∀ v, v ∈ Γ.vertices ↔ v ∈ N.vertices := fun v => by
      rw [← mem_graphToFinDigraph_verts, ← mem_graphToFinDigraph_verts, hveq]
    exact ⟨⟨⟨hot, fun v hv => (hiff v).mp hv⟩, fun v hv => (hiff v).mpr hv⟩,
      fun e he => ⟨(harcs e he).reaches, (harcs e he).ne⟩⟩

theorem computableInPolyTime_isTreeExtensionBool :
    ComputableInPolyTime (fun p : Graph × Graph => isTreeExtensionBool p.1 p.2)
      (encPair encGraph encGraph) encBool := by
  unfold isTreeExtensionBool
  have hN : ComputableInPolyTime (fun p : Graph × Graph => p.1)
      (encPair encGraph encGraph) encGraph := fst encGraph encGraph
  have hG : ComputableInPolyTime (fun p : Graph × Graph => p.2)
      (encPair encGraph encGraph) encGraph := snd encGraph encGraph
  have h1 : ComputableInPolyTime (fun p : Graph × Graph => isOutTreeBool p.2)
      (encPair encGraph encGraph) encBool := computableInPolyTime_isOutTreeBool.comp hG
  have h2 : ComputableInPolyTime
      (fun p : Graph × Graph => p.2.distinctVertices.all fun v => p.1.vertices.contains v)
      (encPair encGraph encGraph) encBool := by
    have hV1 : ComputableInPolyTime (fun q : (Graph × Graph) × ℕ => q.1.1.vertices)
        (encPair (encPair encGraph encGraph) encNat) (encList encNat) :=
      encGraph_vertices_polyTime (hN.comp (fst (encPair encGraph encGraph) encNat))
    exact poly_allWithInput (Graph.computableInPolyTime_distinctVertices.comp hG)
      (contains hV1 (snd (encPair encGraph encGraph) encNat))
  have h3 : ComputableInPolyTime
      (fun p : Graph × Graph => p.1.distinctVertices.all fun v => p.2.vertices.contains v)
      (encPair encGraph encGraph) encBool := by
    have hV2 : ComputableInPolyTime (fun q : (Graph × Graph) × ℕ => q.1.2.vertices)
        (encPair (encPair encGraph encGraph) encNat) (encList encNat) :=
      encGraph_vertices_polyTime (hG.comp (fst (encPair encGraph encGraph) encNat))
    exact poly_allWithInput (Graph.computableInPolyTime_distinctVertices.comp hN)
      (contains hV2 (snd (encPair encGraph encGraph) encNat))
  have h4 : ComputableInPolyTime
      (fun p : Graph × Graph =>
        (distinctArcs p.1).all fun e => reachesBool p.2 e.1 e.2 && !(e.1 == e.2))
      (encPair encGraph encGraph) encBool := by
    let encQ := encPair (encPair encGraph encGraph) (encPair encNat encNat)
    have hG' : ComputableInPolyTime (fun q : (Graph × Graph) × (ℕ × ℕ) => q.1.2) encQ encGraph :=
      hG.comp (fst (encPair encGraph encGraph) (encPair encNat encNat))
    have he1 : ComputableInPolyTime (fun q : (Graph × Graph) × (ℕ × ℕ) => q.2.1) encQ encNat :=
      (fst encNat encNat).comp (snd (encPair encGraph encGraph) (encPair encNat encNat))
    have he2 : ComputableInPolyTime (fun q : (Graph × Graph) × (ℕ × ℕ) => q.2.2) encQ encNat :=
      (snd encNat encNat).comp (snd (encPair encGraph encGraph) (encPair encNat encNat))
    exact poly_allWithInput (computableInPolyTime_distinctArcs.comp hN)
      (bool_and' (computableInPolyTime_reachesBool_comp hG' he1 he2) (bool_not.comp (beq he1 he2)))
  exact bool_and' (bool_and' (bool_and' h1 h2) h3) h4

theorem computableInPolyTime_isTreeExtensionBool_comp {γ : Type} {encIn : γ ↪ List Bool}
    {g₁ g₂ : γ → Graph}
    (h1 : ComputableInPolyTime g₁ encIn encGraph)
    (h2 : ComputableInPolyTime g₂ encIn encGraph) :
    ComputableInPolyTime (fun x => isTreeExtensionBool (g₁ x) (g₂ x)) encIn encBool := by
  simpa only [Function.comp_def] using computableInPolyTime_isTreeExtensionBool.comp (h1.prod h2)

/-- Executable canonical tree-extension test (`IsCanonicalTreeExtension`). -/
@[expose] def isCanonicalTreeExtensionBool (N Γ : Graph) : Bool :=
  isTreeExtensionBool N Γ &&
    Γ.distinctVertices.all fun t => isWeaklyConnInduceBool N (reachList Γ t)

theorem isCanonicalTreeExtensionBool_eq_true_iff (N Γ : Graph) :
    isCanonicalTreeExtensionBool N Γ = true ↔
      IsCanonicalTreeExtension (graphToFinDigraph N) (graphToFinDigraph Γ) := by
  classical
  simp only [isCanonicalTreeExtensionBool, Bool.and_eq_true, isTreeExtensionBool_eq_true_iff,
    List.all_eq_true, Graph.mem_distinctVertices, isWeaklyConnInduceBool_eq_true_iff,
    ← mem_graphToFinDigraph_verts]
  have hsub : ∀ t, (reachList Γ t).toFinset =
      ((graphToFinDigraph Γ).verts.filter fun w => (graphToFinDigraph Γ).Reaches t w) := by
    intro t; ext w
    simp only [List.mem_toFinset, mem_reachList, Finset.mem_filter]
    exact ⟨fun h => ⟨h.tgt_mem, h⟩, fun h => h.2⟩
  simp_rw [hsub]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

theorem computableInPolyTime_isCanonicalTreeExtensionBool :
    ComputableInPolyTime (fun p : Graph × Graph => isCanonicalTreeExtensionBool p.1 p.2)
      (encPair encGraph encGraph) encBool := by
  unfold isCanonicalTreeExtensionBool
  let encQ := encPair (encPair encGraph encGraph) encNat
  have hN : ComputableInPolyTime (fun q : (Graph × Graph) × ℕ => q.1.1) encQ encGraph :=
    (fst encGraph encGraph).comp (fst (encPair encGraph encGraph) encNat)
  have hG : ComputableInPolyTime (fun q : (Graph × Graph) × ℕ => q.1.2) encQ encGraph :=
    (snd encGraph encGraph).comp (fst (encPair encGraph encGraph) encNat)
  have ht : ComputableInPolyTime (fun q : (Graph × Graph) × ℕ => q.2) encQ encNat :=
    snd (encPair encGraph encGraph) encNat
  exact bool_and' computableInPolyTime_isTreeExtensionBool
    (poly_allWithInput (Graph.computableInPolyTime_distinctVertices.comp (snd encGraph encGraph))
      (computableInPolyTime_isWeaklyConnInduceBool_comp hN
        (computableInPolyTime_reachList_comp hG ht)))

theorem computableInPolyTime_isCanonicalTreeExtensionBool_comp {γ : Type} {encIn : γ ↪ List Bool}
    {g₁ g₂ : γ → Graph}
    (h1 : ComputableInPolyTime g₁ encIn encGraph)
    (h2 : ComputableInPolyTime g₂ encIn encGraph) :
    ComputableInPolyTime (fun x => isCanonicalTreeExtensionBool (g₁ x) (g₂ x)) encIn encBool := by
  simpa only [Function.comp_def] using
    computableInPolyTime_isCanonicalTreeExtensionBool.comp (h1.prod h2)

/-! ### Scanwidth and Maximum Out-Degree in Polynomial Time (Unary Output) -/

/-- Duplicate-free list of arcs in `GW^N_v(Γ)`. -/
@[expose] def gwList (N Γ : Graph) (v : ℕ) : List (ℕ × ℕ) :=
  (distinctArcs N).filter fun e =>
    reachesBool Γ e.1 v && !(e.1 == v) && reachesBool Γ v e.2

theorem mem_gwList {N Γ : Graph} {v : ℕ} {e : ℕ × ℕ} :
    e ∈ gwList N Γ v ↔ e ∈ gwSet (graphToFinDigraph N) (graphToFinDigraph Γ) v := by
  simp only [gwList, List.mem_filter, mem_distinctArcs, Bool.and_eq_true, reachesBool_eq_true_iff,
    Bool.not_eq_true', beq_eq_false_iff_ne, mem_gwSet]
  exact ⟨fun ⟨h1, ⟨h2, h3⟩, h4⟩ => ⟨h1, ⟨h2, h3⟩, h4⟩,
    fun ⟨h1, ⟨h2, h3⟩, h4⟩ => ⟨h1, ⟨h2, h3⟩, h4⟩⟩

theorem length_gwList (N Γ : Graph) (v : ℕ) :
    (gwList N Γ v).length = (gwSet (graphToFinDigraph N) (graphToFinDigraph Γ) v).card := by
  rw [gwList, ← List.toFinset_card_of_nodup ((nodup_distinctArcs N).filter _)]
  congr 1; ext e; rw [List.mem_toFinset]; exact mem_gwList

theorem computableInPolyTime_gwList :
    ComputableInPolyTime (fun p : (Graph × Graph) × ℕ => gwList p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encGraph) encNat) (encList (encPair encNat encNat)) := by
  unfold gwList
  let encP := encPair (encPair encGraph encGraph) encNat
  let encQ := encPair encP (encPair encNat encNat)
  have hN : ComputableInPolyTime (fun p : (Graph × Graph) × ℕ => p.1.1) encP encGraph :=
    (fst encGraph encGraph).comp (fst (encPair encGraph encGraph) encNat)
  have hG : ComputableInPolyTime (fun q : ((Graph × Graph) × ℕ) × (ℕ × ℕ) => q.1.1.2)
      encQ encGraph :=
    (snd encGraph encGraph).comp
      ((fst (encPair encGraph encGraph) encNat).comp (fst encP (encPair encNat encNat)))
  have hv : ComputableInPolyTime (fun q : ((Graph × Graph) × ℕ) × (ℕ × ℕ) => q.1.2)
      encQ encNat :=
    (snd (encPair encGraph encGraph) encNat).comp (fst encP (encPair encNat encNat))
  have he1 : ComputableInPolyTime (fun q : ((Graph × Graph) × ℕ) × (ℕ × ℕ) => q.2.1)
      encQ encNat := (fst encNat encNat).comp (snd encP (encPair encNat encNat))
  have he2 : ComputableInPolyTime (fun q : ((Graph × Graph) × ℕ) × (ℕ × ℕ) => q.2.2)
      encQ encNat := (snd encNat encNat).comp (snd encP (encPair encNat encNat))
  exact filterWithInput (computableInPolyTime_distinctArcs.comp hN)
    (bool_and'
      (bool_and'
        (computableInPolyTime_reachesBool_comp hG he1 hv)
        (bool_not.comp (beq he1 hv)))
      (computableInPolyTime_reachesBool_comp hG hv he2))

theorem computableInPolyTime_gwList_comp {γ : Type} {encIn : γ ↪ List Bool}
    {g₁ g₂ : γ → Graph} {v : γ → ℕ}
    (h1 : ComputableInPolyTime g₁ encIn encGraph)
    (h2 : ComputableInPolyTime g₂ encIn encGraph)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => gwList (g₁ x) (g₂ x) (v x)) encIn
      (encList (encPair encNat encNat)) := by
  simpa only [Function.comp_def] using computableInPolyTime_gwList.comp ((h1.prod h2).prod hv)

/-- Executable computation of `scanwidthOf (graphToFinDigraph N) (graphToFinDigraph Γ)`. -/
@[expose] def scanwidthList (N Γ : Graph) : ℕ :=
  listMax (Γ.distinctVertices.map fun v => (gwList N Γ v).length)

theorem scanwidthList_eq_scanwidthOf (N Γ : Graph) :
    scanwidthList N Γ = scanwidthOf (graphToFinDigraph N) (graphToFinDigraph Γ) := by
  apply le_antisymm
  · rw [scanwidthList, listMax_le_iff]
    intro k hk
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk
    rw [length_gwList]
    exact card_gwSet_le_scanwidthOf (mem_graphToFinDigraph_verts.mpr
      (Graph.mem_distinctVertices.mp hv))
  · rw [scanwidthOf_le_iff]
    intro v hv
    rw [← length_gwList]
    exact le_listMax_of_mem (List.mem_map.mpr
      ⟨v, Graph.mem_distinctVertices.mpr (mem_graphToFinDigraph_verts.mp hv), rfl⟩)

theorem computableInPolyTime_scanwidthList :
    ComputableInPolyTime (fun p : Graph × Graph => scanwidthList p.1 p.2)
      (encPair encGraph encGraph) encUnary := by
  unfold scanwidthList
  exact computableInPolyTime_listMax.comp
    (mapWith ((length_list (encPair encNat encNat)).comp computableInPolyTime_gwList) id'
      (Graph.computableInPolyTime_distinctVertices.comp (snd encGraph encGraph)))

theorem computableInPolyTime_scanwidthList_comp {γ : Type} {encIn : γ ↪ List Bool}
    {g₁ g₂ : γ → Graph}
    (h1 : ComputableInPolyTime g₁ encIn encGraph)
    (h2 : ComputableInPolyTime g₂ encIn encGraph) :
    ComputableInPolyTime (fun x => scanwidthList (g₁ x) (g₂ x)) encIn encUnary := by
  simpa only [Function.comp_def] using computableInPolyTime_scanwidthList.comp (h1.prod h2)

/-- Executable computation of `(graphToFinDigraph G).maxOutDeg`. -/
@[expose] def maxOutDegList (G : Graph) : ℕ :=
  listMax (G.distinctVertices.map fun v => (outNeighborsList G v).length)

theorem maxOutDegList_eq_maxOutDeg (G : Graph) :
    maxOutDegList G = (graphToFinDigraph G).maxOutDeg := by
  rw [maxOutDegList, listMax_eq_finset_sup]
  unfold maxOutDeg
  apply le_antisymm
  · refine Finset.sup_le fun k hk => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    rw [id_eq, length_outNeighborsList]
    exact outDeg_le_maxOutDeg (mem_graphToFinDigraph_verts.mpr (Graph.mem_distinctVertices.mp hv))
  · refine Finset.sup_le fun v hv => ?_
    rw [← length_outNeighborsList]
    exact Finset.le_sup (f := id) (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨v, Graph.mem_distinctVertices.mpr (mem_graphToFinDigraph_verts.mp hv),
        rfl⟩))

theorem computableInPolyTime_maxOutDegList :
    ComputableInPolyTime maxOutDegList encGraph encUnary := by
  unfold maxOutDegList
  exact computableInPolyTime_listMax.comp
    (mapWith ((length_list encNat).comp computableInPolyTime_outNeighborsList) id'
      Graph.computableInPolyTime_distinctVertices)

end Papers.arxiv_2511_20771
