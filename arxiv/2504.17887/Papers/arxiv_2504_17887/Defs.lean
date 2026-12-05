module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Searching in trees with
   $k$-up-modular cost functions", arXiv:2504.17887, https://arxiv.org/abs/2504.17887. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Max
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for Tree Search with `k`-Up-Modular Cost Functions

This module defines the mathematical objects of Michał Szyfelbein,
"Searching in trees with $k$-up-modular cost functions" (`arXiv:2504.17887`, Sections 2–3):

* Subtrees, connected components after vertex deletion, neighborhoods, unique paths, open paths,
  and minimal spanning subtrees (`IsSubtreeSet`, `compOf`, `compSets`, `neighborsIn`,
  `treePathVerts`, `openPath`, `subtreeSpan`) built directly on `SimpleGraph.IsTree` and
  `PaperLib.Combinatorics.SimpleGraph.{RootedTree,SubtreeHull}`.
* Decision trees (`SearchTree`, `IsDecisionTree`, `IsPartialDecisionTree`), query paths, worst-case
  cost (`SearchTree.cost`, `partialCost`), and optimal cost (`optCost`), along with the existence
  of optimal decision trees on every finite tree.
* Heavy modules, `k`-up-modularity, up-monotonicity (`IsHeavyModule`, `heavyModules`,
  `upModularityAt`, `upModularity`, `IsKUpModular`, `IsUpMonotonic`), and vertex rankings
  (`IsVertexRanking`).

All proofs in this formalization rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph

section SubtreeAndComponents

variable {V : Type*}

/-- A finite vertex subset `S` induces a connected subtree of `T` (nonempty and connected). -/
def IsSubtreeSet (T : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ (T.induce (S : Set V)).Connected

/-- Characterization of `IsSubtreeSet`. -/
theorem isSubtreeSet_iff {T : SimpleGraph V} {S : Finset V} :
    IsSubtreeSet T S ↔ S.Nonempty ∧ (T.induce (S : Set V)).Connected := by rfl

/-- Every subtree set is nonempty. -/
theorem IsSubtreeSet.nonempty {T : SimpleGraph V} {S : Finset V} (hS : IsSubtreeSet T S) :
    S.Nonempty := by exact hS.1

/-- Every subtree set induces a connected subgraph. -/
theorem IsSubtreeSet.connected {T : SimpleGraph V} {S : Finset V} (hS : IsSubtreeSet T S) :
    (T.induce (S : Set V)).Connected := by exact hS.2

/-- If `T` is a tree and `S` is a subtree set, the induced graph `T[S]` is a tree. -/
theorem IsSubtreeSet.isTree {T : SimpleGraph V} {S : Finset V}
    (hT : T.IsTree) (hS : IsSubtreeSet T S) : (T.induce (S : Set V)).IsTree :=
  ⟨hS.2, hT.isAcyclic.induce _⟩

/-- The full vertex set `Finset.univ` is a subtree set of any finite tree. -/
theorem isSubtreeSet_univ [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    IsSubtreeSet T Finset.univ := by
  have : Nonempty V := hT.connected.nonempty
  refine ⟨Finset.univ_nonempty, ?_⟩
  have : Nonempty ((Finset.univ : Finset V) : Set V) :=
    ⟨⟨Classical.arbitrary V, by simp⟩⟩
  have hpre : (T.induce ((Finset.univ : Finset V) : Set V)).Preconnected := by
    intro ⟨u, _⟩ ⟨v, _⟩
    obtain ⟨w⟩ := hT.connected u v
    exact ⟨w.induce _ (fun _ _ ↦ by simp)⟩
  exact ⟨hpre⟩

/-- A singleton `{v}` is always a subtree set. -/
theorem isSubtreeSet_singleton (T : SimpleGraph V) (v : V) :
    IsSubtreeSet T {v} := by
  refine ⟨Finset.singleton_nonempty v, ?_⟩
  have : Nonempty ({v} : Finset V) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  have ha' : a = v := Finset.mem_singleton.mp ha
  have hb' : b = v := Finset.mem_singleton.mp hb
  subst ha'; subst hb'
  exact Reachable.refl _

/-- Connected component of `u` inside the induced subgraph `T[S]` (empty if `u ∉ S`). -/
noncomputable def compOf (T : SimpleGraph V) (S : Finset V) (u : V) : Finset V := by
  classical
  exact S.filter fun v ↦ ∃ (hu : u ∈ S) (hv : v ∈ S),
    (T.induce (S : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩

/-- The finset of all connected components of `T[S]`. -/
noncomputable def compSets [DecidableEq V] (T : SimpleGraph V) (S : Finset V) :
    Finset (Finset V) :=
  S.image (compOf T S)

/-- Membership in `compOf T S u`. -/
theorem mem_compOf_iff {T : SimpleGraph V} {S : Finset V} {u v : V} :
    v ∈ compOf T S u ↔
      ∃ (hu : u ∈ S) (hv : v ∈ S), (T.induce (S : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  simp only [compOf, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.1, h⟩⟩

/-- `compOf T S u` is a subset of `S`. -/
theorem compOf_subset {T : SimpleGraph V} {S : Finset V} (u : V) :
    compOf T S u ⊆ S := by
  intro v hv
  exact (mem_compOf_iff.mp hv).2.1

/-- Every `u ∈ S` lies in its own component `compOf T S u`. -/
theorem mem_compOf_self {T : SimpleGraph V} {S : Finset V} {u : V} (hu : u ∈ S) :
    u ∈ compOf T S u :=
  mem_compOf_iff.mpr ⟨hu, hu, Reachable.refl _⟩

/-- If `u ∉ S`, then `compOf T S u = ∅`. -/
theorem compOf_eq_empty_of_notMem {T : SimpleGraph V} {S : Finset V} {u : V} (hu : u ∉ S) :
    compOf T S u = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  exact hu (mem_compOf_iff.mp hv).1

/-- Symmetry of membership in `compOf`. -/
theorem mem_compOf_symm {T : SimpleGraph V} {S : Finset V} {u v : V}
    (h : v ∈ compOf T S u) : u ∈ compOf T S v := by
  obtain ⟨hu, hv, hr⟩ := mem_compOf_iff.mp h
  exact mem_compOf_iff.mpr ⟨hv, hu, hr.symm⟩

/-- Equality of `compOf` for vertices in the same component. -/
theorem compOf_eq_of_mem {T : SimpleGraph V} {S : Finset V} {u v : V}
    (h : v ∈ compOf T S u) : compOf T S v = compOf T S u := by
  obtain ⟨hu, hv, hr⟩ := mem_compOf_iff.mp h
  ext w
  simp only [mem_compOf_iff]
  exact ⟨fun ⟨_, hw, hr'⟩ ↦ ⟨hu, hw, hr.trans hr'⟩,
    fun ⟨_, hw, hr'⟩ ↦ ⟨hv, hw, hr.symm.trans hr'⟩⟩

/-- Adjacent vertices inside `S` lie in the same component of `T[S]`. -/
theorem compOf_eq_of_adj {T : SimpleGraph V} {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (hadj : T.Adj u v) : compOf T S u = compOf T S v := by
  apply compOf_eq_of_mem
  exact mem_compOf_iff.mpr ⟨hv, hu, Adj.reachable hadj.symm⟩

/-- Every `compOf T S u` with `u ∈ S` is a connected subtree set. -/
theorem isSubtreeSet_compOf {T : SimpleGraph V} {S : Finset V} {u : V} (hu : u ∈ S) :
    IsSubtreeSet T (compOf T S u) := by
  classical
  refine ⟨⟨u, mem_compOf_self hu⟩, ?_⟩
  have : Nonempty (compOf T S u) := ⟨⟨u, mem_compOf_self hu⟩⟩
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  obtain ⟨_, haS, hra⟩ := mem_compOf_iff.mp ha
  obtain ⟨_, hbS, hrb⟩ := mem_compOf_iff.mp hb
  obtain ⟨w⟩ := hra.symm.trans hrb
  let emb : T.induce (S : Set V) ↪g T := SimpleGraph.Embedding.induce (S : Set V)
  refine ⟨(w.map emb.toHom).induce (compOf T S u : Set V) ?_⟩
  intro x hx
  rw [Walk.support_map, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hrx : (T.induce (S : Set V)).Reachable ⟨a, haS⟩ y := ⟨w.takeUntil y hy⟩
  exact mem_compOf_iff.mpr ⟨hu, y.2, hra.trans hrx⟩

/-- Membership characterization for `compSets T S`. -/
theorem mem_compSets_iff [DecidableEq V] {T : SimpleGraph V} {S K : Finset V} :
    K ∈ compSets T S ↔ ∃ u ∈ S, compOf T S u = K :=
  Finset.mem_image

/-- Every component in `compSets T S` is a subtree set. -/
theorem isSubtreeSet_of_mem_compSets [DecidableEq V] {T : SimpleGraph V} {S K : Finset V}
    (hK : K ∈ compSets T S) : IsSubtreeSet T K := by
  obtain ⟨u, hu, rfl⟩ := mem_compSets_iff.mp hK
  exact isSubtreeSet_compOf hu

/-- Every component in `compSets T S` is a subset of `S`. -/
theorem subset_of_mem_compSets [DecidableEq V] {T : SimpleGraph V} {S K : Finset V}
    (hK : K ∈ compSets T S) : K ⊆ S := by
  obtain ⟨u, _, rfl⟩ := mem_compSets_iff.mp hK
  exact compOf_subset u

/-- Every vertex in `K ∈ compSets T S` determines `K` via `compOf`. -/
theorem compOf_eq_of_mem_compSets [DecidableEq V] {T : SimpleGraph V} {S K : Finset V} {v : V}
    (hK : K ∈ compSets T S) (hv : v ∈ K) : compOf T S v = K := by
  obtain ⟨u, _, rfl⟩ := mem_compSets_iff.mp hK
  exact compOf_eq_of_mem hv

/-- Distinct components in `compSets T S` are disjoint. -/
theorem disjoint_of_mem_compSets [DecidableEq V] {T : SimpleGraph V} {S K₁ K₂ : Finset V}
    (h₁ : K₁ ∈ compSets T S) (h₂ : K₂ ∈ compSets T S) (hne : K₁ ≠ K₂) : Disjoint K₁ K₂ := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  exact hne ((compOf_eq_of_mem_compSets h₁ hv₁).symm.trans (compOf_eq_of_mem_compSets h₂ hv₂))

/-- The components of `T[S]` partition `S`. -/
theorem biUnion_compSets [DecidableEq V] (T : SimpleGraph V) (S : Finset V) :
    (compSets T S).biUnion id = S := by
  ext v
  simp only [Finset.mem_biUnion, id_eq, mem_compSets_iff]
  constructor
  · rintro ⟨K, ⟨u, _, rfl⟩, hv⟩
    exact compOf_subset u hv
  · intro hv
    exact ⟨compOf T S v, ⟨v, hv, rfl⟩, mem_compOf_self hv⟩

/-- The sum of cardinalities of components of `T[S]` equals `S.card`. -/
theorem sum_card_compSets [DecidableEq V] (T : SimpleGraph V) (S : Finset V) :
    ∑ K ∈ compSets T S, K.card = S.card := by
  have hdisj : Set.PairwiseDisjoint (compSets T S : Set (Finset V)) id := by
    intro K₁ h₁ K₂ h₂ hne
    exact disjoint_of_mem_compSets h₁ h₂ hne
  have h := Finset.card_biUnion hdisj
  rw [biUnion_compSets] at h
  simpa using h.symm

/-- Every connected subset `A ⊆ S` is contained in a unique component of `T[S]`. -/
theorem existsUnique_compSets_superset [DecidableEq V] {T : SimpleGraph V} {S A : Finset V}
    (hA : IsSubtreeSet T A) (hAS : A ⊆ S) :
    ∃! K, K ∈ compSets T S ∧ A ⊆ K := by
  obtain ⟨u, huA⟩ := hA.1
  refine ⟨compOf T S u, ⟨mem_compSets_iff.mpr ⟨u, hAS huA, rfl⟩, ?_⟩, ?_⟩
  · intro v hvA
    obtain ⟨w⟩ := hA.2 ⟨u, huA⟩ ⟨v, hvA⟩
    refine mem_compOf_iff.mpr ⟨hAS huA, hAS hvA, ?_⟩
    let f : T.induce (A : Set V) →g T.induce (S : Set V) :=
      ⟨fun x ↦ ⟨x.1, hAS x.2⟩, fun h ↦ h⟩
    exact ⟨w.map f⟩
  · rintro K ⟨hK, hAK⟩
    exact (compOf_eq_of_mem_compSets hK (hAK huA)).symm

/-- If `S` itself is connected, then `compSets T S = {S}`. -/
theorem compSets_eq_singleton_of_isSubtreeSet [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    (hS : IsSubtreeSet T S) : compSets T S = {S} := by
  ext K
  simp only [Finset.mem_singleton, mem_compSets_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    ext v
    simp only [mem_compOf_iff]
    exact ⟨fun h ↦ h.2.1, fun hv ↦ ⟨hu, hv, hS.2 ⟨u, hu⟩ ⟨v, hv⟩⟩⟩
  · rintro rfl
    obtain ⟨u, hu⟩ := hS.1
    refine ⟨u, hu, ?_⟩
    ext v
    simp only [mem_compOf_iff]
    exact ⟨fun h ↦ h.2.1, fun hv ↦ ⟨hu, hv, hS.2 ⟨u, hu⟩ ⟨v, hv⟩⟩⟩

/-- No edge of `T` crosses between distinct components of `T[S]`. -/
theorem not_adj_of_mem_distinct_compSets [DecidableEq V] {T : SimpleGraph V} {S K₁ K₂ : Finset V}
    (h₁ : K₁ ∈ compSets T S) (h₂ : K₂ ∈ compSets T S) (hne : K₁ ≠ K₂)
    {u v : V} (hu : u ∈ K₁) (hv : v ∈ K₂) : ¬ T.Adj u v := by
  intro hadj
  have h1 : compOf T S u = K₁ := compOf_eq_of_mem_compSets h₁ hu
  have h2 : compOf T S v = K₂ := compOf_eq_of_mem_compSets h₂ hv
  have huS : u ∈ S := subset_of_mem_compSets h₁ hu
  have hvS : v ∈ S := subset_of_mem_compSets h₂ hv
  exact hne (h1.symm.trans ((compOf_eq_of_adj huS hvS hadj).trans h2))

/-- The set of neighbors of `A` inside `S` (vertices of `S \ A` adjacent to some vertex of `A`). -/
noncomputable def neighborsIn (T : SimpleGraph V) (S A : Finset V) : Finset V := by
  classical
  exact S.filter fun v ↦ v ∉ A ∧ ∃ u ∈ A, T.Adj u v

/-- Membership characterization for `neighborsIn T S A`. -/
theorem mem_neighborsIn_iff {T : SimpleGraph V} {S A : Finset V} {v : V} :
    v ∈ neighborsIn T S A ↔ v ∈ S ∧ v ∉ A ∧ ∃ u ∈ A, T.Adj u v := by
  classical
  simp [neighborsIn]

/-- Neighbors in `S` of a component `K` of `S \ Z` all belong to `Z`. -/
theorem neighborsIn_compSets_sdiff_subset [DecidableEq V] {T : SimpleGraph V}
    {S Z K : Finset V} (hK : K ∈ compSets T (S \ Z)) :
    neighborsIn T S K ⊆ Z := by
  intro v hv
  obtain ⟨hvS, hvK, u, huK, hadj⟩ := mem_neighborsIn_iff.mp hv
  by_contra hvZ
  have hvSZ : v ∈ S \ Z := Finset.mem_sdiff.mpr ⟨hvS, hvZ⟩
  have huSZ : u ∈ S \ Z := subset_of_mem_compSets hK huK
  have hKeq : compOf T (S \ Z) u = K := compOf_eq_of_mem_compSets hK huK
  have hvIn : v ∈ K := by
    rw [← hKeq]
    exact mem_compOf_iff.mpr ⟨huSZ, hvSZ, Adj.reachable hadj⟩
  exact hvK hvIn

/-- The vertex set of the unique path between `u` and `v` in a tree `T`. -/
noncomputable def treePathVerts [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (u v : V) : Finset V :=
  (hT.uniquePath u v).support.toFinset

/-- The open path `P_T(u, v)` between `u` and `v` in a tree `T` (excluding `u` and `v`). -/
noncomputable def openPath [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (u v : V) : Finset V :=
  ((treePathVerts T hT u v).erase u).erase v

/-- Membership in `treePathVerts`. -/
theorem mem_treePathVerts_iff [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) {u v w : V} :
    w ∈ treePathVerts T hT u v ↔ w ∈ (hT.uniquePath u v).support :=
  List.mem_toFinset

/-- Membership in `openPath`. -/
theorem mem_openPath_iff [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) {u v w : V} :
    w ∈ openPath T hT u v ↔ w ∈ (hT.uniquePath u v).support ∧ w ≠ u ∧ w ≠ v := by
  simp only [openPath, Finset.mem_erase, mem_treePathVerts_iff]
  tauto

/-- Symmetry of `treePathVerts`. -/
theorem treePathVerts_symm [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    treePathVerts T hT u v = treePathVerts T hT v u := by
  ext w
  rw [mem_treePathVerts_iff, mem_treePathVerts_iff, ← hT.uniquePath_reverse,
    Walk.support_reverse, List.mem_reverse]

/-- Symmetry of `openPath`. -/
theorem openPath_symm [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    openPath T hT u v = openPath T hT v u := by
  ext w
  rw [mem_openPath_iff, mem_openPath_iff, ← hT.uniquePath_reverse,
    Walk.support_reverse, List.mem_reverse]
  tauto

/-- `treePathVerts T hT u u = {u}`. -/
@[simp]
theorem treePathVerts_self [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) (u : V) :
    treePathVerts T hT u u = {u} := by
  ext w
  simp [mem_treePathVerts_iff]

/-- `openPath T hT u u = ∅`. -/
@[simp]
theorem openPath_self [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) (u : V) :
    openPath T hT u u = ∅ := by
  ext w
  simp [mem_openPath_iff]

/-- Both endpoints belong to `treePathVerts`. -/
theorem left_mem_treePathVerts [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    u ∈ treePathVerts T hT u v :=
  (mem_treePathVerts_iff hT).mpr (Walk.start_mem_support _)

/-- The second endpoint belongs to `treePathVerts`. -/
theorem right_mem_treePathVerts [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    v ∈ treePathVerts T hT u v :=
  (mem_treePathVerts_iff hT).mpr (Walk.end_mem_support _)

/-- Every subtree set `S` is path-convex: it contains the unique path between any two of its
vertices. -/
theorem treePathVerts_subset_of_isSubtreeSet [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    treePathVerts T hT u v ⊆ S := by
  obtain ⟨w⟩ := hS.2 ⟨u, hu⟩ ⟨v, hv⟩
  let p := w.toPath
  let emb : T.induce (S : Set V) ↪g T := SimpleGraph.Embedding.induce (S : Set V)
  have hp : (p.1.map emb.toHom).IsPath := p.2.map emb.injective
  have heq : p.1.map emb.toHom = hT.uniquePath u v := hT.uniquePath_eq_of_isPath hp
  intro x hx
  have hx' : x ∈ (p.1.map emb.toHom).support := by
    rw [mem_treePathVerts_iff] at hx
    rwa [heq]
  have hsupp : (p.1.map emb.toHom).support = p.1.support.map emb.toHom := Walk.support_map _ _
  rw [hsupp, List.mem_map] at hx'
  obtain ⟨⟨y, hyS⟩, _, rfl⟩ := hx'
  exact hyS

/-- If `u` and `v` are adjacent in `T`, `openPath T hT u v` is empty. -/
theorem openPath_of_adj [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (hadj : T.Adj u v) : openPath T hT u v = ∅ := by
  have hp : (Walk.cons hadj Walk.nil).IsPath := by
    simp [Walk.isPath_def, hadj.ne]
  have heq : hT.uniquePath u v = Walk.cons hadj Walk.nil :=
    (hT.uniquePath_eq_of_isPath hp).symm
  ext w
  simp only [mem_openPath_iff, heq, Walk.support_cons, Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false, Finset.notMem_empty, iff_false]
  tauto

/-- The minimal spanning subtree `T⟨A⟩` as a finset of vertices, wrapping `SimpleGraph.subtreeHull`
from `PaperLib.Combinatorics.SimpleGraph.SubtreeHull`. -/
noncomputable def subtreeSpan [Fintype V] (T : SimpleGraph V) (A : Finset V) : Finset V := by
  classical
  exact (T.subtreeHull (A : Set V)).verts.toFinset

/-- `A` is always a subset of `subtreeSpan T A`. -/
theorem subset_subtreeSpan [Fintype V] (T : SimpleGraph V) (A : Finset V) :
    A ⊆ subtreeSpan T A := by
  classical
  intro v hv
  rw [subtreeSpan, Set.mem_toFinset]
  exact T.subset_verts_subtreeHull (A : Set V) hv

/-- For nonempty `A`, `subtreeSpan T A` is a connected subtree set of `T`. -/
theorem isSubtreeSet_subtreeSpan [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {A : Finset V} (hA : A.Nonempty) : IsSubtreeSet T (subtreeSpan T A) := by
  classical
  have hsub : (T.subtreeHull (A : Set V)).IsSubtree := hT.isSubtree_subtreeHull hA.to_set
  have hconn := hsub.connected
  refine ⟨hA.mono (subset_subtreeSpan T A), ?_⟩
  have : Nonempty (subtreeSpan T A : Set V) :=
    ⟨⟨hA.choose, subset_subtreeSpan T A hA.choose_spec⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  have hu' : u ∈ (T.subtreeHull (A : Set V)).verts := by simpa [subtreeSpan] using hu
  have hv' : v ∈ (T.subtreeHull (A : Set V)).verts := by simpa [subtreeSpan] using hv
  obtain ⟨w⟩ := hconn ⟨u, hu'⟩ ⟨v, hv'⟩
  let f : (T.subtreeHull (A : Set V)).coe →g T.induce (subtreeSpan T A : Set V) :=
    ⟨fun x ↦ ⟨x.1, by simp [subtreeSpan]⟩,
      fun hxy ↦ (T.subtreeHull (A : Set V)).adj_sub hxy⟩
  exact ⟨w.map f⟩

/-- Minimality of `subtreeSpan T A`: any subtree set `H` containing `A` contains
`subtreeSpan T A`. -/
theorem subtreeSpan_subset_of_isSubtreeSet [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {A H : Finset V} (hH : IsSubtreeSet T H) (hAH : A ⊆ H) :
    subtreeSpan T A ⊆ H := by
  classical
  let Hsub : T.Subgraph := (⊤ : T.Subgraph).induce (H : Set V)
  have hHsub : Hsub.IsSubtree := by
    rw [Subgraph.isSubtree_iff_connected_of_isAcyclic hT.isAcyclic]
    have : Nonempty Hsub.verts := ⟨⟨hH.1.choose, hH.1.choose_spec⟩⟩
    have hpre : Hsub.coe.Preconnected := by
      intro ⟨u, hu⟩ ⟨v, hv⟩
      obtain ⟨w⟩ := hH.2 ⟨u, hu⟩ ⟨v, hv⟩
      let f : T.induce (H : Set V) →g Hsub.coe :=
        ⟨fun x ↦ ⟨x.1, x.2⟩, fun {x y} hxy ↦ ⟨x.2, y.2, hxy⟩⟩
      exact ⟨w.map f⟩
    exact ⟨⟨hpre⟩⟩
  have hle : T.subtreeHull (A : Set V) ≤ Hsub :=
    SimpleGraph.subtreeHull_le_of_isSubtree hHsub (Finset.coe_subset.mpr hAH)
  intro v hv
  rw [subtreeSpan, Set.mem_toFinset] at hv
  exact hle.1 hv

/-- `subtreeSpan` is monotone in `A`. -/
theorem subtreeSpan_mono [Fintype V] {T : SimpleGraph V} {A B : Finset V} (hAB : A ⊆ B) :
    subtreeSpan T A ⊆ subtreeSpan T B := by
  classical
  intro v hv
  rw [subtreeSpan, Set.mem_toFinset] at hv ⊢
  exact (SimpleGraph.subtreeHull_mono (Finset.coe_subset.mpr hAB)).1 hv

/-- `subtreeSpan T {u} = {u}`. -/
@[simp]
theorem subtreeSpan_singleton [Fintype V] (T : SimpleGraph V) (u : V) :
    subtreeSpan T {u} = {u} := by
  classical
  ext v
  simp [subtreeSpan]

/-- Open path between two vertex sets `P_T(V₁, V₂) = T⟨V₁ ∪ V₂⟩ \ (V₁ ∪ V₂)`. -/
noncomputable def openPathSets [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    (V₁ V₂ : Finset V) : Finset V :=
  subtreeSpan T (V₁ ∪ V₂) \ (V₁ ∪ V₂)

end SubtreeAndComponents

section DecisionTreeDefs

variable {V : Type*}

/-- A rooted search/decision tree whose internal and leaf nodes are labeled by queried vertices. -/
inductive SearchTree (V : Type*) where
  | node (query : V) (children : List (SearchTree V)) : SearchTree V

namespace SearchTree

/-- Structural induction principle for `SearchTree`. -/
theorem ind {P : SearchTree V → Prop}
    (h : ∀ q cs, (∀ c ∈ cs, P c) → P (.node q cs)) (D : SearchTree V) : P D := by
  match D with
  | .node q cs =>
    exact h q cs fun c hc ↦ ind h c
termination_by sizeOf D
decreasing_by
  have := List.sizeOf_lt_of_mem hc
  simp only [node.sizeOf_spec]
  omega

/-- The root query vertex of a `SearchTree`. -/
@[expose] def root : SearchTree V → V
  | .node q _ => q

/-- Equation lemma for `SearchTree.root` on `.node`. -/
theorem root_node (q : V) (cs : List (SearchTree V)) : (SearchTree.node q cs).root = q := rfl

/-- The immediate child subtrees of the root of a `SearchTree`. -/
@[expose] def children : SearchTree V → List (SearchTree V)
  | .node _ cs => cs

mutual
/-- The finset of all vertices appearing in a `SearchTree`. -/
def verts [DecidableEq V] : SearchTree V → Finset V
  | .node q cs => insert q (vertsList cs)

/-- Union of vertex sets of a list of `SearchTree`s. -/
def vertsList [DecidableEq V] : List (SearchTree V) → Finset V
  | [] => ∅
  | c :: cs => verts c ∪ vertsList cs
end

/-- Unfolding `verts` on `.node q cs`. -/
@[simp]
theorem verts_node [DecidableEq V] (q : V) (cs : List (SearchTree V)) :
    (SearchTree.node q cs).verts = insert q (vertsList cs) := by
  rw [verts]

/-- Unfolding `vertsList` on `[]`. -/
@[simp]
theorem vertsList_nil [DecidableEq V] : vertsList ([] : List (SearchTree V)) = ∅ := by
  rw [vertsList]

/-- Unfolding `vertsList` on `c :: cs`. -/
@[simp]
theorem vertsList_cons [DecidableEq V] (c : SearchTree V) (cs : List (SearchTree V)) :
    vertsList (c :: cs) = c.verts ∪ vertsList cs := by
  rw [vertsList]

/-- Membership in `vertsList`. -/
theorem mem_vertsList_iff [DecidableEq V] {cs : List (SearchTree V)} {v : V} :
    v ∈ vertsList cs ↔ ∃ c ∈ cs, v ∈ c.verts := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih]

/-- Membership in `verts` of `.node q cs`. -/
theorem mem_verts_node_iff [DecidableEq V] {q : V} {cs : List (SearchTree V)} {v : V} :
    v ∈ (SearchTree.node q cs).verts ↔ v = q ∨ ∃ c ∈ cs, v ∈ c.verts := by
  simp [mem_vertsList_iff]

/-- The root always belongs to `verts`. -/
theorem root_mem_verts [DecidableEq V] (D : SearchTree V) : D.root ∈ D.verts := by
  cases D with
  | node q cs => simp [root]

/-- `D.verts` is always nonempty. -/
theorem verts_nonempty [DecidableEq V] (D : SearchTree V) : D.verts.Nonempty :=
  ⟨D.root, D.root_mem_verts⟩

mutual
/-- Maximum number of queries along any root-to-node path in `D`. -/
def depth : SearchTree V → ℕ
  | .node _ cs => 1 + depthList cs

/-- Maximum depth over a list of child `SearchTree`s (`0` if empty). -/
def depthList : List (SearchTree V) → ℕ
  | [] => 0
  | c :: cs => max (depth c) (depthList cs)
end

/-- Unfolding `depth` on `.node q cs`. -/
@[simp]
theorem depth_node (q : V) (cs : List (SearchTree V)) :
    (SearchTree.node q cs).depth = 1 + depthList cs := by
  rw [depth]

/-- Unfolding `depthList` on `[]`. -/
@[simp]
theorem depthList_nil : depthList ([] : List (SearchTree V)) = 0 := by
  rw [depthList]

/-- Unfolding `depthList` on `c :: cs`. -/
@[simp]
theorem depthList_cons (c : SearchTree V) (cs : List (SearchTree V)) :
    depthList (c :: cs) = max c.depth (depthList cs) := by
  rw [depthList]

/-- Every `SearchTree` has depth at least `1`. -/
theorem one_le_depth (D : SearchTree V) : 1 ≤ D.depth := by
  cases D with
  | node q cs => simp

/-- Every child has depth at most `depthList cs`. -/
theorem depth_le_depthList {c : SearchTree V} {cs : List (SearchTree V)} (hc : c ∈ cs) :
    c.depth ≤ depthList cs := by
  induction cs with
  | nil => simp at hc
  | cons a cs ih =>
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

/-- Upper bound characterization for `depthList`. -/
theorem depthList_le_iff {cs : List (SearchTree V)} {m : ℕ} :
    depthList cs ≤ m ↔ ∀ c ∈ cs, c.depth ≤ m := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    simp only [depthList_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- No vertex appears more than once in `D`. -/
def NodupVerts [DecidableEq V] : SearchTree V → Prop
  | .node q cs =>
    q ∉ vertsList cs ∧
    (∀ c ∈ cs, c.NodupVerts) ∧
    cs.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.verts c₂.verts)

/-- Unfolding `NodupVerts` on `.node q cs`. -/
theorem nodupVerts_node_iff [DecidableEq V] {q : V} {cs : List (SearchTree V)} :
    (SearchTree.node q cs).NodupVerts ↔
      q ∉ vertsList cs ∧ (∀ c ∈ cs, c.NodupVerts) ∧
      cs.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.verts c₂.verts) := by
  rw [NodupVerts]

mutual
/-- Sequence of queries from the root of `D` to target `x` (`none` if `x ∉ D.verts`). -/
def queryPath [DecidableEq V] : SearchTree V → V → Option (List V)
  | .node q cs, x =>
    if x = q then some [q]
    else (queryPathList cs x).map (q :: ·)

/-- Search children in order for a query path to `x`. -/
def queryPathList [DecidableEq V] : List (SearchTree V) → V → Option (List V)
  | [], _ => none
  | c :: cs, x =>
    match queryPath c x with
    | some p => some p
    | none => queryPathList cs x
end

/-- `queryPath` succeeds iff `x ∈ D.verts`. -/
theorem queryPath_isSome_iff [DecidableEq V] (D : SearchTree V) (x : V) :
    (D.queryPath x).isSome ↔ x ∈ D.verts := by
  induction D using SearchTree.ind with
  | h q cs ih =>
    by_cases hxq : x = q
    · subst hxq; simp [queryPath]
    · simp only [queryPath, hxq, ↓reduceIte, Option.isSome_map, mem_verts_node_iff, false_or]
      induction cs with
      | nil => simp [queryPathList]
      | cons c cs ihL =>
        simp only [queryPathList, List.mem_cons, exists_eq_or_imp]
        have hc := ih c List.mem_cons_self
        have hrest := ihL (fun d hd ↦ ih d (List.mem_cons_of_mem _ hd))
        cases hq : c.queryPath x with
        | none =>
          rw [hq] at hc
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff] at hc
          simpa [hc] using hrest
        | some p =>
          rw [hq] at hc
          simp only [Option.isSome_some, true_iff] at hc
          simp [hc]

/-- If `x ∉ D.verts`, then `D.queryPath x = none`. -/
theorem queryPath_eq_none_of_notMem [DecidableEq V] {D : SearchTree V} {x : V}
    (hx : x ∉ D.verts) : D.queryPath x = none := by
  rw [← Option.not_isSome_iff_eq_none, queryPath_isSome_iff]
  exact hx

/-- If `D` has no duplicate vertices and `c ∈ cs` contains `x`, then `queryPath (.node q cs) x`
equals `(c.queryPath x).map (q :: ·)`. -/
theorem queryPath_node_of_mem_child [DecidableEq V] {q : V} {cs : List (SearchTree V)}
    (hnodup : (SearchTree.node q cs).NodupVerts) {c : SearchTree V} (hc : c ∈ cs)
    {x : V} (hx : x ∈ c.verts) :
    (SearchTree.node q cs).queryPath x = (c.queryPath x).map (q :: ·) := by
  obtain ⟨hqnot, _, hpair⟩ := nodupVerts_node_iff.mp hnodup
  have hxq : x ≠ q := fun h ↦ hqnot (mem_vertsList_iff.mpr ⟨c, hc, h ▸ hx⟩)
  simp only [queryPath, hxq, ↓reduceIte]
  congr 1
  have hlist : ∀ l : List (SearchTree V),
      l.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.verts c₂.verts) → c ∈ l →
      queryPathList l x = c.queryPath x := by
    intro l hpr hcl
    induction l with
    | nil => simp at hcl
    | cons a l ih =>
      rw [List.pairwise_cons] at hpr
      rcases List.mem_cons.mp hcl with rfl | hmem
      · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((queryPath_isSome_iff c x).mpr hx)
        simp only [queryPathList, hp]
      · have hxa : x ∉ a.verts := Finset.disjoint_right.mp (hpr.1 c hmem) hx
        simp only [queryPathList, queryPath_eq_none_of_notMem hxa]
        exact ih hpr.2 hmem
  exact hlist cs hpair hc

/-- Every query on `D.queryPath x` belongs to `D.verts`, and `queryPath` has no duplicates under
`NodupVerts`. -/
theorem queryPath_mem_verts_and_nodup [DecidableEq V] {D : SearchTree V} (hnodup : D.NodupVerts)
    {x : V} {p : List V} (hp : D.queryPath x = some p) :
    (∀ v ∈ p, v ∈ D.verts) ∧ p.Nodup ∧ x ∈ p ∧ p.length ≤ D.depth := by
  induction D using SearchTree.ind generalizing p with
  | h q cs ih =>
    obtain ⟨hqnot, hcsnd, _⟩ := nodupVerts_node_iff.mp hnodup
    by_cases hxq : x = q
    · subst hxq
      simp only [queryPath, ↓reduceIte, Option.some.injEq] at hp
      subst hp
      refine ⟨fun v hv ↦ ?_, List.nodup_singleton _, List.mem_singleton_self _, by simp⟩
      simp only [List.mem_singleton] at hv
      subst hv; simp
    · simp only [queryPath, hxq, ↓reduceIte, Option.map_eq_some_iff] at hp
      obtain ⟨p', hp', rfl⟩ := hp
      have hxV : x ∈ (SearchTree.node q cs).verts :=
        (queryPath_isSome_iff _ _).mp (by simp [queryPath, hxq, hp'])
      obtain rfl | ⟨c, hc, hxc⟩ := mem_verts_node_iff.mp hxV
      · exact absurd rfl hxq
      have hcp : c.queryPath x = some p' := by
        have h1 := queryPath_node_of_mem_child hnodup hc hxc
        simp only [queryPath, hxq, ↓reduceIte] at h1
        rw [hp'] at h1
        cases hc' : c.queryPath x with
        | none => rw [hc'] at h1; simp at h1
        | some p'' =>
          rw [hc'] at h1
          simp only [Option.map_some, Option.some.injEq, List.cons.injEq, true_and] at h1
          rw [h1]
      obtain ⟨hsub, hnd, hxm, hlen⟩ := ih c hc (hcsnd c hc) hcp
      refine ⟨?_, ?_, List.mem_cons_of_mem _ hxm, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · simp
        · exact mem_verts_node_iff.mpr (Or.inr ⟨c, hc, hsub v hv'⟩)
      · rw [List.nodup_cons]
        refine ⟨fun hqp ↦ hqnot (mem_vertsList_iff.mpr ⟨c, hc, hsub q hqp⟩), hnd⟩
      · simp only [List.length_cons, depth_node]
        have hcle := depth_le_depthList hc
        omega

/-- Querying the root of `D` immediately returns `[q]`. -/
@[simp]
theorem queryPath_self [DecidableEq V] (q : V) (cs : List (SearchTree V)) :
    (SearchTree.node q cs).queryPath q = some [q] := by
  simp [queryPath]

/-- Total query cost along the root-to-`x` path in `D`. -/
def pathCost [DecidableEq V] (c : V → ℝ) (D : SearchTree V) (x : V) : ℝ :=
  ((D.queryPath x).getD []).foldr (fun q acc ↦ c q + acc) 0

/-- Expansion of `pathCost` as a fold over `queryPath`. -/
theorem pathCost_eq_foldr [DecidableEq V] (c : V → ℝ) (D : SearchTree V) (x : V) :
    D.pathCost c x = ((D.queryPath x).getD []).foldr (fun q acc ↦ c q + acc) 0 := by rfl

/-- Evaluation of `pathCost` when `D.queryPath x = some p`. -/
theorem pathCost_of_queryPath [DecidableEq V] {c : V → ℝ} {D : SearchTree V} {x : V} {p : List V}
    (hp : D.queryPath x = some p) :
    D.pathCost c x = p.foldr (fun q acc ↦ c q + acc) 0 := by
  simp [pathCost, hp]

/-- Sum of `c` along a list equals `Finset.sum` when the list is `Nodup`. -/
theorem foldr_add_eq_finset_sum [DecidableEq V] (c : V → ℝ) {l : List V} (hl : l.Nodup) :
    l.foldr (fun q acc ↦ c q + acc) 0 = ∑ q ∈ l.toFinset, c q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have ha : a ∉ l.toFinset := by simpa using hl.1
    simp only [List.foldr_cons, List.toFinset_cons, Finset.sum_insert ha, ih hl.2]

/-- Worst-case cost `COST_D(c) = max_{x ∈ V(D)} ∑_{q ∈ Q_D(x)} c(q)`. -/
noncomputable def cost [DecidableEq V] (c : V → ℝ) (D : SearchTree V) : ℝ :=
  D.verts.sup' D.verts_nonempty (D.pathCost c)

/-- Every vertex `x ∈ D.verts` has `D.pathCost c x ≤ D.cost c`. -/
theorem pathCost_le_cost [DecidableEq V] {c : V → ℝ} {D : SearchTree V} {x : V}
    (hx : x ∈ D.verts) : D.pathCost c x ≤ D.cost c :=
  Finset.le_sup' (D.pathCost c) hx

/-- `D.cost c ≤ B` iff every `x ∈ D.verts` satisfies `D.pathCost c x ≤ B`. -/
theorem cost_le_iff [DecidableEq V] {c : V → ℝ} {D : SearchTree V} {B : ℝ} :
    D.cost c ≤ B ↔ ∀ x ∈ D.verts, D.pathCost c x ≤ B :=
  Finset.sup'_le_iff D.verts_nonempty (D.pathCost c)

/-- `D.cost c` is attained at some vertex `x ∈ D.verts`. -/
theorem exists_mem_verts_pathCost_eq_cost [DecidableEq V] (c : V → ℝ) (D : SearchTree V) :
    ∃ x ∈ D.verts, D.pathCost c x = D.cost c := by
  obtain ⟨x, hx, h⟩ := Finset.exists_mem_eq_sup' D.verts_nonempty (D.pathCost c)
  exact ⟨x, hx, h.symm⟩

/-- Recursive cost formula for `SearchTree.cost` under `NodupVerts`. -/
theorem cost_node [DecidableEq V] {c : V → ℝ} {q : V} {cs : List (SearchTree V)}
    (hnodup : (SearchTree.node q cs).NodupVerts) :
    (SearchTree.node q cs).cost c = c q + cs.foldr (fun d acc ↦ max (d.cost c) acc) 0 := by
  have hfold_nonneg :
      ∀ l : List (SearchTree V), 0 ≤ l.foldr (fun d acc ↦ max (d.cost c) acc) 0 := by
    intro l
    induction l with
    | nil => exact le_rfl
    | cons a l ih => exact le_trans ih (le_max_right _ _)
  have hle_fold : ∀ {l : List (SearchTree V)} {d : SearchTree V},
      d ∈ l → d.cost c ≤ l.foldr (fun d acc ↦ max (d.cost c) acc) 0 := by
    intro l d hd
    induction l with
    | nil => simp at hd
    | cons a l ih =>
      rcases List.mem_cons.mp hd with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (ih hmem) (le_max_right _ _)
  apply le_antisymm
  · rw [cost_le_iff]
    intro x hx
    rcases mem_verts_node_iff.mp hx with rfl | ⟨d, hd, hxd⟩
    · simp only [pathCost, queryPath, ↓reduceIte, Option.getD_some, List.foldr_cons,
        List.foldr_nil, add_zero]
      linarith [hfold_nonneg cs]
    · have hqp := queryPath_node_of_mem_child hnodup hd hxd
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((queryPath_isSome_iff d x).mpr hxd)
      have hpc : (SearchTree.node q cs).pathCost c x = c q + d.pathCost c x := by
        simp [pathCost, hqp, hp]
      rw [hpc]
      have := le_trans (pathCost_le_cost (c := c) hxd) (hle_fold hd)
      linarith
  · have hcase : ∀ l : List (SearchTree V), (∀ d ∈ l, d ∈ cs) →
        c q + l.foldr (fun d acc ↦ max (d.cost c) acc) 0 ≤ (SearchTree.node q cs).cost c := by
      intro l hl
      induction l with
      | nil =>
        have hq : q ∈ (SearchTree.node q cs).verts := by simp
        have hpc : (SearchTree.node q cs).pathCost c q = c q := by
          simp [pathCost, queryPath]
        simpa [hpc] using pathCost_le_cost (c := c) hq
      | cons a l ih =>
        have ha : a ∈ cs := hl a List.mem_cons_self
        have hrest := ih (fun d hd ↦ hl d (List.mem_cons_of_mem _ hd))
        simp only [List.foldr_cons, add_max]
        apply max_le _ hrest
        obtain ⟨x, hxa, hxEq⟩ := exists_mem_verts_pathCost_eq_cost c a
        have hqp := queryPath_node_of_mem_child hnodup ha hxa
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((queryPath_isSome_iff a x).mpr hxa)
        have hpc : (SearchTree.node q cs).pathCost c x = c q + a.cost c := by
          rw [← hxEq]
          simp [pathCost, hqp, hp]
        rw [← hpc]
        exact pathCost_le_cost (mem_verts_node_iff.mpr (Or.inr ⟨a, ha, hxa⟩))
    exact hcase cs (fun _ h ↦ h)

/-- Cost of a single-node search tree `.node q []` is `c q`. -/
@[simp]
theorem cost_singleton [DecidableEq V] (c : V → ℝ) (q : V) :
    (SearchTree.node q []).cost c = c q := by
  simp [cost, pathCost, queryPath]

/-- Upper bound on `cost` in terms of `depth` and maximum vertex cost. -/
theorem cost_le_depth_mul_max [DecidableEq V] {c : V → ℝ} {D : SearchTree V}
    (hnodup : D.NodupVerts) {M : ℝ} (hM : ∀ v ∈ D.verts, c v ≤ M) (hM0 : 0 ≤ M) :
    D.cost c ≤ D.depth * M := by
  rw [cost_le_iff]
  intro x hx
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((queryPath_isSome_iff D x).mpr hx)
  obtain ⟨hsub, _, _, hlen⟩ := queryPath_mem_verts_and_nodup hnodup hp
  have hfold : ∀ l : List V, (∀ v ∈ l, c v ≤ M) →
      l.foldr (fun q acc ↦ c q + acc) 0 ≤ (l.length : ℝ) * M := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ha := hl a List.mem_cons_self
      have hih := ih (fun v hv ↦ hl v (List.mem_cons_of_mem _ hv))
      linarith
  have hpc : D.pathCost c x = p.foldr (fun q acc ↦ c q + acc) 0 := by
    simp [pathCost, hp]
  rw [hpc]
  refine le_trans (hfold p (fun v hv ↦ hM v (hsub v hv))) ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) hM0

/-- Uniform cost equals `depth * a`. -/
theorem cost_const [DecidableEq V] (a : ℝ) (ha : 0 ≤ a) {D : SearchTree V}
    (hnodup : D.NodupVerts) : D.cost (fun _ ↦ a) = D.depth * a := by
  induction D using SearchTree.ind with
  | h q cs ih =>
    rw [cost_node hnodup, depth_node, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    congr 1
    have hcsnd := (nodupVerts_node_iff.mp hnodup).2.1
    have hcs : ∀ l : List (SearchTree V),
        (∀ d ∈ l, d.cost (fun _ ↦ a) = (d.depth : ℝ) * a) →
        l.foldr (fun d acc ↦ max (d.cost fun _ ↦ a) acc) 0 = (depthList l : ℝ) * a := by
      intro l hl
      induction l with
      | nil => simp
      | cons d l ihL =>
        simp only [List.foldr_cons, depthList_cons, Nat.cast_max]
        rw [hl d List.mem_cons_self, ihL (fun e he ↦ hl e (List.mem_cons_of_mem _ he))]
        exact (max_mul_of_nonneg _ _ ha).symm
    exact hcs cs (fun d hd ↦ ih d hd (hcsnd d hd))

/-- `cost` is monotone in the cost function `c`. -/
theorem cost_mono [DecidableEq V] {c₁ c₂ : V → ℝ} {D : SearchTree V}
    (hnodup : D.NodupVerts) (hle : ∀ v ∈ D.verts, c₁ v ≤ c₂ v) :
    D.cost c₁ ≤ D.cost c₂ := by
  rw [cost_le_iff]
  intro x hx
  refine le_trans ?_ (pathCost_le_cost (c := c₂) hx)
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((queryPath_isSome_iff D x).mpr hx)
  obtain ⟨hsub, _, _, _⟩ := queryPath_mem_verts_and_nodup hnodup hp
  simp only [pathCost, hp, Option.getD_some]
  have hfold : ∀ l : List V, (∀ v ∈ l, c₁ v ≤ c₂ v) →
      l.foldr (fun q acc ↦ c₁ q + acc) 0 ≤ l.foldr (fun q acc ↦ c₂ q + acc) 0 := by
    intro l hl
    induction l with
    | nil => exact le_rfl
    | cons a l ih =>
      simp only [List.foldr_cons]
      exact add_le_add (hl a List.mem_cons_self) (ih (fun v hv ↦ hl v (List.mem_cons_of_mem _ hv)))
  exact hfold p (fun v hv ↦ hle v (hsub v hv))

/-- Scaling the cost function by `α ≥ 0` scales `D.cost` by `α`. -/
theorem cost_scale [DecidableEq V] (α : ℝ) (hα : 0 ≤ α) (c : V → ℝ) (D : SearchTree V) :
    D.cost (fun v ↦ α * c v) = α * D.cost c := by
  have hfold : ∀ l : List V,
      l.foldr (fun q acc ↦ α * c q + acc) 0 = α * l.foldr (fun q acc ↦ c q + acc) 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.foldr_cons, ih]; ring
  have hpc : ∀ x, D.pathCost (fun v ↦ α * c v) x = α * D.pathCost c x := fun x ↦ by
    simp only [pathCost, hfold]
  apply le_antisymm
  · rw [cost_le_iff]
    intro x hx
    rw [hpc]
    exact mul_le_mul_of_nonneg_left (pathCost_le_cost hx) hα
  · obtain ⟨x, hx, hxEq⟩ := exists_mem_verts_pathCost_eq_cost c D
    rw [← hxEq, ← hpc]
    exact pathCost_le_cost hx

/-- `u` is a parent of `v` in `D` (with `u ≠ v`). -/
inductive HasParentChild : SearchTree V → V → V → Prop where
  | direct {q : V} {cs : List (SearchTree V)} {c : SearchTree V}
      (hc : c ∈ cs) (hne : q ≠ c.root) : HasParentChild (.node q cs) q c.root
  | child {q : V} {cs : List (SearchTree V)} {c : SearchTree V} {u v : V}
      (hc : c ∈ cs) (h : HasParentChild c u v) : HasParentChild (.node q cs) u v

/-- `HasParentChild` implies distinct endpoints. -/
theorem HasParentChild.ne {D : SearchTree V} {u v : V} (h : D.HasParentChild u v) : u ≠ v := by
  induction h with
  | direct _ hne => exact hne
  | child _ _ ih => exact ih

/-- `HasParentChild` is irreflexive. -/
theorem not_hasParentChild_self {D : SearchTree V} {v : V} (h : D.HasParentChild v v) : False :=
  h.ne rfl

/-- The undirected graph underlying a `SearchTree` (edges connect each node to its children). -/
def toGraph (D : SearchTree V) : SimpleGraph V where
  Adj u v := D.HasParentChild u v ∨ D.HasParentChild v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ hv ↦ hv.elim not_hasParentChild_self not_hasParentChild_self⟩

/-- Rooted subtree relation: `D'` is a subtree of `D` containing `D.root`. -/
def IsRootedSubtree : SearchTree V → SearchTree V → Prop
  | .node q' cs', .node q cs =>
    q' = q ∧
    (∀ c' ∈ cs', ∃ c ∈ cs, c'.IsRootedSubtree c) ∧
    (cs'.Pairwise fun c₁ c₂ ↦ c₁.root ≠ c₂.root)

/-- Unfolding `IsRootedSubtree` on `.node` constructors. -/
theorem isRootedSubtree_node_iff {q' q : V} {cs' cs : List (SearchTree V)} :
    (SearchTree.node q' cs').IsRootedSubtree (.node q cs) ↔
      q' = q ∧ (∀ c' ∈ cs', ∃ c ∈ cs, c'.IsRootedSubtree c) ∧
      (cs'.Pairwise fun c₁ c₂ ↦ c₁.root ≠ c₂.root) := by
  rw [IsRootedSubtree]

/-- Reflexivity of `IsRootedSubtree` for trees with `NodupVerts`. -/
theorem IsRootedSubtree.refl [DecidableEq V] {D : SearchTree V} (hnodup : D.NodupVerts) :
    D.IsRootedSubtree D := by
  induction D using SearchTree.ind with
  | h q cs ih =>
    obtain ⟨_, hcsnd, hpair⟩ := nodupVerts_node_iff.mp hnodup
    rw [isRootedSubtree_node_iff]
    refine ⟨rfl, fun c hc ↦ ⟨c, hc, ih c hc (hcsnd c hc)⟩, ?_⟩
    exact hpair.imp fun {c₁ c₂} hdisj heq ↦ by
      have h1 : c₁.root ∈ c₁.verts := c₁.root_mem_verts
      rw [heq] at h1
      exact Finset.disjoint_left.mp hdisj h1 c₂.root_mem_verts

end SearchTree

/-- Validity of a decision tree `D` for a subtree set `S` of `T` (Section 2.2):
at each query `q ∈ S`, the children of `q` correspond bijectively to the connected components
of `T[S \ {q}]`. -/
def IsDecisionTree [DecidableEq V] (T : SimpleGraph V) (S : Finset V) : SearchTree V → Prop
  | .node q cs =>
    q ∈ S ∧
    (∀ c ∈ cs, c.verts ∈ compSets T (S.erase q) ∧ IsDecisionTree T c.verts c) ∧
    (cs.map SearchTree.verts).Nodup ∧
    (∀ K ∈ compSets T (S.erase q), ∃ c ∈ cs, c.verts = K)

/-- Unfolding `IsDecisionTree` on `.node q cs`. -/
theorem isDecisionTree_node_iff [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    {q : V} {cs : List (SearchTree V)} :
    IsDecisionTree T S (.node q cs) ↔
      q ∈ S ∧
      (∀ c ∈ cs, c.verts ∈ compSets T (S.erase q) ∧ IsDecisionTree T c.verts c) ∧
      (cs.map SearchTree.verts).Nodup ∧
      (∀ K ∈ compSets T (S.erase q), ∃ c ∈ cs, c.verts = K) := by
  rw [IsDecisionTree]

/-- Every valid decision tree for `S` has vertex set equal to `S`. -/
theorem IsDecisionTree.verts_eq [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    {D : SearchTree V} (hD : IsDecisionTree T S D) : D.verts = S := by
  cases D with
  | node q cs =>
    obtain ⟨hqS, hcs, _, hcov⟩ := isDecisionTree_node_iff.mp hD
    ext v
    simp only [SearchTree.mem_verts_node_iff]
    constructor
    · rintro (rfl | ⟨c, hc, hvc⟩)
      · exact hqS
      · exact Finset.erase_subset q S (subset_of_mem_compSets (hcs c hc).1 hvc)
    · intro hvS
      by_cases hvq : v = q
      · exact Or.inl hvq
      · right
        have hvE : v ∈ S.erase q := Finset.mem_erase.mpr ⟨hvq, hvS⟩
        have hK : compOf T (S.erase q) v ∈ compSets T (S.erase q) :=
          mem_compSets_iff.mpr ⟨v, hvE, rfl⟩
        obtain ⟨c, hc, hcEq⟩ := hcov _ hK
        exact ⟨c, hc, hcEq ▸ mem_compOf_self hvE⟩

/-- Every valid decision tree has no duplicate vertices. -/
theorem IsDecisionTree.nodupVerts [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    {D : SearchTree V} (hD : IsDecisionTree T S D) : D.NodupVerts := by
  induction D using SearchTree.ind generalizing S with
  | h q cs ih =>
    obtain ⟨_, hcs, hnd, _⟩ := isDecisionTree_node_iff.mp hD
    rw [SearchTree.nodupVerts_node_iff]
    refine ⟨?_, fun c hc ↦ ih c hc (hcs c hc).2, ?_⟩
    · intro hq
      obtain ⟨c, hc, hqc⟩ := SearchTree.mem_vertsList_iff.mp hq
      have := subset_of_mem_compSets (hcs c hc).1 hqc
      exact (Finset.mem_erase.mp this).1 rfl
    · have hpair : cs.Pairwise (fun c₁ c₂ ↦ c₁.verts ≠ c₂.verts) :=
        List.pairwise_map.mp hnd
      have haux : ∀ l : List (SearchTree V),
          (∀ c ∈ l, c.verts ∈ compSets T (S.erase q)) →
          l.Pairwise (fun c₁ c₂ ↦ c₁.verts ≠ c₂.verts) →
          l.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.verts c₂.verts) := by
        intro l hl hp
        induction l with
        | nil => exact List.Pairwise.nil
        | cons a l ihL =>
          rw [List.pairwise_cons] at hp ⊢
          refine ⟨fun b hb ↦ ?_, ihL (fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)) hp.2⟩
          exact disjoint_of_mem_compSets (hl a List.mem_cons_self)
            (hl b (List.mem_cons_of_mem _ hb)) (hp.1 b hb)
      exact haux cs (fun c hc ↦ (hcs c hc).1) hpair

/-- Every valid decision tree for `S` certifies `S.Nonempty`. -/
theorem IsDecisionTree.nonempty [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    {D : SearchTree V} (hD : IsDecisionTree T S D) : S.Nonempty := by
  cases D with
  | node q cs => exact ⟨q, (isDecisionTree_node_iff.mp hD).1⟩

/-- A single-node tree `.node q []` is a valid decision tree for `{q}`. -/
theorem isDecisionTree_singleton [DecidableEq V] (T : SimpleGraph V) (q : V) :
    IsDecisionTree T {q} (.node q []) := by
  rw [isDecisionTree_node_iff]
  refine ⟨Finset.mem_singleton_self q, by simp, by simp, ?_⟩
  intro K hK
  simp only [Finset.erase_singleton, compSets, Finset.image_empty, Finset.notMem_empty] at hK

/-- Any finite nonempty subtree set admits at least one valid decision tree (by strong induction
on cardinality). -/
theorem exists_isDecisionTree [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    (hS : S.Nonempty) : ∃ D : SearchTree V, IsDecisionTree T S D := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    obtain ⟨q, hqS⟩ := hS
    have hlt : ∀ K ∈ compSets T (S.erase q), K.card < n := by
      intro K hK
      have hsub : K ⊆ S.erase q := subset_of_mem_compSets hK
      have hle : K.card ≤ (S.erase q).card := Finset.card_le_card hsub
      have her : (S.erase q).card < S.card := Finset.card_erase_lt_of_mem hqS
      omega
    have hDT : ∀ K : Finset V, K ∈ compSets T (S.erase q) →
        ∃ D : SearchTree V, IsDecisionTree T K D := fun K hK ↦
      ih K.card (hlt K hK) K (isSubtreeSet_of_mem_compSets hK).1 rfl
    classical
    let compList : List (Finset V) := (compSets T (S.erase q)).toList
    let cs : List (SearchTree V) := compList.attach.map fun ⟨K, hK⟩ ↦
      (hDT K (Finset.mem_toList.mp hK)).choose
    refine ⟨.node q cs, ?_⟩
    rw [isDecisionTree_node_iff]
    refine ⟨hqS, ?_, ?_, ?_⟩
    · intro c hc
      simp only [cs, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hc
      obtain ⟨K, hK, rfl⟩ := hc
      have hKm : K ∈ compSets T (S.erase q) := Finset.mem_toList.mp hK
      have hspec := (hDT K hKm).choose_spec
      rw [hspec.verts_eq]
      exact ⟨hKm, hspec⟩
    · have hmap : cs.map SearchTree.verts = compList := by
        simp only [cs, List.map_map]
        have hEq : (fun x : { K // K ∈ compList } ↦
            ((hDT x.1 (Finset.mem_toList.mp x.2)).choose).verts) = Subtype.val := by
          funext ⟨K, hK⟩
          exact ((hDT K (Finset.mem_toList.mp hK)).choose_spec).verts_eq
        rw [show SearchTree.verts ∘ (fun x : { K // K ∈ compList } ↦
            (hDT x.1 (Finset.mem_toList.mp x.2)).choose) = Subtype.val from hEq]
        simp
      rw [hmap]
      exact Finset.nodup_toList _
    · intro K hK
      have hKm : K ∈ compList := Finset.mem_toList.mpr hK
      refine ⟨(hDT K hK).choose, ?_, ((hDT K hK).choose_spec).verts_eq⟩
      simp only [cs, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      exact ⟨K, hKm, rfl⟩

/-- A partial decision tree `D'` for `(T, S)` is a rooted subtree of some full decision tree `D`
for `(T, S)` (Section 2.2, line 220). -/
def IsPartialDecisionTree [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    (D' : SearchTree V) : Prop :=
  ∃ D : SearchTree V, IsDecisionTree T S D ∧ D'.IsRootedSubtree D

/-- Every rooted subtree of a `NodupVerts` tree has `NodupVerts` and subset `verts`. -/
theorem SearchTree.IsRootedSubtree.verts_subset_and_nodup [DecidableEq V]
    {D' D : SearchTree V} (hsub : D'.IsRootedSubtree D) (hnodup : D.NodupVerts) :
    D'.verts ⊆ D.verts ∧ D'.NodupVerts := by
  induction D' using SearchTree.ind generalizing D with
  | h q' cs' ih =>
    cases D with
    | node q cs =>
      obtain ⟨rfl, hchild, hroots⟩ := SearchTree.isRootedSubtree_node_iff.mp hsub
      obtain ⟨hqnot, hcsnd, hpair⟩ := SearchTree.nodupVerts_node_iff.mp hnodup
      have hmatch : ∀ c' ∈ cs', ∃ c ∈ cs, c'.verts ⊆ c.verts ∧ c'.NodupVerts := by
        intro c' hc'
        obtain ⟨c, hc, hrc⟩ := hchild c' hc'
        exact ⟨c, hc, ih c' hc' hrc (hcsnd c hc)⟩
      have hverts : (SearchTree.node q' cs').verts ⊆ (SearchTree.node q' cs).verts := by
        intro v hv
        rcases SearchTree.mem_verts_node_iff.mp hv with rfl | ⟨c', hc', hvc'⟩
        · exact SearchTree.root_mem_verts _
        · obtain ⟨c, hc, hsubc, _⟩ := hmatch c' hc'
          exact SearchTree.mem_verts_node_iff.mpr (Or.inr ⟨c, hc, hsubc hvc'⟩)
      refine ⟨hverts, ?_⟩
      rw [SearchTree.nodupVerts_node_iff]
      refine ⟨?_, fun c' hc' ↦ (hmatch c' hc').choose_spec.2.2, ?_⟩
      · intro hq
        obtain ⟨c', hc', hqc'⟩ := SearchTree.mem_vertsList_iff.mp hq
        obtain ⟨c, hc, hsubc, _⟩ := hmatch c' hc'
        exact hqnot (SearchTree.mem_vertsList_iff.mpr ⟨c, hc, hsubc hqc'⟩)
      · have hpair' : ∀ l : List (SearchTree V),
            (∀ c' ∈ l, ∃ c ∈ cs, c'.IsRootedSubtree c) →
            (∀ c' ∈ l, c' ∈ cs') →
            l.Pairwise (fun c₁ c₂ ↦ c₁.root ≠ c₂.root) →
            l.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.verts c₂.verts) := by
          intro l hl hlmem hpr
          induction l with
          | nil => exact List.Pairwise.nil
          | cons a l ihL =>
            rw [List.pairwise_cons] at hpr ⊢
            refine ⟨fun b hb ↦ ?_,
              ihL (fun c hc ↦ hl c (List.mem_cons_of_mem _ hc))
                (fun c hc ↦ hlmem c (List.mem_cons_of_mem _ hc)) hpr.2⟩
            obtain ⟨ca, hca, hra⟩ := hl a List.mem_cons_self
            obtain ⟨cb, hcb, hrb⟩ := hl b (List.mem_cons_of_mem _ hb)
            have hsub_a := (ih a (hlmem a List.mem_cons_self) hra (hcsnd ca hca)).1
            have hsub_b := (ih b (hlmem b (List.mem_cons_of_mem _ hb)) hrb (hcsnd cb hcb)).1
            have hroot_a : a.root = ca.root := by
              cases a; cases ca; exact (SearchTree.isRootedSubtree_node_iff.mp hra).1
            have hroot_b : b.root = cb.root := by
              cases b; cases cb; exact (SearchTree.isRootedSubtree_node_iff.mp hrb).1
            have hne_c : ca ≠ cb := by
              intro heq; subst heq
              exact hpr.1 b hb (hroot_a.trans hroot_b.symm)
            have hdisj_c : Disjoint ca.verts cb.verts := by
              have hpw := List.pairwise_iff_getElem.mp hpair
              obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem hca
              obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hcb
              rcases lt_trichotomy ia ib with hlt | rfl | hgt
              · exact hpw ia ib hia hib hlt
              · exact absurd rfl hne_c
              · exact (hpw ib ia hib hia hgt).symm
            exact hdisj_c.mono hsub_a hsub_b
        exact hpair' cs' hchild (fun _ h ↦ h) hroots

/-- Every partial decision tree for `(T, S)` has `NodupVerts` and `D'.verts ⊆ S`. -/
theorem IsPartialDecisionTree.verts_subset_and_nodup [DecidableEq V] {T : SimpleGraph V}
    {S : Finset V} {D' : SearchTree V} (hD' : IsPartialDecisionTree T S D') :
    D'.verts ⊆ S ∧ D'.NodupVerts := by
  obtain ⟨D, hD, hsub⟩ := hD'
  have ⟨hv, hnd⟩ := hsub.verts_subset_and_nodup hD.nodupVerts
  rw [hD.verts_eq] at hv
  exact ⟨hv, hnd⟩

/-- Every full decision tree is a partial decision tree. -/
theorem IsDecisionTree.isPartialDecisionTree [DecidableEq V] {T : SimpleGraph V}
    {S : Finset V} {D : SearchTree V} (hD : IsDecisionTree T S D) :
    IsPartialDecisionTree T S D :=
  ⟨D, hD, SearchTree.IsRootedSubtree.refl hD.nodupVerts⟩

mutual
/-- Queries performed by a partial decision tree `D'` in `(T, S)` when searching for `x ∈ S`. -/
noncomputable def partialQueryPath [DecidableEq V] (T : SimpleGraph V) (S : Finset V) :
    SearchTree V → V → List V
  | .node q cs, x =>
    if x = q then [q]
    else q :: partialQueryPathList T (S.erase q) cs x

/-- Helper scanning child subtrees for the component containing `x`. -/
noncomputable def partialQueryPathList [DecidableEq V] (T : SimpleGraph V) (S' : Finset V) :
    List (SearchTree V) → V → List V
  | [], _ => []
  | c :: cs, x =>
    if x ∈ compOf T S' c.root then partialQueryPath T (compOf T S' c.root) c x
    else partialQueryPathList T S' cs x
end

/-- Unfolding `partialQueryPath` on `.node q cs`. -/
theorem partialQueryPath_node [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    (q : V) (cs : List (SearchTree V)) (x : V) :
    partialQueryPath T S (.node q cs) x =
      if x = q then [q] else q :: partialQueryPathList T (S.erase q) cs x := by
  rw [partialQueryPath]

/-- Unfolding `partialQueryPathList` on `[]`. -/
@[simp]
theorem partialQueryPathList_nil [DecidableEq V] (T : SimpleGraph V) (S' : Finset V) (x : V) :
    partialQueryPathList T S' [] x = [] := by
  rw [partialQueryPathList]

/-- Unfolding `partialQueryPathList` on `c :: cs`. -/
theorem partialQueryPathList_cons [DecidableEq V] (T : SimpleGraph V) (S' : Finset V)
    (c : SearchTree V) (cs : List (SearchTree V)) (x : V) :
    partialQueryPathList T S' (c :: cs) x =
      if x ∈ compOf T S' c.root then partialQueryPath T (compOf T S' c.root) c x
      else partialQueryPathList T S' cs x := by
  rw [partialQueryPathList]

/-- Cost of a partial decision tree `D'` in `(T, S)` under cost function `c`:
maximum over all targets `x ∈ S` of the sum of query costs along `partialQueryPath T S D' x`. -/
noncomputable def partialCost [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    (hS : S.Nonempty) (c : V → ℝ) (D' : SearchTree V) : ℝ :=
  S.sup' hS fun x ↦ (partialQueryPath T S D' x).foldr (fun q acc ↦ c q + acc) 0

/-- Upper bound characterization for `partialCost`. -/
theorem partialCost_le_iff [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    (hS : S.Nonempty) {c : V → ℝ} {D' : SearchTree V} {B : ℝ} :
    partialCost T S hS c D' ≤ B ↔
      ∀ x ∈ S, (partialQueryPath T S D' x).foldr (fun q acc ↦ c q + acc) 0 ≤ B := by
  exact Finset.sup'_le_iff hS _

/-- Every target `x ∈ S` has partial query cost bounded by `partialCost`. -/
theorem le_partialCost_of_mem [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    (hS : S.Nonempty) (c : V → ℝ) (D' : SearchTree V) {x : V} (hx : x ∈ S) :
    (partialQueryPath T S D' x).foldr (fun q acc ↦ c q + acc) 0 ≤ partialCost T S hS c D' := by
  exact Finset.le_sup' (fun y ↦ (partialQueryPath T S D' y).foldr (fun q acc ↦ c q + acc) 0) hx

/-- The optimal worst-case search cost `OPT(T[S], c)` over all valid decision trees for `(T, S)`. -/
noncomputable def optCost [DecidableEq V] (T : SimpleGraph V) (S : Finset V) (c : V → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ D : SearchTree V, IsDecisionTree T S D ∧ D.cost c = r }

private theorem cost_mem_powerset_image [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    {c : V → ℝ} {D : SearchTree V} (hD : IsDecisionTree T S D) :
    D.cost c ∈ S.powerset.image fun A ↦ ∑ q ∈ A, c q := by
  obtain ⟨x, hx, hxEq⟩ := D.exists_mem_verts_pathCost_eq_cost c
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((D.queryPath_isSome_iff x).mpr hx)
  obtain ⟨hsub, hnd, _, _⟩ := D.queryPath_mem_verts_and_nodup hD.nodupVerts hp
  have hpc : D.cost c = ∑ q ∈ p.toFinset, c q := by
    rw [← hxEq, SearchTree.pathCost, hp, Option.getD_some,
      SearchTree.foldr_add_eq_finset_sum c hnd]
  rw [hpc]
  refine Finset.mem_image.mpr ⟨p.toFinset, Finset.mem_powerset.mpr ?_, rfl⟩
  intro v hv
  rw [← hD.verts_eq]
  exact hsub v (List.mem_toFinset.mp hv)

/-- Every valid decision tree for `(T, S)` has cost at least `optCost T S c`. -/
theorem optCost_le_cost [DecidableEq V] {T : SimpleGraph V} {S : Finset V} {c : V → ℝ}
    {D : SearchTree V} (hD : IsDecisionTree T S D) :
    optCost T S c ≤ D.cost c := by
  apply csInf_le
  · refine ⟨(S.powerset.image fun A ↦ ∑ q ∈ A, c q).min'
      ⟨D.cost c, cost_mem_powerset_image hD⟩, ?_⟩
    rintro r ⟨D', hD', rfl⟩
    exact Finset.min'_le _ _ (cost_mem_powerset_image hD')
  · exact ⟨D, hD, rfl⟩

/-- Every finite nonempty subtree set `S` attains its optimal cost `optCost T S c` at some
valid decision tree `D`. -/
theorem exists_optimal_decisionTree [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    (hS : S.Nonempty) (c : V → ℝ) :
    ∃ D : SearchTree V, IsDecisionTree T S D ∧ D.cost c = optCost T S c := by
  classical
  let vals : Finset ℝ := (S.powerset.image fun A ↦ ∑ q ∈ A, c q).filter
    fun r ↦ ∃ D : SearchTree V, IsDecisionTree T S D ∧ D.cost c = r
  obtain ⟨D₀, hD₀⟩ := exists_isDecisionTree T S hS
  have hne : vals.Nonempty := ⟨D₀.cost c,
    Finset.mem_filter.mpr ⟨cost_mem_powerset_image hD₀, D₀, hD₀, rfl⟩⟩
  have hm : vals.min' hne ∈ vals := Finset.min'_mem vals hne
  obtain ⟨_, D, hD, hDEq⟩ := Finset.mem_filter.mp hm
  refine ⟨D, hD, le_antisymm ?_ (optCost_le_cost hD)⟩
  rw [hDEq]
  have hsetne : { r : ℝ | ∃ D : SearchTree V, IsDecisionTree T S D ∧ D.cost c = r }.Nonempty :=
    ⟨D₀.cost c, D₀, hD₀, rfl⟩
  apply le_csInf hsetne
  rintro r ⟨D', hD', rfl⟩
  exact Finset.min'_le vals _ (Finset.mem_filter.mpr ⟨cost_mem_powerset_image hD', D', hD', rfl⟩)

/-- Monotonicity of `optCost` with respect to the cost function `c`. -/
theorem optCost_mono [DecidableEq V] {T : SimpleGraph V} {S : Finset V} (hS : S.Nonempty)
    {c₁ c₂ : V → ℝ} (hle : ∀ v ∈ S, c₁ v ≤ c₂ v) :
    optCost T S c₁ ≤ optCost T S c₂ := by
  obtain ⟨D, hD, hEq⟩ := exists_optimal_decisionTree T S hS c₂
  rw [← hEq]
  refine le_trans (optCost_le_cost hD) ?_
  exact D.cost_mono hD.nodupVerts (fun v hv ↦ hle v (hD.verts_eq ▸ hv))

/-- Scaling the cost function by `α ≥ 0` scales `optCost` by `α`. -/
theorem optCost_scale [DecidableEq V] {T : SimpleGraph V} {S : Finset V} (hS : S.Nonempty)
    (α : ℝ) (hα : 0 ≤ α) (c : V → ℝ) :
    optCost T S (fun v ↦ α * c v) = α * optCost T S c := by
  apply le_antisymm
  · obtain ⟨D, hD, hEq⟩ := exists_optimal_decisionTree T S hS c
    rw [← hEq, ← D.cost_scale α hα c]
    exact optCost_le_cost hD
  · obtain ⟨D, hD, hEq⟩ := exists_optimal_decisionTree T S hS (fun v ↦ α * c v)
    rw [← hEq, D.cost_scale α hα c]
    exact mul_le_mul_of_nonneg_left (optCost_le_cost hD) hα

end DecisionTreeDefs

section UpModularityAndRanking

variable {V : Type*}

/-- A heavy module with respect to threshold `t` in `(T[S], c)` (Section 2.3):
a maximal connected subset `H ⊆ S` on which `c v > t` for every `v ∈ H`. -/
def IsHeavyModule (T : SimpleGraph V) (S : Finset V) (c : V → ℝ) (t : ℝ) (H : Finset V) : Prop :=
  H ⊆ S ∧ IsSubtreeSet T H ∧ (∀ v ∈ H, t < c v) ∧
    ∀ H' : Finset V, H ⊆ H' → H' ⊆ S → IsSubtreeSet T H' → (∀ v ∈ H', t < c v) → H' = H

/-- The heavy module set `ℋ_{T[S], c}(t)` as a finset of vertex subsets. -/
noncomputable def heavyModules [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    (c : V → ℝ) (t : ℝ) : Finset (Finset V) := by
  classical
  exact compSets T (S.filter fun v ↦ t < c v)

/-- Heavy modules equal the connected components of the filtered vertex set `{v ∈ S | t < c v}`. -/
theorem heavyModules_eq_compSets [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    (c : V → ℝ) (t : ℝ) [DecidablePred fun v ↦ t < c v] :
    heavyModules T S c t = compSets T (S.filter fun v ↦ t < c v) := by
  classical
  rw [heavyModules]
  congr 1
  ext v
  simp

/-- Membership in `heavyModules T S c t` via `compSets`. -/
theorem mem_heavyModules_iff [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    {c : V → ℝ} {t : ℝ} {H : Finset V} [DecidablePred fun v ↦ t < c v] :
    H ∈ heavyModules T S c t ↔ H ∈ compSets T (S.filter fun v ↦ t < c v) := by
  rw [heavyModules_eq_compSets]

/-- A subset `H` is a heavy module w.r.t. `t` iff `H ∈ heavyModules T S c t`. -/
theorem isHeavyModule_iff_mem_heavyModules [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    {c : V → ℝ} {t : ℝ} {H : Finset V} :
    IsHeavyModule T S c t H ↔ H ∈ heavyModules T S c t := by
  classical
  simp only [heavyModules]
  constructor
  · rintro ⟨hHS, hHsub, hHgt, hmax⟩
    have hsub : H ⊆ S.filter (fun v ↦ t < c v) := by
      intro v hv
      exact Finset.mem_filter.mpr ⟨hHS hv, hHgt v hv⟩
    obtain ⟨K, ⟨hKmem, hHK⟩, _⟩ := existsUnique_compSets_superset hHsub hsub
    have hKsub : K ⊆ S := (subset_of_mem_compSets hKmem).trans (Finset.filter_subset _ _)
    have hKgt : ∀ v ∈ K, t < c v := fun v hv ↦
      (Finset.mem_filter.mp (subset_of_mem_compSets hKmem hv)).2
    have hEq := hmax K hHK hKsub (isSubtreeSet_of_mem_compSets hKmem) hKgt
    exact hEq ▸ hKmem
  · intro hHmem
    have hHf : H ⊆ S.filter (fun v ↦ t < c v) := subset_of_mem_compSets hHmem
    refine ⟨hHf.trans (Finset.filter_subset _ _), isSubtreeSet_of_mem_compSets hHmem,
      fun v hv ↦ (Finset.mem_filter.mp (hHf hv)).2, ?_⟩
    intro H' hHH' hH'S hH'sub hH'gt
    have hH'f : H' ⊆ S.filter (fun v ↦ t < c v) := fun v hv ↦
      Finset.mem_filter.mpr ⟨hH'S hv, hH'gt v hv⟩
    obtain ⟨K, ⟨hKmem, hH'K⟩, _⟩ := existsUnique_compSets_superset hH'sub hH'f
    have hHK : H ⊆ K := hHH'.trans hH'K
    obtain ⟨u, huH⟩ := (isSubtreeSet_of_mem_compSets hHmem).1
    have hKeq : K = H :=
      (compOf_eq_of_mem_compSets hKmem (hHK huH)).symm.trans
        (compOf_eq_of_mem_compSets hHmem huH)
    exact Finset.Subset.antisymm (hKeq ▸ hH'K) hHH'

/-- Size of the heavy module set `k(T[S], c, t) = |ℋ_{T[S], c}(t)|`. -/
noncomputable def upModularityAt [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    (c : V → ℝ) (t : ℝ) : ℕ :=
  (heavyModules T S c t).card

/-- `upModularityAt T S c t` equals the cardinality of `heavyModules T S c t`. -/
theorem upModularityAt_eq_card [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    (c : V → ℝ) (t : ℝ) : upModularityAt T S c t = (heavyModules T S c t).card := by rfl

/-- The up-modularity number `k(T[S], c) = max_{t ≥ 0} k(T[S], c, t)` (Section 2.3). -/
noncomputable def upModularity [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    (c : V → ℝ) : ℕ :=
  sSup { m : ℕ | ∃ t : ℝ, 0 ≤ t ∧ upModularityAt T S c t = m }

/-- Every `upModularityAt T S c t` is bounded above by `S.card`. -/
theorem upModularityAt_le_card [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    (c : V → ℝ) (t : ℝ) : upModularityAt T S c t ≤ S.card := by
  classical
  have h1 : (heavyModules T S c t).card ≤ (S.filter fun v ↦ t < c v).card := by
    simpa [heavyModules, compSets] using Finset.card_image_le
  exact h1.trans (Finset.card_filter_le _ _)

/-- For every `t ≥ 0`, `upModularityAt T S c t ≤ upModularity T S c`. -/
theorem upModularityAt_le_upModularity [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    (c : V → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    upModularityAt T S c t ≤ upModularity T S c := by
  apply le_csSup
  · refine ⟨S.card, ?_⟩
    rintro m ⟨s, _, rfl⟩
    exact upModularityAt_le_card T S c s
  · exact ⟨t, ht, rfl⟩

/-- `upModularity T S c` is attained at some threshold `t ≥ 0`. -/
theorem exists_upModularityAt_eq [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    (c : V → ℝ) : ∃ t : ℝ, 0 ≤ t ∧ upModularityAt T S c t = upModularity T S c := by
  let A : Set ℕ := { m : ℕ | ∃ t : ℝ, 0 ≤ t ∧ upModularityAt T S c t = m }
  have hne : A.Nonempty := ⟨upModularityAt T S c 0, 0, le_rfl, rfl⟩
  have hbdd : BddAbove A := ⟨S.card, by rintro m ⟨s, _, rfl⟩; exact upModularityAt_le_card T S c s⟩
  exact Nat.sSup_mem hne hbdd

/-- Every connected nonempty subtree with positive costs has `1 ≤ upModularity T S c`. -/
theorem one_le_upModularity [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    (hS : IsSubtreeSet T S) {c : V → ℝ} (hc : ∀ v ∈ S, 0 < c v) :
    1 ≤ upModularity T S c := by
  have h0 : upModularityAt T S c 0 = 1 := by
    classical
    have hflt : (S.filter fun v ↦ (0 : ℝ) < c v) = S := by
      ext v; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hc v
    simp only [upModularityAt, heavyModules, hflt, compSets_eq_singleton_of_isSubtreeSet hS,
      Finset.card_singleton]
  rw [← h0]
  exact upModularityAt_le_upModularity T S c le_rfl

/-- Cost function `c` is `k`-up-modular on `T[S]` when `k(T[S], c) ≤ k` (Section 2.3). -/
def IsKUpModular [DecidableEq V] (T : SimpleGraph V) (S : Finset V) (c : V → ℝ) (k : ℕ) : Prop :=
  upModularity T S c ≤ k

/-- Characterization of `IsKUpModular`. -/
theorem isKUpModular_iff [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    {c : V → ℝ} {k : ℕ} : IsKUpModular T S c k ↔ upModularity T S c ≤ k := by rfl

/-- Cost function `c` is up-monotonic on `T[S]` (Section 2.3): there exists a maximizer `z ∈ S`
such that `c` is non-increasing along every path from `z` to any `u ∈ S`. -/
def IsUpMonotonic [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (S : Finset V) (c : V → ℝ) : Prop :=
  ∃ z ∈ S, (∀ w ∈ S, c w ≤ c z) ∧ ∀ u ∈ S, ∀ v ∈ treePathVerts T hT z u, c u ≤ c v

/-- Characterization of `IsUpMonotonic`. -/
theorem isUpMonotonic_iff [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {S : Finset V} {c : V → ℝ} :
    IsUpMonotonic T hT S c ↔
      ∃ z ∈ S, (∀ w ∈ S, c w ≤ c z) ∧ ∀ u ∈ S, ∀ v ∈ treePathVerts T hT z u, c u ≤ c v := by rfl

/-- A vertex ranking of `T[S]` (Section 3.2): a positive integer labeling `l : V → ℕ` such that
between any two distinct vertices of `S` with the same label there lies a vertex with a strictly
larger label. -/
def IsVertexRanking [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (S : Finset V) (l : V → ℕ) : Prop :=
  (∀ v ∈ S, 1 ≤ l v) ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → l u = l v → ∃ z ∈ openPath T hT u v, l v < l z

/-- Characterization of `IsVertexRanking`. -/
theorem isVertexRanking_iff [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {S : Finset V} {l : V → ℕ} :
    IsVertexRanking T hT S l ↔
      (∀ v ∈ S, 1 ≤ l v) ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → l u = l v → ∃ z ∈ openPath T hT u v, l v < l z := by rfl

/-- Characterization of `IsPartialDecisionTree`. -/
theorem isPartialDecisionTree_iff_exists [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    {D' : SearchTree V} :
    IsPartialDecisionTree T S D' ↔
      ∃ D : SearchTree V, IsDecisionTree T S D ∧ D'.IsRootedSubtree D := by rfl

/-- Characterization of `IsHeavyModule`. -/
theorem isHeavyModule_iff {T : SimpleGraph V} {S : Finset V}
    {c : V → ℝ} {t : ℝ} {H : Finset V} :
    IsHeavyModule T S c t H ↔
      H ⊆ S ∧ IsSubtreeSet T H ∧ (∀ v ∈ H, t < c v) ∧
        ∀ H' : Finset V, H ⊆ H' → H' ⊆ S → IsSubtreeSet T H' →
          (∀ v ∈ H', t < c v) → H' = H := by rfl

end UpModularityAndRanking

end Papers.arxiv_2504_17887
