module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richter Jordaan, "Ideally connected
   cographs and chordal graphs", arXiv:2509.14393, https://arxiv.org/abs/2509.14393, DOI:
   https://doi.org/10.1016/j.disc.2025.114819. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14393.Defs
public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import PaperLib.Probability.Combinatorics.RandomIntersectionGraph.Basic

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Set.Card

/-!
# Clique Trees of Threshold Graphs

This module formalizes Section 5 (`cliquetrees.tex`) of Richter Jordaan, *Ideally connected
cographs and chordal graphs* (`arXiv:2509.14393`), characterizing clique trees of threshold
graphs and establishing clique tree universality under standard Lean axioms on canonical
`SimpleGraph` carriers:

1. **Intersection graphs, subtrees, and clique tree pairs**:
   reusing canonical `SimpleGraph.intersectionGraph`, together with `IsSubtree`,
   `IsSubtreeIntersectionGraph`, `IsCliqueTreePair` (with exact equivalence
   `isCliqueTreePair_iff_isJunctionTree` to `SimpleGraph.IsJunctionTree`), `IsCliqueTree`,
   `HasCliqueTree`, and `maximalCliquesAtLeast`.
2. **Gavril's subtree-intersection and clique-tree theorem**:
   `tfae_isChordal_cliqueTree` proving the equivalence of chordality, existence of a clique tree,
   and representation as the intersection graph of subtrees of a tree.
3. **Maximal clique enumeration and nested-subtree characterization**:
   `splitMaximalCliquesEquiv` bijecting `Option I` onto `G.maximalCliquesFinset` for split
   partitions with proper neighborhoods, and `isCliqueTreePair_iff_nested_subtrees` characterizing
   clique tree pairs `(T, σ)` of threshold graphs via the nested subtrees `T_j` (`1 ≤ j ≤ ω(G)`).
4. **Clique tree universality of threshold graphs**:
   `IsCliqueTreeUniversal` (plus universe-polymorphic `isCliqueTreeUniversal_iff_forall_type`) and
   `isCliqueTreeUniversal_of_isThresholdGraph`.
5. **Split-graph separation witnesses**:
   `threeSunSplitGraph` (a `6`-vertex split graph with `4` maximal cliques that is neither
   threshold nor clique tree universal, failing on `pathGraph 4`) and `edgeDeletedSplitGraph`
   (obtained by deleting one degree-`2` incident edge, remaining chordal and non-threshold while
   becoming clique tree universal).
-/

public section

open Finset SimpleGraph PaperLib.SimpleGraph

namespace Papers.arxiv_2509_14393

universe u v

/-! ### 1. Intersection graphs of subtrees, clique tree pairs, and maximal cliques of size ≥ j -/

/-- A subset `U : Set W` induces a subtree of `T` if `T.induce U` is a tree. -/
def IsSubtree {W : Type*} (T : SimpleGraph W) (U : Set W) : Prop :=
  (T.induce U).IsTree

/-- Definitional expansion of `IsSubtree`. -/
theorem isSubtree_def {W : Type*} (T : SimpleGraph W) (U : Set W) :
    IsSubtree T U = (T.induce U).IsTree := by rfl

/-- Logical characterization of `IsSubtree`. -/
@[simp, grind =]
theorem isSubtree_iff {W : Type*} {T : SimpleGraph W} {U : Set W} :
    IsSubtree T U ↔ (T.induce U).IsTree := by rfl

private theorem isAcyclic_of_injective_hom {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁}
    {G₂ : SimpleGraph W₂} (f : G₁ →g G₂) (hf : Function.Injective f) (hA : G₂.IsAcyclic) :
    G₁.IsAcyclic :=
  fun _ c hc ↦ hA (c.map f) (hc.map hf)

private theorem iso_isTree_iff {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (e : G₁ ≃g G₂) : G₁.IsTree ↔ G₂.IsTree :=
  ⟨fun h ↦ ⟨e.connected_iff.mp h.connected,
      isAcyclic_of_injective_hom e.symm.toHom e.symm.injective h.isAcyclic⟩,
    fun h ↦ ⟨e.connected_iff.mpr h.connected,
      isAcyclic_of_injective_hom e.toHom e.injective h.isAcyclic⟩⟩

/-- In a tree `T`, a vertex subset `U` induces a subtree if and only if `T.induce U` is
connected. -/
theorem isSubtree_iff_connected {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) {U : Set W} :
    IsSubtree T U ↔ (T.induce U).Connected :=
  ⟨fun h ↦ h.connected, fun hconn ↦
    ⟨hconn, isAcyclic_of_injective_hom (Embedding.induce U).toHom Subtype.val_injective
      hT.isAcyclic⟩⟩

/-- In a tree `T`, `U` induces a subtree if and only if `U` is nonempty and `T.induce U` is
preconnected. -/
theorem isSubtree_iff_nonempty_and_preconnected {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {U : Set W} :
    IsSubtree T U ↔ U.Nonempty ∧ (T.induce U).Preconnected := by
  rw [isSubtree_iff_connected hT, connected_iff]
  exact ⟨fun ⟨hpre, ⟨x⟩⟩ ↦ ⟨⟨x.1, x.2⟩, hpre⟩, fun ⟨⟨x, hx⟩, hpre⟩ ↦ ⟨hpre, ⟨⟨x, hx⟩⟩⟩⟩

/-- Every singleton vertex set induces a subtree of `T`. -/
theorem isSubtree_singleton {W : Type*} (T : SimpleGraph W) (w : W) :
    IsSubtree T {w} := by
  have hsub : Subsingleton ({w} : Set W) := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
  refine ⟨⟨fun a b ↦ by rw [Subsingleton.elim a b]⟩, fun _ c hc ↦ ?_⟩
  cases c with
  | nil => exact hc.ne_nil rfl
  | cons hadj _ => exact hadj.ne (Subsingleton.elim _ _)

/-- The full vertex set `Set.univ` induces a subtree of any tree `T`. -/
theorem isSubtree_univ {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) :
    IsSubtree T Set.univ :=
  (iso_isTree_iff { toEquiv := Equiv.Set.univ W, map_rel_iff' := Iff.rfl }).mpr hT

/-- Transitivity of induced subtrees: when `U₂ ⊆ U₁`, `{u : U₁ | u.1 ∈ U₂}` induces a subtree of
`T.induce U₁` if and only if `U₂` induces a subtree of `T`. -/
theorem isSubtree_induce_iff {W : Type*} {T : SimpleGraph W} {U₁ U₂ : Set W} (hsub : U₂ ⊆ U₁) :
    IsSubtree (T.induce U₁) {u : U₁ | u.1 ∈ U₂} ↔ IsSubtree T U₂ :=
  iso_isTree_iff
    { toEquiv :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun y ↦ ⟨⟨y.1, hsub y.2⟩, y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }

/-- A graph `G` on `V : Type u` is a subtree intersection graph if there exist a finite vertex
type `W : Type u`, a tree `T : SimpleGraph W`, and a family `S : V → Set W` of subtrees of `T`
such that `G = intersectionGraph S`. -/
def IsSubtreeIntersectionGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (W : Type u) (_ : Finite W) (T : SimpleGraph W) (S : V → Set W),
    T.IsTree ∧ (∀ v : V, IsSubtree T (S v)) ∧ G = intersectionGraph S

/-- Definitional expansion of `IsSubtreeIntersectionGraph`. -/
theorem isSubtreeIntersectionGraph_def {V : Type u} (G : SimpleGraph V) :
    IsSubtreeIntersectionGraph G =
      (∃ (W : Type u) (_ : Finite W) (T : SimpleGraph W) (S : V → Set W),
        T.IsTree ∧ (∀ v : V, IsSubtree T (S v)) ∧ G = intersectionGraph S) := by rfl

/-- Logical characterization of `IsSubtreeIntersectionGraph`. -/
@[grind =]
theorem isSubtreeIntersectionGraph_iff {V : Type u} {G : SimpleGraph V} :
    IsSubtreeIntersectionGraph G ↔
      ∃ (W : Type u) (_ : Finite W) (T : SimpleGraph W) (S : V → Set W),
        T.IsTree ∧ (∀ v : V, IsSubtree T (S v)) ∧ G = intersectionGraph S := by rfl

/-- Characterization of `IsSubtreeIntersectionGraph` up to graph isomorphism. -/
theorem isSubtreeIntersectionGraph_iff_iso {V : Type u} {G : SimpleGraph V} :
    IsSubtreeIntersectionGraph G ↔
      ∃ (V' W : Type u) (_ : Finite W) (T : SimpleGraph W) (S : V' → Set W),
        T.IsTree ∧ (∀ v : V', IsSubtree T (S v)) ∧ Nonempty (G ≃g intersectionGraph S) := by
  refine ⟨fun ⟨W, hfin, T, S, hT, hS, hG⟩ ↦ ⟨V, W, hfin, T, S, hT, hS, ⟨hG ▸ Iso.refl⟩⟩, ?_⟩
  rintro ⟨_, W, hfin, T, S, hT, hS, ⟨e⟩⟩
  refine ⟨W, hfin, T, fun v ↦ S (e v), hT, fun v ↦ hS (e v), ?_⟩
  ext u v
  rw [← e.map_rel_iff]
  have h1 := congrArg (fun H : SimpleGraph _ ↦ H.Adj (e u) (e v)) (intersectionGraph_def S)
  have h2 := congrArg (fun H : SimpleGraph _ ↦ H.Adj u v)
    (intersectionGraph_def (fun v ↦ S (e v)))
  dsimp only at h1 h2
  rw [h1, h2, e.injective.ne_iff]

/-- A pair `(T, σ)` consisting of a graph `T` on `W` and `σ : W ≃ G.maximalCliquesFinset` is a
clique tree pair of `G` if `T` is a tree and for every `v : V`, `{u : W | v ∈ (σ u).1}` induces
a subtree of `T`. -/
def IsCliqueTreePair {V W : Type*} [Fintype V] (G : SimpleGraph V) (T : SimpleGraph W)
    (σ : W ≃ G.maximalCliquesFinset) : Prop :=
  T.IsTree ∧ ∀ v : V, IsSubtree T {u : W | v ∈ (σ u).1}

/-- Definitional expansion of `IsCliqueTreePair`. -/
theorem isCliqueTreePair_def {V W : Type*} [Fintype V] (G : SimpleGraph V) (T : SimpleGraph W)
    (σ : W ≃ G.maximalCliquesFinset) :
    IsCliqueTreePair G T σ = (T.IsTree ∧ ∀ v : V, IsSubtree T {u : W | v ∈ (σ u).1}) := by rfl

/-- Logical characterization of `IsCliqueTreePair`. -/
@[simp, grind =]
theorem isCliqueTreePair_iff {V W : Type*} [Fintype V] {G : SimpleGraph V} {T : SimpleGraph W}
    {σ : W ≃ G.maximalCliquesFinset} :
    IsCliqueTreePair G T σ ↔ T.IsTree ∧ ∀ v : V, IsSubtree T {u : W | v ∈ (σ u).1} := by rfl

/-- Exact bridge between `IsCliqueTreePair G T σ` and `SimpleGraph.IsJunctionTree`. -/
theorem isCliqueTreePair_iff_isJunctionTree {V W : Type*} [Fintype V] {G : SimpleGraph V}
    {T : SimpleGraph W} {σ : W ≃ G.maximalCliquesFinset} :
    IsCliqueTreePair G T σ ↔ G.IsJunctionTree T (fun u ↦ ((σ u).1 : Set V)) := by
  rw [isCliqueTreePair_iff, isJunctionTree_iff, isTreeDecomposition_iff]
  refine ⟨fun ⟨hT, hsub⟩ ↦ ⟨⟨hT, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, fun ⟨hTD, _, _, _⟩ ↦ ⟨hTD.1, ?_⟩⟩
  · ext v
    simp only [Set.mem_iUnion, mem_coe, Set.mem_univ, iff_true]
    obtain ⟨u⟩ := (isSubtree_iff.mp (hsub v)).connected.nonempty
    exact ⟨u.1, u.2⟩
  · classical
    intro u v hadj
    obtain ⟨C, hC, huvC⟩ := G.exists_mem_maximalCliquesFinset_of_isClique (S := {u, v})
      (by simp [isClique_iff, hadj])
    refine ⟨σ.symm ⟨C, hC⟩, ?_, ?_⟩
    · simpa [σ.apply_symm_apply] using huvC (mem_insert_self u {v})
    · simpa [σ.apply_symm_apply] using huvC (mem_insert_of_mem (mem_singleton_self v))
  · exact fun v ↦ (isSubtree_iff.mp (hsub v)).connected.preconnected
  · exact fun _ _ heq ↦ σ.injective (Subtype.ext (Finset.coe_inj.mp heq))
  · exact fun u ↦ G.maximal_isClique_of_mem_maximalCliquesFinset (σ u).2
  · classical
    intro C hC
    have hmem : C.toFinset ∈ G.maximalCliquesFinset := by
      rw [mem_maximalCliquesFinset_iff, Set.coe_toFinset]; exact hC
    exact ⟨σ.symm ⟨C.toFinset, hmem⟩, by simp [σ.apply_symm_apply]⟩
  · exact fun v ↦ (isSubtree_iff_connected hTD.1).mpr
      ((isTreeDecomposition_iff.mpr hTD).connected_fiber v)

/-- A graph `T` on `W` is a clique tree of `G` if `(T, σ)` is a clique tree pair of `G` for some
bijection `σ : W ≃ G.maximalCliquesFinset`. -/
def IsCliqueTree {V W : Type*} [Fintype V] (G : SimpleGraph V) (T : SimpleGraph W) : Prop :=
  ∃ σ : W ≃ G.maximalCliquesFinset, IsCliqueTreePair G T σ

/-- Definitional expansion of `IsCliqueTree`. -/
theorem isCliqueTree_def {V W : Type*} [Fintype V] (G : SimpleGraph V) (T : SimpleGraph W) :
    IsCliqueTree G T = ∃ σ : W ≃ G.maximalCliquesFinset, IsCliqueTreePair G T σ := by rfl

/-- Logical characterization of `IsCliqueTree`. -/
@[simp, grind =]
theorem isCliqueTree_iff {V W : Type*} [Fintype V] {G : SimpleGraph V} {T : SimpleGraph W} :
    IsCliqueTree G T ↔ ∃ σ : W ≃ G.maximalCliquesFinset, IsCliqueTreePair G T σ := by rfl

/-- Isomorphism invariance of `IsCliqueTree` in the tree argument `T`. -/
theorem Iso.isCliqueTree_iff_right {V W₁ W₂ : Type*} [Fintype V] {G : SimpleGraph V}
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂} (e : T₁ ≃g T₂) :
    IsCliqueTree G T₁ ↔ IsCliqueTree G T₂ := by
  rw [isCliqueTree_iff, isCliqueTree_iff]
  exact ⟨fun ⟨σ, h⟩ ↦ ⟨e.toEquiv.symm.trans σ,
      isCliqueTreePair_iff_isJunctionTree.mpr
        ((isCliqueTreePair_iff_isJunctionTree.mp h).comap_treeIso e.symm)⟩,
    fun ⟨σ, h⟩ ↦ ⟨e.toEquiv.trans σ,
      isCliqueTreePair_iff_isJunctionTree.mpr
        ((isCliqueTreePair_iff_isJunctionTree.mp h).comap_treeIso e)⟩⟩

/-- A finite graph `G` on `V : Type u` has a clique tree if there exist a finite type `W : Type u`
and a graph `T : SimpleGraph W` such that `IsCliqueTree G T`. -/
def HasCliqueTree {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (W : Type u) (_ : Fintype W) (T : SimpleGraph W), IsCliqueTree G T

/-- Definitional expansion of `HasCliqueTree`. -/
theorem hasCliqueTree_def {V : Type u} [Fintype V] (G : SimpleGraph V) :
    HasCliqueTree G =
      ∃ (W : Type u) (_ : Fintype W) (T : SimpleGraph W), IsCliqueTree G T := by rfl

/-- Logical characterization of `HasCliqueTree`. -/
@[simp, grind =]
theorem hasCliqueTree_iff {V : Type u} [Fintype V] {G : SimpleGraph V} :
    HasCliqueTree G ↔
      ∃ (W : Type u) (_ : Fintype W) (T : SimpleGraph W), IsCliqueTree G T := by rfl

/-- The finset `maximalCliquesAtLeast G j` of inclusion-maximal cliques of `G` having cardinality
at least `j`. -/
noncomputable def maximalCliquesAtLeast {V : Type*} [Fintype V] (G : SimpleGraph V) (j : ℕ) :
    Finset (Finset V) :=
  G.maximalCliquesFinset.filter fun M ↦ j ≤ M.card

/-- Definitional expansion of `maximalCliquesAtLeast`. -/
theorem maximalCliquesAtLeast_def {V : Type*} [Fintype V] (G : SimpleGraph V) (j : ℕ) :
    maximalCliquesAtLeast G j = G.maximalCliquesFinset.filter fun M ↦ j ≤ M.card := by rfl

/-- Membership characterization for `maximalCliquesAtLeast`. -/
@[simp, grind =]
theorem mem_maximalCliquesAtLeast_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {j : ℕ}
    {M : Finset V} :
    M ∈ maximalCliquesAtLeast G j ↔ M ∈ G.maximalCliquesFinset ∧ j ≤ M.card := by
  rw [maximalCliquesAtLeast_def, mem_filter]

/-! ### 2. Gavril's characterization of chordal graphs via clique trees -/

/-- Any intersection graph of a family of subtrees of a tree `T` (over arbitrary vertex types) is
chordal. -/
theorem isChordal_of_isSubtree_intersection {V W : Type*} {G : SimpleGraph V}
    {T : SimpleGraph W} {S : V → Set W} (hT : T.IsTree) (hS : ∀ v : V, IsSubtree T (S v))
    (hG : G = intersectionGraph S) :
    G.IsChordal := by
  let bag : W → Set V := fun w ↦ {v : V | w ∈ S v}
  have hTD : G.IsTreeDecomposition T bag := by
    rw [isTreeDecomposition_iff]
    refine ⟨hT, ?_, ?_, fun v ↦ (isSubtree_iff.mp (hS v)).connected.preconnected⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_ofPred, Set.mem_univ, iff_true, bag]
      obtain ⟨w⟩ := (isSubtree_iff.mp (hS v)).connected.nonempty
      exact ⟨w.1, w.2⟩
    · intro u v hadj
      rw [hG, intersectionGraph_def] at hadj
      rcases hadj.2 with ⟨w, hwu, hwv⟩
      exact ⟨w, hwu, hwv⟩
  refine hTD.isChordal_of_forall_isClique fun w u hu v hv hne ↦ ?_
  rw [hG, intersectionGraph_def]
  exact ⟨hne, w, hu, hv⟩

/-- Gavril's characterization: for any finite simple graph `G`, chordality, existence of a clique
tree, and representation as an intersection graph of subtrees of a tree are equivalent. -/
theorem tfae_isChordal_cliqueTree {V : Type u} [Fintype V] (G : SimpleGraph V) :
    List.TFAE [G.IsChordal, HasCliqueTree G, IsSubtreeIntersectionGraph G] := by
  tfae_have 1 → 2 := fun hG ↦ by
    obtain ⟨T, hJT⟩ := isChordal_iff_exists_isJunctionTree_on_maximalCliques.mp hG
    exact ⟨G.maximalCliquesFinset, inferInstance, T, Equiv.refl _,
      isCliqueTreePair_iff_isJunctionTree.mpr hJT⟩
  tfae_have 2 → 3 := fun ⟨W, _, T, σ, hpair⟩ ↦ by
    rw [isCliqueTreePair_iff] at hpair
    refine ⟨W, Finite.of_fintype W, T, fun v ↦ {u : W | v ∈ (σ u).1}, hpair.1, hpair.2, ?_⟩
    ext u v
    rw [intersectionGraph_def]
    refine ⟨fun hadj ↦ ⟨hadj.ne, ?_⟩, fun ⟨hne, w, hu, hv⟩ ↦
      G.isClique_of_mem_maximalCliquesFinset (σ w).2 hu hv hne⟩
    classical
    obtain ⟨C, hC, huvC⟩ := G.exists_mem_maximalCliquesFinset_of_isClique (S := {u, v})
      (by simp [isClique_iff, hadj])
    exact ⟨σ.symm ⟨C, hC⟩,
      by simpa [σ.apply_symm_apply] using huvC (mem_insert_self u {v}),
      by simpa [σ.apply_symm_apply] using huvC (mem_insert_of_mem (mem_singleton_self v))⟩
  tfae_have 3 → 1 := fun ⟨_, _, T, S, hT, hS, hG⟩ ↦
    isChordal_of_isSubtree_intersection hT hS hG
  tfae_finish

/-- A finite simple graph `G` is chordal if and only if `G` has a clique tree. -/
theorem isChordal_iff_hasCliqueTree {V : Type u} [Fintype V] {G : SimpleGraph V} :
    G.IsChordal ↔ HasCliqueTree G :=
  (tfae_isChordal_cliqueTree G).out 1 2 rfl rfl

/-- A finite simple graph `G` is chordal if and only if `G` is an intersection graph of subtrees
of a tree. -/
theorem isChordal_iff_isSubtreeIntersectionGraph {V : Type u} [Finite V] {G : SimpleGraph V} :
    G.IsChordal ↔ IsSubtreeIntersectionGraph G := by
  let _ := Fintype.ofFinite V
  exact (tfae_isChordal_cliqueTree G).out 1 3 rfl rfl

/-! ### 3. Maximal cliques of threshold graphs and nested-subtree clique tree characterization -/

/-- In any graph `G` admitting a split partition `(K, I)` in which every `v ∈ I` has
`G.neighborSet v ⊂ K`, the inclusion-maximal cliques of `G` are precisely `K` and the closed
neighborhoods `insert v (G.neighborSet v)` for `v ∈ I`. -/
theorem maximal_isClique_iff_of_isSplitPartition {V : Type*} {G : SimpleGraph V}
    {K I M : Set V} (hKI : G.IsSplitPartition K I) (hssub : ∀ v ∈ I, G.neighborSet v ⊂ K) :
    Maximal G.IsClique M ↔ M = K ∨ ∃ v ∈ I, M = insert v (G.neighborSet v) := by
  have hK_max : Maximal G.IsClique K := by
    rw [maximal_isClique_iff_forall_notMem_exists_not_adj]
    refine ⟨hKI.isClique, fun x hxK ↦ ?_⟩
    obtain ⟨y, hyK, hy⟩ := Set.exists_of_ssubset (hssub x ((hKI.mem_or_mem x).resolve_left hxK))
    exact ⟨y, hyK, hy⟩
  have hv_max : ∀ v ∈ I, Maximal G.IsClique (insert v (G.neighborSet v)) := fun v hv ↦ by
    rw [maximal_isClique_iff_forall_notMem_exists_not_adj]
    exact ⟨isClique_insert.mpr ⟨hKI.isClique.subset (hssub v hv).subset, fun _ hy _ ↦ hy⟩,
      fun x hx ↦ ⟨v, Set.mem_insert v _, fun hadj ↦ hx (Set.mem_insert_of_mem v hadj.symm)⟩⟩
  refine ⟨fun hM ↦ ?_, ?_⟩
  · by_cases hMK : M ⊆ K
    · exact Or.inl (hM.eq_of_subset hKI.isClique hMK)
    · obtain ⟨v, hvM, hvK⟩ := Set.not_subset.mp hMK
      have hvI : v ∈ I := (hKI.mem_or_mem v).resolve_left hvK
      refine Or.inr ⟨v, hvI, hM.eq_of_subset (hv_max v hvI).prop fun x hxM ↦ ?_⟩
      by_cases hxv : x = v
      · subst hxv; exact Set.mem_insert x _
      · exact Set.mem_insert_of_mem v (hM.prop hvM hxM (Ne.symm hxv))
  · rintro (rfl | ⟨v, hvI, rfl⟩)
    · exact hK_max
    · exact hv_max v hvI

/-- Explicit formula for `G.maximalCliquesFinset` on a finite decidable graph with split
partition `(K, I)` satisfying `∀ v ∈ I, G.neighborSet v ⊂ K`. -/
theorem maximalCliquesFinset_eq_of_isSplitPartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K I : Finset V}
    (hKI : G.IsSplitPartition (K : Set V) (I : Set V))
    (hssub : ∀ v ∈ (I : Set V), G.neighborSet v ⊂ (K : Set V)) :
    G.maximalCliquesFinset = insert K (I.image fun v ↦ insert v (G.neighborFinset v)) := by
  ext C
  rw [mem_maximalCliquesFinset_iff, maximal_isClique_iff_of_isSplitPartition hKI hssub,
    mem_insert, mem_image]
  refine ⟨?_, ?_⟩
  · rintro (hCK | ⟨v, hvI, hCv⟩)
    · exact Or.inl (Finset.coe_inj.mp hCK)
    · refine Or.inr ⟨v, hvI, Finset.coe_inj.mp ?_⟩
      rw [hCv, coe_insert, coe_neighborFinset]
  · rintro (rfl | ⟨v, hvI, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨v, hvI, by rw [coe_insert, coe_neighborFinset]⟩

/-- Canonical bijection between `Option I` and `G.maximalCliquesFinset` for any finite graph `G`
with split partition `(K, I)` satisfying `∀ v ∈ I, G.neighborSet v ⊂ K`, sending `none` to `K`
and `some v` to `insert v.1 (G.neighborSet v.1)`. -/
noncomputable def splitMaximalCliquesEquiv {V : Type*} [Fintype V] {G : SimpleGraph V}
    {K I : Set V} (hKI : G.IsSplitPartition K I) (hssub : ∀ v ∈ I, G.neighborSet v ⊂ K) :
    Option I ≃ G.maximalCliquesFinset := by
  classical
  refine Equiv.ofBijective
    (fun o ↦ match o with
      | none => ⟨K.toFinset, mem_maximalCliquesFinset_iff.mpr <| by
          rw [Set.coe_toFinset, maximal_isClique_iff_of_isSplitPartition hKI hssub]
          exact Or.inl rfl⟩
      | some v => ⟨(insert v.1 (G.neighborSet v.1)).toFinset,
          mem_maximalCliquesFinset_iff.mpr <| by
            rw [Set.coe_toFinset, maximal_isClique_iff_of_isSplitPartition hKI hssub]
            exact Or.inr ⟨v.1, v.2, rfl⟩⟩)
    ⟨?_, ?_⟩
  · rintro (_ | v₁) (_ | v₂) h
    · rfl
    · have heq : K = insert v₂.1 (G.neighborSet v₂.1) := by
        simpa [Subtype.ext_iff, Finset.ext_iff, Set.ext_iff] using h
      exact (Set.disjoint_left.mp hKI.disjoint (heq.symm ▸ Set.mem_insert v₂.1 _) v₂.2).elim
    · have heq : insert v₁.1 (G.neighborSet v₁.1) = K := by
        simpa [Subtype.ext_iff, Finset.ext_iff, Set.ext_iff] using h
      exact (Set.disjoint_left.mp hKI.disjoint (heq ▸ Set.mem_insert v₁.1 _) v₁.2).elim
    · congr 1; apply Subtype.ext
      have heq : insert v₁.1 (G.neighborSet v₁.1) = insert v₂.1 (G.neighborSet v₂.1) := by
        simpa [Subtype.ext_iff, Finset.ext_iff, Set.ext_iff] using h
      rcases Set.mem_insert_iff.mp (heq ▸ Set.mem_insert v₁.1 _) with h12 | h1N
      · exact h12
      · exact (Set.disjoint_left.mp hKI.disjoint ((hssub v₂.1 v₂.2).subset h1N) v₁.2).elim
  · rintro ⟨M, hM⟩
    rcases (maximal_isClique_iff_of_isSplitPartition hKI hssub).mp
      (mem_maximalCliquesFinset_iff.mp hM) with hMK | ⟨v, hvI, hMv⟩
    · exact ⟨none, Subtype.ext (Finset.coe_inj.mp ((Set.coe_toFinset K).trans hMK.symm))⟩
    · exact ⟨some ⟨v, hvI⟩,
        Subtype.ext (Finset.coe_inj.mp ((Set.coe_toFinset _).trans hMv.symm))⟩

/-- Underlying set of `splitMaximalCliquesEquiv hKI hssub none`. -/
@[simp]
theorem splitMaximalCliquesEquiv_none_coe {V : Type*} [Fintype V] {G : SimpleGraph V}
    {K I : Set V} (hKI : G.IsSplitPartition K I) (hssub : ∀ v ∈ I, G.neighborSet v ⊂ K) :
    (((splitMaximalCliquesEquiv hKI hssub none).1 : Finset V) : Set V) = K := by
  classical simp [splitMaximalCliquesEquiv]

/-- Underlying set of `splitMaximalCliquesEquiv hKI hssub (some v)`. -/
@[simp]
theorem splitMaximalCliquesEquiv_some_coe {V : Type*} [Fintype V] {G : SimpleGraph V}
    {K I : Set V} (hKI : G.IsSplitPartition K I) (hssub : ∀ v ∈ I, G.neighborSet v ⊂ K) (v : I) :
    (((splitMaximalCliquesEquiv hKI hssub (some v)).1 : Finset V) : Set V) =
      insert v.1 (G.neighborSet v.1) := by
  classical simp [splitMaximalCliquesEquiv]

private theorem card_splitMaximalCliquesEquiv_none {V : Type*} [Fintype V] {G : SimpleGraph V}
    {K I : Set V} (hKI : G.IsSplitPartition K I) (hssub : ∀ v ∈ I, G.neighborSet v ⊂ K) :
    ((splitMaximalCliquesEquiv hKI hssub none).1 : Finset V).card = K.ncard := by
  rw [← Set.ncard_coe_finset, splitMaximalCliquesEquiv_none_coe]

private theorem card_splitMaximalCliquesEquiv_some {V : Type*} [Fintype V] {G : SimpleGraph V}
    {K I : Set V} (hKI : G.IsSplitPartition K I) (hssub : ∀ v ∈ I, G.neighborSet v ⊂ K) (v : I) :
    ((splitMaximalCliquesEquiv hKI hssub (some v)).1 : Finset V).card =
      (G.neighborSet v.1).ncard + 1 := by
  rw [← Set.ncard_coe_finset, splitMaximalCliquesEquiv_some_coe]
  exact Set.ncard_insert_of_notMem (G.loopless.irrefl v.1) (Set.toFinite _)

private theorem neighborSet_subset_of_ncard_le_of_nested {V : Type*} [Finite V]
    {G : SimpleGraph V} {I : Set V} (hnest : HasNestedNeighborhoods G I) {u v : V}
    (hu : u ∈ I) (hv : v ∈ I) (hle : (G.neighborSet u).ncard ≤ (G.neighborSet v).ncard) :
    G.neighborSet u ⊆ G.neighborSet v := by
  rcases (hasNestedNeighborhoods_iff_pairwise_subset.mp hnest) hu hv with hsub | hsub
  · exact hsub
  · exact (Set.eq_of_subset_of_ncard_le hsub hle (Set.toFinite _)).symm.subset

private theorem mem_maximalCliquesAtLeast_split_none {V : Type*} [Fintype V] {G : SimpleGraph V}
    {K I : Set V} (hKI : G.IsSplitPartition K I) (hssub : ∀ v ∈ I, G.neighborSet v ⊂ K) {j : ℕ} :
    (splitMaximalCliquesEquiv hKI hssub none).1 ∈ maximalCliquesAtLeast G j ↔ j ≤ K.ncard := by
  rw [mem_maximalCliquesAtLeast_iff, card_splitMaximalCliquesEquiv_none]
  exact and_iff_right (splitMaximalCliquesEquiv hKI hssub none).2

private theorem mem_maximalCliquesAtLeast_split_some {V : Type*} [Fintype V] {G : SimpleGraph V}
    {K I : Set V} (hKI : G.IsSplitPartition K I) (hssub : ∀ v ∈ I, G.neighborSet v ⊂ K) (v : I)
    {j : ℕ} :
    (splitMaximalCliquesEquiv hKI hssub (some v)).1 ∈ maximalCliquesAtLeast G j ↔
      j ≤ (G.neighborSet v.1).ncard + 1 := by
  rw [mem_maximalCliquesAtLeast_iff, card_splitMaximalCliquesEquiv_some]
  exact and_iff_right (splitMaximalCliquesEquiv hKI hssub (some v)).2

/-- Characterization of clique tree pairs of threshold graphs: for a finite threshold graph `G`,
a tree `T`, and a bijection `σ : W ≃ G.maximalCliquesFinset`, `(T, σ)` is a clique tree pair of
`G` if and only if for each `1 ≤ j ≤ G.cliqueNum`, the nodes mapping into
`maximalCliquesAtLeast G j` induce a subtree `T_j` of `T`, and for each `1 ≤ j ≤ G.cliqueNum - 1`,
`T_{j + 1}` is a subtree of `T_j`. -/
theorem isCliqueTreePair_iff_nested_subtrees {V W : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) {T : SimpleGraph W} (hT : T.IsTree)
    (σ : W ≃ G.maximalCliquesFinset) :
    IsCliqueTreePair G T σ ↔
      (∀ j : ℕ, 1 ≤ j → j ≤ G.cliqueNum →
        IsSubtree T {u : W | (σ u).1 ∈ maximalCliquesAtLeast G j}) ∧
      (∀ j : ℕ, 1 ≤ j → j + 1 ≤ G.cliqueNum →
        IsSubtree (T.induce {u : W | (σ u).1 ∈ maximalCliquesAtLeast G j})
          {u : {u : W | (σ u).1 ∈ maximalCliquesAtLeast G j} |
            (σ u.1).1 ∈ maximalCliquesAtLeast G (j + 1)}) := by
  obtain ⟨K, I, hKI, hK_card, hnest, hssub⟩ :=
    exists_maxClique_isSplitPartition_hasNestedNeighborhoods hG
  by_cases hV : IsEmpty V
  · have hclique0 : G.cliqueNum = 0 := by
      rw [← hK_card, Set.eq_empty_of_isEmpty K, Set.ncard_empty]
    rw [isCliqueTreePair_iff, hclique0]
    exact ⟨fun _ ↦ ⟨fun _ _ _ ↦ by omega, fun _ _ _ ↦ by omega⟩,
      fun _ ↦ ⟨hT, fun v ↦ isEmptyElim v⟩⟩
  · rw [not_isEmpty_iff] at hV
    let e := splitMaximalCliquesEquiv hKI hssub
    have hK_pos : 1 ≤ G.cliqueNum := by
      rw [← hK_card]
      obtain ⟨v₀⟩ := hV
      rcases hKI.mem_or_mem v₀ with hvK | hvI
      · exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨v₀, hvK⟩
      · obtain ⟨y, hyK, _⟩ := Set.exists_of_ssubset (hssub v₀ hvI)
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hyK⟩
    refine ⟨fun hpair ↦ ?_, fun ⟨hsubT, _⟩ ↦ isCliqueTreePair_iff.mpr ⟨hT, fun v ↦ ?_⟩⟩
    · rw [isCliqueTreePair_iff] at hpair
      have hTj : ∀ j : ℕ, 1 ≤ j → j ≤ G.cliqueNum →
          IsSubtree T {u : W | (σ u).1 ∈ maximalCliquesAtLeast G j} := by
        intro j hj1 hjω
        by_cases hj_eq : j = 1
        · subst hj_eq
          have huniv : {u : W | (σ u).1 ∈ maximalCliquesAtLeast G 1} = Set.univ := by
            ext u
            obtain ⟨o, ho⟩ := e.surjective (σ u)
            simp only [Set.mem_ofPred, Set.mem_univ, iff_true, ← ho, e]
            cases o with
            | none => rwa [mem_maximalCliquesAtLeast_split_none, hK_card]
            | some v => rw [mem_maximalCliquesAtLeast_split_some]; omega
          rw [huniv]
          exact isSubtree_univ hT
        · classical
          let Sge : Finset I := univ.filter fun v : I ↦ j - 1 ≤ (G.neighborSet v.1).ncard
          by_cases hSge : Sge.Nonempty
          · obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := Sge.exists_min_image
              (fun v : I ↦ (G.neighborSet v.1).ncard) hSge
            have hv₀_ge : j - 1 ≤ (G.neighborSet v₀.1).ncard := (mem_filter.mp hv₀_mem).2
            have hv₀_ne : (G.neighborSet v₀.1).Nonempty :=
              (Set.ncard_pos (Set.toFinite _)).mp (by omega)
            let Slt : Finset I := univ.filter fun w : I ↦ (G.neighborSet w.1).ncard < j - 1
            have hex_z : ∃ z ∈ G.neighborSet v₀.1, ∀ w ∈ Slt, z ∉ G.neighborSet w.1 := by
              by_cases hSlt : Slt.Nonempty
              · obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := Slt.exists_max_image
                  (fun w : I ↦ (G.neighborSet w.1).ncard) hSlt
                have hw₀_lt : (G.neighborSet w₀.1).ncard < j - 1 := (mem_filter.mp hw₀_mem).2
                have hwn_ssub : G.neighborSet w₀.1 ⊂ G.neighborSet v₀.1 :=
                  ssubset_iff_subset_not_subset.mpr
                    ⟨neighborSet_subset_of_ncard_le_of_nested hnest w₀.2 v₀.2 (by omega),
                      fun hbad ↦ by have := Set.ncard_le_ncard hbad (Set.toFinite _); omega⟩
                obtain ⟨z, hzv₀, hzw₀⟩ := Set.exists_of_ssubset hwn_ssub
                exact ⟨z, hzv₀, fun w hw hzw ↦ hzw₀
                  (neighborSet_subset_of_ncard_le_of_nested hnest w.2 w₀.2 (hw₀_max w hw) hzw)⟩
              · obtain ⟨z, hzv₀⟩ := hv₀_ne
                exact ⟨z, hzv₀, fun w hw ↦ (hSlt ⟨w, hw⟩).elim⟩
            obtain ⟨z, hzv₀, hz_not_lt⟩ := hex_z
            have hzK : z ∈ K := (hssub v₀.1 v₀.2).subset hzv₀
            have hset_eq : {u : W | (σ u).1 ∈ maximalCliquesAtLeast G j} =
                {u : W | z ∈ (σ u).1} := by
              ext u
              obtain ⟨o, ho⟩ := e.surjective (σ u)
              simp only [Set.mem_ofPred, ← ho, e]
              cases o with
              | none =>
                rw [mem_maximalCliquesAtLeast_split_none, hK_card, ← mem_coe,
                  splitMaximalCliquesEquiv_none_coe]
                exact ⟨fun _ ↦ hzK, fun _ ↦ hjω⟩
              | some v =>
                rw [mem_maximalCliquesAtLeast_split_some, ← mem_coe,
                  splitMaximalCliquesEquiv_some_coe, Set.mem_insert_iff]
                have hzv_ne : z ≠ v.1 :=
                  fun heq ↦ Set.disjoint_left.mp hKI.disjoint hzK (heq ▸ v.2)
                simp only [hzv_ne, false_or]
                refine ⟨fun _ ↦ neighborSet_subset_of_ncard_le_of_nested hnest v₀.2 v.2
                  (hv₀_min v (mem_filter.mpr ⟨mem_univ v, by omega⟩)) hzv₀, fun hzv ↦ ?_⟩
                by_contra hlt
                exact hz_not_lt v (mem_filter.mpr ⟨mem_univ v, by omega⟩) hzv
            rw [hset_eq]
            exact hpair.2 z
          · have hsing : {u : W | (σ u).1 ∈ maximalCliquesAtLeast G j} = {σ.symm (e none)} := by
              ext u
              obtain ⟨o, ho⟩ := e.surjective (σ u)
              rw [Set.mem_ofPred, Set.mem_singleton_iff, σ.eq_symm_apply, ← ho]
              cases o with
              | none =>
                simp only [iff_true]
                rwa [mem_maximalCliquesAtLeast_split_none, hK_card]
              | some v =>
                simp only [e, mem_maximalCliquesAtLeast_split_some, EmbeddingLike.apply_eq_iff_eq,
                  reduceCtorEq, iff_false]
                exact fun hge ↦ hSge ⟨v, mem_filter.mpr ⟨mem_univ v, by omega⟩⟩
            rw [hsing]
            exact isSubtree_singleton T _
      refine ⟨hTj, fun j _ hjω ↦ ?_⟩
      have hsub_set : {u : W | (σ u).1 ∈ maximalCliquesAtLeast G (j + 1)} ⊆
          {u : W | (σ u).1 ∈ maximalCliquesAtLeast G j} := fun u hu ↦ by
        simp only [Set.mem_ofPred, mem_maximalCliquesAtLeast_iff] at hu ⊢
        exact ⟨hu.1, by omega⟩
      exact (isSubtree_induce_iff hsub_set).mpr (hTj (j + 1) (by omega) hjω)
    · rcases hKI.mem_or_mem v with hvK | hvI
      · classical
        let Sv : Finset I := univ.filter fun w : I ↦ v ∈ G.neighborSet w.1
        by_cases hSv : Sv.Nonempty
        · obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := Sv.exists_min_image
            (fun w : I ↦ (G.neighborSet w.1).ncard) hSv
          have hvw₀ : v ∈ G.neighborSet w₀.1 := (mem_filter.mp hw₀_mem).2
          set j := (G.neighborSet w₀.1).ncard + 1
          have hjω : j ≤ G.cliqueNum := by
            have := Set.ncard_lt_ncard (hssub w₀.1 w₀.2) (Set.toFinite _)
            omega
          have hset_eq : {u : W | v ∈ (σ u).1} =
              {u : W | (σ u).1 ∈ maximalCliquesAtLeast G j} := by
            ext u
            obtain ⟨o, ho⟩ := e.surjective (σ u)
            simp only [Set.mem_ofPred, ← ho, e]
            cases o with
            | none =>
              rw [← mem_coe, splitMaximalCliquesEquiv_none_coe,
                mem_maximalCliquesAtLeast_split_none, hK_card]
              exact ⟨fun _ ↦ hjω, fun _ ↦ hvK⟩
            | some w =>
              rw [← mem_coe, splitMaximalCliquesEquiv_some_coe, Set.mem_insert_iff,
                mem_maximalCliquesAtLeast_split_some]
              have hvw_ne : v ≠ w.1 :=
                fun heq ↦ Set.disjoint_left.mp hKI.disjoint hvK (heq ▸ w.2)
              simp only [hvw_ne, false_or]
              exact ⟨fun hvw ↦ by have := hw₀_min w (mem_filter.mpr ⟨mem_univ w, hvw⟩); omega,
                fun hle ↦ neighborSet_subset_of_ncard_le_of_nested hnest w₀.2 w.2 (by omega) hvw₀⟩
          rw [hset_eq]
          exact hsubT j (by omega) hjω
        · have hsing : {u : W | v ∈ (σ u).1} = {σ.symm (e none)} := by
            ext u
            obtain ⟨o, ho⟩ := e.surjective (σ u)
            rw [Set.mem_ofPred, Set.mem_singleton_iff, σ.eq_symm_apply, ← ho]
            cases o with
            | none =>
              simpa [e, ← mem_coe, splitMaximalCliquesEquiv_none_coe] using hvK
            | some w =>
              simp only [e, ← mem_coe, splitMaximalCliquesEquiv_some_coe, Set.mem_insert_iff,
                EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, iff_false]
              rintro (rfl | hvw)
              · exact Set.disjoint_left.mp hKI.disjoint hvK w.2
              · exact hSv ⟨w, mem_filter.mpr ⟨mem_univ w, hvw⟩⟩
          rw [hsing]
          exact isSubtree_singleton T _
      · have hsing : {u : W | v ∈ (σ u).1} = {σ.symm (e (some ⟨v, hvI⟩))} := by
          ext u
          obtain ⟨o, ho⟩ := e.surjective (σ u)
          rw [Set.mem_ofPred, Set.mem_singleton_iff, σ.eq_symm_apply, ← ho]
          cases o with
          | none =>
            simp only [e, ← mem_coe, splitMaximalCliquesEquiv_none_coe,
              EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, iff_false]
            exact fun hvK ↦ Set.disjoint_left.mp hKI.disjoint hvK hvI
          | some w =>
            simp only [e, ← mem_coe, splitMaximalCliquesEquiv_some_coe, Set.mem_insert_iff,
              EmbeddingLike.apply_eq_iff_eq, Option.some.injEq, Subtype.ext_iff]
            exact ⟨fun h ↦ (h.resolve_right fun hvw ↦
                Set.disjoint_left.mp hKI.disjoint ((hssub w.1 w.2).subset hvw) hvI).symm,
              fun h ↦ Or.inl h.symm⟩
        rw [hsing]
        exact isSubtree_singleton T _

/-! ### 4. Clique tree universality and threshold graphs -/

/-- A finite chordal graph `G` on `V : Type u` is clique tree universal if every tree `T` on
`G.maximalCliquesFinset.card` vertices in `Type u` is a clique tree of `G`. -/
def IsCliqueTreeUniversal {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.IsChordal ∧ ∀ {W : Type u} [Fintype W] (T : SimpleGraph W),
    T.IsTree → Fintype.card W = G.maximalCliquesFinset.card → IsCliqueTree G T

/-- Definitional expansion of `IsCliqueTreeUniversal`. -/
theorem isCliqueTreeUniversal_def {V : Type u} [Fintype V] (G : SimpleGraph V) :
    IsCliqueTreeUniversal G =
      (G.IsChordal ∧ ∀ {W : Type u} [Fintype W] (T : SimpleGraph W),
        T.IsTree → Fintype.card W = G.maximalCliquesFinset.card → IsCliqueTree G T) := by rfl

/-- Logical characterization of `IsCliqueTreeUniversal`. -/
@[grind =]
theorem isCliqueTreeUniversal_iff {V : Type u} [Fintype V] {G : SimpleGraph V} :
    IsCliqueTreeUniversal G ↔
      G.IsChordal ∧ ∀ {W : Type u} [Fintype W] (T : SimpleGraph W),
        T.IsTree → Fintype.card W = G.maximalCliquesFinset.card → IsCliqueTree G T := by rfl

/-- Universe-polymorphic elimination for `IsCliqueTreeUniversal`: if `G` is clique tree universal,
then any tree `T` on an arbitrary finite type `W : Type v` of cardinality
`G.maximalCliquesFinset.card` is a clique tree of `G`. -/
theorem IsCliqueTreeUniversal.isCliqueTree_of_card_eq {V : Type u} {W : Type v} [Fintype V]
    [Fintype W] {G : SimpleGraph V} (hG : IsCliqueTreeUniversal G) {T : SimpleGraph W}
    (hT : T.IsTree) (hcard : Fintype.card W = G.maximalCliquesFinset.card) :
    IsCliqueTree G T := by
  rw [isCliqueTreeUniversal_iff] at hG
  let eW : W ≃ ULift.{u} (Fin (Fintype.card W)) := (Fintype.equivFin W).trans Equiv.ulift.symm
  let T' : SimpleGraph (ULift.{u} (Fin (Fintype.card W))) := SimpleGraph.comap eW.symm T
  let iso : T ≃g T' := { toEquiv := eW, map_rel_iff' := fun {a b} ↦ by simp [T'] }
  exact (Iso.isCliqueTree_iff_right iso).mpr
    (hG.2 T' ((iso_isTree_iff iso).mp hT) (by simp [hcard]))

/-- Universe-polymorphic characterization of `IsCliqueTreeUniversal`. -/
theorem isCliqueTreeUniversal_iff_forall_type {V : Type u} [Fintype V] {G : SimpleGraph V} :
    IsCliqueTreeUniversal G ↔
      G.IsChordal ∧ ∀ ⦃W : Type v⦄ [Fintype W] (T : SimpleGraph W),
        T.IsTree → Fintype.card W = G.maximalCliquesFinset.card → IsCliqueTree G T :=
  ⟨fun hG ↦ ⟨(isCliqueTreeUniversal_iff.mp hG).1,
      fun _ _ _ hT hcard ↦ hG.isCliqueTree_of_card_eq hT hcard⟩,
    fun ⟨hch, hall⟩ ↦ isCliqueTreeUniversal_iff.mpr ⟨hch, fun {W} _ T hT hcard ↦ by
      let eW : W ≃ ULift.{v} (Fin (Fintype.card W)) := (Fintype.equivFin W).trans Equiv.ulift.symm
      let T' : SimpleGraph (ULift.{v} (Fin (Fintype.card W))) := SimpleGraph.comap eW.symm T
      let iso : T ≃g T' := { toEquiv := eW, map_rel_iff' := fun {a b} ↦ by simp [T'] }
      exact (Iso.isCliqueTree_iff_right iso).mpr
        (hall T' ((iso_isTree_iff iso).mp hT) (by simp [hcard]))⟩⟩

private theorem isSubtree_of_parent_closed {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {r : W} {P : Set W} (hr : r ∈ P) (hparent : ∀ u ∈ P, u ≠ r → hT.treeParent r u ∈ P) :
    IsSubtree T P := by
  rw [isSubtree_iff_connected hT]
  have hreach : ∀ d : ℕ, ∀ u : W, (hu : u ∈ P) → T.vertexLength r u = d →
      (T.induce P).Reachable ⟨r, hr⟩ ⟨u, hu⟩ := by
    intro d
    induction d with
    | zero =>
      intro u hu hd0
      obtain rfl := hT.vertexLength_eq_zero_iff.mp hd0
      exact Reachable.refl _
    | succ d ih =>
      intro u hu hd
      have hne : u ≠ r := fun heq ↦ by rw [heq, vertexLength_self] at hd; omega
      have hp_mem : hT.treeParent r u ∈ P := hparent u hu hne
      have hp_len : T.vertexLength r (hT.treeParent r u) = d := by
        have := hT.vertexLength_treeParent_add_one hne; omega
      have hadj : (T.induce P).Adj ⟨hT.treeParent r u, hp_mem⟩ ⟨u, hu⟩ := hT.adj_treeParent hne
      exact (ih (hT.treeParent r u) hp_mem hp_len).trans hadj.reachable
  have _ : Nonempty P := ⟨⟨r, hr⟩⟩
  exact ⟨fun a b ↦ (hreach _ a.1 a.2 rfl).symm.trans (hreach _ b.1 b.2 rfl)⟩

private theorem exists_prefix_isSubtree_equiv {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) :
    ∃ w : Fin (Fintype.card W) ≃ W, ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card W →
      IsSubtree T {u : W | (w.symm u).1 < k} := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  set n := Fintype.card W
  let eW : Fin n ≃ W := (Fintype.equivFin W).symm
  let f : Fin n → ℕ := fun i ↦ T.vertexLength r (eW i)
  let w : Fin n ≃ W := (Tuple.sort f).trans eW
  have hmon : ∀ ⦃i j : Fin n⦄, i ≤ j → T.vertexLength r (w i) ≤ T.vertexLength r (w j) :=
    fun i j hij ↦ Tuple.monotone_sort f hij
  refine ⟨w, fun k hk1 _ ↦ ?_⟩
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨r⟩
  have hw0 : w ⟨0, hn_pos⟩ = r := by
    apply hT.vertexLength_eq_zero_iff.mp
    apply Nat.eq_zero_of_le_zero
    calc
      T.vertexLength r (w ⟨0, hn_pos⟩) ≤ T.vertexLength r (w (w.symm r)) :=
        hmon (Fin.mk_le_mk.mpr (Nat.zero_le _))
      _ = 0 := by rw [w.apply_symm_apply, vertexLength_self]
  have hr_symm : w.symm r = ⟨0, hn_pos⟩ := w.symm_apply_eq.mpr hw0.symm
  refine isSubtree_of_parent_closed hT (r := r)
    (show (w.symm r).1 < k by rw [hr_symm]; exact hk1) fun u hu hne ↦ ?_
  simp only [Set.mem_ofPred] at hu ⊢
  by_contra hnot
  have hle_len := hmon (Fin.le_def.mpr (by omega : (w.symm u).1 ≤ (w.symm (hT.treeParent r u)).1))
  rw [w.apply_symm_apply, w.apply_symm_apply] at hle_len
  have := hT.vertexLength_treeParent_add_one hne
  omega

/-- Every finite threshold graph is clique tree universal. -/
theorem isCliqueTreeUniversal_of_isThresholdGraph {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) :
    IsCliqueTreeUniversal G := by
  rw [isCliqueTreeUniversal_iff]
  refine ⟨hG.isSplit.isChordal, fun {W} _ T hT hcard ↦ ?_⟩
  classical
  obtain ⟨w, hw_sub⟩ := exists_prefix_isSubtree_equiv hT
  have hcard_coe : Fintype.card W = Fintype.card G.maximalCliquesFinset :=
    hcard.trans (Fintype.card_coe _).symm
  let eM : Fin (Fintype.card W) ≃ G.maximalCliquesFinset :=
    (finCongr hcard_coe).trans (Fintype.equivFin G.maximalCliquesFinset).symm
  let g : Fin (Fintype.card W) → ℕ := fun i ↦ Fintype.card V - (eM i).1.card
  let m : Fin (Fintype.card W) ≃ G.maximalCliquesFinset := (Tuple.sort g).trans eM
  have hanti : ∀ ⦃i j : Fin (Fintype.card W)⦄, i ≤ j → (m j).1.card ≤ (m i).1.card := by
    intro i j hij
    have hle : Fintype.card V - (m i).1.card ≤ Fintype.card V - (m j).1.card :=
      Tuple.monotone_sort g hij
    have hi_le : (m i).1.card ≤ Fintype.card V := Finset.card_le_univ _
    have hj_le : (m j).1.card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  let σ : W ≃ G.maximalCliquesFinset := w.symm.trans m
  refine ⟨σ, (isCliqueTreePair_iff_nested_subtrees hG hT σ).mpr ?_⟩
  obtain ⟨K, I, hKI, hK_card, _, hssub⟩ :=
    exists_maxClique_isSplitPartition_hasNestedNeighborhoods hG
  have hTj : ∀ j : ℕ, 1 ≤ j → j ≤ G.cliqueNum →
      IsSubtree T {u : W | (σ u).1 ∈ maximalCliquesAtLeast G j} := by
    intro j hj1 hjω
    let M₀ := splitMaximalCliquesEquiv hKI hssub none
    have hM₀_card : j ≤ M₀.1.card := by rwa [card_splitMaximalCliquesEquiv_none, hK_card]
    let Sidx : Finset (Fin (Fintype.card W)) := univ.filter fun i ↦ j ≤ (m i).1.card
    have hSidx_ne : Sidx.Nonempty :=
      ⟨m.symm M₀, mem_filter.mpr ⟨mem_univ _, by simpa [m.apply_symm_apply] using hM₀_card⟩⟩
    set i_max := Sidx.max' hSidx_ne
    have hset_eq : {u : W | (σ u).1 ∈ maximalCliquesAtLeast G j} =
        {u : W | (w.symm u).1 < i_max.1 + 1} := by
      ext u
      simp only [Set.mem_ofPred, mem_maximalCliquesAtLeast_iff, (σ u).2, true_and]
      change j ≤ (m (w.symm u)).1.card ↔ (w.symm u).1 < i_max.1 + 1
      refine ⟨fun hge ↦ Nat.lt_succ_of_le
          (Finset.le_max' Sidx (w.symm u) (mem_filter.mpr ⟨mem_univ _, hge⟩)), fun hlt ↦ ?_⟩
      have himax_ge : j ≤ (m i_max).1.card := (mem_filter.mp (Finset.max'_mem Sidx hSidx_ne)).2
      exact himax_ge.trans (hanti (Fin.le_def.mpr (Nat.le_of_lt_succ hlt)))
    rw [hset_eq]
    exact hw_sub (i_max.1 + 1) (by omega) i_max.2
  refine ⟨hTj, fun j _ hjω ↦ ?_⟩
  have hsub_set : {u : W | (σ u).1 ∈ maximalCliquesAtLeast G (j + 1)} ⊆
      {u : W | (σ u).1 ∈ maximalCliquesAtLeast G j} := fun u hu ↦ by
    simp only [Set.mem_ofPred, mem_maximalCliquesAtLeast_iff] at hu ⊢
    exact ⟨hu.1, by omega⟩
  exact (isSubtree_induce_iff hsub_set).mpr (hTj (j + 1) (by omega) hjω)

/-! ### 5. Explicit split-graph counterexamples separating threshold and clique-tree-universal -/

/-- The `6`-vertex `3`-sun split graph with clique `{0, 1, 2}`, independent set `{3, 4, 5}`, and
cross-edges `3 ~ 0, 1`, `4 ~ 0, 2`, and `5 ~ 1, 2`. -/
def threeSunSplitGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u.1 < 3 ∧ v.1 < 3 ∧ u ≠ v) ∨
    (u = 3 ∧ (v = 0 ∨ v = 1)) ∨ ((u = 0 ∨ u = 1) ∧ v = 3) ∨
    (u = 4 ∧ (v = 0 ∨ v = 2)) ∨ ((u = 0 ∨ u = 2) ∧ v = 4) ∨
    (u = 5 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 5)
  symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  loopless := ⟨by intro u; fin_cases u <;> decide⟩

/-- Decidable adjacency instance for `threeSunSplitGraph`. -/
instance instDecidableRelThreeSunSplitGraphAdj : DecidableRel threeSunSplitGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u.1 < 3 ∧ v.1 < 3 ∧ u ≠ v) ∨
    (u = 3 ∧ (v = 0 ∨ v = 1)) ∨ ((u = 0 ∨ u = 1) ∧ v = 3) ∨
    (u = 4 ∧ (v = 0 ∨ v = 2)) ∨ ((u = 0 ∨ u = 2) ∧ v = 4) ∨
    (u = 5 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 5)))

/-- Definitional expansion of `threeSunSplitGraph`. -/
theorem threeSunSplitGraph_def :
    threeSunSplitGraph =
      { Adj := fun (u v : Fin 6) ↦
          (u.1 < 3 ∧ v.1 < 3 ∧ u ≠ v) ∨
          (u = 3 ∧ (v = 0 ∨ v = 1)) ∨ ((u = 0 ∨ u = 1) ∧ v = 3) ∨
          (u = 4 ∧ (v = 0 ∨ v = 2)) ∨ ((u = 0 ∨ u = 2) ∧ v = 4) ∨
          (u = 5 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 5)
        symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
        loopless := ⟨by intro u; fin_cases u <;> decide⟩ } := by rfl

/-- Adjacency characterization for `threeSunSplitGraph`. -/
@[simp, grind =]
theorem threeSunSplitGraph_adj {u v : Fin 6} :
    threeSunSplitGraph.Adj u v ↔
      (u.1 < 3 ∧ v.1 < 3 ∧ u ≠ v) ∨
      (u = 3 ∧ (v = 0 ∨ v = 1)) ∨ ((u = 0 ∨ u = 1) ∧ v = 3) ∨
      (u = 4 ∧ (v = 0 ∨ v = 2)) ∨ ((u = 0 ∨ u = 2) ∧ v = 4) ∨
      (u = 5 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 5) := by rfl

private theorem isSplitPartition_threeSunSplitGraph :
    threeSunSplitGraph.IsSplitPartition
      (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6))
      (({3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) := by
  refine ⟨Set.disjoint_left.mpr fun x hxK hxI ↦ by fin_cases x <;> simp at hxK hxI,
    by ext x; fin_cases x <;> simp, ?_, ?_⟩
  · intro x hx y hy hne; fin_cases x <;> fin_cases y <;> revert hx hy hne <;> decide
  · intro x hx y hy hne; fin_cases x <;> fin_cases y <;> revert hx hy hne <;> decide

/-- `threeSunSplitGraph` is a split graph. -/
theorem isSplit_threeSunSplitGraph : threeSunSplitGraph.IsSplit :=
  ⟨_, _, isSplitPartition_threeSunSplitGraph⟩

/-- `threeSunSplitGraph` is chordal. -/
theorem isChordal_threeSunSplitGraph : threeSunSplitGraph.IsChordal :=
  isSplit_threeSunSplitGraph.isChordal

/-- `threeSunSplitGraph` is not a threshold graph, witnessed by the induced `P₄` on
`3, 0, 2, 5`. -/
theorem not_isThresholdGraph_threeSunSplitGraph : ¬ threeSunSplitGraph.IsThresholdGraph :=
  fun hG ↦ hG.isEmpty_pathGraph_four_embedding.false
    { toFun := ![3, 0, 2, 5]
      inj' := fun i j h ↦ by fin_cases i <;> fin_cases j <;> revert h <;> decide
      map_rel_iff' := fun {i j} ↦ by fin_cases i <;> fin_cases j <;> decide }

/-- The inclusion-maximal cliques of `threeSunSplitGraph` are `{0, 1, 2}`, `{0, 1, 3}`,
`{0, 2, 4}`, and `{1, 2, 5}`. -/
theorem maximalCliquesFinset_threeSunSplitGraph :
    threeSunSplitGraph.maximalCliquesFinset = {{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {1, 2, 5}} := by
  have hssub : ∀ v ∈ (({3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)),
      threeSunSplitGraph.neighborSet v ⊂ (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) := by
    intro v hv; rw [ssubset_iff_subset_not_subset]; fin_cases v <;> simp at hv
    · exact ⟨fun x hx ↦ by fin_cases x <;> revert hx <;> decide,
        fun h ↦ absurd (h (by simp : (2 : Fin 6) ∈ (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6))))
          (by decide)⟩
    · exact ⟨fun x hx ↦ by fin_cases x <;> revert hx <;> decide,
        fun h ↦ absurd (h (by simp : (1 : Fin 6) ∈ (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6))))
          (by decide)⟩
    · exact ⟨fun x hx ↦ by fin_cases x <;> revert hx <;> decide,
        fun h ↦ absurd (h (by simp : (0 : Fin 6) ∈ (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6))))
          (by decide)⟩
  rw [maximalCliquesFinset_eq_of_isSplitPartition isSplitPartition_threeSunSplitGraph hssub]
  decide

/-- `threeSunSplitGraph` has `4` inclusion-maximal cliques. -/
theorem card_maximalCliquesFinset_threeSunSplitGraph :
    threeSunSplitGraph.maximalCliquesFinset.card = 4 := by
  rw [maximalCliquesFinset_threeSunSplitGraph]; decide

private theorem end_of_isSubtree_pathGraph_four_compl {x : Fin 4}
    (hs : IsSubtree (pathGraph 4) ({x}ᶜ : Set (Fin 4))) :
    x = 0 ∨ x = 3 := by
  rw [isSubtree_iff] at hs
  fin_cases x
  · exact Or.inl rfl
  · exfalso
    obtain ⟨p⟩ := hs.connected.preconnected ⟨0, by decide⟩ ⟨3, by decide⟩
    cases p with
    | @cons _ b _ hadj _ =>
      have hb : (pathGraph 4).Adj 0 b.1 := hadj
      have hb2 := b.2
      fin_cases b <;> revert hb hb2 <;> decide
  · exfalso
    obtain ⟨p⟩ := hs.connected.preconnected ⟨3, by decide⟩ ⟨0, by decide⟩
    cases p with
    | @cons _ b _ hadj _ =>
      have hb : (pathGraph 4).Adj 3 b.1 := hadj
      have hb2 := b.2
      fin_cases b <;> revert hb hb2 <;> decide
  · exact Or.inr rfl

private theorem fiber_threeSunSplitGraph_eq_compl
    (σ : Fin 4 ≃ threeSunSplitGraph.maximalCliquesFinset) {v : Fin 6}
    {M : threeSunSplitGraph.maximalCliquesFinset} (hvM : v ∉ M.1)
    (hall : ∀ C ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {1, 2, 5}} : Finset (Finset (Fin 6))),
      C ≠ M.1 → v ∈ C) :
    {u : Fin 4 | v ∈ (σ u).1} = ({σ.symm M}ᶜ : Set (Fin 4)) := by
  ext u
  rw [Set.mem_ofPred, Set.mem_compl_singleton_iff]
  refine ⟨fun hvu heq ↦ hvM (by subst heq; simpa using hvu), fun hne ↦ ?_⟩
  have hmem : (σ u).1 ∈
      ({{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {1, 2, 5}} : Finset (Finset (Fin 6))) :=
    maximalCliquesFinset_threeSunSplitGraph ▸ (σ u).2
  refine hall (σ u).1 hmem fun hC ↦ hne (σ.eq_symm_apply.mpr (Subtype.ext hC))

/-- `threeSunSplitGraph` does not admit `pathGraph 4` as a clique tree. -/
theorem not_isCliqueTree_threeSunSplitGraph_pathGraph_four :
    ¬ IsCliqueTree threeSunSplitGraph (pathGraph 4) := by
  rintro ⟨σ, hpair⟩
  rcases isCliqueTreePair_iff.mp hpair with ⟨_, hsub⟩
  have hM₁ : ({0, 1, 3} : Finset (Fin 6)) ∈ threeSunSplitGraph.maximalCliquesFinset := by
    rw [maximalCliquesFinset_threeSunSplitGraph]; simp
  have hM₂ : ({0, 2, 4} : Finset (Fin 6)) ∈ threeSunSplitGraph.maximalCliquesFinset := by
    rw [maximalCliquesFinset_threeSunSplitGraph]; simp
  have hM₃ : ({1, 2, 5} : Finset (Fin 6)) ∈ threeSunSplitGraph.maximalCliquesFinset := by
    rw [maximalCliquesFinset_threeSunSplitGraph]; simp
  let M₁ : threeSunSplitGraph.maximalCliquesFinset := ⟨{0, 1, 3}, hM₁⟩
  let M₂ : threeSunSplitGraph.maximalCliquesFinset := ⟨{0, 2, 4}, hM₂⟩
  let M₃ : threeSunSplitGraph.maximalCliquesFinset := ⟨{1, 2, 5}, hM₃⟩
  have h12 : σ.symm M₁ ≠ σ.symm M₂ :=
    σ.symm.injective.ne fun h ↦ absurd (congrArg Subtype.val h) (by dsimp [M₁, M₂]; decide)
  have h13 : σ.symm M₁ ≠ σ.symm M₃ :=
    σ.symm.injective.ne fun h ↦ absurd (congrArg Subtype.val h) (by dsimp [M₁, M₃]; decide)
  have h23 : σ.symm M₂ ≠ σ.symm M₃ :=
    σ.symm.injective.ne fun h ↦ absurd (congrArg Subtype.val h) (by dsimp [M₂, M₃]; decide)
  have hu₁ := end_of_isSubtree_pathGraph_four_compl
    (fiber_threeSunSplitGraph_eq_compl σ (v := 2) (M := M₁)
      (show (2 : Fin 6) ∉ ({0, 1, 3} : Finset (Fin 6)) by decide)
      (by intro C hC hne; simp only [mem_insert, mem_singleton] at hC
          rcases hC with rfl | rfl | rfl | rfl <;>
            first | decide | exact (hne rfl).elim) ▸ hsub 2)
  have hu₂ := end_of_isSubtree_pathGraph_four_compl
    (fiber_threeSunSplitGraph_eq_compl σ (v := 1) (M := M₂)
      (show (1 : Fin 6) ∉ ({0, 2, 4} : Finset (Fin 6)) by decide)
      (by intro C hC hne; simp only [mem_insert, mem_singleton] at hC
          rcases hC with rfl | rfl | rfl | rfl <;>
            first | decide | exact (hne rfl).elim) ▸ hsub 1)
  have hu₃ := end_of_isSubtree_pathGraph_four_compl
    (fiber_threeSunSplitGraph_eq_compl σ (v := 0) (M := M₃)
      (show (0 : Fin 6) ∉ ({1, 2, 5} : Finset (Fin 6)) by decide)
      (by intro C hC hne; simp only [mem_insert, mem_singleton] at hC
          rcases hC with rfl | rfl | rfl | rfl <;>
            first | decide | exact (hne rfl).elim) ▸ hsub 0)
  rcases hu₁ with h1 | h1 <;> rcases hu₂ with h2 | h2 <;> rcases hu₃ with h3 | h3 <;> omega

/-- `threeSunSplitGraph` is not clique tree universal. -/
theorem not_isCliqueTreeUniversal_threeSunSplitGraph :
    ¬ IsCliqueTreeUniversal threeSunSplitGraph :=
  fun hU ↦ not_isCliqueTree_threeSunSplitGraph_pathGraph_four
    (hU.isCliqueTree_of_card_eq (isTree_pathGraph_add_one 3)
      (by rw [Fintype.card_fin, card_maximalCliquesFinset_threeSunSplitGraph]))

/-- The `6`-vertex split graph obtained from `threeSunSplitGraph` by deleting the edge `{5, 1}`,
leaving `5` adjacent only to `2`. -/
def edgeDeletedSplitGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u.1 < 3 ∧ v.1 < 3 ∧ u ≠ v) ∨
    (u = 3 ∧ (v = 0 ∨ v = 1)) ∨ ((u = 0 ∨ u = 1) ∧ v = 3) ∨
    (u = 4 ∧ (v = 0 ∨ v = 2)) ∨ ((u = 0 ∨ u = 2) ∧ v = 4) ∨
    (u = 5 ∧ v = 2) ∨ (u = 2 ∧ v = 5)
  symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  loopless := ⟨by intro u; fin_cases u <;> decide⟩

/-- Decidable adjacency instance for `edgeDeletedSplitGraph`. -/
instance instDecidableRelEdgeDeletedSplitGraphAdj : DecidableRel edgeDeletedSplitGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u.1 < 3 ∧ v.1 < 3 ∧ u ≠ v) ∨
    (u = 3 ∧ (v = 0 ∨ v = 1)) ∨ ((u = 0 ∨ u = 1) ∧ v = 3) ∨
    (u = 4 ∧ (v = 0 ∨ v = 2)) ∨ ((u = 0 ∨ u = 2) ∧ v = 4) ∨
    (u = 5 ∧ v = 2) ∨ (u = 2 ∧ v = 5)))

/-- Definitional expansion of `edgeDeletedSplitGraph`. -/
theorem edgeDeletedSplitGraph_def :
    edgeDeletedSplitGraph =
      { Adj := fun (u v : Fin 6) ↦
          (u.1 < 3 ∧ v.1 < 3 ∧ u ≠ v) ∨
          (u = 3 ∧ (v = 0 ∨ v = 1)) ∨ ((u = 0 ∨ u = 1) ∧ v = 3) ∨
          (u = 4 ∧ (v = 0 ∨ v = 2)) ∨ ((u = 0 ∨ u = 2) ∧ v = 4) ∨
          (u = 5 ∧ v = 2) ∨ (u = 2 ∧ v = 5)
        symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
        loopless := ⟨by intro u; fin_cases u <;> decide⟩ } := by rfl

/-- Adjacency characterization for `edgeDeletedSplitGraph`. -/
@[simp, grind =]
theorem edgeDeletedSplitGraph_adj {u v : Fin 6} :
    edgeDeletedSplitGraph.Adj u v ↔
      (u.1 < 3 ∧ v.1 < 3 ∧ u ≠ v) ∨
      (u = 3 ∧ (v = 0 ∨ v = 1)) ∨ ((u = 0 ∨ u = 1) ∧ v = 3) ∨
      (u = 4 ∧ (v = 0 ∨ v = 2)) ∨ ((u = 0 ∨ u = 2) ∧ v = 4) ∨
      (u = 5 ∧ v = 2) ∨ (u = 2 ∧ v = 5) := by rfl

/-- `edgeDeletedSplitGraph` arises from `threeSunSplitGraph` by deleting
`SimpleGraph.edge 5 1`. -/
theorem edgeDeletedSplitGraph_eq_sdiff_edge :
    edgeDeletedSplitGraph = threeSunSplitGraph \ SimpleGraph.edge 5 1 := by
  ext u v; fin_cases u <;> fin_cases v <;> simp [sdiff_adj, edge_adj]

private theorem isSplitPartition_edgeDeletedSplitGraph :
    edgeDeletedSplitGraph.IsSplitPartition
      (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6))
      (({3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) := by
  refine ⟨Set.disjoint_left.mpr fun x hxK hxI ↦ by fin_cases x <;> simp at hxK hxI,
    by ext x; fin_cases x <;> simp, ?_, ?_⟩
  · intro x hx y hy hne; fin_cases x <;> fin_cases y <;> revert hx hy hne <;> decide
  · intro x hx y hy hne; fin_cases x <;> fin_cases y <;> revert hx hy hne <;> decide

/-- `edgeDeletedSplitGraph` is a split graph. -/
theorem isSplit_edgeDeletedSplitGraph : edgeDeletedSplitGraph.IsSplit :=
  ⟨_, _, isSplitPartition_edgeDeletedSplitGraph⟩

/-- `edgeDeletedSplitGraph` is chordal. -/
theorem isChordal_edgeDeletedSplitGraph : edgeDeletedSplitGraph.IsChordal :=
  isSplit_edgeDeletedSplitGraph.isChordal

/-- `edgeDeletedSplitGraph` is not a threshold graph, witnessed by the induced `P₄` on
`3, 0, 2, 5`. -/
theorem not_isThresholdGraph_edgeDeletedSplitGraph :
    ¬ edgeDeletedSplitGraph.IsThresholdGraph :=
  fun hG ↦ hG.isEmpty_pathGraph_four_embedding.false
    { toFun := ![3, 0, 2, 5]
      inj' := fun i j h ↦ by fin_cases i <;> fin_cases j <;> revert h <;> decide
      map_rel_iff' := fun {i j} ↦ by fin_cases i <;> fin_cases j <;> decide }

/-- The inclusion-maximal cliques of `edgeDeletedSplitGraph` are `{0, 1, 2}`, `{0, 1, 3}`,
`{0, 2, 4}`, and `{2, 5}`. -/
theorem maximalCliquesFinset_edgeDeletedSplitGraph :
    edgeDeletedSplitGraph.maximalCliquesFinset = {{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {2, 5}} := by
  have hssub : ∀ v ∈ (({3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)),
      edgeDeletedSplitGraph.neighborSet v ⊂ (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) := by
    intro v hv; rw [ssubset_iff_subset_not_subset]; fin_cases v <;> simp at hv
    · exact ⟨fun x hx ↦ by fin_cases x <;> revert hx <;> decide,
        fun h ↦ absurd (h (by simp : (2 : Fin 6) ∈ (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6))))
          (by decide)⟩
    · exact ⟨fun x hx ↦ by fin_cases x <;> revert hx <;> decide,
        fun h ↦ absurd (h (by simp : (1 : Fin 6) ∈ (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6))))
          (by decide)⟩
    · exact ⟨fun x hx ↦ by fin_cases x <;> revert hx <;> decide,
        fun h ↦ absurd (h (by simp : (0 : Fin 6) ∈ (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6))))
          (by decide)⟩
  rw [maximalCliquesFinset_eq_of_isSplitPartition isSplitPartition_edgeDeletedSplitGraph hssub]
  decide

/-- `edgeDeletedSplitGraph` has `4` inclusion-maximal cliques. -/
theorem card_maximalCliquesFinset_edgeDeletedSplitGraph :
    edgeDeletedSplitGraph.maximalCliquesFinset.card = 4 := by
  rw [maximalCliquesFinset_edgeDeletedSplitGraph]; decide

private theorem isSubtree_compl_of_degree_eq_one {W : Type*} [Fintype W] {T : SimpleGraph W}
    [DecidableRel T.Adj] (hT : T.IsTree) {x : W} (hdeg : T.degree x = 1)
    (hne : ({x}ᶜ : Set W).Nonempty) :
    IsSubtree T ({x}ᶜ : Set W) := by
  rw [isSubtree_iff_nonempty_and_preconnected hT]
  refine ⟨hne, hT.connected.preconnected.induce_of_degree_eq_one fun v hv ↦ ?_⟩
  obtain rfl : v = x := by simpa using hv
  intro a ha b hb
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hdeg : (T.neighborFinset v).card = 1)
  have ha' : a ∈ ({z} : Finset W) := hz ▸ (mem_neighborFinset T v a).mpr ha
  have hb' : b ∈ ({z} : Finset W) := hz ▸ (mem_neighborFinset T v b).mpr hb
  simp only [mem_singleton] at ha' hb'
  exact ha'.trans hb'.symm

private theorem isSubtree_pair_of_adj {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {a b : W} (hadj : T.Adj a b) :
    IsSubtree T ({a, b} : Set W) := by
  rw [isSubtree_iff_connected hT]
  have hreach : ∀ u : ({a, b} : Set W), (T.induce ({a, b} : Set W)).Reachable ⟨a, by simp⟩ u := by
    rintro ⟨u, hu⟩
    rcases Set.mem_insert_iff.mp hu with rfl | hub
    · exact Reachable.refl _
    · obtain rfl := Set.mem_singleton_iff.mp hub
      exact SimpleGraph.Adj.reachable hadj
  have _ : Nonempty ({a, b} : Set W) := ⟨⟨a, by simp⟩⟩
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- `edgeDeletedSplitGraph` is clique tree universal, showing that threshold graphs are a proper
subclass of clique tree universal chordal graphs. -/
theorem isCliqueTreeUniversal_edgeDeletedSplitGraph :
    IsCliqueTreeUniversal edgeDeletedSplitGraph := by
  rw [isCliqueTreeUniversal_iff]
  refine ⟨isChordal_edgeDeletedSplitGraph, fun {W} _ T hT hcard ↦ ?_⟩
  classical
  rw [card_maximalCliquesFinset_edgeDeletedSplitGraph] at hcard
  have _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w₀, w₃, h03, hdeg0, hdeg3⟩ := hT.exists_ne_and_degree_eq_one
  obtain ⟨w₁, hw₁_eq⟩ := Finset.card_eq_one.mp hdeg0
  have hadj01 : T.Adj w₀ w₁ := (mem_neighborFinset T w₀ w₁).mp (hw₁_eq ▸ mem_singleton_self w₁)
  have h01 : w₀ ≠ w₁ := hadj01.ne
  have h13 : w₁ ≠ w₃ := by
    intro heq; subst heq
    have hconn_compl : (T.induce ({w₀}ᶜ : Set W)).Connected :=
      (isSubtree_iff_connected hT).mp (isSubtree_compl_of_degree_eq_one hT hdeg0 ⟨w₁, h01.symm⟩)
    have hcard_compl : Fintype.card ({w₀}ᶜ : Set W) = 3 := by
      have _ : Unique ({w₀} : Set W) := ⟨⟨⟨w₀, rfl⟩⟩, fun a ↦ Subtype.ext a.2⟩
      rw [Fintype.card_compl_set, hcard, Fintype.card_unique]
    have _ : Nontrivial ({w₀}ᶜ : Set W) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨y, hy⟩ := exists_ne (⟨w₁, h01.symm⟩ : ({w₀}ᶜ : Set W))
    obtain ⟨p⟩ := hconn_compl.preconnected ⟨w₁, h01.symm⟩ y
    cases p with
    | nil => exact hy rfl
    | @cons _ z _ hadjz _ =>
      obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hdeg3
      have hw₀_mem : w₀ ∈ ({z₀} : Finset W) :=
        hz₀ ▸ (mem_neighborFinset T w₁ w₀).mpr hadj01.symm
      have hz_mem : z.1 ∈ ({z₀} : Finset W) :=
        hz₀ ▸ (mem_neighborFinset T w₁ z.1).mpr hadjz
      simp only [mem_singleton] at hw₀_mem hz_mem
      exact z.2 (hz_mem.trans hw₀_mem.symm)
  let rest : Finset W := univ \ {w₀, w₁, w₃}
  have hcard_triple : ({w₀, w₁, w₃} : Finset W).card = 3 := by
    rw [card_insert_of_notMem (by simp [h01, h03]),
      card_insert_of_notMem (by simp [h13]), card_singleton]
  have hrest_card : rest.card = 1 := by
    rw [Finset.card_sdiff_of_subset (subset_univ _), card_univ, hcard, hcard_triple]
  obtain ⟨w₂, hw₂_eq⟩ := Finset.card_eq_one.mp hrest_card
  have hw₂_mem : w₂ ∈ rest := hw₂_eq ▸ mem_singleton_self w₂
  have h20 : w₂ ≠ w₀ := fun h ↦ by simp [rest, h] at hw₂_mem
  have h21 : w₂ ≠ w₁ := fun h ↦ by simp [rest, h] at hw₂_mem
  have h23 : w₂ ≠ w₃ := fun h ↦ by simp [rest, h] at hw₂_mem
  have huniv : ∀ u : W, u = w₀ ∨ u = w₁ ∨ u = w₂ ∨ u = w₃ := fun u ↦ by
    by_cases h : u ∈ ({w₀, w₁, w₃} : Finset W)
    · rcases mem_insert.mp h with rfl | h
      · exact Or.inl rfl
      · rcases mem_insert.mp h with rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (mem_singleton.mp h)))
    · have hu_rest : u ∈ rest := mem_sdiff.mpr ⟨mem_univ u, h⟩
      rw [hw₂_eq, mem_singleton] at hu_rest
      exact Or.inr (Or.inr (Or.inl hu_rest))
  have hC₀ : ({0, 1, 3} : Finset (Fin 6)) ∈ edgeDeletedSplitGraph.maximalCliquesFinset := by
    rw [maximalCliquesFinset_edgeDeletedSplitGraph]; simp
  have hC₁ : ({0, 1, 2} : Finset (Fin 6)) ∈ edgeDeletedSplitGraph.maximalCliquesFinset := by
    rw [maximalCliquesFinset_edgeDeletedSplitGraph]; simp
  have hC₂ : ({0, 2, 4} : Finset (Fin 6)) ∈ edgeDeletedSplitGraph.maximalCliquesFinset := by
    rw [maximalCliquesFinset_edgeDeletedSplitGraph]; simp
  have hC₃ : ({2, 5} : Finset (Fin 6)) ∈ edgeDeletedSplitGraph.maximalCliquesFinset := by
    rw [maximalCliquesFinset_edgeDeletedSplitGraph]; simp
  let f : Fin 4 → W := ![w₀, w₁, w₂, w₃]
  have hf_bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, by simp [hcard]⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij
    · rfl
    · exact (h01 hij).elim
    · exact (h20 hij.symm).elim
    · exact (h03 hij).elim
    · exact (h01 hij.symm).elim
    · rfl
    · exact (h21 hij.symm).elim
    · exact (h13 hij).elim
    · exact (h20 hij).elim
    · exact (h21 hij).elim
    · rfl
    · exact (h23 hij).elim
    · exact (h03 hij.symm).elim
    · exact (h13 hij.symm).elim
    · exact (h23 hij.symm).elim
    · rfl
  let g : Fin 4 → edgeDeletedSplitGraph.maximalCliquesFinset :=
    ![⟨{0, 1, 3}, hC₀⟩, ⟨{0, 1, 2}, hC₁⟩, ⟨{0, 2, 4}, hC₂⟩, ⟨{2, 5}, hC₃⟩]
  have hg_bij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨?_, ?_⟩
    · intro i j hij
      have hsub := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> dsimp [g] at hsub
      all_goals first | rfl | exact absurd hsub (by clear * -; decide)
    · rw [Fintype.card_fin, Fintype.card_coe, card_maximalCliquesFinset_edgeDeletedSplitGraph]
  let ef : Fin 4 ≃ W := Equiv.ofBijective f hf_bij
  let eg : Fin 4 ≃ edgeDeletedSplitGraph.maximalCliquesFinset := Equiv.ofBijective g hg_bij
  let σ : W ≃ edgeDeletedSplitGraph.maximalCliquesFinset := ef.symm.trans eg
  have hσ0 : (σ w₀).1 = {0, 1, 3} := by
    have : ef.symm w₀ = 0 := ef.symm_apply_eq.mpr rfl
    simp [σ, eg, g, this]
  have hσ1 : (σ w₁).1 = {0, 1, 2} := by
    have : ef.symm w₁ = 1 := ef.symm_apply_eq.mpr rfl
    simp [σ, eg, g, this]
  have hσ2 : (σ w₂).1 = {0, 2, 4} := by
    have : ef.symm w₂ = 2 := ef.symm_apply_eq.mpr rfl
    simp [σ, eg, g, this]
  have hσ3 : (σ w₃).1 = {2, 5} := by
    have : ef.symm w₃ = 3 := ef.symm_apply_eq.mpr rfl
    simp [σ, eg, g, this]
  refine ⟨σ, isCliqueTreePair_iff.mpr ⟨hT, fun v ↦ ?_⟩⟩
  fin_cases v
  · change IsSubtree T {u : W | (0 : Fin 6) ∈ (σ u).1}
    have hset : {u : W | (0 : Fin 6) ∈ (σ u).1} = ({w₃}ᶜ : Set W) := by
      ext u; rcases huniv u with rfl | rfl | rfl | rfl <;>
        simp [hσ0, hσ1, hσ2, hσ3, h03, h13, h23]
    rw [hset]; exact isSubtree_compl_of_degree_eq_one hT hdeg3 ⟨w₀, h03⟩
  · change IsSubtree T {u : W | (1 : Fin 6) ∈ (σ u).1}
    have hset : {u : W | (1 : Fin 6) ∈ (σ u).1} = ({w₀, w₁} : Set W) := by
      ext u; rcases huniv u with rfl | rfl | rfl | rfl <;>
        simp [hσ0, hσ1, hσ2, hσ3, h20, h21, h03.symm, h13.symm]
    rw [hset]; exact isSubtree_pair_of_adj hT hadj01
  · change IsSubtree T {u : W | (2 : Fin 6) ∈ (σ u).1}
    have hset : {u : W | (2 : Fin 6) ∈ (σ u).1} = ({w₀}ᶜ : Set W) := by
      ext u; rcases huniv u with rfl | rfl | rfl | rfl <;>
        simp [hσ0, hσ1, hσ2, hσ3, h01.symm, h20, h03.symm]
    rw [hset]; exact isSubtree_compl_of_degree_eq_one hT hdeg0 ⟨w₁, h01.symm⟩
  · change IsSubtree T {u : W | (3 : Fin 6) ∈ (σ u).1}
    have hset : {u : W | (3 : Fin 6) ∈ (σ u).1} = {w₀} := by
      ext u; rcases huniv u with rfl | rfl | rfl | rfl <;>
        simp [hσ0, hσ1, hσ2, hσ3, h01.symm, h20, h03.symm]
    rw [hset]; exact isSubtree_singleton T w₀
  · change IsSubtree T {u : W | (4 : Fin 6) ∈ (σ u).1}
    have hset : {u : W | (4 : Fin 6) ∈ (σ u).1} = {w₂} := by
      ext u; rcases huniv u with rfl | rfl | rfl | rfl <;>
        simp [hσ0, hσ1, hσ2, hσ3, h20.symm, h21.symm, h23.symm]
    rw [hset]; exact isSubtree_singleton T w₂
  · change IsSubtree T {u : W | (5 : Fin 6) ∈ (σ u).1}
    have hset : {u : W | (5 : Fin 6) ∈ (σ u).1} = {w₃} := by
      ext u; rcases huniv u with rfl | rfl | rfl | rfl <;>
        simp [hσ0, hσ1, hσ2, hσ3, h03, h13, h23]
    rw [hset]; exact isSubtree_singleton T w₃

end Papers.arxiv_2509_14393
