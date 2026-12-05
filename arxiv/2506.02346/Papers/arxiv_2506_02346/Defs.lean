module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Alejandro-Soto, Joel Antonio
   Trejo-Sanchez, Carlos Segura, "A Practical Linear Time Algorithm for Optimal Tree
   Decomposition of Halin Graphs", arXiv:2506.02346, https://arxiv.org/abs/2506.02346. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Rotate
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Halin Graphs and Rooted Tree Preliminaries

This module formalizes Section 3 (`Sec:PrelTerm`, lines 226–271) of Alejandro-Soto,
Trejo-Sanchez, and Segura (*A Practical Linear Time Algorithm for Optimal Tree Decomposition of
Halin Graphs*, `arXiv:2506.02346`), including:

- Rooted-tree terminology: leaves, internal vertices, child degree `δ_c`, subtrees `T_v`, subtree
  leaves, vertex height `h(v)`, and **Remark 1** (`rem:parentleaves`).
- The canonical Halin graph carrier `HalinGraph V`, built from a finite skeleton tree `S_k` with
  `|V| ≥ 4`, no degree-2 vertices, and a genus-zero combinatorial planar embedding
  `SimpleGraph.PlanarRotation` from `PaperLib`.
- Derivation of the canonical leaf cycle `C = (V_C, E_C)` from the single facial boundary walk of
  the planar tree embedding, disjointness of `E_T` and `E_C`, minimum degree at least `3` in
  `H = S_k ⊔ C`, and the lower bound `3 ≤ H.graph.treewidth` via `CslibFrontier`'s
  `SimpleGraph.minDegree_le_treewidth`.
- Proofs of **Remark 2** (`rem:subtree_leaves_connected`: subtree leaves induce a connected
  subgraph of the leaf cycle `C`) and **Remark 3** (`remark:vertexdegree3`: existence of an
  internal vertex of degree at least `3`).

## Main definitions

- `Papers.arxiv_2506_02346.IsLeaf`, `Papers.arxiv_2506_02346.IsInternal`,
  `Papers.arxiv_2506_02346.childCount`, `Papers.arxiv_2506_02346.subtreeFinset`,
  `Papers.arxiv_2506_02346.subtreeLeaves`, `Papers.arxiv_2506_02346.vertexHeight`.
- `Papers.arxiv_2506_02346.CyclicAdj`, `Papers.arxiv_2506_02346.HalinGraph`,
  `Papers.arxiv_2506_02346.IsHalinGraph`.
- `Papers.arxiv_2506_02346.HalinGraph.faceWalk`,
  `Papers.arxiv_2506_02346.HalinGraph.leafWalkFrom`,
  `Papers.arxiv_2506_02346.HalinGraph.leafCycle`,
  `Papers.arxiv_2506_02346.HalinGraph.graph`.

## Main results

- `Papers.arxiv_2506_02346.exists_vertex_all_children_leaves` (Remark 1, `rem:parentleaves`).
- `Papers.arxiv_2506_02346.HalinGraph.subtreeLeaves_connected_in_leafCycle` (Remark 2,
  `rem:subtree_leaves_connected`).
- `Papers.arxiv_2506_02346.HalinGraph.exists_internal_degree_ge_three` (Remark 3,
  `remark:vertexdegree3`).
- `Papers.arxiv_2506_02346.HalinGraph.three_le_treewidth`: every Halin graph has treewidth at
  least `3`.
-/

public section

namespace Papers.arxiv_2506_02346

open SimpleGraph

/-! ### Rooted Tree Preliminaries -/

section TreePreliminaries

variable {V : Type*}

private theorem ncard_neighborSet_eq_degree [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (v : V) : (T.neighborSet v).ncard = T.degree v := by
  rw [← T.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, T.coe_neighborFinset]

private theorem degree_pos_of_adj [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {v w : V} (h : T.Adj v w) : 0 < T.degree v := by
  rw [← T.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset T v w).mpr h⟩

/-- A vertex `v` of a graph `T` is a *leaf* if it has degree `1` (equivalently, `ncard = 1`). -/
def IsLeaf (T : SimpleGraph V) (v : V) : Prop :=
  (T.neighborSet v).ncard = 1

/-- A vertex `v` of a graph `T` is an *internal vertex* if it is not a leaf. -/
def IsInternal (T : SimpleGraph V) (v : V) : Prop :=
  ¬ IsLeaf T v

theorem isInternal_iff {T : SimpleGraph V} {v : V} : IsInternal T v ↔ ¬ IsLeaf T v :=
  Iff.rfl

theorem isLeaf_iff_degree_eq_one [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj] {v : V} :
    IsLeaf T v ↔ T.degree v = 1 := by
  rw [IsLeaf, ncard_neighborSet_eq_degree]

/-- Computable decidability of `IsLeaf` on finite graphs with decidable adjacency. -/
instance instDecidablePredIsLeaf [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] :
    DecidablePred (IsLeaf T) := fun v ↦
  decidable_of_iff (T.degree v = 1) isLeaf_iff_degree_eq_one.symm

theorem isInternal_iff_degree_ne_one [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {v : V} : IsInternal T v ↔ T.degree v ≠ 1 := by
  rw [IsInternal, isLeaf_iff_degree_eq_one]

theorem isLeaf_iff_existsUnique_adj {T : SimpleGraph V} {v : V} :
    IsLeaf T v ↔ ∃! w, T.Adj v w := by
  rw [IsLeaf, Set.ncard_eq_one]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_, fun u hu ↦ ?_⟩
    · have : w ∈ T.neighborSet v := hw ▸ Set.mem_singleton w
      exact this
    · have : u ∈ ({w} : Set V) := hw ▸ hu
      exact Set.mem_singleton_iff.mp this
  · rintro ⟨w, hw, huniq⟩
    refine ⟨w, ?_⟩
    ext u
    exact ⟨fun hu ↦ Set.mem_singleton_iff.mpr (huniq u hu),
      fun hu ↦ (Set.mem_singleton_iff.mp hu) ▸ hw⟩

/-- The *degree children* `δ_c(v)` of `v` in a tree `T` rooted at `r`: the number of children of
`v`. -/
noncomputable def childCount {T : SimpleGraph V} (hT : T.IsTree) (r v : V) : ℕ :=
  (hT.children r v).ncard

/-- The finite set of vertices in the subtree `T_v` rooted at `v` in `(T, r)`. -/
noncomputable def subtreeFinset [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (hT.IsAncestor r v)

/-- The finite set of leaves in the subtree `T_v` rooted at `v` in `(T, r)`. -/
noncomputable def subtreeLeaves [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    Finset V := by
  classical
  exact (subtreeFinset hT r v).filter (IsLeaf T)

/-- The *height* `h(v)` of `v` in `(T, r)`: the maximum distance from `v` to any leaf in `T_v`. -/
noncomputable def vertexHeight [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r v : V) : ℕ :=
  (subtreeLeaves hT r v).sup (T.dist v)

theorem mem_subtreeFinset_iff [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {r v u : V} :
    u ∈ subtreeFinset hT r v ↔ hT.IsAncestor r v u := by
  classical
  simp [subtreeFinset]

theorem mem_subtreeLeaves_iff [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {r v u : V} :
    u ∈ subtreeLeaves hT r v ↔ hT.IsAncestor r v u ∧ IsLeaf T u := by
  classical
  simp [subtreeLeaves, subtreeFinset]

theorem childCount_eq_card_childrenFinset {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (r v : V) :
    childCount hT r v = (hT.childrenFinset r v).card := by
  rw [childCount, ← hT.coe_childrenFinset r v, Set.ncard_coe_finset]

/-- In a rooted tree `(T, r)`, the neighbors of `r` are precisely its children. -/
theorem neighborSet_root_eq_children {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    T.neighborSet r = hT.children r r := by
  ext w
  simp only [mem_neighborSet, IsTree.mem_children_iff, IsTree.isChild_def,
    IsTree.isAncestor_root, and_true]

/-- In a rooted tree `(T, r)`, the neighbors of a non-root vertex `v` are its parent together with
its children. -/
theorem neighborSet_eq_insert_parent_children {T : SimpleGraph V} (hT : T.IsTree) {r v : V}
    (hv : v ≠ r) :
    T.neighborSet v = insert (hT.treeParent r v) (hT.children r v) := by
  ext w
  simp only [mem_neighborSet, Set.mem_insert_iff, IsTree.mem_children_iff]
  rw [hT.adj_iff_isChild_or_isChild (o := r)]
  constructor
  · rintro (hchild | hpar)
    · exact Or.inr hchild
    · exact Or.inl ((hT.treeParent_eq_iff hv).mpr hpar).symm
  · rintro (rfl | hchild)
    · exact Or.inr (hT.isChild_treeParent hv)
    · exact Or.inl hchild

theorem treeParent_notMem_children {T : SimpleGraph V} (hT : T.IsTree) {r v : V} (hv : v ≠ r) :
    hT.treeParent r v ∉ hT.children r v := by
  intro hmem
  have h1 := hmem.vertexLength_eq
  have h2 := hT.vertexLength_treeParent_add_one hv
  omega

/-- Degree of the root equals its child count. -/
theorem degree_root_eq_childCount [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (r : V) : T.degree r = childCount hT r r := by
  rw [← ncard_neighborSet_eq_degree, neighborSet_root_eq_children, childCount]

/-- Degree of a non-root vertex equals its child count plus one (for its parent). -/
theorem degree_eq_childCount_add_one [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {r v : V} (hv : v ≠ r) :
    T.degree v = childCount hT r v + 1 := by
  rw [← ncard_neighborSet_eq_degree, neighborSet_eq_insert_parent_children hT hv,
    Set.ncard_insert_of_notMem (treeParent_notMem_children hT hv) (Set.toFinite _), childCount]

/-- A non-root vertex is a leaf iff it has no children. -/
theorem isLeaf_iff_children_eq_empty [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {r v : V}
    (hv : v ≠ r) : IsLeaf T v ↔ hT.children r v = ∅ := by
  classical
  have := Fintype.ofFinite V
  rw [isLeaf_iff_degree_eq_one, degree_eq_childCount_add_one hT hv]
  simp only [Nat.add_eq_right, childCount, Set.ncard_eq_zero (Set.toFinite _)]

/-- A non-root vertex is a leaf iff its child count is `0`. -/
theorem isLeaf_iff_childCount_eq_zero [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {r v : V}
    (hv : v ≠ r) : IsLeaf T v ↔ childCount hT r v = 0 := by
  rw [isLeaf_iff_children_eq_empty hT hv, childCount, Set.ncard_eq_zero (Set.toFinite _)]

/-- If `v` is a non-root leaf, its subtree consists solely of `v`. -/
theorem subtreeFinset_eq_singleton_of_isLeaf [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {r v : V} (hv : v ≠ r) (hleaf : IsLeaf T v) :
    subtreeFinset hT r v = {v} := by
  ext u
  rw [mem_subtreeFinset_iff, Finset.mem_singleton]
  constructor
  · intro hanc
    by_contra hne
    have hmem : u ∈ hT.sector r v ∧ u ≠ v := ⟨hanc, hne⟩
    obtain ⟨c, ⟨hchild, _⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp hmem
    have hempty := (isLeaf_iff_children_eq_empty hT hv).mp hleaf
    exact Set.notMem_empty c (hempty ▸ hchild)
  · intro hu
    rw [hu]
    exact hT.isAncestor_refl r v

/-- Every subtree of a nontrivial finite rooted tree contains at least one leaf. -/
theorem subtreeLeaves_nonempty [Fintype V] [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree)
    (r v : V) : (subtreeLeaves hT r v).Nonempty := by
  classical
  have hsub_ne : (subtreeFinset hT r v).Nonempty :=
    ⟨v, (mem_subtreeFinset_iff hT).mpr (hT.isAncestor_refl r v)⟩
  obtain ⟨u, hu, hmax⟩ := (subtreeFinset hT r v).exists_max_image (T.vertexLength r) hsub_ne
  have hanc : hT.IsAncestor r v u := (mem_subtreeFinset_iff hT).mp hu
  have hnochild : hT.children r u = ∅ := by
    ext c
    simp only [IsTree.mem_children_iff, Set.mem_empty_iff_false, iff_false]
    intro hchild
    have hc_mem : c ∈ subtreeFinset hT r v :=
      (mem_subtreeFinset_iff hT).mpr (hT.isAncestor_trans hanc hchild.isAncestor)
    have hle := hmax c hc_mem
    have hlen := hchild.vertexLength_eq
    omega
  have hu_ne : u ≠ r := by
    intro hur
    rw [hur] at hnochild
    have hdeg0 : T.degree r = 0 := by
      rw [degree_root_eq_childCount hT r, childCount, hnochild, Set.ncard_empty]
    obtain ⟨w, hw⟩ := exists_ne r
    have hpos : 0 < T.degree r := by
      obtain ⟨p⟩ := hT.connected.preconnected r w
      have hnn := Walk.not_nil_of_ne hw.symm (p := p)
      exact degree_pos_of_adj (p.adj_snd hnn)
    omega
  exact ⟨u, (mem_subtreeLeaves_iff hT).mpr
    ⟨hanc, (isLeaf_iff_children_eq_empty hT hu_ne).mpr hnochild⟩⟩

/-- For a tree rooted at an internal vertex `r` on a nontrivial finite vertex set, a vertex has
height `0` iff it is a leaf. -/
theorem vertexHeight_eq_zero_iff [Fintype V] [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} (hr : IsInternal T r) (v : V) :
    vertexHeight hT r v = 0 ↔ IsLeaf T v := by
  classical
  constructor
  · intro h0
    obtain ⟨l, hl⟩ := subtreeLeaves_nonempty hT r v
    have hle : T.dist v l ≤ 0 := h0 ▸ Finset.le_sup (f := T.dist v) hl
    have hvl : v = l := hT.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)
    exact hvl ▸ ((mem_subtreeLeaves_iff hT).mp hl).2
  · intro hleaf
    have hv_ne : v ≠ r := fun h ↦ hr (h ▸ hleaf)
    have hsub : subtreeLeaves hT r v = {v} := by
      ext u
      rw [mem_subtreeLeaves_iff, Finset.mem_singleton]
      constructor
      · intro ⟨hanc, _⟩
        have : u ∈ subtreeFinset hT r v := (mem_subtreeFinset_iff hT).mpr hanc
        rw [subtreeFinset_eq_singleton_of_isLeaf hT hv_ne hleaf, Finset.mem_singleton] at this
        exact this
      · intro hu
        rw [hu]
        exact ⟨hT.isAncestor_refl r v, hleaf⟩
    rw [vertexHeight, hsub, Finset.sup_singleton, T.dist_self]

/-- **Remark 1** (`rem:parentleaves`, `main.tex:240-243`): in any finite tree `T` rooted at `r`,
there exists a vertex `u` whose children are all leaves. -/
theorem exists_vertex_all_children_leaves [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∃ u : V, ∀ c : V, hT.IsChild r u c → IsLeaf T c := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨u, _, hmax⟩ := Finset.univ.exists_max_image (T.vertexLength r) ⟨r, Finset.mem_univ r⟩
  refine ⟨u, fun c hc ↦ ?_⟩
  have hle := hmax c (Finset.mem_univ c)
  have hlen := hc.vertexLength_eq
  omega

/-- Strengthened **Remark 1** (`rem:parentleaves`) on any nontrivial finite tree: there exists a
vertex `u` that has at least one child and all of whose children are leaves. -/
theorem exists_parent_with_children_all_leaves [Finite V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    ∃ u : V, (hT.children r u).Nonempty ∧ ∀ c : V, hT.IsChild r u c → IsLeaf T c := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨w, _, hmax⟩ := Finset.univ.exists_max_image (T.vertexLength r) ⟨r, Finset.mem_univ r⟩
  have hw_ne : w ≠ r := by
    intro hwr
    obtain ⟨z, hz⟩ := exists_ne r
    have hle := hmax z (Finset.mem_univ z)
    have hpos := hT.vertexLength_pos_of_ne hz
    rw [hwr, vertexLength_self] at hle
    omega
  refine ⟨hT.treeParent r w, ⟨w, hT.isChild_treeParent hw_ne⟩, fun c hc ↦ ?_⟩
  rw [isLeaf_iff_children_eq_empty hT hc.ne_root]
  ext d
  simp only [IsTree.mem_children_iff, Set.mem_empty_iff_false, iff_false]
  intro hd
  have hle := hmax d (Finset.mem_univ d)
  have h1 := hd.vertexLength_eq
  have h2 := hc.vertexLength_eq
  have h3 := hT.vertexLength_treeParent_add_one hw_ne
  omega

end TreePreliminaries

/-! ### Cyclic Adjacency on Lists -/

section CyclicAdj

variable {α : Type*}

/-- Two elements `u, v` are *cyclically adjacent* in a list `L` if they occupy consecutive
positions modulo `L.length`. -/
def CyclicAdj (L : List α) (u v : α) : Prop :=
  ∃ (i : ℕ) (hi : i < L.length),
    let j := (i + 1) % L.length
    have hj : j < L.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
    (L[i]'hi = u ∧ L[j]'hj = v) ∨ (L[i]'hi = v ∧ L[j]'hj = u)

theorem cyclicAdj_iff {L : List α} {u v : α} :
    CyclicAdj L u v ↔
      ∃ (i : ℕ) (hi : i < L.length),
        let j := (i + 1) % L.length
        have hj : j < L.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
        (L[i]'hi = u ∧ L[j]'hj = v) ∨ (L[i]'hi = v ∧ L[j]'hj = u) :=
  Iff.rfl

theorem cyclicAdj_symm {L : List α} {u v : α} (h : CyclicAdj L u v) : CyclicAdj L v u := by
  rcases h with ⟨i, hi, h1 | h2⟩
  · exact ⟨i, hi, Or.inr h1⟩
  · exact ⟨i, hi, Or.inl h2⟩

theorem cyclicAdj_ne_of_nodup {L : List α} (hnd : L.Nodup) (hlen : 2 ≤ L.length) {u v : α}
    (h : CyclicAdj L u v) : u ≠ v := by
  rcases h with ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · intro heq
    have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hlt | heql
    · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
    · have heql' : i + 1 = L.length := heql
      rw [heql', Nat.mod_self] at hidx; omega
  · intro heq
    have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq.symm
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hlt | heql
    · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
    · have heql' : i + 1 = L.length := heql
      rw [heql', Nat.mod_self] at hidx; omega

private theorem cyclicAdj_rotate_imp {L : List α} {k : ℕ} {u v : α} (h : CyclicAdj L u v) :
    CyclicAdj (L.rotate k) u v := by
  rcases h with ⟨i, hi, hpair⟩
  have hpos : 0 < L.length := Nat.zero_lt_of_lt hi
  set n := L.length
  set k' := k % n
  have hk' : k' < n := Nat.mod_lt k hpos
  set i' := (i + n - k') % n
  have hi' : i' < (L.rotate k).length := by
    rw [List.length_rotate]; exact Nat.mod_lt _ hpos
  have hj' : (i' + 1) % (L.rotate k).length < (L.rotate k).length :=
    Nat.mod_lt _ (by rw [List.length_rotate]; exact hpos)
  have hshift : (i' + k) % n = i := by
    have hmod : (i' + k) % n = ((i + n - k') + k') % n := by
      simp only [i', k', Nat.add_mod, Nat.mod_mod]
    rw [hmod]
    have hsub : i + n - k' + k' = i + n := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hget1 : (L.rotate k)[i']'hi' = L[i]'hi := by
    rw [List.getElem_rotate]
    congr 1
  have hget2 : (L.rotate k)[(i' + 1) % (L.rotate k).length]'hj' =
      L[(i + 1) % n]'(Nat.mod_lt _ hpos) := by
    rw [List.getElem_rotate]
    congr 1
    simp only [List.length_rotate]
    have h1 : ((i' + 1) % n + k) % n = (i' + k + 1) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rw [h1, Nat.add_mod (i' + k) 1 n, hshift, Nat.add_mod_mod]
  refine ⟨i', hi', ?_⟩
  simpa only [hget1, hget2] using hpair

theorem cyclicAdj_rotate_iff {L : List α} (k : ℕ) {u v : α} :
    CyclicAdj (L.rotate k) u v ↔ CyclicAdj L u v := by
  constructor
  · intro h
    cases L with
    | nil => simpa [List.rotate_nil] using h
    | cons a t =>
      have hpos : 0 < (a :: t).length := Nat.succ_pos _
      set L' := a :: t
      set m := L'.length - k % L'.length
      have hback : (L'.rotate k).rotate m = L' := by
        rw [List.rotate_rotate]
        have hlt : k % L'.length < L'.length := Nat.mod_lt k hpos
        have hzero : (k + m) % L'.length = 0 := by
          have hk : k = L'.length * (k / L'.length) + k % L'.length :=
            (Nat.div_add_mod k L'.length).symm
          have hsum : k + m = L'.length * (k / L'.length + 1) := by
            dsimp only [m]
            rw [Nat.mul_add, mul_one]
            omega
          rw [hsum, Nat.mul_mod_right]
        rw [← List.rotate_mod, hzero, List.rotate_zero]
      exact hback ▸ cyclicAdj_rotate_imp h
  · exact cyclicAdj_rotate_imp

/-- Filtering a rotated list yields a rotation of the filtered list. -/
theorem filter_rotate_eq_rotate_filter (L : List α) (p : α → Bool) (k : ℕ) :
    ∃ j : ℕ, (L.rotate k).filter p = (L.filter p).rotate j := by
  cases L with
  | nil => exact ⟨0, by simp⟩
  | cons a t =>
    set L' := a :: t
    set r := k % L'.length
    have hr_le : r ≤ L'.length := (Nat.mod_lt k (Nat.succ_pos _)).le
    have hrot : L'.rotate k = L'.drop r ++ L'.take r := by
      rw [← List.rotate_mod, List.rotate_eq_drop_append_take hr_le]
    have hfl : L'.filter p = (L'.take r).filter p ++ (L'.drop r).filter p := by
      conv_lhs => rw [← List.take_append_drop r L']
      rw [List.filter_append]
    refine ⟨((L'.take r).filter p).length, ?_⟩
    rw [hrot, List.filter_append, hfl, List.rotate_append_length_eq]

end CyclicAdj

/-! ### Halin Graphs via Combinatorial Planar Tree Embeddings -/

/-- A *Halin graph* on a finite vertex type `V` (`main.tex:245-246`): a tree skeleton `S_k` with
`|V| ≥ 4` and no vertices of degree `2`, together with a genus-zero combinatorial planar embedding
(`SimpleGraph.PlanarRotation`). The leaf cycle `C` and full Halin graph `H = S_k ⊔ C` are
canonically determined by the facial boundary walk of `embedding`. -/
structure HalinGraph (V : Type*) [Finite V] where
  /-- The spanning tree skeleton `S_k = (V_T, E_T)`. -/
  skeleton : SimpleGraph V
  /-- The skeleton is a tree. -/
  isTree : skeleton.IsTree
  /-- No vertex of the skeleton has degree `2`. -/
  no_degree_two : ∀ v : V, (skeleton.neighborSet v).ncard ≠ 2
  /-- The graph has at least `4` vertices (`K_4` is the smallest Halin graph). -/
  four_le_card : 4 ≤ Nat.card V
  /-- A planar (genus-zero) combinatorial rotation system of the skeleton tree. -/
  embedding : skeleton.PlanarRotation

namespace HalinGraph

section Finite

variable {V : Type*} [Finite V]

/-- Every Halin graph has at least `4` vertices, hence a nontrivial vertex type. -/
theorem nontrivial (H : HalinGraph V) : Nontrivial V := by
  have := H.four_le_card
  exact Finite.one_lt_card_iff_nontrivial.mp (by omega)

variable (H : HalinGraph V)

/-- The dart type of a Halin skeleton is finite. -/
theorem finite_dart : Finite H.skeleton.Dart :=
  Finite.of_injective (fun d : H.skeleton.Dart ↦ d.toProd)
    (fun d₁ d₂ h ↦ by cases d₁; cases d₂; simp only [Dart.mk.injEq]; exact h)

/-- The set of leaves `V_C` of the skeleton `S_k`. -/
def leafSet : Set V := {v : V | IsLeaf H.skeleton v}

theorem mem_leafSet_iff {v : V} : v ∈ H.leafSet ↔ IsLeaf H.skeleton v := Iff.rfl

/-- Every vertex of a Halin skeleton has at least one neighbor. -/
theorem exists_adj_skeleton (v : V) : ∃ w : V, H.skeleton.Adj v w := by
  have := H.nontrivial
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := H.isTree.connected.preconnected v w
  have hnn := Walk.not_nil_of_ne hw.symm (p := p)
  exact ⟨p.snd, p.adj_snd hnn⟩

/-- Every Halin skeleton has at least one dart. -/
theorem nonempty_dart : Nonempty H.skeleton.Dart := by
  obtain ⟨v⟩ := H.isTree.connected.nonempty
  obtain ⟨w, hw⟩ := H.exists_adj_skeleton v
  exact ⟨⟨(v, w), hw⟩⟩

/-- No two leaves of a Halin skeleton can be adjacent in the skeleton (otherwise `|V| = 2 < 4`). -/
theorem not_adj_skeleton_of_isLeaf {u v : V} (hu : IsLeaf H.skeleton u)
    (hv : IsLeaf H.skeleton v) : ¬ H.skeleton.Adj u v := by
  intro hadj
  obtain ⟨_, _, hu_uniq⟩ := isLeaf_iff_existsUnique_adj.mp hu
  obtain ⟨_, _, hv_uniq⟩ := isLeaf_iff_existsUnique_adj.mp hv
  have hstep : ∀ {a b : V}, H.skeleton.Walk a b → (a = u ∨ a = v) → (b = u ∨ b = v) := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a b c hab _ ih =>
      rintro (rfl | rfl)
      · have hbv : b = v := (hu_uniq b hab).trans (hu_uniq v hadj).symm
        exact ih (Or.inr hbv)
      · have hbu : b = u := (hv_uniq b hab).trans (hv_uniq u hadj.symm).symm
        exact ih (Or.inl hbu)
  have hall : ∀ w : V, w = u ∨ w = v := fun w ↦ by
    obtain ⟨p⟩ := H.isTree.connected.preconnected u w
    exact hstep p (Or.inl rfl)
  classical
  have := Fintype.ofFinite V
  have hsub : (Finset.univ : Finset V) ⊆ {u, v} := fun w _ ↦ by
    simp [hall w]
  have hle : Fintype.card V ≤ 2 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le u {v})
  have h4 := H.four_le_card
  rw [Nat.card_eq_fintype_card] at h4
  omega

end Finite

section Fintype

variable {V : Type*} [Fintype V] (H : HalinGraph V)

/-- The finite set of leaves `V_C` of the skeleton `S_k`. -/
noncomputable def leafFinset : Finset V := by
  classical
  exact Finset.univ.filter (IsLeaf H.skeleton)

/-- The finite set of internal vertices `V_T \ V_C` of the skeleton `S_k`. -/
noncomputable def internalFinset : Finset V := by
  classical
  exact Finset.univ.filter (IsInternal H.skeleton)

theorem mem_leafFinset_iff {v : V} : v ∈ H.leafFinset ↔ IsLeaf H.skeleton v := by
  classical
  simp [leafFinset]

theorem mem_internalFinset_iff {v : V} :
    v ∈ H.internalFinset ↔ IsInternal H.skeleton v := by
  classical
  simp [internalFinset]

/-- Every vertex of a Halin skeleton has degree at least `1`. -/
theorem one_le_degree_skeleton [DecidableRel H.skeleton.Adj] (v : V) :
    1 ≤ H.skeleton.degree v := by
  obtain ⟨w, hw⟩ := H.exists_adj_skeleton v
  exact degree_pos_of_adj hw

/-- Every internal vertex of a Halin skeleton has degree at least `3`. -/
theorem three_le_degree_of_isInternal [DecidableRel H.skeleton.Adj] {v : V}
    (hv : IsInternal H.skeleton v) : 3 ≤ H.skeleton.degree v := by
  have h1 := H.one_le_degree_skeleton v
  have hne1 : H.skeleton.degree v ≠ 1 := isInternal_iff_degree_ne_one.mp hv
  have hne2 : H.skeleton.degree v ≠ 2 := by
    have := H.no_degree_two v
    rwa [ncard_neighborSet_eq_degree] at this
  omega

/-- Counting leaves and internal vertices via the handshaking lemma on the skeleton tree:
`#internal + 2 ≤ #leaves` and `1 ≤ #internal`. -/
theorem card_internal_and_leaves :
    1 ≤ H.internalFinset.card ∧ H.internalFinset.card + 2 ≤ H.leafFinset.card := by
  classical
  let L := H.leafFinset
  let I := H.internalFinset
  have hdisj : Disjoint L I := by
    rw [Finset.disjoint_left]
    intro v hvL hvI
    exact (H.mem_internalFinset_iff.mp hvI) (H.mem_leafFinset_iff.mp hvL)
  have hunion : L ∪ I = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, L, I, H.mem_leafFinset_iff,
      H.mem_internalFinset_iff, IsInternal]
    exact em _
  have hpart : L.card + I.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hsum_edges : ∑ v : V, H.skeleton.degree v = 2 * (Fintype.card V - 1) := by
    rw [H.skeleton.sum_degrees_eq_twice_card_edges]
    have hnc := H.isTree.ncard_edgeSet_add_one
    rw [← H.skeleton.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hnc
    omega
  have hsum_split : ∑ v : V, H.skeleton.degree v =
      ∑ v ∈ L, H.skeleton.degree v + ∑ v ∈ I, H.skeleton.degree v := by
    rw [← Finset.sum_union hdisj, hunion]
  have hsumL : ∑ v ∈ L, H.skeleton.degree v = L.card := by
    have h1 : ∀ v ∈ L, H.skeleton.degree v = 1 := fun v hv ↦
      isLeaf_iff_degree_eq_one.mp (H.mem_leafFinset_iff.mp hv)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hsumI : 3 * I.card ≤ ∑ v ∈ I, H.skeleton.degree v := by
    calc 3 * I.card = ∑ _ ∈ I, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ I, H.skeleton.degree v := Finset.sum_le_sum fun v hv ↦
          H.three_le_degree_of_isInternal (H.mem_internalFinset_iff.mp hv)
  have h4 : 4 ≤ Fintype.card V := by
    have := H.four_le_card; rwa [Nat.card_eq_fintype_card] at this
  have hL : L.card = H.leafFinset.card := rfl
  have hI : I.card = H.internalFinset.card := rfl
  have hI_pos : 1 ≤ I.card := by
    by_contra h0
    have hI_empty : I = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsum0 : ∑ v ∈ I, H.skeleton.degree v = 0 := by rw [hI_empty, Finset.sum_empty]
    omega
  constructor <;> omega

/-- **Remark 3** (`remark:vertexdegree3`, `main.tex:257-260`): every Halin graph has an internal
vertex in its skeleton of degree at least `3`. -/
theorem exists_internal_degree_ge_three [DecidableRel H.skeleton.Adj] :
    ∃ v : V, IsInternal H.skeleton v ∧ 3 ≤ H.skeleton.degree v := by
  have hpos : 0 < H.internalFinset.card := by
    have := H.card_internal_and_leaves.1; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  have hint : IsInternal H.skeleton v := H.mem_internalFinset_iff.mp hv
  exact ⟨v, hint, H.three_le_degree_of_isInternal hint⟩

/-- Every Halin graph has at least `3` leaves. -/
theorem three_le_card_leafFinset : 3 ≤ H.leafFinset.card := by
  have ⟨h1, h2⟩ := H.card_internal_and_leaves
  omega

end Fintype

section FacialWalk

variable {V : Type*} [Finite V] (H : HalinGraph V)

/-- Every Halin graph has at least `3` leaves (`Set.ncard` form). -/
theorem three_le_ncard_leafSet : 3 ≤ H.leafSet.ncard := by
  classical
  have := Fintype.ofFinite V
  have hcoe : (H.leafFinset : Set V) = H.leafSet := by
    ext v; simp [H.mem_leafFinset_iff, H.mem_leafSet_iff]
  rw [← hcoe, Set.ncard_coe_finset]
  exact H.three_le_card_leafFinset

/-! ### Facial Boundary Walk and Canonical Leaf Cycle -/

/-- The forward facial boundary walk permutation `facePerm⁻¹ = rot⁻¹ * dartRev` on `S_k.Dart`. -/
def faceWalk : Equiv.Perm H.skeleton.Dart :=
  H.embedding.facePerm⁻¹

theorem faceWalk_apply (d : H.skeleton.Dart) :
    H.faceWalk d = H.embedding.rot⁻¹ d.symm := by
  apply H.embedding.facePerm.injective
  simp only [faceWalk, PlanarRotation.facePerm_apply, Equiv.Perm.inv_def,
    Equiv.apply_symm_apply, Dart.symm_symm]

theorem faceWalk_fst (d : H.skeleton.Dart) : (H.faceWalk d).fst = d.snd := by
  rw [faceWalk_apply, H.embedding.fst_rot_inv]
  rfl

/-- Because `S_k` is a tree with a genus-zero embedding, `facePerm` has exactly one orbit. -/
theorem orbitCount_facePerm_eq_one : TauCeti.orbitCount H.embedding.facePerm = 1 := by
  have := Fintype.ofFinite V
  have heu := H.embedding.euler_formula H.exists_adj_skeleton
  have htree := H.isTree.ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card] at htree
  omega

/-- `faceWalk` acts transitively as a single cycle on all darts of the skeleton tree. -/
theorem faceWalk_sameCycle (d₁ d₂ : H.skeleton.Dart) : H.faceWalk.SameCycle d₁ d₂ := by
  have := H.finite_dart
  have h1 : TauCeti.orbitCount H.faceWalk ≤ 1 := by
    rw [faceWalk, Equiv.Perm.orbitCount_inv, H.orbitCount_facePerm_eq_one]
  exact (TauCeti.orbitCount_le_one_iff.mp h1) d₁ d₂

/-- Helper: integer powers of a periodic permutation reduce modulo its minimal period. -/
private theorem zpow_eq_pow_emod {α : Type*} (σ : Equiv.Perm α) (x : α) (m : ℕ) (hm : 0 < m)
    (hper : (σ ^ m) x = x) (k : ℤ) : (σ ^ k) x = (σ ^ (k.emod m).toNat) x := by
  have hperZ : (σ ^ (m : ℤ)) x = x := by rwa [zpow_natCast]
  have hpow : ∀ q : ℤ, (σ ^ ((m : ℤ) * q)) x = x := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ q ih =>
      have : (m : ℤ) * ((q : ℤ) + 1) = (m : ℤ) * q + m := by ring
      rw [this, zpow_add, Equiv.Perm.mul_apply, hperZ, ih]
    | pred q ih =>
      have : (m : ℤ) * (-(q : ℤ) - 1) = (m : ℤ) * (-q) - m := by ring
      rw [this, zpow_sub, Equiv.Perm.mul_apply]
      have hinv : (σ ^ (m : ℤ))⁻¹ x = x := by
        apply (σ ^ (m : ℤ)).injective
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hperZ]
      rw [hinv, ih]
  have heq : k = k.emod m + (m : ℤ) * (k / m) := (Int.emod_add_mul_ediv k m).symm
  have hrem_nn : 0 ≤ k.emod m := Int.emod_nonneg k (by omega)
  conv_lhs => rw [heq, zpow_add, Equiv.Perm.mul_apply, hpow (k / m)]
  have hnat : ((k.emod m).toNat : ℤ) = k.emod m := Int.toNat_of_nonneg hrem_nn
  conv_lhs => rw [← hnat, zpow_natCast]

/-- The minimal period of `faceWalk` at any dart equals `Nat.card H.skeleton.Dart`. -/
theorem faceWalk_minimalPeriod (d : H.skeleton.Dart) :
    Function.minimalPeriod H.faceWalk d = Nat.card H.skeleton.Dart := by
  have := H.finite_dart
  set m := Function.minimalPeriod H.faceWalk d
  have hm_pos : 0 < m :=
    Function.minimalPeriod_pos_of_mem_periodicPts (H.faceWalk.injective.mem_periodicPts d)
  have hper : (H.faceWalk ^ m) d = d := by
    rw [Equiv.Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have hbij : Function.Bijective (fun k : Fin m ↦ (H.faceWalk ^ k.1) d) := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have h1 : H.faceWalk^[a.1] d = H.faceWalk^[b.1] d := by simpa [Equiv.Perm.coe_pow] using hab
      exact Fin.ext ((Function.iterate_injOn_Iio_minimalPeriod (f := H.faceWalk) (x := d))
        a.2 b.2 h1)
    · intro d'
      obtain ⟨k, hk⟩ := H.faceWalk_sameCycle d d'
      have hmod := zpow_eq_pow_emod H.faceWalk d m hm_pos hper k
      have hlt : (k.emod m).toNat < m := by
        have h1 : k.emod m < m := Int.emod_lt_of_pos k (by omega)
        have h2 : 0 ≤ k.emod m := Int.emod_nonneg k (by omega)
        omega
      exact ⟨⟨(k.emod m).toNat, hlt⟩, hmod.symm.trans hk⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The full single-cycle list of darts visited by `faceWalk` starting from `d₀`. -/
noncomputable def dartCycleFrom (d₀ : H.skeleton.Dart) : List H.skeleton.Dart :=
  List.ofFn fun k : Fin (Nat.card H.skeleton.Dart) ↦ (H.faceWalk ^ k.1) d₀

theorem length_dartCycleFrom (d₀ : H.skeleton.Dart) :
    (H.dartCycleFrom d₀).length = Nat.card H.skeleton.Dart := by
  simp [dartCycleFrom]

theorem nodup_dartCycleFrom (d₀ : H.skeleton.Dart) : (H.dartCycleFrom d₀).Nodup := by
  rw [dartCycleFrom, List.nodup_ofFn]
  intro a b hab
  have h1 : H.faceWalk^[a.1] d₀ = H.faceWalk^[b.1] d₀ := by simpa [Equiv.Perm.coe_pow] using hab
  have ha : a.1 < Function.minimalPeriod H.faceWalk d₀ := by
    rw [H.faceWalk_minimalPeriod]; exact a.2
  have hb : b.1 < Function.minimalPeriod H.faceWalk d₀ := by
    rw [H.faceWalk_minimalPeriod]; exact b.2
  exact Fin.ext ((Function.iterate_injOn_Iio_minimalPeriod (f := H.faceWalk) (x := d₀)) ha hb h1)

theorem mem_dartCycleFrom (d₀ d : H.skeleton.Dart) : d ∈ H.dartCycleFrom d₀ := by
  classical
  have := H.finite_dart
  have := Fintype.ofFinite H.skeleton.Dart
  have hcard : (H.dartCycleFrom d₀).toFinset.card = Fintype.card H.skeleton.Dart := by
    rw [List.toFinset_card_of_nodup (H.nodup_dartCycleFrom d₀), H.length_dartCycleFrom,
      Nat.card_eq_fintype_card]
  have huniv : (H.dartCycleFrom d₀).toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  have : d ∈ (H.dartCycleFrom d₀).toFinset := huniv ▸ Finset.mem_univ d
  exact List.mem_toFinset.mp this

theorem dartCycleFrom_rotate (d₁ d₂ : H.skeleton.Dart) :
    ∃ k : ℕ, H.dartCycleFrom d₂ = (H.dartCycleFrom d₁).rotate k := by
  have := H.finite_dart
  have hmem : d₂ ∈ H.dartCycleFrom d₁ := H.mem_dartCycleFrom d₁ d₂
  rw [dartCycleFrom, List.mem_ofFn] at hmem
  obtain ⟨k, rfl⟩ := hmem
  refine ⟨k.1, ?_⟩
  apply List.ext_getElem
  · simp [dartCycleFrom]
  · intro i h1 h2
    rw [List.getElem_rotate]
    simp only [dartCycleFrom, List.getElem_ofFn, List.length_ofFn]
    have hper := H.faceWalk_minimalPeriod d₁
    have hm_pos : 0 < Nat.card H.skeleton.Dart := Nat.zero_lt_of_lt k.2
    have hperm : (H.faceWalk ^ Nat.card H.skeleton.Dart) d₁ = d₁ := by
      rw [← hper, Equiv.Perm.coe_pow]; exact Function.iterate_minimalPeriod
    have hpow_mod : ∀ n : ℕ, (H.faceWalk ^ (n % Nat.card H.skeleton.Dart)) d₁ =
        (H.faceWalk ^ n) d₁ := by
      intro n
      have hz := zpow_eq_pow_emod H.faceWalk d₁ (Nat.card H.skeleton.Dart) hm_pos hperm (n : ℤ)
      rw [zpow_natCast] at hz
      have hmod : ((n : ℤ).emod (Nat.card H.skeleton.Dart)).toNat =
          n % Nat.card H.skeleton.Dart := by
        change ((n : ℤ) % (Nat.card H.skeleton.Dart : ℤ)).toNat = n % Nat.card H.skeleton.Dart
        rw [← Int.natCast_emod, Int.toNat_natCast]
      rw [hmod] at hz
      exact hz.symm
    rw [hpow_mod, ← Equiv.Perm.mul_apply, ← pow_add, add_comm]

/-- The cyclic leaf traversal induced by `faceWalk` starting from dart `d₀`. -/
noncomputable def leafWalkFrom (d₀ : H.skeleton.Dart) : List V := by
  classical
  exact ((H.dartCycleFrom d₀).filter fun d ↦ decide (IsLeaf H.skeleton d.fst)).map fun d ↦ d.fst

theorem mem_leafWalkFrom_iff (d₀ : H.skeleton.Dart) {v : V} :
    v ∈ H.leafWalkFrom d₀ ↔ IsLeaf H.skeleton v := by
  classical
  simp only [leafWalkFrom, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨d, ⟨_, hd⟩, rfl⟩
    exact hd
  · intro hv
    obtain ⟨w, hw⟩ := H.exists_adj_skeleton v
    exact ⟨⟨(v, w), hw⟩, ⟨H.mem_dartCycleFrom d₀ _, hv⟩, rfl⟩

theorem nodup_leafWalkFrom (d₀ : H.skeleton.Dart) : (H.leafWalkFrom d₀).Nodup := by
  classical
  rw [leafWalkFrom, List.nodup_map_iff_inj_on ((H.nodup_dartCycleFrom d₀).filter _)]
  intro d₁ hd₁ d₂ hd₂ hfst
  have hleaf : IsLeaf H.skeleton d₁.fst := by
    simp only [List.mem_filter, decide_eq_true_eq] at hd₁
    exact hd₁.2
  obtain ⟨w, _, huniq⟩ := isLeaf_iff_existsUnique_adj.mp hleaf
  apply Dart.ext
  apply Prod.ext hfst
  have h1 : d₁.snd = w := huniq d₁.snd d₁.adj
  have h2 : d₂.snd = w := huniq d₂.snd (hfst ▸ d₂.adj)
  exact h1.trans h2.symm

theorem length_leafWalkFrom (d₀ : H.skeleton.Dart) :
    (H.leafWalkFrom d₀).length = H.leafSet.ncard := by
  classical
  have := Fintype.ofFinite V
  have hfin : (H.leafWalkFrom d₀).toFinset = H.leafFinset := by
    ext v
    rw [List.mem_toFinset, H.mem_leafWalkFrom_iff, H.mem_leafFinset_iff]
  have hcoe : (H.leafFinset : Set V) = H.leafSet := by
    ext v; simp [H.mem_leafFinset_iff, H.mem_leafSet_iff]
  rw [← List.toFinset_card_of_nodup (H.nodup_leafWalkFrom d₀), hfin, ← hcoe, Set.ncard_coe_finset]

theorem leafWalkFrom_rotate (d₁ d₂ : H.skeleton.Dart) :
    ∃ j : ℕ, H.leafWalkFrom d₂ = (H.leafWalkFrom d₁).rotate j := by
  classical
  obtain ⟨k, hk⟩ := H.dartCycleFrom_rotate d₁ d₂
  obtain ⟨j, hj⟩ := filter_rotate_eq_rotate_filter (H.dartCycleFrom d₁)
    (fun d ↦ decide (IsLeaf H.skeleton d.fst)) k
  refine ⟨j, ?_⟩
  simp only [leafWalkFrom, hk, hj, List.map_rotate]

/-- The canonical *leaf cycle* `C = (V_C, E_C)` of a Halin graph, connecting consecutive leaves in
the cyclic order induced by the planar embedding of `S_k`. -/
def leafCycle : SimpleGraph V where
  Adj u v := ∃ d₀ : H.skeleton.Dart, CyclicAdj (H.leafWalkFrom d₀) u v
  symm := ⟨fun _ _ ⟨d₀, h⟩ ↦ ⟨d₀, cyclicAdj_symm h⟩⟩
  loopless := ⟨fun _ ⟨d₀, h⟩ ↦ by
    have hlen : 2 ≤ (H.leafWalkFrom d₀).length := by
      rw [H.length_leafWalkFrom]; have := H.three_le_ncard_leafSet; omega
    exact cyclicAdj_ne_of_nodup (H.nodup_leafWalkFrom d₀) hlen h rfl⟩

/-- `H.leafCycle.Adj u v` holds iff `u` and `v` are cyclically adjacent in `H.leafWalkFrom d₀`
for any chosen starting dart `d₀`. -/
theorem leafCycle_adj_iff (d₀ : H.skeleton.Dart) {u v : V} :
    H.leafCycle.Adj u v ↔ CyclicAdj (H.leafWalkFrom d₀) u v := by
  constructor
  · rintro ⟨d₁, h⟩
    obtain ⟨j, hj⟩ := H.leafWalkFrom_rotate d₀ d₁
    rw [hj, cyclicAdj_rotate_iff] at h
    exact h
  · intro h
    exact ⟨d₀, h⟩

theorem isLeaf_of_leafCycle_adj {u v : V} (h : H.leafCycle.Adj u v) :
    IsLeaf H.skeleton u ∧ IsLeaf H.skeleton v := by
  obtain ⟨d₀, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨(H.mem_leafWalkFrom_iff d₀).mp (List.getElem_mem hi),
      (H.mem_leafWalkFrom_iff d₀).mp (List.getElem_mem _)⟩
  · exact ⟨(H.mem_leafWalkFrom_iff d₀).mp (List.getElem_mem _),
      (H.mem_leafWalkFrom_iff d₀).mp (List.getElem_mem hi)⟩

/-- The full Halin graph `H = (V_T, E_T ∪ E_C)` (`main.tex:245`). -/
def graph : SimpleGraph V :=
  H.skeleton ⊔ H.leafCycle

theorem graph_adj_iff {u v : V} :
    H.graph.Adj u v ↔ H.skeleton.Adj u v ∨ H.leafCycle.Adj u v := Iff.rfl

/-- The skeleton `S_k` and leaf cycle `C` are edge-disjoint. -/
theorem disjoint_skeleton_leafCycle : Disjoint H.skeleton H.leafCycle := by
  rw [_root_.disjoint_iff]
  ext u v
  simp only [inf_adj, bot_adj, iff_false, not_and]
  intro hsk hlc
  obtain ⟨hu, hv⟩ := H.isLeaf_of_leafCycle_adj hlc
  exact H.not_adj_skeleton_of_isLeaf hu hv hsk

end FacialWalk

section DegreeFintype

variable {V : Type*} [Fintype V] (H : HalinGraph V)

/-- Every leaf has degree `2` in the leaf cycle `C`. -/
theorem degree_leafCycle_of_isLeaf [DecidableRel H.leafCycle.Adj] {v : V}
    (hv : IsLeaf H.skeleton v) : H.leafCycle.degree v = 2 := by
  classical
  obtain ⟨d₀⟩ := H.nonempty_dart
  set L := H.leafWalkFrom d₀
  have hnd : L.Nodup := H.nodup_leafWalkFrom d₀
  have hlen3 : 3 ≤ L.length := by
    rw [H.length_leafWalkFrom]; exact H.three_le_ncard_leafSet
  have hv_mem : v ∈ L := (H.mem_leafWalkFrom_iff d₀).mpr hv
  obtain ⟨idx, hidx, hv_eq⟩ := List.getElem_of_mem hv_mem
  set n := L.length
  set nxt := L[(idx + 1) % n]'(Nat.mod_lt _ (by omega))
  set prv := L[(idx + n - 1) % n]'(Nat.mod_lt _ (by omega))
  have hne : nxt ≠ prv := by
    intro heq
    have hidx_eq := (List.Nodup.getElem_inj_iff hnd).mp heq
    rcases idx with _ | idx
    · rw [Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hidx_eq
      omega
    · by_cases hlt : idx + 2 < n
      · rw [Nat.mod_eq_of_lt hlt] at hidx_eq
        have hsub : idx + 1 + n - 1 = idx + n := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hidx_eq
        omega
      · have heq' : idx + 2 = n := by omega
        rw [heq', Nat.mod_self] at hidx_eq
        have hsub : idx + 1 + n - 1 = idx + n := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hidx_eq
        omega
  have hnb : H.leafCycle.neighborFinset v = {nxt, prv} := by
    ext w
    rw [mem_neighborFinset, H.leafCycle_adj_iff d₀, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, ⟨hjv, hjw⟩ | ⟨hjw, hjv⟩⟩
      · have hji : j = idx := (List.Nodup.getElem_inj_iff hnd).mp (hjv.trans hv_eq.symm)
        subst hji
        exact Or.inl hjw.symm
      · have hji : (j + 1) % n = idx := (List.Nodup.getElem_inj_iff hnd).mp (hjv.trans hv_eq.symm)
        have hj_eq : j = (idx + n - 1) % n := by
          rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hlt | hlast
          · rw [Nat.mod_eq_of_lt hlt] at hji
            subst hji
            have hsub : j + 1 + n - 1 = j + n := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          · have hlast' : j + 1 = n := hlast
            rw [hlast', Nat.mod_self] at hji
            subst hji
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            omega
        subst hj_eq
        exact Or.inr hjw.symm
    · rintro (rfl | rfl)
      · exact ⟨idx, hidx, Or.inl ⟨hv_eq, rfl⟩⟩
      · set p := (idx + n - 1) % n
        have hp : p < n := Nat.mod_lt _ (by omega)
        have hp_succ : (p + 1) % n = idx := by
          rcases idx with _ | idx
          · simp only [p, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
            have : n - 1 + 1 = n := by omega
            rw [this, Nat.mod_self]
          · have hsub : idx + 1 + n - 1 = idx + n := by omega
            simp only [p, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : idx < n)]
            exact Nat.mod_eq_of_lt hidx
        refine ⟨p, hp, Or.inr ⟨rfl, ?_⟩⟩
        change L[(p + 1) % n]'(Nat.mod_lt _ (by omega)) = v
        simpa only [hp_succ] using hv_eq
  rw [← H.leafCycle.card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]

/-- Every vertex of a Halin graph has degree at least `3` in `H = S_k ⊔ C`. -/
theorem three_le_degree [DecidableRel H.graph.Adj] (v : V) :
    3 ≤ H.graph.degree v := by
  classical
  have hdisj : Disjoint (H.skeleton.neighborFinset v) (H.leafCycle.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    have hbot : (H.skeleton ⊓ H.leafCycle).Adj v w :=
      ⟨(mem_neighborFinset _ _ _).mp h1, (mem_neighborFinset _ _ _).mp h2⟩
    rw [_root_.disjoint_iff.mp H.disjoint_skeleton_leafCycle] at hbot
    exact hbot
  have hunion : H.graph.neighborFinset v =
      H.skeleton.neighborFinset v ∪ H.leafCycle.neighborFinset v := by
    ext w
    simp [graph_adj_iff]
  have hdeg : H.graph.degree v = H.skeleton.degree v + H.leafCycle.degree v := by
    rw [← H.graph.card_neighborFinset_eq_degree, hunion, Finset.card_union_of_disjoint hdisj,
      H.skeleton.card_neighborFinset_eq_degree, H.leafCycle.card_neighborFinset_eq_degree]
  rw [hdeg]
  by_cases hv : IsLeaf H.skeleton v
  · rw [isLeaf_iff_degree_eq_one.mp hv, H.degree_leafCycle_of_isLeaf hv]
  · have h3 := H.three_le_degree_of_isInternal hv
    omega

end DegreeFintype

section TreewidthAndArc

variable {V : Type*} [Finite V] (H : HalinGraph V)

/-- Every Halin graph has treewidth at least `3` (from `SimpleGraph.minDegree_le_treewidth` in
`CslibFrontier`). -/
theorem three_le_treewidth : 3 ≤ H.graph.treewidth := by
  classical
  have := Fintype.ofFinite V
  have : Nonempty V := H.isTree.connected.nonempty
  exact (SimpleGraph.le_minDegree_of_forall_le_degree H.graph 3 H.three_le_degree).trans
    SimpleGraph.minDegree_le_treewidth

/-! ### Remark 2: Subtree Leaves Form a Contiguous Connected Arc in `C` -/

/-- The bridge dart entering the subtree `T_v` from its parent `p_v`. -/
noncomputable def enterDart (r : V) {v : V} (hv : v ≠ r) : H.skeleton.Dart :=
  ⟨(H.isTree.treeParent r v, v), H.isTree.adj_treeParent hv⟩

/-- In the facial walk starting at the entry dart `(p_v, v)`, the darts whose tail lies in the
subtree `T_v` form an exact initial interval `1 ≤ t ≤ k` ending at the exit dart `(v, p_v)`. -/
theorem dartCycleFrom_enterDart_mem_sector (r : V) {v : V} (hv : v ≠ r) :
    ∃ k : ℕ, 1 ≤ k ∧ k < Nat.card H.skeleton.Dart ∧
      ∀ (t : ℕ), t < Nat.card H.skeleton.Dart →
        (((H.faceWalk ^ t) (H.enterDart r hv)).fst ∈ H.isTree.sector r v ↔ 1 ≤ t ∧ t ≤ k) := by
  set d_in := H.enterDart r hv
  set d_out := d_in.symm
  set m := Nat.card H.skeleton.Dart
  have hper := H.faceWalk_minimalPeriod d_in
  have hout_mem : d_out ∈ H.dartCycleFrom d_in := H.mem_dartCycleFrom d_in d_out
  rw [dartCycleFrom, List.mem_ofFn] at hout_mem
  obtain ⟨⟨k, hk_lt⟩, hk_eq⟩ := hout_mem
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hk_eq
    exact d_in.symm_ne hk_eq.symm
  have hcross_out : ∀ d : H.skeleton.Dart,
      d.fst ∈ H.isTree.sector r v → d.snd ∉ H.isTree.sector r v → d = d_out := by
    intro d h1 h2
    rcases (H.isTree.adj_iff_isChild_or_isChild (o := r)).mp d.adj with hch | hpar
    · exact absurd (H.isTree.isAncestor_trans h1 hch.isAncestor) h2
    · have hne_r : d.fst ≠ r := hpar.ne_root
      have hpar_eq : H.isTree.treeParent r d.fst = d.snd :=
        (H.isTree.treeParent_eq_iff hne_r).mpr hpar
      have hdv : d.fst = v := by
        by_contra hne
        have hmem : d.fst ∈ H.isTree.sector r v ∧ d.fst ≠ v := ⟨h1, hne⟩
        obtain ⟨c, ⟨hvc, hcd⟩, -⟩ := (H.isTree.mem_sector_ne_iff_existsUnique_child).mp hmem
        have : H.isTree.IsAncestor r v (H.isTree.treeParent r d.fst) := by
          rcases eq_or_ne d.fst c with rfl | hne_c
          · rw [H.isTree.isAncestor_treeParent_of_isChild hvc]
            exact H.isTree.isAncestor_refl r v
          · have hanc := (H.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hne_r).mp hcd
            exact H.isTree.isAncestor_trans hvc.isAncestor (hanc.resolve_left (Ne.symm hne_c))
        exact h2 (hpar_eq ▸ this)
      apply Dart.ext
      exact Prod.ext hdv (by rw [← hpar_eq, hdv]; rfl)
  have hcross_in : ∀ d : H.skeleton.Dart,
      d.fst ∉ H.isTree.sector r v → d.snd ∈ H.isTree.sector r v → d = d_in := by
    intro d h1 h2
    have hsym := hcross_out d.symm h2 h1
    exact (Dart.symm_symm d) ▸ congrArg Dart.symm hsym
  have hinj : ∀ a b : ℕ, a < m → b < m →
      (H.faceWalk ^ a) d_in = (H.faceWalk ^ b) d_in → a = b := by
    intro a b ha hb heq
    have h1 : H.faceWalk^[a] d_in = H.faceWalk^[b] d_in := by
      simpa [Equiv.Perm.coe_pow] using heq
    have ha' : a < Function.minimalPeriod H.faceWalk d_in := by rw [hper]; exact ha
    have hb' : b < Function.minimalPeriod H.faceWalk d_in := by rw [hper]; exact hb
    exact (Function.iterate_injOn_Iio_minimalPeriod (f := H.faceWalk) (x := d_in)) ha' hb' h1
  have hstep : ∀ t : ℕ, ((H.faceWalk ^ (t + 1)) d_in).fst = ((H.faceWalk ^ t) d_in).snd := by
    intro t
    rw [pow_succ', Equiv.Perm.mul_apply, H.faceWalk_fst]
  have h0_out : d_in.fst ∉ H.isTree.sector r v :=
    H.isTree.notMem_sector_of_isChild (H.isTree.isChild_treeParent hv)
  have h0_in : d_in.snd ∈ H.isTree.sector r v := H.isTree.self_mem_sector r v
  have hle_k : ∀ t : ℕ, 1 ≤ t → t ≤ k → ((H.faceWalk ^ t) d_in).fst ∈ H.isTree.sector r v := by
    intro t ht1
    induction t with
    | zero => omega
    | succ t ih =>
      intro htk
      rw [hstep t]
      rcases eq_or_ne t 0 with rfl | ht0
      · simpa using h0_in
      · have hprev : ((H.faceWalk ^ t) d_in).fst ∈ H.isTree.sector r v := ih (by omega) (by omega)
        by_contra hnot
        have heq := hcross_out ((H.faceWalk ^ t) d_in) hprev hnot
        have : t = k := hinj t k (by omega) hk_lt (heq.trans hk_eq.symm)
        omega
  have hgt_k : ∀ t : ℕ, k < t → t < m → ((H.faceWalk ^ t) d_in).fst ∉ H.isTree.sector r v := by
    intro t hkt
    induction t with
    | zero => omega
    | succ t ih =>
      intro htm
      rw [hstep t]
      rcases eq_or_ne t k with rfl | htk
      · rw [hk_eq]
        exact h0_out
      · have hprev : ((H.faceWalk ^ t) d_in).fst ∉ H.isTree.sector r v :=
          ih (by omega) (by omega)
        intro hin
        have heq := hcross_in ((H.faceWalk ^ t) d_in) hprev hin
        have : t = 0 := hinj t 0 (by omega) (by omega) (by simpa using heq)
        omega
  refine ⟨k, hk_pos, hk_lt, fun t ht ↦ ?_⟩
  constructor
  · intro hin
    by_contra hnot
    rcases eq_or_ne t 0 with rfl | ht0
    · exact h0_out (by simpa using hin)
    · exact hgt_k t (by omega) ht hin
  · rintro ⟨ht1, htk⟩
    exact hle_k t ht1 htk

/-- For any root `r` and non-root `v`, the leaves of `T_v` form a contiguous nonempty slice of
`H.leafWalkFrom (H.enterDart r hv)`. -/
theorem leafWalkFrom_enterDart_contiguous (r : V) {v : V} (hv : v ≠ r) :
    ∃ a b : ℕ, a < b ∧ b ≤ (H.leafWalkFrom (H.enterDart r hv)).length ∧
      ∀ (i : ℕ) (hi : i < (H.leafWalkFrom (H.enterDart r hv)).length),
        ((H.leafWalkFrom (H.enterDart r hv))[i]'hi ∈ H.isTree.sector r v ↔ a ≤ i ∧ i < b) := by
  classical
  obtain ⟨k, hk1, hk_lt, hsec⟩ := H.dartCycleFrom_enterDart_mem_sector r hv
  set d_in := H.enterDart r hv
  set L_dart := H.dartCycleFrom d_in
  have hLlen : L_dart.length = Nat.card H.skeleton.Dart := H.length_dartCycleFrom d_in
  set p : H.skeleton.Dart → Bool := fun d ↦ decide (IsLeaf H.skeleton d.fst)
  set L0 := L_dart.take 1
  set L1 := (L_dart.drop 1).take k
  set L2 := L_dart.drop (k + 1)
  have hsplit : L_dart = L0 ++ L1 ++ L2 := by
    have h1 : L_dart = L_dart.take 1 ++ L_dart.drop 1 := (List.take_append_drop 1 L_dart).symm
    have h2 : L_dart.drop 1 = (L_dart.drop 1).take k ++ (L_dart.drop 1).drop k :=
      (List.take_append_drop k (L_dart.drop 1)).symm
    rw [List.drop_drop, add_comm] at h2
    calc L_dart = L0 ++ (L_dart.drop 1) := h1
      _ = L0 ++ (L1 ++ L2) := by rw [h2]
      _ = L0 ++ L1 ++ L2 := (List.append_assoc _ _ _).symm
  have hmem0 : ∀ d ∈ L0, d.fst ∉ H.isTree.sector r v := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    have hi0 : i = 0 := by simp only [L0, List.length_take] at hi; omega
    subst hi0
    have hlen : 0 < L_dart.length := by omega
    have hget : L0[0]'hi = L_dart[0]'hlen := List.getElem_take
    rw [hget]
    simp only [L_dart, dartCycleFrom, List.getElem_ofFn]
    have hiff := hsec 0 (by omega)
    intro hin
    have := hiff.mp hin
    omega
  have hmem1 : ∀ d ∈ L1, d.fst ∈ H.isTree.sector r v := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    have hi_lt : i < k := by simp only [L1, List.length_take] at hi; omega
    have hlen : 1 + i < L_dart.length := by omega
    have hget : L1[i]'hi = L_dart[1 + i]'hlen := by
      simp only [L1, List.getElem_take, List.getElem_drop]
    rw [hget]
    simp only [L_dart, dartCycleFrom, List.getElem_ofFn]
    exact (hsec (1 + i) (by omega)).mpr ⟨by omega, by omega⟩
  have hmem2 : ∀ d ∈ L2, d.fst ∉ H.isTree.sector r v := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    have hlen : k + 1 + i < L_dart.length := by
      simp only [L2, List.length_drop] at hi; omega
    have hget : L2[i]'hi = L_dart[k + 1 + i]'hlen := List.getElem_drop
    rw [hget]
    simp only [L_dart, dartCycleFrom, List.getElem_ofFn]
    have hlt_m : k + 1 + i < Nat.card H.skeleton.Dart := by omega
    have hiff := hsec (k + 1 + i) hlt_m
    intro hin
    have := hiff.mp hin
    omega
  set W0 := (L0.filter p).map fun d ↦ d.fst
  set W1 := (L1.filter p).map fun d ↦ d.fst
  set W2 := (L2.filter p).map fun d ↦ d.fst
  have hW : H.leafWalkFrom d_in = W0 ++ W1 ++ W2 := by
    simp only [leafWalkFrom, hsplit, List.filter_append, List.map_append, W0, W1, W2, L_dart, p]
  have hW0_out : ∀ x ∈ W0, x ∉ H.isTree.sector r v := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact hmem0 d (List.mem_filter.mp hd).1
  have hW1_in : ∀ x ∈ W1, x ∈ H.isTree.sector r v := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact hmem1 d (List.mem_filter.mp hd).1
  have hW2_out : ∀ x ∈ W2, x ∉ H.isTree.sector r v := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact hmem2 d (List.mem_filter.mp hd).1
  have hW1_ne : 0 < W1.length := by
    have := Fintype.ofFinite V
    have := H.nontrivial
    obtain ⟨l, hl⟩ := subtreeLeaves_nonempty H.isTree r v
    have ⟨hl_sec, hl_leaf⟩ := (mem_subtreeLeaves_iff H.isTree).mp hl
    have hl_mem : l ∈ W0 ++ W1 ++ W2 := hW ▸ (H.mem_leafWalkFrom_iff d_in).mpr hl_leaf
    simp only [List.mem_append] at hl_mem
    rcases hl_mem with (h | h) | h
    · exact absurd hl_sec (hW0_out l h)
    · exact List.length_pos_of_mem h
    · exact absurd hl_sec (hW2_out l h)
  have hlenW : (H.leafWalkFrom d_in).length = W0.length + W1.length + W2.length := by
    rw [hW, List.length_append, List.length_append]
  refine ⟨W0.length, W0.length + W1.length, by omega, by omega, fun i hi ↦ ?_⟩
  have hget : (H.leafWalkFrom d_in)[i]'hi = (W0 ++ W1 ++ W2)[i]'(by rw [← hW]; exact hi) := by
    simp only [hW]
  rw [hget]
  by_cases h1 : i < W0.length
  · have hmem : (W0 ++ W1 ++ W2)[i]'(by rw [← hW]; exact hi) ∈ W0 := by
      have heq : (W0 ++ W1 ++ W2)[i]'(by rw [← hW]; exact hi) = W0[i]'h1 := by
        rw [List.getElem_append_left (by rw [List.length_append]; omega),
          List.getElem_append_left h1]
      rw [heq]
      exact List.getElem_mem h1
    exact ⟨fun hin ↦ absurd hin (hW0_out _ hmem), fun ⟨hge, _⟩ ↦ by omega⟩
  · by_cases h2 : i < W0.length + W1.length
    · have hmem : (W0 ++ W1 ++ W2)[i]'(by rw [← hW]; exact hi) ∈ W1 := by
        have heq : (W0 ++ W1 ++ W2)[i]'(by rw [← hW]; exact hi) = W1[i - W0.length]'(by omega) := by
          rw [List.getElem_append_left (by rw [List.length_append]; omega),
            List.getElem_append_right (by omega)]
        rw [heq]
        exact List.getElem_mem (by omega)
      exact ⟨fun _ ↦ ⟨by omega, h2⟩, fun _ ↦ hW1_in _ hmem⟩
    · have hmem : (W0 ++ W1 ++ W2)[i]'(by rw [← hW]; exact hi) ∈ W2 := by
        have hi2 : i - (W0.length + W1.length) < W2.length := by omega
        have heq : (W0 ++ W1 ++ W2)[i]'(by rw [← hW]; exact hi) =
            W2[i - (W0.length + W1.length)]'hi2 := by
          rw [List.getElem_append_right (by rw [List.length_append]; omega)]
          simp only [List.length_append]
        rw [heq]
        exact List.getElem_mem hi2
      exact ⟨fun hin ↦ absurd hin (hW2_out _ hmem), fun ⟨_, hlt⟩ ↦ by omega⟩

/-- **Remark 2** (`rem:subtree_leaves_connected`, `main.tex:252-255`): for any root `r` and any
vertex `v` of a Halin graph `H`, the leaves in the subtree `T_v` induce a connected subgraph of the
leaf cycle `C`. -/
theorem subtreeLeaves_connected_in_leafCycle (r v : V) :
    (H.leafCycle.induce {u : V | IsLeaf H.skeleton u ∧ H.isTree.IsAncestor r v u}).Connected := by
  have := Fintype.ofFinite V
  have := H.nontrivial
  set S : Set V := {u : V | IsLeaf H.skeleton u ∧ H.isTree.IsAncestor r v u}
  have hS_ne : Nonempty S := by
    obtain ⟨l, hl⟩ := subtreeLeaves_nonempty H.isTree r v
    obtain ⟨hanc, hleaf⟩ := (mem_subtreeLeaves_iff H.isTree).mp hl
    exact ⟨⟨l, hleaf, hanc⟩⟩
  refine (SimpleGraph.connected_iff _).mpr ⟨?_, hS_ne⟩
  have hreach_slice : ∀ (d₀ : H.skeleton.Dart) (a b : ℕ), b ≤ (H.leafWalkFrom d₀).length →
      ∀ (hsub : ∀ (i : ℕ) (hi : i < (H.leafWalkFrom d₀).length), a ≤ i → i < b →
        (H.leafWalkFrom d₀)[i]'hi ∈ S),
      ∀ (i j : ℕ) (hi : i < (H.leafWalkFrom d₀).length) (hj : j < (H.leafWalkFrom d₀).length)
        (hai : a ≤ i) (hij : i ≤ j) (hjb : j < b),
        (H.leafCycle.induce S).Reachable
          ⟨(H.leafWalkFrom d₀)[i]'hi, hsub i hi hai (by omega)⟩
          ⟨(H.leafWalkFrom d₀)[j]'hj, hsub j hj (by omega) hjb⟩ := by
    intro d₀ a b hb hsub i j hi hj hai hij hjb
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      rfl
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · rfl
      · have hj_lt : j < (H.leafWalkFrom d₀).length := by omega
        have hstep : (H.leafCycle.induce S).Adj
            ⟨(H.leafWalkFrom d₀)[j]'hj_lt, hsub j hj_lt (by omega) (by omega)⟩
            ⟨(H.leafWalkFrom d₀)[j + 1]'hj, hsub (j + 1) hj (by omega) hjb⟩ := by
          change H.leafCycle.Adj (H.leafWalkFrom d₀)[j] (H.leafWalkFrom d₀)[j + 1]
          rw [H.leafCycle_adj_iff d₀]
          refine ⟨j, hj_lt, Or.inl ⟨rfl, ?_⟩⟩
          simp only [Nat.mod_eq_of_lt hj]
        exact (ih hj_lt (by omega) (by omega)).trans hstep.reachable
  rcases eq_or_ne v r with rfl | hvr
  · obtain ⟨d₀⟩ := H.nonempty_dart
    have hsub : ∀ (i : ℕ) (hi : i < (H.leafWalkFrom d₀).length),
        0 ≤ i → i < (H.leafWalkFrom d₀).length → (H.leafWalkFrom d₀)[i]'hi ∈ S := by
      intro i hi _ _
      exact ⟨(H.mem_leafWalkFrom_iff d₀).mp (List.getElem_mem hi), H.isTree.isAncestor_root v _⟩
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((H.mem_leafWalkFrom_iff d₀).mpr hx.1)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((H.mem_leafWalkFrom_iff d₀).mpr hy.1)
    rcases le_total i j with hij | hji
    · exact hreach_slice d₀ 0 _ le_rfl hsub i j hi hj (Nat.zero_le _) hij hj
    · exact (hreach_slice d₀ 0 _ le_rfl hsub j i hj hi (Nat.zero_le _) hji hi).symm
  · set d_in := H.enterDart r hvr
    obtain ⟨a, b, _, hb, hslice⟩ := H.leafWalkFrom_enterDart_contiguous r hvr
    have hsub : ∀ (i : ℕ) (hi : i < (H.leafWalkFrom d_in).length),
        a ≤ i → i < b → (H.leafWalkFrom d_in)[i]'hi ∈ S := by
      intro i hi hai hib
      exact ⟨(H.mem_leafWalkFrom_iff d_in).mp (List.getElem_mem hi),
        (hslice i hi).mpr ⟨hai, hib⟩⟩
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((H.mem_leafWalkFrom_iff d_in).mpr hx.1)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((H.mem_leafWalkFrom_iff d_in).mpr hy.1)
    have hiab := (hslice i hi).mp hx.2
    have hjab := (hslice j hj).mp hy.2
    rcases le_total i j with hij | hji
    · exact hreach_slice d_in a b hb hsub i j hi hj hiab.1 hij hjab.2
    · exact (hreach_slice d_in a b hb hsub j i hj hi hjab.1 hji hiab.2).symm

end TreewidthAndArc

end HalinGraph

/-- A simple graph `G` on a finite vertex type `V` is a *Halin graph* if it equals `H.graph`
for some skeleton tree and planar embedding `H : HalinGraph V`. -/
def IsHalinGraph {V : Type*} [Finite V] (G : SimpleGraph V) : Prop :=
  ∃ H : HalinGraph V, H.graph = G

/-- Semantic characterization of `IsHalinGraph G`. -/
theorem isHalinGraph_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    IsHalinGraph G ↔ ∃ H : HalinGraph V, H.graph = G :=
  Iff.rfl

end Papers.arxiv_2506_02346
