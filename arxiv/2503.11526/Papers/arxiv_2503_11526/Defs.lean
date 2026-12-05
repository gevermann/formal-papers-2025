module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruixi Luo, Taikun Zhu, Kai Jin, "Sum-of-Max
   Chain Partition of a Tree", arXiv:2503.11526, https://arxiv.org/abs/2503.11526. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset

/-!
# Sum-of-Max and Generalized Chain Partition of a Tree: Core Definitions

This module formalizes the rooted-tree chain geometry, Problem 1 (sum-of-max chain partition),
Problem 2 (sum-of-dominant chain partition with distinct ranks), and Definitions 1 and 2
(`def:preliminary` and `def:gen`) of Ruixi Luo, Taikun Zhu, and Kai Jin, *Sum-of-Max Chain
Partition of a Tree* (`arXiv:2503.11526`, Sections 1, 2, and 4).

## Main definitions

* `Papers.arxiv_2503_11526.subtreeFinset`, `childrenOf`, `chainVertices`,
  `properChainVertices`, `tailChainVertices`, `chainBoundary`: rooted-tree subsets, chains
  `T[v, u]`, half-open chains `T[v, u)` and `T(v, u]`, and boundary children of a chain.
* `Papers.arxiv_2503_11526.IsChain`, `ChainPartition`: path-based chains (`main.tex:98`) and
  weight-constrained chain partitions of a rooted subtree `T_v`.
* `Papers.arxiv_2503_11526.maxChainCost`, `partitionMaxCost`: Problem 1 objective
  (`main.tex:105`).
* `Papers.arxiv_2503_11526.dominantVertex`, `dominantChainCost`, `partitionDominantCost`:
  Problem 2 objective (`main.tex:606-613`).
* `Papers.arxiv_2503_11526.rankMaxVertex`, `rankMaxChainCost`, `partitionRankMaxCost`: unified
  shallowest-rank-maximizer chain objective specializing to Problem 1 (`rk = s`) and Problem 2
  (`rk` injective).
* `Papers.arxiv_2503_11526.chainWeight`, `window`, `IsRankMaximal`, `IsSMaximal`, `winStar`,
  `winMinus`, `nextRankMax`: windows `win_v`, maximality sets `win*_v` and `win⁻_v`, and
  closest proper maximal ancestor `next_v(u)` (`def:preliminary`, `def:gen`).

## Main results

* `Papers.arxiv_2503_11526.isChain_iff_exists_chainVertices`: equivalence between path-based
  chains and ancestor-interval chains `T[a, b]`.
* `Papers.arxiv_2503_11526.subtree_sdiff_chainVertices_eq_biUnion`,
  `Papers.arxiv_2503_11526.existsUnique_boundary_of_chain_subset_sdiff`: decomposition of
  `T_v \ T[v, i]` into disjoint boundary subtrees.
* `Papers.arxiv_2503_11526.partitionRankMaxCost_eq_max`,
  `Papers.arxiv_2503_11526.partitionRankMaxCost_eq_dominant`,
  `Papers.arxiv_2503_11526.partitionDominantCost_lex_eq_max`: exact unification of Problem 1 and
  Problem 2.
* `Papers.arxiv_2503_11526.rankMaxVertex_chainVertices_of_isRankMaximal`,
  `Papers.arxiv_2503_11526.rankMaxVertex_chainVertices_of_not_isRankMaximal`: characterization of
  the chain cost vertex via `IsRankMaximal` and `nextRankMax`.
-/

public section

namespace Papers.arxiv_2503_11526

open SimpleGraph

/-! ### Rooted-tree subtrees, chains, and boundary children -/

section TreeAncestors

variable {V : Type*} {T : SimpleGraph V}

/-- Any two ancestors of a vertex `c` in a rooted tree are ancestor-comparable. -/
theorem isAncestor_total_of_isAncestor (hT : T.IsTree) {r a b c : V}
    (ha : hT.IsAncestor r a c) (hb : hT.IsAncestor r b c) :
    hT.IsAncestor r a b ∨ hT.IsAncestor r b a := by
  have happ : (hT.uniquePath r a).append (hT.uniquePath a c) = hT.uniquePath r c :=
    hT.uniquePath_append_of_mem_support ha
  have hmem : b ∈ ((hT.uniquePath r a).append (hT.uniquePath a c)).support := by
    rw [happ]
    exact hb
  rcases (Walk.mem_support_append_iff _ _).mp hmem with hba | hab
  · exact Or.inr hba
  · refine Or.inl ?_
    have hdist_ac := hT.isAncestor_iff_dist_add_dist_eq.mp ha
    have hdist_bc := hT.isAncestor_iff_dist_add_dist_eq.mp hb
    have hdist_abc := hT.dist_add_dist_eq_of_mem_uniquePath_support hab
    rw [hT.isAncestor_iff_dist_add_dist_eq]
    omega

/-- A chain in a rooted tree `(T, r)` is the vertex set of a simple path in `T` whose vertices
are pairwise ancestor-comparable (`main.tex:98`). -/
def IsChain (hT : T.IsTree) (r : V) (C : Finset V) : Prop :=
  ∃ a b : V, ∃ p : T.Walk a b, p.IsPath ∧ (∀ x, x ∈ C ↔ x ∈ p.support) ∧
    ∀ u ∈ C, ∀ v ∈ C, hT.IsAncestor r u v ∨ hT.IsAncestor r v u

theorem IsChain.nonempty {hT : T.IsTree} {r : V} {C : Finset V} (hC : IsChain hT r C) :
    C.Nonempty := by
  rcases hC with ⟨a, _, p, _, hsupp, _⟩
  exact ⟨a, (hsupp a).mpr p.start_mem_support⟩

end TreeAncestors

section FiniteTreeGeometry

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

/-- The finite set of vertices in the rooted subtree `T_v` below `v` in `(T, r)`. -/
noncomputable def subtreeFinset (hT : T.IsTree) (r v : V) : Finset V := by
  classical exact Finset.univ.filter (hT.IsAncestor r v)

@[simp]
theorem mem_subtreeFinset {hT : T.IsTree} {r v u : V} :
    u ∈ subtreeFinset hT r v ↔ hT.IsAncestor r v u := by
  classical simp [subtreeFinset]

theorem self_mem_subtreeFinset (hT : T.IsTree) (r v : V) : v ∈ subtreeFinset hT r v :=
  mem_subtreeFinset.mpr (hT.isAncestor_refl r v)

theorem subtreeFinset_nonempty (hT : T.IsTree) (r v : V) : (subtreeFinset hT r v).Nonempty :=
  ⟨v, self_mem_subtreeFinset hT r v⟩

theorem subtreeFinset_root (hT : T.IsTree) (r : V) : subtreeFinset hT r r = Finset.univ := by
  ext u
  simp

/-- The finite set of children `Child(v)` of `v` in the rooted tree `(T, r)`. -/
noncomputable def childrenOf (hT : T.IsTree) (r v : V) : Finset V := by
  classical exact Finset.univ.filter (hT.IsChild r v)

@[simp]
theorem mem_childrenOf {hT : T.IsTree} {r v c : V} :
    c ∈ childrenOf hT r v ↔ hT.IsChild r v c := by
  classical simp [childrenOf]

/-- The chain vertex set `T[v, u]` of all vertices between `v` and `u` in `(T, r)`. -/
noncomputable def chainVertices (hT : T.IsTree) (r v u : V) : Finset V := by
  classical exact Finset.univ.filter fun p ↦ hT.IsAncestor r v p ∧ hT.IsAncestor r p u

@[simp]
theorem mem_chainVertices {hT : T.IsTree} {r v u p : V} :
    p ∈ chainVertices hT r v u ↔ hT.IsAncestor r v p ∧ hT.IsAncestor r p u := by
  classical simp [chainVertices]

/-- The half-open chain `T[v, u) = T[v, u] \ {u}` from `v` to the parent of `u`. -/
noncomputable def properChainVertices (hT : T.IsTree) (r v u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun p ↦ p ≠ u ∧ hT.IsAncestor r v p ∧ hT.IsAncestor r p u

@[simp]
theorem mem_properChainVertices {hT : T.IsTree} {r v u p : V} :
    p ∈ properChainVertices hT r v u ↔
      p ≠ u ∧ hT.IsAncestor r v p ∧ hT.IsAncestor r p u := by
  classical simp [properChainVertices]

/-- The half-open chain `T(v, u] = T[v, u] \ {v}`. -/
noncomputable def tailChainVertices (hT : T.IsTree) (r v u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun p ↦ p ≠ v ∧ hT.IsAncestor r v p ∧ hT.IsAncestor r p u

@[simp]
theorem mem_tailChainVertices {hT : T.IsTree} {r v u p : V} :
    p ∈ tailChainVertices hT r v u ↔
      p ≠ v ∧ hT.IsAncestor r v p ∧ hT.IsAncestor r p u := by
  classical simp [tailChainVertices]

@[simp]
theorem chainVertices_self (hT : T.IsTree) (r v : V) : chainVertices hT r v v = {v} := by
  ext p
  simp only [mem_chainVertices, Finset.mem_singleton]
  refine ⟨fun ⟨h1, h2⟩ ↦ hT.isAncestor_antisymm h2 h1, ?_⟩
  rintro rfl
  exact ⟨hT.isAncestor_refl r p, hT.isAncestor_refl r p⟩

@[simp]
theorem properChainVertices_self (hT : T.IsTree) (r v : V) :
    properChainVertices hT r v v = ∅ := by
  ext p
  simp only [mem_properChainVertices, Finset.notMem_empty, iff_false, not_and]
  intro hne h1 h2
  exact hne (hT.isAncestor_antisymm h2 h1)

theorem left_mem_chainVertices {hT : T.IsTree} {r v u : V} (h : hT.IsAncestor r v u) :
    v ∈ chainVertices hT r v u :=
  mem_chainVertices.mpr ⟨hT.isAncestor_refl r v, h⟩

theorem right_mem_chainVertices {hT : T.IsTree} {r v u : V} (h : hT.IsAncestor r v u) :
    u ∈ chainVertices hT r v u :=
  mem_chainVertices.mpr ⟨h, hT.isAncestor_refl r u⟩

theorem chainVertices_nonempty {hT : T.IsTree} {r v u : V} (h : hT.IsAncestor r v u) :
    (chainVertices hT r v u).Nonempty :=
  ⟨v, left_mem_chainVertices h⟩

theorem chainVertices_subset_subtree {hT : T.IsTree} {r v u : V} :
    chainVertices hT r v u ⊆ subtreeFinset hT r v :=
  fun _ hp ↦ mem_subtreeFinset.mpr (mem_chainVertices.mp hp).1

theorem properChainVertices_subset_chainVertices {hT : T.IsTree} {r v u : V} :
    properChainVertices hT r v u ⊆ chainVertices hT r v u :=
  fun _ hp ↦ mem_chainVertices.mpr (mem_properChainVertices.mp hp).2

/-- In a rooted tree, if `v` is an ancestor of `u`, then `p ∈ T[v, u]` iff `p` lies on the
support of the unique path from `v` to `u`. -/
theorem mem_chainVertices_iff_mem_uniquePath_support (hT : T.IsTree) {r v u p : V}
    (h : hT.IsAncestor r v u) :
    p ∈ chainVertices hT r v u ↔ p ∈ (hT.uniquePath v u).support := by
  rw [mem_chainVertices]
  constructor
  · rintro ⟨hvp, hpu⟩
    have happ : (hT.uniquePath v p).append (hT.uniquePath p u) = hT.uniquePath v u := by
      have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp h
      have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hvp
      have h3 := hT.isAncestor_iff_dist_add_dist_eq.mp hpu
      have htri : T.dist v u ≤ T.dist v p + T.dist p u := hT.connected.dist_triangle
      have hdist : T.dist v p + T.dist p u = T.dist v u := by omega
      let w : T.Walk v u := (hT.uniquePath v p).append (hT.uniquePath p u)
      have hwlen : w.length = T.dist v u := by
        rw [Walk.length_append, hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist, hdist]
      exact hT.uniquePath_eq_of_isPath (w.isPath_of_length_eq_dist hwlen)
    rw [← happ]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inl (hT.uniquePath v p).end_mem_support)
  · intro hp
    have hdist_vu := hT.isAncestor_iff_dist_add_dist_eq.mp h
    have hdist_vpu := hT.dist_add_dist_eq_of_mem_uniquePath_support hp
    have hmem_ru : p ∈ (hT.uniquePath r u).support := by
      rw [← hT.uniquePath_append_of_mem_support h]
      exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hp)
    have hdist_rp := hT.isAncestor_iff_dist_add_dist_eq.mp hmem_ru
    have htri1 : T.dist r p ≤ T.dist r v + T.dist v p := hT.connected.dist_triangle
    have htri2 : T.dist r u ≤ T.dist r p + T.dist p u := hT.connected.dist_triangle
    refine ⟨?_, hmem_ru⟩
    rw [hT.isAncestor_iff_dist_add_dist_eq]
    omega

/-- Path-based chains coincide with ancestor-interval chains `T[a, b]`. -/
theorem isChain_iff_exists_chainVertices (hT : T.IsTree) (r : V) (C : Finset V) :
    IsChain hT r C ↔ ∃ a b : V, hT.IsAncestor r a b ∧ C = chainVertices hT r a b := by
  constructor
  · rintro ⟨x, y, p, hp, hsupp, htot⟩
    have hp_eq : p = hT.uniquePath x y := hT.uniquePath_eq_of_isPath hp
    subst hp_eq
    have hx_mem : x ∈ C := (hsupp x).mpr (hT.uniquePath x y).start_mem_support
    have hy_mem : y ∈ C := (hsupp y).mpr (hT.uniquePath x y).end_mem_support
    rcases htot x hx_mem y hy_mem with hxy | hyx
    · refine ⟨x, y, hxy, ?_⟩
      ext z
      rw [hsupp z, mem_chainVertices_iff_mem_uniquePath_support hT hxy]
    · refine ⟨y, x, hyx, ?_⟩
      ext z
      rw [hsupp z, mem_chainVertices_iff_mem_uniquePath_support hT hyx,
        ← hT.uniquePath_reverse x y, Walk.support_reverse, List.mem_reverse]
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨a, b, hT.uniquePath a b, hT.uniquePath_isPath a b,
      fun z ↦ mem_chainVertices_iff_mem_uniquePath_support hT hab, ?_⟩
    intro u hu v hv
    exact isAncestor_total_of_isAncestor hT (mem_chainVertices.mp hu).2 (mem_chainVertices.mp hv).2

/-- The endpoints `a` (shallowest) and `b` (deepest) of a chain `T[a, b]` are uniquely
determined by the vertex set. -/
theorem chainVertices_inj {hT : T.IsTree} {r a₁ b₁ a₂ b₂ : V}
    (h1 : hT.IsAncestor r a₁ b₁) (h2 : hT.IsAncestor r a₂ b₂)
    (heq : chainVertices hT r a₁ b₁ = chainVertices hT r a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha1 : a₁ ∈ chainVertices hT r a₂ b₂ := heq ▸ left_mem_chainVertices h1
  have ha2 : a₂ ∈ chainVertices hT r a₁ b₁ := heq.symm ▸ left_mem_chainVertices h2
  have hb1 : b₁ ∈ chainVertices hT r a₂ b₂ := heq ▸ right_mem_chainVertices h1
  have hb2 : b₂ ∈ chainVertices hT r a₁ b₁ := heq.symm ▸ right_mem_chainVertices h2
  exact ⟨hT.isAncestor_antisymm (mem_chainVertices.mp ha2).1 (mem_chainVertices.mp ha1).1,
    hT.isAncestor_antisymm (mem_chainVertices.mp hb1).2 (mem_chainVertices.mp hb2).2⟩

theorem disjoint_properChain_chain {hT : T.IsTree} {r v x u : V} :
    Disjoint (properChainVertices hT r v x) (chainVertices hT r x u) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  obtain ⟨hne, _, hpx⟩ := mem_properChainVertices.mp hp1
  obtain ⟨hxp, _⟩ := mem_chainVertices.mp hp2
  exact hne (hT.isAncestor_antisymm hpx hxp)

/-- Splitting a chain `T[v, u]` at an intermediate vertex `x ∈ T[v, u]` into `T[v, x)` and
`T[x, u]`. -/
theorem chainVertices_eq_proper_union [DecidableEq V] {hT : T.IsTree} {r v x u : V}
    (hvx : hT.IsAncestor r v x) (hxu : hT.IsAncestor r x u) :
    chainVertices hT r v u = properChainVertices hT r v x ∪ chainVertices hT r x u := by
  ext p
  simp only [mem_chainVertices, Finset.mem_union, mem_properChainVertices]
  constructor
  · rintro ⟨hvp, hpu⟩
    rcases isAncestor_total_of_isAncestor hT hpu hxu with hpx | hxp
    · by_cases heq : p = x
      · exact Or.inr ⟨heq ▸ hT.isAncestor_refl r x, hpu⟩
      · exact Or.inl ⟨heq, hvp, hpx⟩
    · exact Or.inr ⟨hxp, hpu⟩
  · rintro (⟨_, hvp, hpx⟩ | ⟨hxp, hpu⟩)
    · exact ⟨hvp, hT.isAncestor_trans hpx hxu⟩
    · exact ⟨hT.isAncestor_trans hvx hxp, hpu⟩

/-- The boundary children of `T[v, i]`: vertices `j ∉ T[v, i]` whose parent lies in `T[v, i]`
(`eq:chainsum`, `main.tex:234`). -/
noncomputable def chainBoundary (hT : T.IsTree) (r v i : V) : Finset V := by
  classical
  exact Finset.univ.filter fun j ↦
    j ∉ chainVertices hT r v i ∧ j ≠ r ∧ hT.treeParent r j ∈ chainVertices hT r v i

@[simp]
theorem mem_chainBoundary {hT : T.IsTree} {r v i j : V} :
    j ∈ chainBoundary hT r v i ↔
      j ∉ chainVertices hT r v i ∧ j ≠ r ∧ hT.treeParent r j ∈ chainVertices hT r v i := by
  classical simp [chainBoundary]

theorem chainBoundary_self (hT : T.IsTree) (r v : V) :
    chainBoundary hT r v v = childrenOf hT r v := by
  ext j
  simp only [mem_chainBoundary, chainVertices_self, Finset.mem_singleton, mem_childrenOf]
  constructor
  · rintro ⟨_, hjr, hpar⟩
    exact (hT.treeParent_eq_iff hjr).mp hpar
  · intro hc
    exact ⟨hc.ne.symm, hc.ne_root, hT.isAncestor_treeParent_of_isChild hc⟩

theorem chainBoundary_subset_subtree {hT : T.IsTree} {r v i : V} :
    chainBoundary hT r v i ⊆ subtreeFinset hT r v := by
  intro j hj
  obtain ⟨_, hjr, hpar⟩ := mem_chainBoundary.mp hj
  exact mem_subtreeFinset.mpr
    (hT.isAncestor_trans (mem_chainVertices.mp hpar).1 (hT.treeParent_isAncestor hjr))

theorem subtree_disjoint_chain_of_mem_chainBoundary {hT : T.IsTree} {r v i j : V}
    (hj : j ∈ chainBoundary hT r v i) :
    Disjoint (subtreeFinset hT r j) (chainVertices hT r v i) := by
  obtain ⟨hj_not, hjr, hpar⟩ := mem_chainBoundary.mp hj
  rw [Finset.disjoint_left]
  intro u huj hu_chain
  have hji : hT.IsAncestor r j i :=
    hT.isAncestor_trans (mem_subtreeFinset.mp huj) (mem_chainVertices.mp hu_chain).2
  have hvj : hT.IsAncestor r v j :=
    hT.isAncestor_trans (mem_chainVertices.mp hpar).1 (hT.treeParent_isAncestor hjr)
  exact hj_not (mem_chainVertices.mpr ⟨hvj, hji⟩)

/-- Distinct vertices in `chainBoundary hT r v i` have disjoint subtrees. -/
theorem pairwiseDisjoint_subtree_chainBoundary (hT : T.IsTree) (r v i : V) :
    (chainBoundary hT r v i : Set V).PairwiseDisjoint (subtreeFinset hT r) := by
  intro j₁ hj₁ j₂ hj₂ hne
  have hj₁' : j₁ ∈ chainBoundary hT r v i := Finset.mem_coe.mp hj₁
  have hj₂' : j₂ ∈ chainBoundary hT r v i := Finset.mem_coe.mp hj₂
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  obtain ⟨_, hj₁r, hpar₁⟩ := mem_chainBoundary.mp hj₁'
  obtain ⟨_, hj₂r, hpar₂⟩ := mem_chainBoundary.mp hj₂'
  rcases isAncestor_total_of_isAncestor hT (mem_subtreeFinset.mp hu₁)
      (mem_subtreeFinset.mp hu₂) with h12 | h21
  · have hp2 : hT.IsAncestor r j₁ (hT.treeParent r j₂) := by
      rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hj₂r).mp h12 with rfl | h
      · exact (hne rfl).elim
      · exact h
    exact Finset.disjoint_left.mp (subtree_disjoint_chain_of_mem_chainBoundary hj₁')
      (mem_subtreeFinset.mpr hp2) hpar₂
  · have hp1 : hT.IsAncestor r j₂ (hT.treeParent r j₁) := by
      rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hj₁r).mp h21 with rfl | h
      · exact (hne rfl).elim
      · exact h
    exact Finset.disjoint_left.mp (subtree_disjoint_chain_of_mem_chainBoundary hj₂')
      (mem_subtreeFinset.mpr hp1) hpar₁

/-- Removing a chain `T[v, i]` from `T_v` partitions the remaining vertices into the subtrees
rooted at `chainBoundary hT r v i`. -/
theorem subtree_sdiff_chainVertices_eq_biUnion [DecidableEq V] (hT : T.IsTree) {r v i : V}
    (hvi : hT.IsAncestor r v i) :
    subtreeFinset hT r v \ chainVertices hT r v i =
      (chainBoundary hT r v i).biUnion (subtreeFinset hT r) := by
  ext u
  simp only [Finset.mem_sdiff, mem_subtreeFinset, Finset.mem_biUnion]
  constructor
  · rintro ⟨hvu, hu_not⟩
    suffices ∀ d, ∀ x, T.vertexLength r x = d → hT.IsAncestor r v x →
        x ∉ chainVertices hT r v i →
        ∃ j ∈ chainBoundary hT r v i, hT.IsAncestor r j x from
      this (T.vertexLength r u) u rfl hvu hu_not
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro x hdx hvx hx_not
      have hxv : x ≠ v := by
        rintro rfl
        exact hx_not (left_mem_chainVertices hvi)
      have hxr : x ≠ r := by
        rintro rfl
        exact hxv (hT.isAncestor_root_iff.mp hvx).symm
      have hpar_mem : hT.IsAncestor r v (hT.treeParent r x) := by
        rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxr).mp hvx with rfl | h
        · exact (hxv rfl).elim
        · exact h
      by_cases hpar_in : hT.treeParent r x ∈ chainVertices hT r v i
      · exact ⟨x, mem_chainBoundary.mpr ⟨hx_not, hxr, hpar_in⟩, hT.isAncestor_refl r x⟩
      · have hlt : T.vertexLength r (hT.treeParent r x) < d := by
          have := hT.vertexLength_treeParent_add_one hxr
          omega
        obtain ⟨j, hj, hj_anc⟩ := ih _ hlt (hT.treeParent r x) rfl hpar_mem hpar_in
        exact ⟨j, hj, hT.isAncestor_trans hj_anc (hT.treeParent_isAncestor hxr)⟩
  · rintro ⟨j, hj, hju⟩
    have hj_sub := chainBoundary_subset_subtree hj
    refine ⟨hT.isAncestor_trans (mem_subtreeFinset.mp hj_sub) hju, ?_⟩
    exact Finset.disjoint_left.mp (subtree_disjoint_chain_of_mem_chainBoundary hj)
      (mem_subtreeFinset.mpr hju)

/-- Any chain in `T_v \ T[v, i]` lies completely inside `T_j` for a unique boundary vertex
`j ∈ chainBoundary hT r v i`. -/
theorem existsUnique_boundary_of_chain_subset_sdiff [DecidableEq V] (hT : T.IsTree) {r v i : V}
    (hvi : hT.IsAncestor r v i) {C : Finset V} (hC : IsChain hT r C)
    (hsub : C ⊆ subtreeFinset hT r v \ chainVertices hT r v i) :
    ∃! j, j ∈ chainBoundary hT r v i ∧ C ⊆ subtreeFinset hT r j := by
  obtain ⟨a, b, hab, rfl⟩ := (isChain_iff_exists_chainVertices hT r C).mp hC
  have ha_sdiff : a ∈ subtreeFinset hT r v \ chainVertices hT r v i :=
    hsub (left_mem_chainVertices hab)
  rw [subtree_sdiff_chainVertices_eq_biUnion hT hvi, Finset.mem_biUnion] at ha_sdiff
  obtain ⟨j, hj, hja⟩ := ha_sdiff
  refine ⟨j, ⟨hj, ?_⟩, ?_⟩
  · intro u hu
    exact mem_subtreeFinset.mpr
      (hT.isAncestor_trans (mem_subtreeFinset.mp hja) (mem_chainVertices.mp hu).1)
  · rintro j' ⟨hj', hsub'⟩
    by_contra hne
    exact Finset.disjoint_left.mp
      (pairwiseDisjoint_subtree_chainBoundary hT r v i hj' hj hne)
      (hsub' (left_mem_chainVertices hab)) hja

end FiniteTreeGeometry

/-! ### Chain partitions and objective functions (Problems 1 and 2) -/

section ChainObjectives

variable {V S R : Type*} {T : SimpleGraph V}

/-- The cost of a nonempty chain `C` in Problem 1: `max_{j ∈ C} s_j` (`main.tex:105`). -/
def maxChainCost [LinearOrder S] (s : V → S) (C : Finset V) (hC : C.Nonempty) : S :=
  C.sup' hC s

/-- The dominant vertex of a nonempty chain `C` in Problem 2 (`main.tex:607`): a vertex in `C`
maximizing `rk` (unique when `rk` is injective). -/
noncomputable def dominantVertex [LinearOrder R] (rk : V → R) (C : Finset V)
    (hC : C.Nonempty) : V :=
  Classical.choose (Finset.exists_max_image C rk hC)

theorem dominantVertex_mem [LinearOrder R] (rk : V → R) (C : Finset V) (hC : C.Nonempty) :
    dominantVertex rk C hC ∈ C :=
  (Classical.choose_spec (Finset.exists_max_image C rk hC)).1

theorem rk_le_dominantVertex [LinearOrder R] (rk : V → R) (C : Finset V) (hC : C.Nonempty)
    {u : V} (hu : u ∈ C) : rk u ≤ rk (dominantVertex rk C hC) :=
  (Classical.choose_spec (Finset.exists_max_image C rk hC)).2 u hu

theorem dominantVertex_unique [LinearOrder R] {rk : V → R} (hrk : Function.Injective rk)
    {C : Finset V} (hC : C.Nonempty) {u : V} (hu : u ∈ C)
    (hmax : ∀ x ∈ C, rk x ≤ rk u) : u = dominantVertex rk C hC :=
  hrk (le_antisymm (rk_le_dominantVertex rk C hC hu)
    (hmax _ (dominantVertex_mem rk C hC)))

/-- The cost `s_{dom(C)}` of a nonempty chain `C` in Problem 2 (`main.tex:611`). -/
noncomputable def dominantChainCost [LinearOrder R] (s : V → S) (rk : V → R)
    (C : Finset V) (hC : C.Nonempty) : S :=
  s (dominantVertex rk C hC)

private noncomputable def rankMaxFilter [LinearOrder R] (rk : V → R) (C : Finset V)
    (hC : C.Nonempty) : Finset V := by
  classical exact C.filter fun u ↦ rk u = C.sup' hC rk

private theorem rankMaxFilter_nonempty [LinearOrder R] (rk : V → R) (C : Finset V)
    (hC : C.Nonempty) : (rankMaxFilter rk C hC).Nonempty := by
  classical
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image C rk hC
  refine ⟨u, Finset.mem_filter.mpr ⟨hu, le_antisymm (Finset.le_sup' rk hu) ?_⟩⟩
  exact Finset.sup'_le hC rk fun x hx ↦ hmax x hx

/-- The shallowest vertex of a nonempty subset `C` attaining the maximum of `rk` on `C`.
On a chain `T[v, i]`, this equals `i` if `i` is `rk`-maximal in `T_v`, and `next_v(i)`
otherwise. -/
noncomputable def rankMaxVertex (T : SimpleGraph V) (r : V) [LinearOrder R] (rk : V → R)
    (C : Finset V) (hC : C.Nonempty) : V :=
  Classical.choose (Finset.exists_min_image (rankMaxFilter rk C hC) (T.vertexLength r)
    (rankMaxFilter_nonempty rk C hC))

theorem rankMaxVertex_mem (T : SimpleGraph V) (r : V) [LinearOrder R] (rk : V → R)
    (C : Finset V) (hC : C.Nonempty) :
    rankMaxVertex T r rk C hC ∈ C := by
  classical
  have hmem := (Classical.choose_spec (Finset.exists_min_image (rankMaxFilter rk C hC)
    (T.vertexLength r) (rankMaxFilter_nonempty rk C hC))).1
  exact (Finset.mem_filter.mp hmem).1

theorem rk_rankMaxVertex_eq_sup' (T : SimpleGraph V) (r : V) [LinearOrder R] (rk : V → R)
    (C : Finset V) (hC : C.Nonempty) :
    rk (rankMaxVertex T r rk C hC) = C.sup' hC rk := by
  classical
  have hmem := (Classical.choose_spec (Finset.exists_min_image (rankMaxFilter rk C hC)
    (T.vertexLength r) (rankMaxFilter_nonempty rk C hC))).1
  exact (Finset.mem_filter.mp hmem).2

theorem rk_le_rankMaxVertex (T : SimpleGraph V) (r : V) [LinearOrder R] (rk : V → R)
    (C : Finset V) (hC : C.Nonempty) {u : V} (hu : u ∈ C) :
    rk u ≤ rk (rankMaxVertex T r rk C hC) := by
  rw [rk_rankMaxVertex_eq_sup' T r rk C hC]
  exact Finset.le_sup' rk hu

theorem vertexLength_rankMaxVertex_le (T : SimpleGraph V) (r : V) [LinearOrder R] (rk : V → R)
    (C : Finset V) (hC : C.Nonempty) {u : V} (hu : u ∈ C)
    (hmax : rk u = C.sup' hC rk) :
    T.vertexLength r (rankMaxVertex T r rk C hC) ≤ T.vertexLength r u := by
  classical
  exact (Classical.choose_spec (Finset.exists_min_image (rankMaxFilter rk C hC)
    (T.vertexLength r) (rankMaxFilter_nonempty rk C hC))).2 u
    (Finset.mem_filter.mpr ⟨hu, hmax⟩)

/-- Unified chain cost `s (rankMaxVertex C)` covering both Problem 1 (`rk = s`) and
Problem 2 (`rk` injective). -/
noncomputable def rankMaxChainCost (T : SimpleGraph V) (r : V) [LinearOrder R]
    (s : V → S) (rk : V → R) (C : Finset V) (hC : C.Nonempty) : S :=
  s (rankMaxVertex T r rk C hC)

/-- Characterization of `rankMaxChainCost` as `s` evaluated at `rankMaxVertex`. -/
theorem rankMaxChainCost_eq (T : SimpleGraph V) (r : V) [LinearOrder R]
    (s : V → S) (rk : V → R) (C : Finset V) (hC : C.Nonempty) :
    rankMaxChainCost T r s rk C hC = s (rankMaxVertex T r rk C hC) := by rfl

/-- When `rk = s`, the unified chain cost equals `maxChainCost` (Problem 1). -/
theorem rankMaxChainCost_eq_max (T : SimpleGraph V) (r : V) [LinearOrder S]
    (s : V → S) (C : Finset V) (hC : C.Nonempty) :
    rankMaxChainCost T r s s C hC = maxChainCost s C hC :=
  rk_rankMaxVertex_eq_sup' T r s C hC

/-- When `rk` is injective, `rankMaxVertex` equals `dominantVertex` (Problem 2). -/
theorem rankMaxVertex_eq_dominantVertex (T : SimpleGraph V) (r : V) [LinearOrder R]
    {rk : V → R} (hrk : Function.Injective rk) (C : Finset V) (hC : C.Nonempty) :
    rankMaxVertex T r rk C hC = dominantVertex rk C hC :=
  dominantVertex_unique hrk hC (rankMaxVertex_mem T r rk C hC)
    (fun _ hu ↦ rk_le_rankMaxVertex T r rk C hC hu)

end ChainObjectives

section ChainPartitions

variable {V W S R : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}

/-- A weight-constrained chain partition of the rooted subtree `T_v` (`main.tex:100-105`):
a pairwise-disjoint collection of chains covering `T_v` such that each chain has total weight
at most `w₀`. -/
@[ext]
structure ChainPartition (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W]
    (w : V → W) (w₀ : W) (v : V) where
  /-- The finite set of chains forming the partition. -/
  parts : Finset (Finset V)
  /-- Every part is a chain in `(T, r)`. -/
  all_chain : ∀ C ∈ parts, IsChain hT r C
  /-- Every chain has total weight at most `w₀`. -/
  weight_le : ∀ C ∈ parts, (∑ j ∈ C, w j) ≤ w₀
  /-- Distinct chains in the partition are vertex-disjoint. -/
  pairwise_disjoint : (parts : Set (Finset V)).PairwiseDisjoint id
  /-- The chains cover the rooted subtree `T_v` exactly. -/
  biUnion_eq : parts.biUnion id = subtreeFinset hT r v

/-- The singleton chain partition of `T_v`, valid whenever every vertex has weight `w u ≤ w₀`. -/
noncomputable def singletonPartition (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W]
    (w : V → W) (w₀ : W) (hw : ∀ u, w u ≤ w₀) (v : V) : ChainPartition hT r w w₀ v where
  parts := (subtreeFinset hT r v).image singleton
  all_chain C hC := by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hC
    rw [isChain_iff_exists_chainVertices]
    exact ⟨u, u, hT.isAncestor_refl r u, (chainVertices_self hT r u).symm⟩
  weight_le C hC := by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hC
    simpa using hw u
  pairwise_disjoint := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₁)
    obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₂)
    exact Finset.disjoint_singleton.mpr (fun h ↦ hne (congrArg singleton h))
  biUnion_eq := by
    ext u
    simp

/-- `ChainPartition` embeds into `Finset (Finset V)` and is therefore finite. -/
noncomputable instance instFiniteChainPartition (hT : T.IsTree) (r : V)
    [AddCommMonoid W] [Preorder W] (w : V → W) (w₀ : W) (v : V) :
    Finite (ChainPartition hT r w w₀ v) :=
  Finite.of_injective ChainPartition.parts (fun _ _ h ↦ ChainPartition.ext h)

/-- A valid chain partition of `T_v` always exists when `∀ u, w u ≤ w₀`. -/
theorem nonempty_chainPartition (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W]
    (w : V → W) (w₀ : W) (hw : ∀ u, w u ≤ w₀) (v : V) :
    Nonempty (ChainPartition hT r w w₀ v) :=
  ⟨singletonPartition hT r w w₀ hw v⟩

/-- In any chain partition of `T_v`, the root `v` belongs to a unique chain `T[v, i]` with
`i ∈ T_v` and total weight `≤ w₀`. -/
theorem exists_topChain_of_chainPartition {hT : T.IsTree} {r : V}
    [AddCommMonoid W] [Preorder W] {w : V → W} {w₀ : W} {v : V}
    (P : ChainPartition hT r w w₀ v) :
    ∃ i : V, hT.IsAncestor r v i ∧ chainVertices hT r v i ∈ P.parts := by
  have hv_mem : v ∈ P.parts.biUnion id := P.biUnion_eq.symm ▸ self_mem_subtreeFinset hT r v
  obtain ⟨C, hC_mem, hvC⟩ := Finset.mem_biUnion.mp hv_mem
  obtain ⟨a, b, hab, rfl⟩ := (isChain_iff_exists_chainVertices hT r C).mp (P.all_chain C hC_mem)
  have ha_sub : hT.IsAncestor r v a := by
    have ha_bi : a ∈ P.parts.biUnion id :=
      Finset.mem_biUnion.mpr ⟨chainVertices hT r a b, hC_mem, left_mem_chainVertices hab⟩
    exact mem_subtreeFinset.mp (P.biUnion_eq ▸ ha_bi)
  have hav : hT.IsAncestor r a v := (mem_chainVertices.mp hvC).1
  have hva : v = a := hT.isAncestor_antisymm ha_sub hav
  subst hva
  exact ⟨b, hab, hC_mem⟩

/-- The total cost `cost(P) = ∑_{C ∈ P} max_{j ∈ C} s_j` of a chain partition in Problem 1
(`main.tex:105`). -/
def partitionMaxCost {hT : T.IsTree} {r : V} [AddCommMonoid W] [Preorder W]
    {w : V → W} {w₀ : W} {v : V} [AddCommMonoid S] [LinearOrder S]
    (s : V → S) (P : ChainPartition hT r w w₀ v) : S :=
  ∑ C ∈ P.parts.attach, maxChainCost s C.1 (P.all_chain C.1 C.2).nonempty

/-- The total cost of a chain partition in Problem 2 (`main.tex:611`). -/
noncomputable def partitionDominantCost {hT : T.IsTree} {r : V}
    [AddCommMonoid W] [Preorder W] {w : V → W} {w₀ : W} {v : V}
    [AddCommMonoid S] [LinearOrder R]
    (s : V → S) (rk : V → R) (P : ChainPartition hT r w w₀ v) : S :=
  ∑ C ∈ P.parts.attach, dominantChainCost s rk C.1 (P.all_chain C.1 C.2).nonempty

/-- Unified total cost of a chain partition. -/
noncomputable def partitionRankMaxCost {hT : T.IsTree} {r : V}
    [AddCommMonoid W] [Preorder W] {w : V → W} {w₀ : W} {v : V}
    [AddCommMonoid S] [LinearOrder R]
    (s : V → S) (rk : V → R) (P : ChainPartition hT r w w₀ v) : S :=
  ∑ C ∈ P.parts.attach, rankMaxChainCost T r s rk C.1 (P.all_chain C.1 C.2).nonempty

/-- Express `partitionRankMaxCost` as a sum over `P.parts` using any total extension `f` of
`rankMaxChainCost` on nonempty sets. -/
theorem partitionRankMaxCost_eq_sum_of_agree {hT : T.IsTree} {r : V}
    [AddCommMonoid W] [Preorder W] {w : V → W} {w₀ : W} {v : V}
    [AddCommMonoid S] [LinearOrder R] (s : V → S) (rk : V → R)
    (P : ChainPartition hT r w w₀ v) (f : Finset V → S)
    (hf : ∀ C (hC : C.Nonempty), f C = rankMaxChainCost T r s rk C hC) :
    partitionRankMaxCost s rk P = ∑ C ∈ P.parts, f C := by
  unfold partitionRankMaxCost
  rw [← Finset.sum_attach P.parts f]
  exact Finset.sum_congr rfl fun C _ ↦ (hf C.1 (P.all_chain C.1 C.2).nonempty).symm

/-- When `rk = s`, the unified partition cost equals `partitionMaxCost` (Problem 1). -/
theorem partitionRankMaxCost_eq_max {hT : T.IsTree} {r : V}
    [AddCommMonoid W] [Preorder W] {w : V → W} {w₀ : W} {v : V}
    [AddCommMonoid S] [LinearOrder S] (s : V → S) (P : ChainPartition hT r w w₀ v) :
    partitionRankMaxCost s s P = partitionMaxCost s P := by
  simp only [partitionRankMaxCost, partitionMaxCost, rankMaxChainCost_eq_max]

/-- When `rk` is injective, the unified partition cost equals `partitionDominantCost`
(Problem 2). -/
theorem partitionRankMaxCost_eq_dominant {hT : T.IsTree} {r : V}
    [AddCommMonoid W] [Preorder W] {w : V → W} {w₀ : W} {v : V}
    [AddCommMonoid S] [LinearOrder R] (s : V → S) {rk : V → R} (hrk : Function.Injective rk)
    (P : ChainPartition hT r w w₀ v) :
    partitionRankMaxCost s rk P = partitionDominantCost s rk P := by
  simp only [partitionRankMaxCost, partitionDominantCost, rankMaxChainCost, dominantChainCost,
    rankMaxVertex_eq_dominantVertex T r hrk]

/-- Problem 1 (sum-of-max, even with tied `s`-values) is a special case of Problem 2
(distinct ranks): breaking ties in `s` lexicographically by any bijection `e : V ≃ Fin n`
gives an injective rank function whose dominant-vertex cost equals the max cost on every
chain partition (`main.tex:615`). -/
theorem partitionDominantCost_lex_eq_max {hT : T.IsTree} {r : V}
    [AddCommMonoid W] [Preorder W] {w : V → W} {w₀ : W} {v : V}
    [AddCommMonoid S] [LinearOrder S] (s : V → S) (e : V ≃ Fin (Fintype.card V))
    (P : ChainPartition hT r w w₀ v) :
    let rk : V → S ×ₗ Fin (Fintype.card V) := fun u ↦ toLex (s u, e u)
    Function.Injective rk ∧ partitionDominantCost s rk P = partitionMaxCost s P := by
  intro rk
  refine ⟨fun u₁ u₂ h ↦ e.injective (congrArg (fun p ↦ (ofLex p).2) h), ?_⟩
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  dsimp only [dominantChainCost, maxChainCost]
  have hmem := dominantVertex_mem rk C.1 (P.all_chain C.1 C.2).nonempty
  refine le_antisymm (Finset.le_sup' s hmem) (Finset.sup'_le _ s fun u hu ↦ ?_)
  have hle := rk_le_dominantVertex rk C.1 (P.all_chain C.1 C.2).nonempty hu
  rcases (Prod.Lex.le_iff.mp hle) with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

end ChainPartitions

/-! ### Windows, `rk`-maximality, and `next_v` (Definitions 1 and 2) -/

section WindowAndMaximal

variable {V W R : Type*} [Fintype V] {T : SimpleGraph V}

/-- The total weight `∑_{j ∈ T[v, u]} w_j` of the chain `T[v, u]`. -/
noncomputable def chainWeight (hT : T.IsTree) (r : V) [AddCommMonoid W]
    (w : V → W) (v u : V) : W :=
  ∑ j ∈ chainVertices hT r v u, w j

/-- Weight of a chain as the sum of vertex weights along `T[v, u]`. -/
theorem chainWeight_eq_sum (hT : T.IsTree) (r : V) [AddCommMonoid W]
    (w : V → W) (v u : V) :
    chainWeight hT r w v u = ∑ j ∈ chainVertices hT r v u, w j := by rfl

@[simp]
theorem chainWeight_self (hT : T.IsTree) (r : V) [AddCommMonoid W] (w : V → W) (v : V) :
    chainWeight hT r w v v = w v := by
  simp [chainWeight]

/-- The window `win_v` of `v` (`def:preliminary`, `main.tex:180-181`): vertices `u ∈ T_v` such
that the chain `T[v, u]` has total weight at most `w₀`. -/
noncomputable def window (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W]
    (w : V → W) (w₀ : W) (v : V) : Finset V := by
  classical exact (subtreeFinset hT r v).filter fun u ↦ chainWeight hT r w v u ≤ w₀

@[simp]
theorem mem_window {hT : T.IsTree} {r : V} [AddCommMonoid W] [Preorder W]
    {w : V → W} {w₀ : W} {v u : V} :
    u ∈ window hT r w w₀ v ↔ hT.IsAncestor r v u ∧ chainWeight hT r w v u ≤ w₀ := by
  classical simp [window]

theorem self_mem_window {hT : T.IsTree} {r : V} [AddCommMonoid W] [Preorder W]
    {w : V → W} {w₀ : W} {v : V} (hv : w v ≤ w₀) :
    v ∈ window hT r w w₀ v := by
  simp [chainWeight, hv]

theorem window_nonempty {hT : T.IsTree} {r : V} [AddCommMonoid W] [Preorder W]
    {w : V → W} {w₀ : W} {v : V} (hv : w v ≤ w₀) :
    (window hT r w w₀ v).Nonempty :=
  ⟨v, self_mem_window hv⟩

/-- A vertex `u ∈ T_v` is `rk`-maximal in `T_v` if every proper ancestor `p ∈ T[v, u)` satisfies
`rk p < rk u` (`def:preliminary` when `rk = s`, `def:gen` in general). -/
def IsRankMaximal (hT : T.IsTree) (r : V) [LT R] (rk : V → R) (v u : V) : Prop :=
  hT.IsAncestor r v u ∧ ∀ p ∈ properChainVertices hT r v u, rk p < rk u

/-- Alias for `s`-maximality (`def:preliminary`, `main.tex:183`). -/
abbrev IsSMaximal (hT : T.IsTree) (r : V) [LT R] (s : V → R) (v u : V) : Prop :=
  IsRankMaximal hT r s v u

theorem isRankMaximal_iff {hT : T.IsTree} {r : V} [LT R] {rk : V → R} {v u : V} :
    IsRankMaximal hT r rk v u ↔
      hT.IsAncestor r v u ∧ ∀ p ∈ properChainVertices hT r v u, rk p < rk u := by rfl

theorem IsRankMaximal.isAncestor {hT : T.IsTree} {r : V} [LT R] {rk : V → R} {v u : V}
    (h : IsRankMaximal hT r rk v u) : hT.IsAncestor r v u := h.1

theorem IsRankMaximal.lt_of_mem_properChain {hT : T.IsTree} {r : V} [LT R] {rk : V → R} {v u p : V}
    (h : IsRankMaximal hT r rk v u) (hp : p ∈ properChainVertices hT r v u) : rk p < rk u :=
  h.2 p hp

theorem isRankMaximal_self (hT : T.IsTree) (r : V) [LT R] (rk : V → R) (v : V) :
    IsRankMaximal hT r rk v v :=
  ⟨hT.isAncestor_refl r v, by simp⟩

/-- The set `win*_v` of `rk`-maximal vertices in `win_v` (`main.tex:187, 624`). -/
noncomputable def winStar (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W]
    [LT R] (w : V → W) (w₀ : W) (rk : V → R) (v : V) : Finset V := by
  classical exact (window hT r w w₀ v).filter (IsRankMaximal hT r rk v)

@[simp]
theorem mem_winStar {hT : T.IsTree} {r : V} [AddCommMonoid W] [Preorder W]
    [LT R] {w : V → W} {w₀ : W} {rk : V → R} {v u : V} :
    u ∈ winStar hT r w w₀ rk v ↔ u ∈ window hT r w w₀ v ∧ IsRankMaximal hT r rk v u := by
  classical simp [winStar]

theorem self_mem_winStar {hT : T.IsTree} {r : V} [AddCommMonoid W] [Preorder W]
    [LT R] {w : V → W} {w₀ : W} {rk : V → R} {v : V} (hv : w v ≤ w₀) :
    v ∈ winStar hT r w w₀ rk v :=
  mem_winStar.mpr ⟨self_mem_window hv, isRankMaximal_self hT r rk v⟩

/-- The set `win⁻_v = win_v \ win*_v` of non-`rk`-maximal vertices in `win_v`
(`main.tex:187, 624`). -/
noncomputable def winMinus (hT : T.IsTree) (r : V) [AddCommMonoid W] [Preorder W]
    [LT R] (w : V → W) (w₀ : W) (rk : V → R) (v : V) : Finset V := by
  classical exact (window hT r w w₀ v).filter fun u ↦ ¬IsRankMaximal hT r rk v u

@[simp]
theorem mem_winMinus {hT : T.IsTree} {r : V} [AddCommMonoid W] [Preorder W]
    [LT R] {w : V → W} {w₀ : W} {rk : V → R} {v u : V} :
    u ∈ winMinus hT r w w₀ rk v ↔ u ∈ window hT r w w₀ v ∧ ¬IsRankMaximal hT r rk v u := by
  classical simp [winMinus]

theorem ne_of_mem_winMinus {hT : T.IsTree} {r : V} [AddCommMonoid W] [Preorder W]
    [LT R] {w : V → W} {w₀ : W} {rk : V → R} {v u : V}
    (hu : u ∈ winMinus hT r w w₀ rk v) : u ≠ v := by
  rintro rfl
  exact (mem_winMinus.mp hu).2 (isRankMaximal_self hT r rk u)

private noncomputable def properMaxAncestors (hT : T.IsTree) (r : V) [LT R]
    (rk : V → R) (v u : V) : Finset V := by
  classical exact (properChainVertices hT r v u).filter (IsRankMaximal hT r rk v)

private theorem properMaxAncestors_nonempty {hT : T.IsTree} {r v u : V} [LT R] (rk : V → R)
    (hvu : hT.IsAncestor r v u) (hne : u ≠ v) :
    (properMaxAncestors hT r rk v u).Nonempty := by
  classical
  exact ⟨v, Finset.mem_filter.mpr
    ⟨mem_properChainVertices.mpr ⟨hne.symm, hT.isAncestor_refl r v, hvu⟩,
      isRankMaximal_self hT r rk v⟩⟩

/-- The closest proper `rk`-maximal ancestor `next_v(u)` of `u` in `T_v`
(`def:preliminary` at `main.tex:184`, `def:gen` at `main.tex:622`). Defaults to `v` if
`u = v` or `u ∉ T_v`. -/
noncomputable def nextRankMax (hT : T.IsTree) (r : V) [LT R] (rk : V → R) (v u : V) : V := by
  classical
  exact if hA : (properMaxAncestors hT r rk v u).Nonempty then
    Classical.choose (Finset.exists_max_image (properMaxAncestors hT r rk v u)
      (T.vertexLength r) hA)
  else
    v

theorem nextRankMax_mem_properChain {hT : T.IsTree} {r v u : V} [LT R] (rk : V → R)
    (hvu : hT.IsAncestor r v u) (hne : u ≠ v) :
    nextRankMax hT r rk v u ∈ properChainVertices hT r v u := by
  classical
  have hA := properMaxAncestors_nonempty rk hvu hne
  simp only [nextRankMax, hA, ↓reduceDIte]
  have hmem := (Classical.choose_spec
    (Finset.exists_max_image (properMaxAncestors hT r rk v u) (T.vertexLength r) hA)).1
  exact (Finset.mem_filter.mp hmem).1

theorem nextRankMax_isRankMaximal {hT : T.IsTree} {r v u : V} [LT R] (rk : V → R)
    (hvu : hT.IsAncestor r v u) (hne : u ≠ v) :
    IsRankMaximal hT r rk v (nextRankMax hT r rk v u) := by
  classical
  have hA := properMaxAncestors_nonempty rk hvu hne
  simp only [nextRankMax, hA, ↓reduceDIte]
  have hmem := (Classical.choose_spec
    (Finset.exists_max_image (properMaxAncestors hT r rk v u) (T.vertexLength r) hA)).1
  exact (Finset.mem_filter.mp hmem).2

theorem nextRankMax_isAncestor_of_isRankMaximal {hT : T.IsTree} {r v u p : V} [LT R]
    (rk : V → R) (hvu : hT.IsAncestor r v u) (hne : u ≠ v)
    (hp : p ∈ properChainVertices hT r v u) (hmax : IsRankMaximal hT r rk v p) :
    hT.IsAncestor r p (nextRankMax hT r rk v u) := by
  classical
  have hA := properMaxAncestors_nonempty rk hvu hne
  have hlen : T.vertexLength r p ≤ T.vertexLength r (nextRankMax hT r rk v u) := by
    simp only [nextRankMax, hA, ↓reduceDIte]
    exact (Classical.choose_spec
      (Finset.exists_max_image (properMaxAncestors hT r rk v u) (T.vertexLength r) hA)).2 p
      (Finset.mem_filter.mpr ⟨hp, hmax⟩)
  have hx_mem := nextRankMax_mem_properChain rk hvu hne
  rcases isAncestor_total_of_isAncestor hT (mem_properChainVertices.mp hp).2.2
      (mem_properChainVertices.mp hx_mem).2.2 with hpx | hxp
  · exact hpx
  · by_cases heq : p = nextRankMax hT r rk v u
    · exact heq ▸ hT.isAncestor_refl r p
    · have hlt := hT.vertexLength_lt_of_isAncestor_ne hxp (Ne.symm heq)
      omega

/-- Uniqueness characterization of `nextRankMax`: if `x` is a proper `rk`-maximal ancestor of `u`
in `T_v` and no strictly deeper vertex in `T(x, u)` is `rk`-maximal in `T_v`, then
`nextRankMax hT r rk v u = x`. -/
theorem nextRankMax_eq_of_spec {hT : T.IsTree} {r v u x : V} [LT R] {rk : V → R}
    (hx_prop : x ∈ properChainVertices hT r v u) (hx_max : IsRankMaximal hT r rk v x)
    (hclosest : ∀ p ∈ properChainVertices hT r v u,
      IsRankMaximal hT r rk v p → hT.IsAncestor r p x) :
    nextRankMax hT r rk v u = x := by
  obtain ⟨hne_xu, hvx, hxu⟩ := mem_properChainVertices.mp hx_prop
  have hvu : hT.IsAncestor r v u := hT.isAncestor_trans hvx hxu
  have hne : u ≠ v := by
    rintro rfl
    exact hne_xu (hT.isAncestor_antisymm hxu hvx)
  have h1 := hclosest _ (nextRankMax_mem_properChain rk hvu hne)
    (nextRankMax_isRankMaximal rk hvu hne)
  have h2 := nextRankMax_isAncestor_of_isRankMaximal rk hvu hne hx_prop hx_max
  exact hT.isAncestor_antisymm h1 h2

/-- Every proper ancestor `p ∈ T[v, u)` has `rk p ≤ rk (next_v(u))`. -/
theorem rk_le_rk_nextRankMax_of_mem_properChain {hT : T.IsTree} {r v u p : V} [LinearOrder R]
    (rk : V → R) (hvu : hT.IsAncestor r v u) (hne : u ≠ v)
    (hp : p ∈ properChainVertices hT r v u) :
    rk p ≤ rk (nextRankMax hT r rk v u) := by
  suffices ∀ d, ∀ q, T.vertexLength r q = d → q ∈ properChainVertices hT r v u →
      rk q ≤ rk (nextRankMax hT r rk v u) from
    this (T.vertexLength r p) p rfl hp
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro q hdq hq
    by_cases hmax : IsRankMaximal hT r rk v q
    · have hqx := nextRankMax_isAncestor_of_isRankMaximal rk hvu hne hq hmax
      by_cases heq : q = nextRankMax hT r rk v u
      · rw [heq]
      · have hq_prop : q ∈ properChainVertices hT r v (nextRankMax hT r rk v u) :=
          mem_properChainVertices.mpr ⟨heq, (mem_properChainVertices.mp hq).2.1, hqx⟩
        exact le_of_lt ((nextRankMax_isRankMaximal rk hvu hne).2 q hq_prop)
    · have hvq : hT.IsAncestor r v q := (mem_properChainVertices.mp hq).2.1
      have hnot : ¬∀ a ∈ properChainVertices hT r v q, rk a < rk q :=
        fun hall ↦ hmax ⟨hvq, hall⟩
      push Not at hnot
      obtain ⟨a, ha_prop, hqa⟩ := hnot
      obtain ⟨ha_ne, hva, haq⟩ := mem_properChainVertices.mp ha_prop
      have ha_lt : T.vertexLength r a < d := by
        rw [← hdq]
        exact hT.vertexLength_lt_of_isAncestor_ne haq ha_ne
      have ha_in : a ∈ properChainVertices hT r v u := by
        refine mem_properChainVertices.mpr ⟨?_, hva,
          hT.isAncestor_trans haq (mem_properChainVertices.mp hq).2.2⟩
        rintro rfl
        exact (mem_properChainVertices.mp hq).1
          (hT.isAncestor_antisymm (mem_properChainVertices.mp hq).2.2 haq)
      exact le_trans hqa (ih _ ha_lt a rfl ha_in)

/-- If `u` is not `rk`-maximal in `T_v`, then `rk u ≤ rk (next_v(u))`. -/
theorem rk_le_rk_nextRankMax_of_not_isRankMaximal {hT : T.IsTree} {r v u : V} [LinearOrder R]
    (rk : V → R) (hvu : hT.IsAncestor r v u) (hnot : ¬IsRankMaximal hT r rk v u) :
    rk u ≤ rk (nextRankMax hT r rk v u) := by
  have hne : u ≠ v := by
    rintro rfl
    exact hnot (isRankMaximal_self hT r rk u)
  have hnot_all : ¬∀ p ∈ properChainVertices hT r v u, rk p < rk u :=
    fun hall ↦ hnot ⟨hvu, hall⟩
  push Not at hnot_all
  obtain ⟨p, hp, hup⟩ := hnot_all
  exact le_trans hup (rk_le_rk_nextRankMax_of_mem_properChain rk hvu hne hp)

/-- When `u` is `rk`-maximal in `T_v`, `rankMaxVertex` on `T[v, u]` equals `u`. -/
theorem rankMaxVertex_chainVertices_of_isRankMaximal (hT : T.IsTree) {r v u : V} [LinearOrder R]
    (rk : V → R) (hmax : IsRankMaximal hT r rk v u) :
    rankMaxVertex T r rk (chainVertices hT r v u)
      (chainVertices_nonempty hmax.isAncestor) = u := by
  set C := chainVertices hT r v u
  have hC := chainVertices_nonempty hmax.isAncestor
  set m := rankMaxVertex T r rk C hC
  have hm_mem : m ∈ C := rankMaxVertex_mem T r rk C hC
  by_contra hne
  have hm_prop : m ∈ properChainVertices hT r v u :=
    mem_properChainVertices.mpr ⟨hne, (mem_chainVertices.mp hm_mem).1,
      (mem_chainVertices.mp hm_mem).2⟩
  have hlt : rk m < rk u := hmax.lt_of_mem_properChain hm_prop
  have hle : rk u ≤ rk m :=
    rk_le_rankMaxVertex T r rk C hC (right_mem_chainVertices hmax.isAncestor)
  exact not_lt_of_ge hle hlt

/-- When `u ∈ T_v` is not `rk`-maximal in `T_v`, `rankMaxVertex` on `T[v, u]` equals
`next_v(u)`. -/
theorem rankMaxVertex_chainVertices_of_not_isRankMaximal (hT : T.IsTree) {r v u : V}
    [LinearOrder R] (rk : V → R) (hvu : hT.IsAncestor r v u)
    (hnot : ¬IsRankMaximal hT r rk v u) :
    rankMaxVertex T r rk (chainVertices hT r v u) (chainVertices_nonempty hvu) =
      nextRankMax hT r rk v u := by
  set C := chainVertices hT r v u
  have hC := chainVertices_nonempty hvu
  set m := rankMaxVertex T r rk C hC
  have hm_mem : m ∈ C := rankMaxVertex_mem T r rk C hC
  have hm_sup : rk m = C.sup' hC rk := rk_rankMaxVertex_eq_sup' T r rk C hC
  have hne : u ≠ v := by
    rintro rfl
    exact hnot (isRankMaximal_self hT r rk u)
  set x := nextRankMax hT r rk v u
  have hx_prop : x ∈ properChainVertices hT r v u := nextRankMax_mem_properChain rk hvu hne
  have hx_mem : x ∈ C := properChainVertices_subset_chainVertices hx_prop
  have hx_max : IsRankMaximal hT r rk v x := nextRankMax_isRankMaximal rk hvu hne
  have hsup_eq : C.sup' hC rk = rk x := by
    refine le_antisymm (Finset.sup'_le hC rk fun p hp ↦ ?_) (Finset.le_sup' rk hx_mem)
    by_cases hpu : p = u
    · exact hpu ▸ rk_le_rk_nextRankMax_of_not_isRankMaximal rk hvu hnot
    · exact rk_le_rk_nextRankMax_of_mem_properChain rk hvu hne
        (mem_properChainVertices.mpr ⟨hpu, (mem_chainVertices.mp hp).1,
          (mem_chainVertices.mp hp).2⟩)
  have hlen_mx : T.vertexLength r m ≤ T.vertexLength r x :=
    vertexLength_rankMaxVertex_le T r rk C hC hx_mem hsup_eq.symm
  rcases isAncestor_total_of_isAncestor hT (mem_chainVertices.mp hm_mem).2
      (mem_chainVertices.mp hx_mem).2 with hmx | hxm
  · by_contra hne_mx
    have hm_prop_x : m ∈ properChainVertices hT r v x :=
      mem_properChainVertices.mpr ⟨hne_mx, (mem_chainVertices.mp hm_mem).1, hmx⟩
    have hlt : rk m < rk x := hx_max.2 m hm_prop_x
    rw [hm_sup, hsup_eq] at hlt
    exact lt_irrefl _ hlt
  · by_contra hne_mx
    have hlt := hT.vertexLength_lt_of_isAncestor_ne hxm (Ne.symm hne_mx)
    omega

end WindowAndMaximal

end Papers.arxiv_2503_11526
