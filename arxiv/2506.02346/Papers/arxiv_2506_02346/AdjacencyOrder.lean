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

public import CslibFrontier.Algorithms.Lean.DFS.Basic
public import Papers.arxiv_2506_02346.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Mathlib.Order.Prod.Lex.Basic

/-!
# Adjacency Order and Depth-First Leaf Traversal

This module formalizes Section 4 (`sec:AdjacencyOrder`, lines 278–336) of Alejandro-Soto,
Trejo-Sanchez, and Segura (*A Practical Linear Time Algorithm for Optimal Tree Decomposition of
Halin Graphs*, `arXiv:2506.02346`), including:

- **Lowest common ancestor at the root** (`IsLCARoot`) and existence of adjacent leaves `v, w` in
  `C` with `LCA_r(v, w) = r` for any root `r` of degree at least `3`.
- **Contiguous subtree leaf intervals**: for every vertex `y`, the `x`-values of leaves in `T_y`
  form an exact contiguous interval `[xMin y, xMax y] ⊆ [0, |V_C| - 1]`, and sorting the children
  of any internal vertex `z` by increasing `xMin` partitions `[xMin z, xMax z]` into consecutive
  intervals with `xMax c_i + 1 = xMin c_{i+1}`.
- **Definitions 1–4** (`defi:adjnotation`, `defi:leafnotation`, `defi:leaveslabel`,
  `defi:leafNxtPrv`): `childAt` (`c_{v,i}`), `lastChild` (`c_{v,∞}`), `subtreeLeafAt` (`l_{v,i}`),
  `firstLeaf` (`l_{v,1}`), `lastLeaf` (`l_{v,∞}`), `leafX` (`x_u`), `nextLeaf` (`u⁺`), and
  `prevLeaf` (`u⁻`).
- **Proposition 1** (`TEO:ORDEN`, `main.tex:284-302`): rearranging adjacency lists of `S_k` so that
  depth-first search (`Cslib.Algorithms.Lean.DFS.visit`) starting from `r` visits all leaves in the
  exact traversal order of `C`.

## Main definitions

- `Papers.arxiv_2506_02346.IsLCARoot`
- `Papers.arxiv_2506_02346.AdjacencyOrder`
- `Papers.arxiv_2506_02346.AdjacencyOrder.leafX`,
  `Papers.arxiv_2506_02346.AdjacencyOrder.xMin`,
  `Papers.arxiv_2506_02346.AdjacencyOrder.xMax`,
  `Papers.arxiv_2506_02346.AdjacencyOrder.sortedChildren`,
  `Papers.arxiv_2506_02346.AdjacencyOrder.childAt`,
  `Papers.arxiv_2506_02346.AdjacencyOrder.lastChild`,
  `Papers.arxiv_2506_02346.AdjacencyOrder.firstLeaf`,
  `Papers.arxiv_2506_02346.AdjacencyOrder.lastLeaf`,
  `Papers.arxiv_2506_02346.AdjacencyOrder.nextLeaf`,
  `Papers.arxiv_2506_02346.AdjacencyOrder.prevLeaf`,
  `Papers.arxiv_2506_02346.AdjacencyOrder.rearrangedAdj`.

## Main results

- `Papers.arxiv_2506_02346.HalinGraph.exists_split_leaf_pair`
- `Papers.arxiv_2506_02346.AdjacencyOrder.mem_subtreeLeaves_iff_xMin_le_le_xMax`
- `Papers.arxiv_2506_02346.AdjacencyOrder.child_interval_partition`
- `Papers.arxiv_2506_02346.proposition_adjacency_order` (Proposition 1, `TEO:ORDEN`).
-/

public section

namespace Papers.arxiv_2506_02346

open SimpleGraph

/-! ### Split Leaf Pairs and Rooted Traversals -/

section SplitPair

variable {V : Type*} [Finite V]

/-- Two vertices `u, w` have lowest common ancestor equal to the root `r` in `H.skeleton` if `r`
is their only common ancestor. -/
def IsLCARoot (H : HalinGraph V) (r u w : V) : Prop :=
  ∀ z : V, H.isTree.IsAncestor r z u → H.isTree.IsAncestor r z w → z = r

/-- Eliminator for `IsLCARoot`: any common ancestor of `u` and `w` equals `r`. -/
theorem IsLCARoot.eq_root {H : HalinGraph V} {r u w z : V} (h : IsLCARoot H r u w)
    (hu : H.isTree.IsAncestor r z u) (hw : H.isTree.IsAncestor r z w) : z = r :=
  h z hu hw

/-- If `u` lies in the subtree of child `c` of `r` and `w` does not, then `LCA_r(u, w) = r`. -/
theorem isLCARoot_of_mem_sector_notMem_sector {H : HalinGraph V} {r c u w : V}
    (hc : H.isTree.IsChild r r c) (hu : u ∈ H.isTree.sector r c)
    (hw : w ∉ H.isTree.sector r c) : IsLCARoot H r u w := by
  intro z hzu hzw
  by_contra hzr
  have hmem : z ∈ H.isTree.sector r r ∧ z ≠ r := ⟨H.isTree.isAncestor_root r z, hzr⟩
  obtain ⟨c', ⟨hrc', hc'z⟩, -⟩ := (H.isTree.mem_sector_ne_iff_existsUnique_child).mp hmem
  have hu' : u ∈ H.isTree.sector r c' := H.isTree.isAncestor_trans hc'z hzu
  have hcc' : c' = c := by
    by_contra hne
    exact Set.disjoint_left.mp (H.isTree.disjoint_sector_of_isChild_ne hrc' hc hne) hu' hu
  subst hcc'
  exact hw (H.isTree.isAncestor_trans hc'z hzw)

/-- In a Halin graph rooted at an internal vertex `r` (of degree `≥ 3`), there exist leaves `v, w`
adjacent in the leaf cycle `C` whose lowest common ancestor is `r` (`main.tex:290-291`). -/
theorem HalinGraph.exists_split_leaf_pair (H : HalinGraph V) {r : V}
    (hr : IsInternal H.skeleton r) :
    ∃ v w : V, IsLeaf H.skeleton v ∧ IsLeaf H.skeleton w ∧
      H.leafCycle.Adj v w ∧ IsLCARoot H r v w := by
  classical
  have := Fintype.ofFinite V
  have := H.nontrivial
  have hdeg3 : 3 ≤ H.skeleton.degree r := H.three_le_degree_of_isInternal hr
  have hcard : 3 ≤ (H.isTree.childrenFinset r r).card := by
    rw [← childCount_eq_card_childrenFinset, ← degree_root_eq_childCount]
    exact hdeg3
  have h1lt : 1 < (H.isTree.childrenFinset r r).card := by omega
  obtain ⟨c₀, hc₀, c₁, hc₁, hcne⟩ := Finset.one_lt_card.mp h1lt
  have hrc₀ : H.isTree.IsChild r r c₀ := (H.isTree.mem_childrenFinset_iff).mp hc₀
  have hrc₁ : H.isTree.IsChild r r c₁ := (H.isTree.mem_childrenFinset_iff).mp hc₁
  set d_in := H.enterDart r hrc₀.ne_root
  set L := H.leafWalkFrom d_in
  obtain ⟨a, b, hab, hble, hslice⟩ := H.leafWalkFrom_enterDart_contiguous r hrc₀.ne_root
  have hble' : b ≤ L.length := hble
  have hslice' : ∀ (i : ℕ) (hi : i < L.length), L[i]'hi ∈ H.isTree.sector r c₀ ↔ a ≤ i ∧ i < b :=
    hslice
  obtain ⟨l₁, hl₁⟩ := subtreeLeaves_nonempty H.isTree r c₁
  have ⟨hl₁_sec, hl₁_leaf⟩ := (mem_subtreeLeaves_iff H.isTree).mp hl₁
  have hl₁_out : l₁ ∉ H.isTree.sector r c₀ :=
    Set.disjoint_left.mp (H.isTree.disjoint_sector_of_isChild_ne hrc₁ hrc₀ hcne.symm) hl₁_sec
  obtain ⟨k, hk, hl₁_eq⟩ := List.getElem_of_mem ((H.mem_leafWalkFrom_iff d_in).mpr hl₁_leaf)
  have hk' : k < L.length := hk
  have hk_out : ¬ (a ≤ k ∧ k < b) := fun h ↦ hl₁_out (hl₁_eq ▸ (hslice' k hk').mpr h)
  have hb1_lt : b - 1 < L.length := by omega
  have hbmod_lt : b % L.length < L.length := Nat.mod_lt b (by omega)
  have hb_succ : (b - 1 + 1) % L.length = b % L.length := by
    have : b - 1 + 1 = b := by omega
    rw [this]
  have hv_in : L[b - 1]'hb1_lt ∈ H.isTree.sector r c₀ :=
    (hslice' (b - 1) hb1_lt).mpr ⟨by omega, by omega⟩
  have hw_out : L[b % L.length]'hbmod_lt ∉ H.isTree.sector r c₀ := by
    intro hin
    have hmem := (hslice' (b % L.length) hbmod_lt).mp hin
    rcases lt_or_eq_of_le hble' with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hmem; omega
    · rw [heq, Nat.mod_self] at hmem
      omega
  refine ⟨L[b - 1]'hb1_lt, L[b % L.length]'hbmod_lt,
    (H.mem_leafWalkFrom_iff d_in).mp (List.getElem_mem hb1_lt),
    (H.mem_leafWalkFrom_iff d_in).mp (List.getElem_mem hbmod_lt), ?_,
    isLCARoot_of_mem_sector_notMem_sector hrc₀ hv_in hw_out⟩
  rw [H.leafCycle_adj_iff d_in, cyclicAdj_iff]
  refine ⟨b - 1, hb1_lt, Or.inl ⟨rfl, ?_⟩⟩
  change L[(b - 1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[b % L.length]'hbmod_lt
  simp only [hb_succ]

/-- `CyclicAdj` is preserved by list reversal. -/
theorem cyclicAdj_reverse_iff {α : Type*} {L : List α} {u v : α} :
    CyclicAdj L.reverse u v ↔ CyclicAdj L u v := by
  have himp : ∀ {M : List α}, CyclicAdj M u v → CyclicAdj M.reverse u v := by
    intro M h
    rw [cyclicAdj_iff] at h ⊢
    rcases h with ⟨i, hi, hpair⟩
    set n := M.length
    have hpos : 0 < n := Nat.zero_lt_of_lt hi
    set j := (i + 1) % n
    have hj : j < n := Nat.mod_lt _ hpos
    set i' := n - 1 - j
    have hi' : i' < M.reverse.length := by rw [List.length_reverse]; omega
    have hj' : (i' + 1) % M.reverse.length < M.reverse.length :=
      Nat.mod_lt _ (by rw [List.length_reverse]; exact hpos)
    have hrev1 : M.reverse[i']'hi' = M[j]'hj := by
      rw [List.getElem_reverse]
      congr 1; omega
    have hnext : (i' + 1) % n = n - 1 - i := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hlt | hlast
      · have hj_eq : j = i + 1 := Nat.mod_eq_of_lt hlt
        have : i' + 1 = n - 1 - i := by simp only [i', hj_eq]; omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      · have hj_eq : j = 0 := by
          have : i + 1 = n := hlast
          simp only [j, this, Nat.mod_self]
        have : i' + 1 = n := by simp only [i', hj_eq]; omega
        rw [this, Nat.mod_self]
        omega
    have hrev2 : M.reverse[(i' + 1) % M.reverse.length]'hj' = M[i]'hi := by
      rw [List.getElem_reverse]
      congr 1
      simp only [List.length_reverse]
      rw [hnext]
      omega
    refine ⟨i', hi', ?_⟩
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨hrev1.trans h2, hrev2.trans h1⟩
    · exact Or.inl ⟨hrev1.trans h2, hrev2.trans h1⟩
  exact ⟨fun h ↦ by simpa using himp h, himp⟩

/-- Given adjacent leaves `v, w` in `C`, there exists a cyclic traversal `L` of `C` starting at
`v` (`L[0] = v`) and ending at `w` (`L[L.length - 1] = w`). -/
theorem HalinGraph.exists_leafTraversal_endpoints (H : HalinGraph V) {v w : V}
    (hadj : H.leafCycle.Adj v w) :
    ∃ L : List V, L.Nodup ∧ (∀ u, u ∈ L ↔ IsLeaf H.skeleton u) ∧
      (∀ u₁ u₂, H.leafCycle.Adj u₁ u₂ ↔ CyclicAdj L u₁ u₂) ∧
      ∃ (hpos : 0 < L.length), L[0]'hpos = v ∧ L[L.length - 1]'(by omega) = w := by
  obtain ⟨d₀⟩ := H.nonempty_dart
  set L₀ := H.leafWalkFrom d₀
  have hnd₀ : L₀.Nodup := H.nodup_leafWalkFrom d₀
  have hlen3 : 3 ≤ L₀.length := by rw [H.length_leafWalkFrom]; exact H.three_le_ncard_leafSet
  obtain ⟨i, hi, hpair⟩ := cyclicAdj_iff.mp ((H.leafCycle_adj_iff d₀).mp hadj)
  set n := L₀.length
  rcases hpair with ⟨hiv, hjw⟩ | ⟨hiw, hjv⟩
  · set L₁ := L₀.reverse
    set k := n - 1 - i
    set L := L₁.rotate k
    have hLlen : L.length = n := by simp [L, L₁, n]
    have hpos : 0 < L.length := by omega
    refine ⟨L, List.nodup_rotate.mpr (List.nodup_reverse.mpr hnd₀), fun u ↦ ?_, fun u₁ u₂ ↦ ?_,
      hpos, ?_, ?_⟩
    · simp only [L, L₁, List.mem_rotate, List.mem_reverse]
      exact H.mem_leafWalkFrom_iff d₀
    · rw [H.leafCycle_adj_iff d₀, cyclicAdj_rotate_iff, cyclicAdj_reverse_iff]
    · simp only [L, List.getElem_rotate, Nat.zero_add, L₁, List.length_reverse]
      rw [List.getElem_reverse]
      have hidx : n - 1 - k % n = i := by
        rw [Nat.mod_eq_of_lt (by omega : k < n)]
        simp only [k]; omega
      calc L₀[n - 1 - k % n]'(by omega) = L₀[i]'hi := by congr 1
        _ = v := hiv
    · simp only [L, List.getElem_rotate, List.length_rotate, L₁, List.length_reverse]
      rw [List.getElem_reverse]
      have hidx : n - 1 - (n - 1 + k) % n = (i + 1) % n := by
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hlt | hlast
        · have h1 : n - 1 + k = n + (n - 2 - i) := by simp only [k]; omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : n - 2 - i < n),
            Nat.mod_eq_of_lt hlt]
          omega
        · have hi' : i + 1 = n := hlast
          have hk0 : k = 0 := by simp only [k]; omega
          rw [hk0, Nat.add_zero, Nat.mod_eq_of_lt (by omega : n - 1 < n), hi', Nat.mod_self]
          omega
      calc L₀[n - 1 - (n - 1 + k) % n]'(by omega) = L₀[(i + 1) % n]'(Nat.mod_lt _ (by omega)) := by
            congr 1
        _ = w := hjw
  · set k := (i + 1) % n
    set L := L₀.rotate k
    have hLlen : L.length = n := by simp [L, n]
    have hpos : 0 < L.length := by omega
    refine ⟨L, List.nodup_rotate.mpr hnd₀, fun u ↦ ?_, fun u₁ u₂ ↦ ?_, hpos, ?_, ?_⟩
    · simp only [L, List.mem_rotate]
      exact H.mem_leafWalkFrom_iff d₀
    · rw [H.leafCycle_adj_iff d₀, cyclicAdj_rotate_iff]
    · simp only [L, List.getElem_rotate, Nat.zero_add]
      have hkmod : k % n = (i + 1) % n := Nat.mod_mod _ _
      calc L₀[k % n]'(Nat.mod_lt _ (by omega)) = L₀[(i + 1) % n]'(Nat.mod_lt _ (by omega)) := by
            congr 1
        _ = v := hjv
    · simp only [L, List.getElem_rotate, List.length_rotate]
      have hidx : (n - 1 + k) % n = i := by
        have h1 : (n - 1 + k) % n = (n - 1 + (i + 1)) % n := by
          simp only [k]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1]
        have h2 : n - 1 + (i + 1) = i + n := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      calc L₀[(n - 1 + k) % n]'(Nat.mod_lt _ (by omega)) = L₀[i]'hi := by congr 1
        _ = w := hiw

end SplitPair

/-! ### Adjacency Order Structure and Contiguous Subtree Intervals -/

/-- A rooted Halin graph equipped with a cyclic leaf traversal `leafOrder` starting at `v` and
ending at `w` where `LCA_r(v, w) = r` (Proposition 1 / Section 4 standing setup,
`main.tex:284-336`). -/
structure AdjacencyOrder {V : Type*} [Fintype V] [DecidableEq V] (H : HalinGraph V) where
  /-- The chosen internal root `r` of the skeleton `S_k`. -/
  root : V
  /-- `r` is an internal vertex (hence has skeleton degree at least `3`). -/
  root_internal : IsInternal H.skeleton root
  /-- The traversal of the leaf cycle `C` from `v` (`x = 0`) to `w` (`x = |V_C| - 1`). -/
  leafOrder : List V
  /-- Every leaf appears at most once in `leafOrder`. -/
  leafOrder_nodup : leafOrder.Nodup
  /-- `leafOrder` contains precisely the leaves of `S_k`. -/
  mem_leafOrder_iff : ∀ u : V, u ∈ leafOrder ↔ IsLeaf H.skeleton u
  /-- `leafOrder` realizes the cyclic adjacency of `C`. -/
  leafCycle_adj_iff : ∀ u₁ u₂ : V, H.leafCycle.Adj u₁ u₂ ↔ CyclicAdj leafOrder u₁ u₂
  /-- `leafOrder` is nonempty (in fact has length `≥ 3`). -/
  leafOrder_pos : 0 < leafOrder.length
  /-- The first and last leaves of `leafOrder` have lowest common ancestor `root`. -/
  endpoints_lca_root :
    IsLCARoot H root (leafOrder[0]'leafOrder_pos)
      (leafOrder[leafOrder.length - 1]'(by omega))

/-- Every Halin graph rooted at any internal vertex `r` admits an `AdjacencyOrder`. -/
noncomputable def AdjacencyOrder.ofRoot {V : Type*} [Fintype V] [DecidableEq V]
    (H : HalinGraph V) (r : V) (hr : IsInternal H.skeleton r) : AdjacencyOrder H := by
  have hex := H.exists_split_leaf_pair hr
  let v := Classical.choose hex
  let hw := Classical.choose_spec hex
  let w := Classical.choose hw
  have hspec := Classical.choose_spec hw
  have htrav := H.exists_leafTraversal_endpoints hspec.2.2.1
  let L := Classical.choose htrav
  have hL := Classical.choose_spec htrav
  exact
    { root := r
      root_internal := hr
      leafOrder := L
      leafOrder_nodup := hL.1
      mem_leafOrder_iff := hL.2.1
      leafCycle_adj_iff := hL.2.2.1
      leafOrder_pos := hL.2.2.2.choose
      endpoints_lca_root := by
        have hend := hL.2.2.2.choose_spec
        rw [hend.1, hend.2]
        exact hspec.2.2.2 }

namespace AdjacencyOrder

variable {V : Type*} [Fintype V] [DecidableEq V] {H : HalinGraph V} (O : AdjacencyOrder H)

theorem length_leafOrder_eq : O.leafOrder.length = H.leafFinset.card := by
  have hfin : O.leafOrder.toFinset = H.leafFinset := by
    ext u
    rw [List.mem_toFinset, O.mem_leafOrder_iff, H.mem_leafFinset_iff]
  rw [← List.toFinset_card_of_nodup O.leafOrder_nodup, hfin]

theorem three_le_length_leafOrder : 3 ≤ O.leafOrder.length := by
  rw [O.length_leafOrder_eq]
  exact H.three_le_card_leafFinset

theorem three_le_childCount_root : 3 ≤ childCount H.isTree O.root O.root := by
  classical
  rw [← degree_root_eq_childCount H.isTree]
  exact H.three_le_degree_of_isInternal O.root_internal

theorem two_le_childCount_of_internal {v : V} (hv : IsInternal H.skeleton v) :
    2 ≤ childCount H.isTree O.root v := by
  classical
  have h3 := H.three_le_degree_of_isInternal hv
  by_cases hvr : v = O.root
  · subst hvr
    rw [degree_root_eq_childCount H.isTree] at h3
    omega
  · rw [degree_eq_childCount_add_one H.isTree hvr] at h3
    omega

/-! ### Definition 3 (`defi:leaveslabel`): `x`-Values of Leaves and Internal Vertices -/

/-- The `x`-value `x_u` of a leaf `u` (**Definition 3**, `defi:leaveslabel`, `main.tex:325-328`):
its 0-based position in the traversal `leafOrder`. -/
def leafX (u : V) : ℕ :=
  O.leafOrder.idxOf u

theorem leafX_lt {u : V} (hu : IsLeaf H.skeleton u) : O.leafX u < O.leafOrder.length :=
  List.idxOf_lt_length_of_mem ((O.mem_leafOrder_iff u).mpr hu)

theorem getElem_leafX {u : V} (hu : IsLeaf H.skeleton u) :
    O.leafOrder[O.leafX u]'(O.leafX_lt hu) = u :=
  List.getElem_idxOf (O.leafX_lt hu)

theorem leafX_getElem {i : ℕ} (hi : i < O.leafOrder.length) :
    O.leafX (O.leafOrder[i]'hi) = i :=
  O.leafOrder_nodup.idxOf_getElem i hi

theorem leafX_inj {u₁ u₂ : V} (hu₁ : IsLeaf H.skeleton u₁) (hu₂ : IsLeaf H.skeleton u₂)
    (heq : O.leafX u₁ = O.leafX u₂) : u₁ = u₂ := by
  have h1 := O.getElem_leafX hu₁
  have h2 := O.getElem_leafX hu₂
  rw [← h1, ← h2]
  congr 1

theorem leafX_injOn : Set.InjOn O.leafX H.leafSet := fun _ hu₁ _ hu₂ heq ↦
  O.leafX_inj (H.mem_leafSet_iff.mp hu₁) (H.mem_leafSet_iff.mp hu₂) heq

theorem subtreeLeaves_nonempty (y : V) : (subtreeLeaves H.isTree O.root y).Nonempty := by
  have := H.nontrivial
  exact Papers.arxiv_2506_02346.subtreeLeaves_nonempty H.isTree O.root y

/-- The `x`-value `x_y` of any vertex `y` (`main.tex:294`): minimum `x_u` over all leaves `u` in
the subtree `T_y`. -/
noncomputable def xMin (y : V) : ℕ :=
  (subtreeLeaves H.isTree O.root y).inf' (O.subtreeLeaves_nonempty y) O.leafX

/-- The maximum `x_u` over all leaves `u` in the subtree `T_y`. -/
noncomputable def xMax (y : V) : ℕ :=
  (subtreeLeaves H.isTree O.root y).sup' (O.subtreeLeaves_nonempty y) O.leafX

theorem xMin_le_leafX {y u : V} (hu : u ∈ subtreeLeaves H.isTree O.root y) :
    O.xMin y ≤ O.leafX u :=
  Finset.inf'_le O.leafX hu

theorem leafX_le_xMax {y u : V} (hu : u ∈ subtreeLeaves H.isTree O.root y) :
    O.leafX u ≤ O.xMax y :=
  Finset.le_sup' O.leafX hu

theorem xMin_le_xMax (y : V) : O.xMin y ≤ O.xMax y := by
  obtain ⟨u, hu⟩ := O.subtreeLeaves_nonempty y
  exact (O.xMin_le_leafX hu).trans (O.leafX_le_xMax hu)

theorem xMax_lt_length (y : V) : O.xMax y < O.leafOrder.length := by
  rw [xMax, Finset.sup'_lt_iff]
  intro u hu
  exact O.leafX_lt ((mem_subtreeLeaves_iff H.isTree).mp hu).2

theorem xMin_lt_length (y : V) : O.xMin y < O.leafOrder.length :=
  lt_of_le_of_lt (O.xMin_le_xMax y) (O.xMax_lt_length y)

theorem exists_leaf_xMin (y : V) :
    ∃ u ∈ subtreeLeaves H.isTree O.root y, O.leafX u = O.xMin y := by
  obtain ⟨u, hu, hmin⟩ := (subtreeLeaves H.isTree O.root y).exists_min_image O.leafX
    (O.subtreeLeaves_nonempty y)
  refine ⟨u, hu, le_antisymm ?_ (O.xMin_le_leafX hu)⟩
  rw [xMin, Finset.le_inf'_iff]
  exact hmin

theorem exists_leaf_xMax (y : V) :
    ∃ u ∈ subtreeLeaves H.isTree O.root y, O.leafX u = O.xMax y := by
  obtain ⟨u, hu, hmax⟩ := (subtreeLeaves H.isTree O.root y).exists_max_image O.leafX
    (O.subtreeLeaves_nonempty y)
  refine ⟨u, hu, le_antisymm (O.leafX_le_xMax hu) ?_⟩
  rw [xMax, Finset.sup'_le_iff]
  exact hmax

theorem xMin_eq_leafX_of_isLeaf {u : V} (hu : IsLeaf H.skeleton u) : O.xMin u = O.leafX u := by
  have hne : u ≠ O.root := fun h ↦ isInternal_iff.mp O.root_internal (h ▸ hu)
  have hsub : subtreeLeaves H.isTree O.root u = {u} := by
    ext w
    rw [mem_subtreeLeaves_iff, Finset.mem_singleton]
    constructor
    · intro ⟨hanc, _⟩
      have hw : w ∈ subtreeFinset H.isTree O.root u := (mem_subtreeFinset_iff H.isTree).mpr hanc
      rw [subtreeFinset_eq_singleton_of_isLeaf H.isTree hne hu, Finset.mem_singleton] at hw
      exact hw
    · intro hw
      rw [hw]
      exact ⟨H.isTree.isAncestor_refl O.root u, hu⟩
  simp [xMin, hsub]

theorem xMax_eq_leafX_of_isLeaf {u : V} (hu : IsLeaf H.skeleton u) : O.xMax u = O.leafX u := by
  have hne : u ≠ O.root := fun h ↦ isInternal_iff.mp O.root_internal (h ▸ hu)
  have hsub : subtreeLeaves H.isTree O.root u = {u} := by
    ext w
    rw [mem_subtreeLeaves_iff, Finset.mem_singleton]
    constructor
    · intro ⟨hanc, _⟩
      have hw : w ∈ subtreeFinset H.isTree O.root u := (mem_subtreeFinset_iff H.isTree).mpr hanc
      rw [subtreeFinset_eq_singleton_of_isLeaf H.isTree hne hu, Finset.mem_singleton] at hw
      exact hw
    · intro hw
      rw [hw]
      exact ⟨H.isTree.isAncestor_refl O.root u, hu⟩
  simp [xMax, hsub]

theorem xMin_root : O.xMin O.root = 0 := by
  have hv_mem : O.leafOrder[0]'O.leafOrder_pos ∈ subtreeLeaves H.isTree O.root O.root :=
    (mem_subtreeLeaves_iff H.isTree).mpr
      ⟨H.isTree.isAncestor_root O.root _, (O.mem_leafOrder_iff _).mp (List.getElem_mem _)⟩
  have hle : O.xMin O.root ≤ 0 := by
    simpa [O.leafX_getElem O.leafOrder_pos] using O.xMin_le_leafX hv_mem
  omega

theorem xMax_root : O.xMax O.root = O.leafOrder.length - 1 := by
  have hlast : O.leafOrder.length - 1 < O.leafOrder.length := by
    have := O.leafOrder_pos; omega
  have hw_mem : O.leafOrder[O.leafOrder.length - 1]'hlast ∈
      subtreeLeaves H.isTree O.root O.root :=
    (mem_subtreeLeaves_iff H.isTree).mpr
      ⟨H.isTree.isAncestor_root O.root _, (O.mem_leafOrder_iff _).mp (List.getElem_mem _)⟩
  have hge : O.leafOrder.length - 1 ≤ O.xMax O.root := by
    simpa [O.leafX_getElem hlast] using O.leafX_le_xMax hw_mem
  have hlt := O.xMax_lt_length O.root
  omega

/-- Discrete intermediate value theorem along a walk in a graph with a `ℕ`-labeling changing by at
most `1` per edge. -/
private theorem exists_mem_support_of_step_le_one {W : Type*} {G : SimpleGraph W}
    (f : W → ℕ) (hstep : ∀ {a b : W}, G.Adj a b → f a ≤ f b + 1 ∧ f b ≤ f a + 1)
    {x y : W} (p : G.Walk x y) {t : ℕ} (h1 : f x ≤ t) (h2 : t ≤ f y) :
    ∃ z ∈ p.support, f z = t := by
  induction p with
  | nil =>
    exact ⟨_, Walk.start_mem_support _, by omega⟩
  | @cons a b c hab rest ih =>
    have hst := hstep hab
    by_cases hbt : f b ≤ t
    · obtain ⟨z, hz, hfz⟩ := ih hbt h2
      exact ⟨z, List.mem_cons_of_mem a hz, hfz⟩
    · exact ⟨a, List.mem_cons_self, by omega⟩

/-- **Contiguous Subtree Leaf Interval Theorem** (`main.tex:299-300`): for every vertex `y`, the
leaves in the subtree `T_y` are precisely the leaves whose `x`-values lie in `[xMin y, xMax y]`. -/
theorem mem_subtreeLeaves_iff_xMin_le_le_xMax (y : V) {u : V} (hu : IsLeaf H.skeleton u) :
    u ∈ subtreeLeaves H.isTree O.root y ↔ O.xMin y ≤ O.leafX u ∧ O.leafX u ≤ O.xMax y := by
  constructor
  · intro hmem
    exact ⟨O.xMin_le_leafX hmem, O.leafX_le_xMax hmem⟩
  · rintro ⟨hlo, hhi⟩
    by_cases hyr : y = O.root
    · subst hyr
      exact (mem_subtreeLeaves_iff H.isTree).mpr ⟨H.isTree.isAncestor_root O.root u, hu⟩
    · set S : Set V := {z : V | IsLeaf H.skeleton z ∧ H.isTree.IsAncestor O.root y z}
      have hconn := H.subtreeLeaves_connected_in_leafCycle O.root y
      obtain ⟨lmin, hlmin, hlmin_x⟩ := O.exists_leaf_xMin y
      obtain ⟨lmax, hlmax, hlmax_x⟩ := O.exists_leaf_xMax y
      have hlminS : lmin ∈ S := by
        have := (mem_subtreeLeaves_iff H.isTree).mp hlmin
        exact ⟨this.2, this.1⟩
      have hlmaxS : lmax ∈ S := by
        have := (mem_subtreeLeaves_iff H.isTree).mp hlmax
        exact ⟨this.2, this.1⟩
      obtain ⟨p⟩ := hconn.preconnected ⟨lmin, hlminS⟩ ⟨lmax, hlmaxS⟩
      have hlast_lt : O.leafOrder.length - 1 < O.leafOrder.length := by
        have := O.leafOrder_pos; omega
      have hnot_both : ¬ (O.leafOrder[0]'O.leafOrder_pos ∈ S ∧
          O.leafOrder[O.leafOrder.length - 1]'hlast_lt ∈ S) := by
        rintro ⟨hvS, hwS⟩
        exact hyr (O.endpoints_lca_root y hvS.2 hwS.2)
      have hstep : ∀ {a b : S}, (H.leafCycle.induce S).Adj a b →
          O.leafX a.1 ≤ O.leafX b.1 + 1 ∧ O.leafX b.1 ≤ O.leafX a.1 + 1 := by
        intro a b hab
        have hcyc := cyclicAdj_iff.mp ((O.leafCycle_adj_iff a.1 b.1).mp hab)
        rcases hcyc with ⟨i, hi, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
        · have hxa : O.leafX a.1 = i := by rw [← ha, O.leafX_getElem hi]
          have hxb : O.leafX b.1 = (i + 1) % O.leafOrder.length := by
            rw [← hb, O.leafX_getElem]
          rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hlt | hlast
          · rw [Nat.mod_eq_of_lt hlt] at hxb; omega
          · exfalso
            have hi' : i = O.leafOrder.length - 1 := by omega
            have hj0 : (i + 1) % O.leafOrder.length = 0 := by
              have : i + 1 = O.leafOrder.length := hlast
              rw [this, Nat.mod_self]
            have ha_end : a.1 = O.leafOrder[O.leafOrder.length - 1]'hlast_lt := by
              simpa [hi'] using ha.symm
            have hb_start : b.1 = O.leafOrder[0]'O.leafOrder_pos := by
              simpa [hj0] using hb.symm
            exact hnot_both ⟨hb_start ▸ b.2, ha_end ▸ a.2⟩
        · have hxb : O.leafX b.1 = i := by rw [← hb, O.leafX_getElem hi]
          have hxa : O.leafX a.1 = (i + 1) % O.leafOrder.length := by
            rw [← ha, O.leafX_getElem]
          rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hlt | hlast
          · rw [Nat.mod_eq_of_lt hlt] at hxa; omega
          · exfalso
            have hi' : i = O.leafOrder.length - 1 := by omega
            have hj0 : (i + 1) % O.leafOrder.length = 0 := by
              have : i + 1 = O.leafOrder.length := hlast
              rw [this, Nat.mod_self]
            have hb_end : b.1 = O.leafOrder[O.leafOrder.length - 1]'hlast_lt := by
              simpa [hi'] using hb.symm
            have ha_start : a.1 = O.leafOrder[0]'O.leafOrder_pos := by
              simpa [hj0] using ha.symm
            exact hnot_both ⟨ha_start ▸ a.2, hb_end ▸ b.2⟩
      obtain ⟨z, _, hfz⟩ := exists_mem_support_of_step_le_one (fun s : S ↦ O.leafX s.1) hstep p
        (by simpa [hlmin_x] using hlo) (by simpa [hlmax_x] using hhi)
      have hzu : z.1 = u := O.leafX_inj z.2.1 hu hfz
      rw [← hzu]
      exact (mem_subtreeLeaves_iff H.isTree).mpr ⟨z.2.2, z.2.1⟩

/-- Every leaf in `[xMin y, xMax y]` belongs to `subtreeLeaves H.isTree O.root y`. -/
theorem getElem_mem_subtreeLeaves_of_interval (y : V) {i : ℕ} (hi : i < O.leafOrder.length)
    (hlo : O.xMin y ≤ i) (hhi : i ≤ O.xMax y) :
    O.leafOrder[i]'hi ∈ subtreeLeaves H.isTree O.root y := by
  have hleaf : IsLeaf H.skeleton (O.leafOrder[i]'hi) :=
    (O.mem_leafOrder_iff _).mp (List.getElem_mem hi)
  rw [O.mem_subtreeLeaves_iff_xMin_le_le_xMax y hleaf, O.leafX_getElem hi]
  exact ⟨hlo, hhi⟩

/-- The `x`-values of distinct children of `z` are distinct. -/
theorem xMin_ne_of_isChild_ne {z c₁ c₂ : V} (h₁ : H.isTree.IsChild O.root z c₁)
    (h₂ : H.isTree.IsChild O.root z c₂) (hne : c₁ ≠ c₂) : O.xMin c₁ ≠ O.xMin c₂ := by
  intro heq
  obtain ⟨u₁, hu₁, hx₁⟩ := O.exists_leaf_xMin c₁
  obtain ⟨u₂, hu₂, hx₂⟩ := O.exists_leaf_xMin c₂
  have h1 := (mem_subtreeLeaves_iff H.isTree).mp hu₁
  have h2 := (mem_subtreeLeaves_iff H.isTree).mp hu₂
  have hu_eq : u₁ = u₂ := O.leafX_inj h1.2 h2.2 (hx₁.trans (heq.trans hx₂.symm))
  exact Set.disjoint_left.mp (H.isTree.disjoint_sector_of_isChild_ne h₁ h₂ hne) h1.1
    (hu_eq ▸ h2.1)

/-- If `c₁, c₂` are distinct children of `z` with `xMin c₁ < xMin c₂`, then `xMax c₁ < xMin c₂`. -/
theorem xMax_lt_xMin_of_isChild_lt {z c₁ c₂ : V} (h₁ : H.isTree.IsChild O.root z c₁)
    (h₂ : H.isTree.IsChild O.root z c₂) (hlt : O.xMin c₁ < O.xMin c₂) :
    O.xMax c₁ < O.xMin c₂ := by
  by_contra hge
  have hne : c₁ ≠ c₂ := fun h ↦ by subst h; exact lt_irrefl _ hlt
  have hle : O.xMin c₂ ≤ O.xMax c₁ := by omega
  obtain ⟨u₂, hu₂, hx₂⟩ := O.exists_leaf_xMin c₂
  have h2 := (mem_subtreeLeaves_iff H.isTree).mp hu₂
  have hu₂_in_c₁ : u₂ ∈ subtreeLeaves H.isTree O.root c₁ :=
    (O.mem_subtreeLeaves_iff_xMin_le_le_xMax c₁ h2.2).mpr ⟨by omega, by omega⟩
  have h1 := (mem_subtreeLeaves_iff H.isTree).mp hu₂_in_c₁
  exact Set.disjoint_left.mp (H.isTree.disjoint_sector_of_isChild_ne h₁ h₂ hne) h1.1 h2.1

/-! ### Sorted Children Lists and Definitions 1, 2, 4 -/

/-- Auxiliary total linear-order key `(xMin v, equivFin v)` used to sort children canonically. -/
private noncomputable def childSortKey (v : V) : ℕ ×ₗ Fin (Fintype.card V) :=
  toLex (O.xMin v, Fintype.equivFin V v)

private theorem childSortKey_injective : Function.Injective O.childSortKey := by
  intro a b h
  have h2 : Fintype.equivFin V a = Fintype.equivFin V b := congrArg (fun x ↦ (ofLex x).2) h
  exact (Fintype.equivFin V).injective h2

/-- The children of `z` sorted in strictly increasing order of their `x`-values (`main.tex:297`). -/
noncomputable def sortedChildren (z : V) : List V := by
  classical
  let _ : LinearOrder V := LinearOrder.lift' O.childSortKey O.childSortKey_injective
  exact (H.isTree.childrenFinset O.root z).sort (· ≤ ·)

theorem mem_sortedChildren_iff {z c : V} :
    c ∈ O.sortedChildren z ↔ H.isTree.IsChild O.root z c := by
  classical
  let _ : LinearOrder V := LinearOrder.lift' O.childSortKey O.childSortKey_injective
  change c ∈ (H.isTree.childrenFinset O.root z).sort (· ≤ ·) ↔ _
  simp only [Finset.mem_sort, H.isTree.mem_childrenFinset_iff]

theorem nodup_sortedChildren (z : V) : (O.sortedChildren z).Nodup := by
  classical
  let _ : LinearOrder V := LinearOrder.lift' O.childSortKey O.childSortKey_injective
  exact (H.isTree.childrenFinset O.root z).sort_nodup (· ≤ ·)

theorem length_sortedChildren (z : V) :
    (O.sortedChildren z).length = childCount H.isTree O.root z := by
  classical
  let _ : LinearOrder V := LinearOrder.lift' O.childSortKey O.childSortKey_injective
  change ((H.isTree.childrenFinset O.root z).sort (· ≤ ·)).length = _
  rw [Finset.length_sort, childCount_eq_card_childrenFinset]

theorem pairwise_xMin_lt_sortedChildren (z : V) :
    (O.sortedChildren z).Pairwise (fun a b ↦ O.xMin a < O.xMin b) := by
  classical
  let _ : LinearOrder V := LinearOrder.lift' O.childSortKey O.childSortKey_injective
  have hle : (O.sortedChildren z).Pairwise (fun a b ↦ O.childSortKey a ≤ O.childSortKey b) :=
    (H.isTree.childrenFinset O.root z).pairwise_sort (· ≤ ·)
  have hnd := O.nodup_sortedChildren z
  refine List.Pairwise.imp_of_mem ?_ (hle.and hnd)
  intro a b ha hb ⟨hab_le, hab_ne⟩
  have hle_x : O.xMin a ≤ O.xMin b := by
    rcases (Prod.Lex.le_iff).mp hab_le with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have hne : O.xMin a ≠ O.xMin b :=
    O.xMin_ne_of_isChild_ne (O.mem_sortedChildren_iff.mp ha) (O.mem_sortedChildren_iff.mp hb) hab_ne
  omega

/-- Every leaf in `T_z` (when `z` is internal) lies in `T_c` for a unique child `c` of `z`. -/
theorem existsUnique_child_of_mem_subtreeLeaves {z u : V} (hz : IsInternal H.skeleton z)
    (hu : u ∈ subtreeLeaves H.isTree O.root z) :
    ∃! c, H.isTree.IsChild O.root z c ∧ u ∈ subtreeLeaves H.isTree O.root c := by
  have ⟨hanc, hleaf⟩ := (mem_subtreeLeaves_iff H.isTree).mp hu
  have hne : u ≠ z := fun h ↦ isInternal_iff.mp hz (h ▸ hleaf)
  obtain ⟨c, ⟨hzc, hcu⟩, huniq⟩ :=
    (H.isTree.mem_sector_ne_iff_existsUnique_child (o := O.root) (u := z) (v := u)).mp ⟨hanc, hne⟩
  exact ⟨c, ⟨hzc, (mem_subtreeLeaves_iff H.isTree).mpr ⟨hcu, hleaf⟩⟩,
    fun c' ⟨hzc', hc'u⟩ ↦ huniq c' ⟨hzc', ((mem_subtreeLeaves_iff H.isTree).mp hc'u).1⟩⟩

/-- **Child Interval Partition Theorem** (`main.tex:301`): if `c_0, ..., c_{k-1}` are the sorted
children of `z` (with `k > 0`), then `xMin c_0 = xMin z`, `xMax c_{k-1} = xMax z`, and for every
`i + 1 < k`, `xMax c_i + 1 = xMin c_{i+1}`. -/
theorem child_interval_partition (z : V) (hpos : 0 < (O.sortedChildren z).length) :
    O.xMin ((O.sortedChildren z)[0]'hpos) = O.xMin z ∧
    O.xMax ((O.sortedChildren z)[(O.sortedChildren z).length - 1]'(by omega)) = O.xMax z ∧
    ∀ (i : ℕ) (hi : i + 1 < (O.sortedChildren z).length),
      O.xMax ((O.sortedChildren z)[i]'(by omega)) + 1 =
        O.xMin ((O.sortedChildren z)[i + 1]'hi) := by
  have hz_int : IsInternal H.skeleton z := by
    rw [isInternal_iff]
    intro hleaf
    by_cases hzr : z = O.root
    · exact isInternal_iff.mp O.root_internal (hzr ▸ hleaf)
    · have h0 := (isLeaf_iff_childCount_eq_zero H.isTree hzr).mp hleaf
      rw [← O.length_sortedChildren] at h0
      omega
  have hpw := O.pairwise_xMin_lt_sortedChildren z
  have hget_lt : ∀ (a b : ℕ) (ha : a < (O.sortedChildren z).length)
      (hb : b < (O.sortedChildren z).length), a < b →
      O.xMin ((O.sortedChildren z)[a]'ha) < O.xMin ((O.sortedChildren z)[b]'hb) :=
    fun a b ha hb hab ↦ List.pairwise_iff_getElem.mp hpw a b ha hb hab
  have hget_child : ∀ (a : ℕ) (ha : a < (O.sortedChildren z).length),
      H.isTree.IsChild O.root z ((O.sortedChildren z)[a]'ha) :=
    fun a ha ↦ O.mem_sortedChildren_iff.mp (List.getElem_mem ha)
  have hsub_interval : ∀ (a : ℕ) (ha : a < (O.sortedChildren z).length),
      O.xMin z ≤ O.xMin ((O.sortedChildren z)[a]'ha) ∧
      O.xMax ((O.sortedChildren z)[a]'ha) ≤ O.xMax z := by
    intro a ha
    have hch := hget_child a ha
    have hsub : subtreeLeaves H.isTree O.root ((O.sortedChildren z)[a]'ha) ⊆
        subtreeLeaves H.isTree O.root z := fun u hu ↦ by
      have ⟨h1, h2⟩ := (mem_subtreeLeaves_iff H.isTree).mp hu
      exact (mem_subtreeLeaves_iff H.isTree).mpr ⟨H.isTree.isAncestor_trans hch.isAncestor h1, h2⟩
    obtain ⟨u₁, hu₁, hx₁⟩ := O.exists_leaf_xMin ((O.sortedChildren z)[a]'ha)
    obtain ⟨u₂, hu₂, hx₂⟩ := O.exists_leaf_xMax ((O.sortedChildren z)[a]'ha)
    exact ⟨hx₁ ▸ O.xMin_le_leafX (hsub hu₁), hx₂ ▸ O.leafX_le_xMax (hsub hu₂)⟩
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm _ (hsub_interval 0 hpos).1
    obtain ⟨u, hu, hxu⟩ := O.exists_leaf_xMin z
    obtain ⟨c, ⟨hzc, hcu⟩, -⟩ := O.existsUnique_child_of_mem_subtreeLeaves hz_int hu
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem (O.mem_sortedChildren_iff.mpr hzc)
    have h0le : O.xMin ((O.sortedChildren z)[0]'hpos) ≤ O.xMin ((O.sortedChildren z)[a]'ha) := by
      rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | hlt
      · exact le_rfl
      · exact (hget_lt 0 a hpos ha hlt).le
    exact h0le.trans ((O.xMin_le_leafX hcu).trans hxu.le)
  · have hlast : (O.sortedChildren z).length - 1 < (O.sortedChildren z).length := by omega
    apply le_antisymm (hsub_interval _ hlast).2
    obtain ⟨u, hu, hxu⟩ := O.exists_leaf_xMax z
    obtain ⟨c, ⟨hzc, hcu⟩, -⟩ := O.existsUnique_child_of_mem_subtreeLeaves hz_int hu
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem (O.mem_sortedChildren_iff.mpr hzc)
    have hle_last : O.xMax ((O.sortedChildren z)[a]'ha) ≤
        O.xMax ((O.sortedChildren z)[(O.sortedChildren z).length - 1]'hlast) := by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt ha) with heq | hlt
      · simp only [heq, le_refl]
      · have h1 := O.xMax_lt_xMin_of_isChild_lt (hget_child a ha) (hget_child _ hlast)
          (hget_lt a _ ha hlast hlt)
        exact (h1.le).trans (O.xMin_le_xMax _)
    exact (hxu ▸ O.leafX_le_xMax hcu).trans hle_last
  · intro i hi
    have hi0 : i < (O.sortedChildren z).length := by omega
    have hlt := O.xMax_lt_xMin_of_isChild_lt (hget_child i hi0) (hget_child (i + 1) hi)
      (hget_lt i (i + 1) hi0 hi (Nat.lt_succ_self i))
    apply le_antisymm (Nat.succ_le_of_lt hlt)
    by_contra hgap
    set t := O.xMax ((O.sortedChildren z)[i]'hi0) + 1
    have ht_lt : t < O.leafOrder.length :=
      lt_of_lt_of_le (by omega : t < O.xMin ((O.sortedChildren z)[i + 1]'hi))
        (O.xMin_lt_length _).le
    have ht_lo : O.xMin z ≤ t := (hsub_interval i hi0).1.trans ((O.xMin_le_xMax _).trans (by omega))
    have ht_hi : t ≤ O.xMax z :=
      (by omega : t ≤ O.xMin ((O.sortedChildren z)[i + 1]'hi)).trans
        ((O.xMin_le_xMax _).trans (hsub_interval (i + 1) hi).2)
    have hmem_z := O.getElem_mem_subtreeLeaves_of_interval z ht_lt ht_lo ht_hi
    obtain ⟨c, ⟨hzc, hcu⟩, -⟩ := O.existsUnique_child_of_mem_subtreeLeaves hz_int hmem_z
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem (O.mem_sortedChildren_iff.mpr hzc)
    have htx : O.leafX (O.leafOrder[t]'ht_lt) = t := O.leafX_getElem ht_lt
    have ha_lo := htx ▸ O.xMin_le_leafX hcu
    have ha_hi := htx ▸ O.leafX_le_xMax hcu
    rcases le_or_gt a i with hai | hai
    · have hmax_le :
          O.xMax ((O.sortedChildren z)[a]'ha) ≤ O.xMax ((O.sortedChildren z)[i]'hi0) := by
        rcases eq_or_lt_of_le hai with rfl | hlt'
        · exact le_rfl
        · exact ((O.xMax_lt_xMin_of_isChild_lt (hget_child a ha) (hget_child i hi0)
            (hget_lt a i ha hi0 hlt')).le).trans (O.xMin_le_xMax _)
      omega
    · have hmin_ge : O.xMin ((O.sortedChildren z)[i + 1]'hi) ≤
          O.xMin ((O.sortedChildren z)[a]'ha) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hai) with rfl | hlt'
        · exact le_rfl
        · exact (hget_lt (i + 1) a hi ha hlt').le
      omega

/-- **Definition 1** (`defi:adjnotation`, `main.tex:315-318`): the 1-indexed `i`-th child `c_{v, i}`
of `v` (for `1 ≤ i ≤ δ_c(v)`). -/
noncomputable def childAt (v : V) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ childCount H.isTree O.root v) :
    V :=
  (O.sortedChildren v)[i - 1]'(by rw [O.length_sortedChildren]; omega)

/-- Every `O.childAt v k` is a child of `v` in the rooted skeleton tree. -/
theorem isChild_childAt (v : V) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ childCount H.isTree O.root v) :
    H.isTree.IsChild O.root v (O.childAt v k hk1 hk2) :=
  O.mem_sortedChildren_iff.mp (List.getElem_mem _)

/-- Distinct 1-based indices yield distinct children of `v`. -/
theorem childAt_ne_of_ne (v : V) {k₁ k₂ : ℕ}
    (hk₁1 : 1 ≤ k₁) (hk₁2 : k₁ ≤ childCount H.isTree O.root v)
    (hk₂1 : 1 ≤ k₂) (hk₂2 : k₂ ≤ childCount H.isTree O.root v) (hne : k₁ ≠ k₂) :
    O.childAt v k₁ hk₁1 hk₁2 ≠ O.childAt v k₂ hk₂1 hk₂2 := by
  intro heq
  have hnd := List.nodup_iff_injective_getElem.mp (O.nodup_sortedChildren v)
  have hidx := @hnd ⟨k₁ - 1, by rw [O.length_sortedChildren]; omega⟩
    ⟨k₂ - 1, by rw [O.length_sortedChildren]; omega⟩ heq
  have : k₁ - 1 = k₂ - 1 := congrArg Fin.val hidx
  omega

/-- Every child of `v` equals `O.childAt v k` for some `1 ≤ k ≤ δ_c(v)`. -/
theorem exists_childAt_of_isChild {v c : V} (hvc : H.isTree.IsChild O.root v c) :
    ∃ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ childCount H.isTree O.root v),
      O.childAt v k hk1 hk2 = c := by
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem (O.mem_sortedChildren_iff.mpr hvc)
  have hmlen : m + 1 ≤ childCount H.isTree O.root v := by rw [← O.length_sortedChildren]; omega
  exact ⟨m + 1, by omega, hmlen, rfl⟩

/-- Monotonicity of `xMin` along `O.childAt v k`. -/
theorem xMin_childAt_le (v : V) {k₁ k₂ : ℕ}
    (hk₁1 : 1 ≤ k₁) (hk₁2 : k₁ ≤ childCount H.isTree O.root v)
    (hk₂1 : 1 ≤ k₂) (hk₂2 : k₂ ≤ childCount H.isTree O.root v) (hle : k₁ ≤ k₂) :
    O.xMin (O.childAt v k₁ hk₁1 hk₁2) ≤ O.xMin (O.childAt v k₂ hk₂1 hk₂2) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp (O.pairwise_xMin_lt_sortedChildren v)
      (k₁ - 1) (k₂ - 1) (by rw [O.length_sortedChildren]; omega)
      (by rw [O.length_sortedChildren]; omega) (by omega)).le

/-- Strict separation `xMax c_{v, k₁} < xMin c_{v, k₂}` for `k₁ < k₂`. -/
theorem xMax_childAt_lt_xMin_childAt (v : V) {k₁ k₂ : ℕ}
    (hk₁1 : 1 ≤ k₁) (hk₁2 : k₁ ≤ childCount H.isTree O.root v)
    (hk₂1 : 1 ≤ k₂) (hk₂2 : k₂ ≤ childCount H.isTree O.root v) (hlt : k₁ < k₂) :
    O.xMax (O.childAt v k₁ hk₁1 hk₁2) < O.xMin (O.childAt v k₂ hk₂1 hk₂2) :=
  O.xMax_lt_xMin_of_isChild_lt (O.isChild_childAt v k₁ hk₁1 hk₁2) (O.isChild_childAt v k₂ hk₂1 hk₂2)
    (List.pairwise_iff_getElem.mp (O.pairwise_xMin_lt_sortedChildren v)
      (k₁ - 1) (k₂ - 1) (by rw [O.length_sortedChildren]; omega)
      (by rw [O.length_sortedChildren]; omega) (by omega))

/-- Monotonicity of `xMax` along `O.childAt v k`. -/
theorem xMax_childAt_le (v : V) {k₁ k₂ : ℕ}
    (hk₁1 : 1 ≤ k₁) (hk₁2 : k₁ ≤ childCount H.isTree O.root v)
    (hk₂1 : 1 ≤ k₂) (hk₂2 : k₂ ≤ childCount H.isTree O.root v) (hle : k₁ ≤ k₂) :
    O.xMax (O.childAt v k₁ hk₁1 hk₁2) ≤ O.xMax (O.childAt v k₂ hk₂1 hk₂2) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact ((O.xMax_childAt_lt_xMin_childAt v hk₁1 hk₁2 hk₂1 hk₂2 hlt).le).trans (O.xMin_le_xMax _)

/-- `xMin (childAt v 1) = xMin v` when `1 ≤ δ_c(v)`. -/
theorem xMin_childAt_one (v : V) (h1 : 1 ≤ childCount H.isTree O.root v) :
    O.xMin (O.childAt v 1 le_rfl h1) = O.xMin v :=
  (O.child_interval_partition v (by rw [O.length_sortedChildren]; omega)).1

/-- `xMax (childAt v (δ_c v)) = xMax v` when `1 ≤ δ_c(v)`. -/
theorem xMax_childAt_last (v : V) (h1 : 1 ≤ childCount H.isTree O.root v) :
    O.xMax (O.childAt v (childCount H.isTree O.root v) h1 le_rfl) = O.xMax v := by
  have h := (O.child_interval_partition v (by rw [O.length_sortedChildren]; omega)).2.1
  simpa only [childAt, O.length_sortedChildren] using h

/-- `xMax (childAt v i) + 1 = xMin (childAt v (i + 1))` for consecutive children. -/
theorem xMax_childAt_add_one_eq_xMin_childAt (v : V) (i : ℕ) (hi1 : 1 ≤ i)
    (hi2 : i + 1 ≤ childCount H.isTree O.root v) :
    O.xMax (O.childAt v i hi1 (by omega)) + 1 =
      O.xMin (O.childAt v (i + 1) (by omega) hi2) := by
  have h := (O.child_interval_partition v (by rw [O.length_sortedChildren]; omega)).2.2 (i - 1)
    (by rw [O.length_sortedChildren]; omega)
  convert h using 2
  · rfl
  · simp only [childAt]; congr 1; omega

/-- **Definition 1** (`defi:adjnotation`, `main.tex:317`): the last child `c_{v, ∞}` of `v`
(for `0 < δ_c(v)`). -/
noncomputable def lastChild (v : V) (hpos : 0 < childCount H.isTree O.root v) : V :=
  O.childAt v (childCount H.isTree O.root v) hpos le_rfl

/-- The list of leaves in `T_v` in increasing `x`-value (DFS visit) order. -/
noncomputable def subtreeLeafList (v : V) : List V :=
  (O.leafOrder.drop (O.xMin v)).take (O.xMax v - O.xMin v + 1)

theorem length_subtreeLeafList (v : V) :
    (O.subtreeLeafList v).length = O.xMax v - O.xMin v + 1 := by
  have h1 := O.xMin_le_xMax v
  have h2 := O.xMax_lt_length v
  simp only [subtreeLeafList, List.length_take, List.length_drop]
  omega

theorem getElem_subtreeLeafList (v : V) {k : ℕ} (hk : k < (O.subtreeLeafList v).length) :
    (O.subtreeLeafList v)[k]'hk =
      O.leafOrder[O.xMin v + k]'(by
        have hlen := O.length_subtreeLeafList v
        have h1 := O.xMin_le_xMax v
        have h2 := O.xMax_lt_length v
        omega) := by
  simp only [subtreeLeafList, List.getElem_take, List.getElem_drop]

/-- **Definition 2** (`defi:leafnotation`, `main.tex:320-323`): the 1-indexed `i`-th leaf `l_{v, i}`
visited in `T_v`. -/
noncomputable def subtreeLeafAt (v : V) (i : ℕ) (hi1 : 1 ≤ i)
    (hi2 : i ≤ O.xMax v - O.xMin v + 1) : V :=
  (O.subtreeLeafList v)[i - 1]'(by rw [O.length_subtreeLeafList]; omega)

/-- The first leaf `l_{v, 1}` visited in `T_v` (`leafOrder[xMin v]`). -/
noncomputable def firstLeaf (v : V) : V :=
  O.leafOrder[O.xMin v]'(O.xMin_lt_length v)

/-- The last leaf `l_{v, ∞}` visited in `T_v` (`leafOrder[xMax v]`). -/
noncomputable def lastLeaf (v : V) : V :=
  O.leafOrder[O.xMax v]'(O.xMax_lt_length v)

theorem firstLeaf_eq_subtreeLeafAt_one (v : V) :
    O.firstLeaf v = O.subtreeLeafAt v 1 le_rfl (by omega) := by
  simp [firstLeaf, subtreeLeafAt, getElem_subtreeLeafList]

theorem lastLeaf_eq_subtreeLeafAt_last (v : V) :
    O.lastLeaf v = O.subtreeLeafAt v (O.xMax v - O.xMin v + 1) (by omega) le_rfl := by
  have hle := O.xMin_le_xMax v
  simp only [lastLeaf, subtreeLeafAt, getElem_subtreeLeafList]
  congr 1; omega

theorem firstLeaf_mem_subtreeLeaves (v : V) :
    O.firstLeaf v ∈ subtreeLeaves H.isTree O.root v :=
  O.getElem_mem_subtreeLeaves_of_interval v (O.xMin_lt_length v) le_rfl (O.xMin_le_xMax v)

theorem lastLeaf_mem_subtreeLeaves (v : V) :
    O.lastLeaf v ∈ subtreeLeaves H.isTree O.root v :=
  O.getElem_mem_subtreeLeaves_of_interval v (O.xMax_lt_length v) (O.xMin_le_xMax v) le_rfl

theorem firstLeaf_isLeaf (v : V) : IsLeaf H.skeleton (O.firstLeaf v) :=
  ((mem_subtreeLeaves_iff H.isTree).mp (O.firstLeaf_mem_subtreeLeaves v)).2

theorem lastLeaf_isLeaf (v : V) : IsLeaf H.skeleton (O.lastLeaf v) :=
  ((mem_subtreeLeaves_iff H.isTree).mp (O.lastLeaf_mem_subtreeLeaves v)).2

theorem leafX_firstLeaf (v : V) : O.leafX (O.firstLeaf v) = O.xMin v :=
  O.leafX_getElem (O.xMin_lt_length v)

theorem leafX_lastLeaf (v : V) : O.leafX (O.lastLeaf v) = O.xMax v :=
  O.leafX_getElem (O.xMax_lt_length v)

theorem firstLeaf_of_isLeaf {v : V} (hv : IsLeaf H.skeleton v) : O.firstLeaf v = v := by
  simp only [firstLeaf, O.xMin_eq_leafX_of_isLeaf hv]
  exact O.getElem_leafX hv

theorem lastLeaf_of_isLeaf {v : V} (hv : IsLeaf H.skeleton v) : O.lastLeaf v = v := by
  simp only [lastLeaf, O.xMax_eq_leafX_of_isLeaf hv]
  exact O.getElem_leafX hv

/-- **Definition 4** (`defi:leafNxtPrv`, `main.tex:332-335`): for a leaf `u`, `u⁺` is the leaf with
`x`-value `(x_u + 1) mod |V_C|`. -/
def nextLeaf (u : V) : V :=
  O.leafOrder[(O.leafX u + 1) % O.leafOrder.length]'(Nat.mod_lt _ O.leafOrder_pos)

/-- **Definition 4** (`defi:leafNxtPrv`, `main.tex:332-335`): for a leaf `u`, `u⁻` is the leaf with
`x`-value `(x_u - 1) mod |V_C|`. -/
def prevLeaf (u : V) : V :=
  O.leafOrder[(O.leafX u + O.leafOrder.length - 1) % O.leafOrder.length]'(Nat.mod_lt _
    O.leafOrder_pos)

theorem nextLeaf_isLeaf (u : V) : IsLeaf H.skeleton (O.nextLeaf u) :=
  (O.mem_leafOrder_iff _).mp (List.getElem_mem _)

theorem prevLeaf_isLeaf (u : V) : IsLeaf H.skeleton (O.prevLeaf u) :=
  (O.mem_leafOrder_iff _).mp (List.getElem_mem _)

theorem leafX_nextLeaf (u : V) : O.leafX (O.nextLeaf u) = (O.leafX u + 1) % O.leafOrder.length :=
  O.leafX_getElem _

theorem leafX_prevLeaf (u : V) :
    O.leafX (O.prevLeaf u) = (O.leafX u + O.leafOrder.length - 1) % O.leafOrder.length :=
  O.leafX_getElem _

theorem leafCycle_adj_nextLeaf {u : V} (hu : IsLeaf H.skeleton u) :
    H.leafCycle.Adj u (O.nextLeaf u) := by
  rw [O.leafCycle_adj_iff, cyclicAdj_iff]
  refine ⟨O.leafX u, O.leafX_lt hu, Or.inl ⟨O.getElem_leafX hu, rfl⟩⟩

theorem nextLeaf_prevLeaf {u : V} (hu : IsLeaf H.skeleton u) :
    O.nextLeaf (O.prevLeaf u) = u := by
  have hlt := O.leafX_lt hu
  have hlen := O.three_le_length_leafOrder
  apply O.leafX_inj (O.nextLeaf_isLeaf _) hu
  rw [O.leafX_nextLeaf, O.leafX_prevLeaf]
  set n := O.leafOrder.length
  set x := O.leafX u
  rcases x with _ | x
  · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    have : n - 1 + 1 = n := by omega
    rw [this, Nat.mod_self]
  · have hsub : x + 1 + n - 1 = x + n := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x < n), Nat.mod_eq_of_lt hlt]

theorem prevLeaf_nextLeaf {u : V} (hu : IsLeaf H.skeleton u) :
    O.prevLeaf (O.nextLeaf u) = u := by
  have hlt := O.leafX_lt hu
  have hlen := O.three_le_length_leafOrder
  apply O.leafX_inj (O.prevLeaf_isLeaf _) hu
  rw [O.leafX_prevLeaf, O.leafX_nextLeaf]
  set n := O.leafOrder.length
  set x := O.leafX u
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with h1 | hlast
  · rw [Nat.mod_eq_of_lt h1]
    have hsub : x + 1 + n - 1 = x + n := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · have hx' : x + 1 = n := hlast
    rw [hx', Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    omega

/-- Between consecutive children `c_{v, i}` and `c_{v, i+1}`,
`l_{c_{v, i}, ∞}⁺ = l_{c_{v, i+1}, 1}`. -/
theorem nextLeaf_lastLeaf_childAt (v : V) (i : ℕ) (hi1 : 1 ≤ i)
    (hi2 : i + 1 ≤ childCount H.isTree O.root v) :
    O.nextLeaf (O.lastLeaf (O.childAt v i hi1 (by omega))) =
      O.firstLeaf (O.childAt v (i + 1) (by omega) hi2) := by
  have hlen : i < (O.sortedChildren v).length := by rw [O.length_sortedChildren]; omega
  have hpos : 0 < (O.sortedChildren v).length := by omega
  have hpart := (O.child_interval_partition v hpos).2.2 (i - 1) (by omega)
  have hidx1 : (O.sortedChildren v)[i - 1]'(by omega) = O.childAt v i hi1 (by omega) := rfl
  have hidx2 : (O.sortedChildren v)[i - 1 + 1]'(by omega) =
      O.childAt v (i + 1) (by omega) hi2 := by
    simp only [childAt]
    congr 1; omega
  rw [hidx1, hidx2] at hpart
  apply O.leafX_inj (O.nextLeaf_isLeaf _) (O.firstLeaf_isLeaf _)
  rw [O.leafX_nextLeaf, O.leafX_lastLeaf, O.leafX_firstLeaf, hpart,
    Nat.mod_eq_of_lt (O.xMin_lt_length _)]

/-! ### Proposition 1 (`TEO:ORDEN`): Rearranged Adjacency Lists and DFS Leaf Order -/

/-- Rearranged undirected adjacency list of `S_k` (`main.tex:286, 297`): for the root, its sorted
children; for non-root vertices, its parent followed by its sorted children. -/
noncomputable def rearrangedAdj (v : V) : List V :=
  if v = O.root then O.sortedChildren v
  else H.isTree.treeParent O.root v :: O.sortedChildren v

theorem rearrangedAdj_nodup (v : V) : (O.rearrangedAdj v).Nodup := by
  unfold rearrangedAdj
  split_ifs with hvr
  · exact O.nodup_sortedChildren v
  · rw [List.nodup_cons]
    refine ⟨?_, O.nodup_sortedChildren v⟩
    rw [O.mem_sortedChildren_iff]
    exact treeParent_notMem_children H.isTree hvr

theorem mem_rearrangedAdj_iff (v w : V) :
    w ∈ O.rearrangedAdj v ↔ H.skeleton.Adj v w := by
  unfold rearrangedAdj
  split_ifs with hvr
  · subst hvr
    rw [O.mem_sortedChildren_iff]
    change H.isTree.IsChild O.root O.root w ↔ w ∈ H.skeleton.neighborSet O.root
    rw [neighborSet_root_eq_children]
    rfl
  · rw [List.mem_cons, O.mem_sortedChildren_iff]
    change w = H.isTree.treeParent O.root v ∨ H.isTree.IsChild O.root v w ↔
      w ∈ H.skeleton.neighborSet v
    rw [neighborSet_eq_insert_parent_children H.isTree hvr, Set.mem_insert_iff]
    rfl

private theorem list_take_succ {α : Type*} (L : List α) {m : ℕ} (hm : m < L.length) :
    L.take (m + 1) = L.take m ++ [L[m]'hm] := by
  apply List.ext_getElem
  · simp [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hm)]
  · intro i h1 h2
    simp only [List.length_take] at h1
    by_cases hlt : i < m
    · rw [List.getElem_take,
        List.getElem_append_left (by simp [List.length_take, Nat.min_eq_left hm.le, hlt]),
        List.getElem_take]
    · have him : i = m := by omega
      subst him
      rw [List.getElem_take,
        List.getElem_append_right (by simp [List.length_take, Nat.min_eq_left hm.le])]
      simp [List.length_take, Nat.min_eq_left hm.le]

/-- Concatenating `O.subtreeLeafList` across the sorted children of an internal vertex `z`
reproduces `O.subtreeLeafList z`. -/
theorem flatten_map_subtreeLeafList_of_internal {z : V} (hz : IsInternal H.skeleton z) :
    ((O.sortedChildren z).map O.subtreeLeafList).flatten = O.subtreeLeafList z := by
  have hpos_ch : 0 < (O.sortedChildren z).length := by
    rw [O.length_sortedChildren]
    have := O.two_le_childCount_of_internal hz
    omega
  have hcat_slice : ∀ (a b c : ℕ), a ≤ b → b + 1 ≤ c → c < O.leafOrder.length →
      (O.leafOrder.drop a).take (b - a + 1) ++
        (O.leafOrder.drop (b + 1)).take (c - (b + 1) + 1) =
        (O.leafOrder.drop a).take (c - a + 1) := by
    intro a b c hab hbc hclt
    apply List.ext_getElem
    · simp only [List.length_append, List.length_take, List.length_drop]
      omega
    · intro idx h1 h2
      simp only [List.length_append, List.length_take, List.length_drop] at h1 h2
      by_cases hlt : idx < ((O.leafOrder.drop a).take (b - a + 1)).length
      · rw [List.getElem_append_left hlt]
        simp only [List.getElem_take, List.getElem_drop]
      · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
        simp only [List.getElem_take, List.getElem_drop]
        have hlen_l : ((O.leafOrder.drop a).take (b - a + 1)).length = b - a + 1 := by
          simp only [List.length_take, List.length_drop]; omega
        congr 1; omega
  have hpart := O.child_interval_partition z hpos_ch
  have hprefix_flat : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ (O.sortedChildren z).length),
      (((O.sortedChildren z).take m).map O.subtreeLeafList).flatten =
        (O.leafOrder.drop (O.xMin z)).take
          (O.xMax ((O.sortedChildren z)[m - 1]'(by omega)) - O.xMin z + 1) := by
    intro m
    induction m with
    | zero => omega
    | succ m ihm =>
      intro _ hm2
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [list_take_succ (O.sortedChildren z) hpos_ch, List.take_zero, List.nil_append]
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, subtreeLeafList, Nat.sub_self, hpart.1]
      · have hm_lt : m < (O.sortedChildren z).length := by omega
        have hm1_lt : m - 1 < (O.sortedChildren z).length := by omega
        rw [list_take_succ (O.sortedChildren z) hm_lt, List.map_append, List.flatten_append,
          ihm (by omega) (by omega)]
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, subtreeLeafList]
        have hconsec := hpart.2.2 (m - 1) (by omega)
        have hconsec' : O.xMax ((O.sortedChildren z)[m - 1]'hm1_lt) + 1 =
            O.xMin ((O.sortedChildren z)[m]'hm_lt) := by
          convert hconsec using 2
          congr 1; omega
        rw [← hconsec']
        have hle1 : O.xMin z ≤ O.xMax ((O.sortedChildren z)[m - 1]'hm1_lt) := by
          have hch := O.mem_sortedChildren_iff.mp (List.getElem_mem hm1_lt)
          obtain ⟨u, hu, hxu⟩ := O.exists_leaf_xMin ((O.sortedChildren z)[m - 1]'hm1_lt)
          have ⟨h1, h2⟩ := (mem_subtreeLeaves_iff H.isTree).mp hu
          have hmin_le : O.xMin z ≤ O.xMin ((O.sortedChildren z)[m - 1]'hm1_lt) :=
            hxu ▸ O.xMin_le_leafX
              ((mem_subtreeLeaves_iff H.isTree).mpr
                ⟨H.isTree.isAncestor_trans hch.isAncestor h1, h2⟩)
          exact hmin_le.trans (O.xMin_le_xMax _)
        have hle2 : O.xMax ((O.sortedChildren z)[m - 1]'hm1_lt) + 1 ≤
            O.xMax ((O.sortedChildren z)[m]'hm_lt) := by
          have := O.xMin_le_xMax ((O.sortedChildren z)[m]'hm_lt)
          omega
        have hlt3 := O.xMax_lt_length ((O.sortedChildren z)[m]'hm_lt)
        have hcat := hcat_slice (O.xMin z) (O.xMax ((O.sortedChildren z)[m - 1]'hm1_lt))
          (O.xMax ((O.sortedChildren z)[m]'hm_lt)) hle1 hle2 hlt3
        simpa only [Nat.add_sub_cancel] using hcat
  have hall := hprefix_flat (O.sortedChildren z).length hpos_ch le_rfl
  rw [List.take_length, hpart.2.1] at hall
  exact hall

/-- For a leaf `z`, `O.subtreeLeafList z = [z]`. -/
theorem subtreeLeafList_of_isLeaf {z : V} (hzl : IsLeaf H.skeleton z) :
    O.subtreeLeafList z = [z] := by
  apply List.ext_getElem
  · rw [O.length_subtreeLeafList, O.xMin_eq_leafX_of_isLeaf hzl, O.xMax_eq_leafX_of_isLeaf hzl]
    simp
  · intro i h1 h2
    have hi0 : i = 0 := by simp at h2; omega
    subst hi0
    rw [O.getElem_subtreeLeafList z h1]
    simp only [List.getElem_cons_zero, O.xMin_eq_leafX_of_isLeaf hzl, Nat.add_zero]
    exact O.getElem_leafX hzl

private theorem subtreeFinset_eq_insert_foldr (z : V) :
    insert z ((O.sortedChildren z).foldr
      (fun c acc ↦ subtreeFinset H.isTree O.root c ∪ acc) ∅) =
      subtreeFinset H.isTree O.root z := by
  have hmem_foldr : ∀ (cs : List V) (w : V),
      w ∈ cs.foldr (fun c acc ↦ subtreeFinset H.isTree O.root c ∪ acc) ∅ ↔
        ∃ c ∈ cs, w ∈ subtreeFinset H.isTree O.root c := by
    intro cs w
    induction cs with
    | nil => simp
    | cons c rest ih_r => simp [ih_r]
  ext w
  rw [Finset.mem_insert, hmem_foldr, mem_subtreeFinset_iff]
  have hsec := H.isTree.sector_eq_insert_biUnion_children O.root z
  have hmem_sec : w ∈ H.isTree.sector O.root z ↔
      w = z ∨ ∃ c, H.isTree.IsChild O.root z c ∧ H.isTree.IsAncestor O.root c w := by
    rw [hsec]
    simp [Set.mem_insert_iff, Set.mem_iUnion]
  rw [← H.isTree.mem_sector_iff, hmem_sec]
  refine or_congr_right ?_
  simp only [O.mem_sortedChildren_iff, mem_subtreeFinset_iff]

/-- Subtree DFS invariant for `Cslib.Algorithms.Lean.DFS.visit` on `O.rearrangedAdj`:
visiting `z` from a state whose `visited` set is disjoint from `T_z` (and contains `p_z` if
`z ≠ root`) visits exactly `T_z` and appends `O.subtreeLeafList z` to the leaf finishing order. -/
theorem dfs_visit_subtree [DecidableRel H.skeleton.Adj] (z : V) :
    ∀ (k : ℕ) (s : Cslib.Algorithms.Lean.DFS.State V),
      (subtreeFinset H.isTree O.root z).card ≤ k →
      Disjoint s.visited (subtreeFinset H.isTree O.root z) →
      (z ≠ O.root → H.isTree.treeParent O.root z ∈ s.visited) →
      let s' := Cslib.Algorithms.Lean.DFS.visit O.rearrangedAdj k z s
      s'.visited = s.visited ∪ subtreeFinset H.isTree O.root z ∧
      (s'.finished.reverse.filter fun u ↦ decide (IsLeaf H.skeleton u)) =
        (s.finished.reverse.filter fun u ↦ decide (IsLeaf H.skeleton u)) ++
          O.subtreeLeafList z := by
  suffices h : ∀ (n : ℕ) (z : V), (subtreeFinset H.isTree O.root z).card = n →
      ∀ (k : ℕ) (s : Cslib.Algorithms.Lean.DFS.State V),
        n ≤ k →
        Disjoint s.visited (subtreeFinset H.isTree O.root z) →
        (z ≠ O.root → H.isTree.treeParent O.root z ∈ s.visited) →
        let s' := Cslib.Algorithms.Lean.DFS.visit O.rearrangedAdj k z s
        s'.visited = s.visited ∪ subtreeFinset H.isTree O.root z ∧
        (s'.finished.reverse.filter fun u ↦ decide (IsLeaf H.skeleton u)) =
          (s.finished.reverse.filter fun u ↦ decide (IsLeaf H.skeleton u)) ++
            O.subtreeLeafList z from
    fun k s hk hdisj hpar ↦ h _ z rfl k s hk hdisj hpar
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hcard k s hnk hdisj hpar
    have hz_mem : z ∈ subtreeFinset H.isTree O.root z :=
      (mem_subtreeFinset_iff H.isTree).mpr (H.isTree.isAncestor_refl O.root z)
    have hn_pos : 0 < n := hcard ▸ Finset.card_pos.mpr ⟨z, hz_mem⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hz_not_vis : z ∉ s.visited := Finset.disjoint_left.mp hdisj.symm hz_mem
    have hvis_eq : Cslib.Algorithms.Lean.DFS.visit O.rearrangedAdj (k' + 1) z s =
        let t := (O.rearrangedAdj z).foldl
          (fun t c ↦ Cslib.Algorithms.Lean.DFS.visit O.rearrangedAdj k' c t)
          ⟨insert z s.visited, s.finished⟩
        ⟨t.visited, z :: t.finished⟩ := by
      simp [Cslib.Algorithms.Lean.DFS.visit, hz_not_vis]
    have hfold_adj : (O.rearrangedAdj z).foldl
        (fun t c ↦ Cslib.Algorithms.Lean.DFS.visit O.rearrangedAdj k' c t)
        ⟨insert z s.visited, s.finished⟩ =
        (O.sortedChildren z).foldl
        (fun t c ↦ Cslib.Algorithms.Lean.DFS.visit O.rearrangedAdj k' c t)
        ⟨insert z s.visited, s.finished⟩ := by
      unfold rearrangedAdj
      split_ifs with hzr
      · rfl
      · simp only [List.foldl_cons]
        have hp_vis : H.isTree.treeParent O.root z ∈ insert z s.visited :=
          Finset.mem_insert_of_mem (hpar hzr)
        cases k' with
        | zero => rfl
        | succ k'' => simp [Cslib.Algorithms.Lean.DFS.visit, hp_vis]
    have hchild_sub : ∀ c ∈ O.sortedChildren z,
        subtreeFinset H.isTree O.root c ⊂ subtreeFinset H.isTree O.root z := by
      intro c hc
      have hzc := O.mem_sortedChildren_iff.mp hc
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨z, hz_mem, ?_⟩
        rw [mem_subtreeFinset_iff]
        exact H.isTree.notMem_sector_of_isChild hzc
      · intro w hw
        rw [mem_subtreeFinset_iff] at hw ⊢
        exact H.isTree.isAncestor_trans hzc.isAncestor hw
    have hfold_prefix : ∀ (cs : List V),
        cs.Nodup → (∀ c ∈ cs, c ∈ O.sortedChildren z) →
        ∀ (t₀ : Cslib.Algorithms.Lean.DFS.State V),
          z ∈ t₀.visited →
          (∀ c ∈ cs, Disjoint t₀.visited (subtreeFinset H.isTree O.root c)) →
          let t := cs.foldl
            (fun t c ↦ Cslib.Algorithms.Lean.DFS.visit O.rearrangedAdj k' c t) t₀
          t.visited = t₀.visited ∪ cs.foldr (fun c acc ↦ subtreeFinset H.isTree O.root c ∪ acc) ∅ ∧
          (t.finished.reverse.filter fun u ↦ decide (IsLeaf H.skeleton u)) =
            (t₀.finished.reverse.filter fun u ↦ decide (IsLeaf H.skeleton u)) ++
              (cs.map O.subtreeLeafList).flatten := by
      intro cs
      induction cs with
      | nil =>
        intro _ _ t₀ _ _
        simp
      | cons c rest ih_cs =>
        intro hnd hsub t₀ hz_in hdisj_cs
        rw [List.nodup_cons] at hnd
        have hc_mem : c ∈ O.sortedChildren z := hsub c List.mem_cons_self
        have hzc : H.isTree.IsChild O.root z c := O.mem_sortedChildren_iff.mp hc_mem
        have hc_lt : (subtreeFinset H.isTree O.root c).card < n :=
          hcard ▸ Finset.card_lt_card (hchild_sub c hc_mem)
        have hc_par : c ≠ O.root → H.isTree.treeParent O.root c ∈ t₀.visited := by
          intro _
          rwa [H.isTree.isAncestor_treeParent_of_isChild hzc]
        have hstep1 := ih (subtreeFinset H.isTree O.root c).card hc_lt c rfl k' t₀
          (by omega) (hdisj_cs c List.mem_cons_self) hc_par
        set t₁ := Cslib.Algorithms.Lean.DFS.visit O.rearrangedAdj k' c t₀
        have hz_t₁ : z ∈ t₁.visited := by
          rw [hstep1.1]; exact Finset.mem_union_left _ hz_in
        have hdisj_rest : ∀ c' ∈ rest, Disjoint t₁.visited (subtreeFinset H.isTree O.root c') := by
          intro c' hc'
          rw [hstep1.1, Finset.disjoint_union_left]
          refine ⟨hdisj_cs c' (List.mem_cons_of_mem c hc'), ?_⟩
          have hzc' := O.mem_sortedChildren_iff.mp (hsub c' (List.mem_cons_of_mem c hc'))
          have hne : c ≠ c' := fun h ↦ hnd.1 (h ▸ hc')
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          exact Set.disjoint_left.mp (H.isTree.disjoint_sector_of_isChild_ne hzc hzc' hne)
            ((mem_subtreeFinset_iff H.isTree).mp hw1) ((mem_subtreeFinset_iff H.isTree).mp hw2)
        have hstep2 := ih_cs hnd.2 (fun c' hc' ↦ hsub c' (List.mem_cons_of_mem c hc')) t₁ hz_t₁
          hdisj_rest
        simp only [List.foldl_cons, List.foldr_cons, List.map_cons, List.flatten_cons]
        exact ⟨by rw [hstep2.1, hstep1.1, Finset.union_assoc],
          by rw [hstep2.2, hstep1.2, List.append_assoc]⟩
    have hdisj_init : ∀ c ∈ O.sortedChildren z,
        Disjoint (insert z s.visited) (subtreeFinset H.isTree O.root c) := by
      intro c hc
      rw [Finset.disjoint_insert_left]
      have hzc := O.mem_sortedChildren_iff.mp hc
      refine ⟨fun hz_in ↦ H.isTree.notMem_sector_of_isChild hzc
        ((mem_subtreeFinset_iff H.isTree).mp hz_in), ?_⟩
      exact hdisj.mono_right (hchild_sub c hc).le
    have hf := hfold_prefix (O.sortedChildren z) (O.nodup_sortedChildren z) (fun _ h ↦ h)
      ⟨insert z s.visited, s.finished⟩ (Finset.mem_insert_self z s.visited) hdisj_init
    rw [hvis_eq, hfold_adj]
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [hf.1, Finset.insert_union, Finset.union_comm s.visited, ← Finset.insert_union,
        O.subtreeFinset_eq_insert_foldr z, Finset.union_comm]
    · dsimp only
      rw [List.reverse_cons, List.filter_append, hf.2]
      by_cases hzl : IsLeaf H.skeleton z
      · have hzr : z ≠ O.root := fun h ↦ isInternal_iff.mp O.root_internal (h ▸ hzl)
        have hlen0 : (O.sortedChildren z).length = 0 := by
          rw [O.length_sortedChildren]
          exact (isLeaf_iff_childCount_eq_zero H.isTree hzr).mp hzl
        have hnil : O.sortedChildren z = [] := List.eq_nil_of_length_eq_zero hlen0
        have hfilt_z : ([z].filter fun u ↦ decide (IsLeaf H.skeleton u)) = [z] := by simp [hzl]
        rw [hnil, hfilt_z, List.map_nil, List.flatten_nil, List.append_nil,
          O.subtreeLeafList_of_isLeaf hzl]
      · have hfilt_z : ([z].filter fun u ↦ decide (IsLeaf H.skeleton u)) = [] := by simp [hzl]
        rw [hfilt_z, List.append_nil,
          O.flatten_map_subtreeLeafList_of_internal (isInternal_iff.mpr hzl)]

/-- Running `Cslib.Algorithms.Lean.DFS.visit` from `O.root` on `O.rearrangedAdj` visits all leaves
of `S_k` in the exact order `O.leafOrder`. -/
theorem dfs_visit_root_leaves [DecidableRel H.skeleton.Adj] :
    ((Cslib.Algorithms.Lean.DFS.visit O.rearrangedAdj (Fintype.card V) O.root
      ⟨∅, []⟩).finished.reverse.filter fun u ↦ decide (IsLeaf H.skeleton u)) = O.leafOrder := by
  have hcard : (subtreeFinset H.isTree O.root O.root).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  have h := O.dfs_visit_subtree O.root (Fintype.card V) ⟨∅, []⟩ hcard
    (Finset.disjoint_empty_left _) (fun hne ↦ absurd rfl hne)
  have hsub_root : O.subtreeLeafList O.root = O.leafOrder := by
    simp only [subtreeLeafList, O.xMin_root, O.xMax_root, List.drop_zero, Nat.sub_zero]
    have hpos := O.leafOrder_pos
    have : O.leafOrder.length - 1 + 1 = O.leafOrder.length := by omega
    rw [this, List.take_length]
  simpa [hsub_root] using h.2

end AdjacencyOrder

/-- **Proposition 1** (`TEO:ORDEN`, `main.tex:284-302`): given a Halin graph `H` and any vertex
`r` with skeleton degree at least `3`, there exists a cyclic traversal `L` of the leaf cycle `C`
and a rearrangement `adj` of the adjacency lists of the skeleton `S_k` such that depth-first
search (`Cslib.Algorithms.Lean.DFS.visit`) starting from `r` visits the leaves in the exact order
`L`. -/
theorem proposition_adjacency_order {V : Type*} [Fintype V] [DecidableEq V]
    (H : HalinGraph V) [DecidableRel H.skeleton.Adj] {r : V}
    (hr : 3 ≤ H.skeleton.degree r) :
    ∃ (L : List V) (adj : V → List V),
      L.Nodup ∧
      (∀ u, u ∈ L ↔ IsLeaf H.skeleton u) ∧
      (∀ u₁ u₂, H.leafCycle.Adj u₁ u₂ ↔ CyclicAdj L u₁ u₂) ∧
      (∀ v, (adj v).Nodup ∧ ∀ w, w ∈ adj v ↔ H.skeleton.Adj v w) ∧
      ((Cslib.Algorithms.Lean.DFS.visit adj (Fintype.card V) r ⟨∅, []⟩).finished.reverse.filter
        fun u ↦ decide (IsLeaf H.skeleton u)) = L := by
  have hr_int : IsInternal H.skeleton r := by
    rw [isInternal_iff_degree_ne_one]; omega
  let O := AdjacencyOrder.ofRoot H r hr_int
  refine ⟨O.leafOrder, O.rearrangedAdj, O.leafOrder_nodup, O.mem_leafOrder_iff,
    O.leafCycle_adj_iff, fun v ↦ ⟨O.rearrangedAdj_nodup v, O.mem_rearrangedAdj_iff v⟩,
    O.dfs_visit_root_leaves⟩

end Papers.arxiv_2506_02346
