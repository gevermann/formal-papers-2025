module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Weller, Norbert Zeh, "When Many
   Trees Go to War: On Sets of Phylogenetic Trees With Almost No Common Structure",
   arXiv:2508.21749v3, https://arxiv.org/abs/2508.21749, DOI:
   https://doi.org/10.46298/dmtcs.16446. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Unrooted Binary Phylogenetic Networks, Trees, and Subdivisions

This file defines concrete and isomorphism-class carriers for unrooted binary phylogenetic networks,
leaf-connecting unrooted networks, and unrooted trees, together with reticulation counts, vertex
and edge count formulas (`|V| = 2n + 2r - 2`, `|E| = 2n + 3r - 3`), the subdivision-based
tree-display relation (`Displays`), and reticulation-padding monotonicity for `3 ≤ n`.

## Main declarations

- `Papers.arxiv_2508_21749.RawUnrootedNetwork`: concrete unrooted binary phylogenetic network on
  a finite vertex type `V` with `n` leaves labelled `1, ..., n` (`0` on internal nodes).
- `Papers.arxiv_2508_21749.RawUnrootedNetwork.reticCount`, `card_vertices_eq`, `card_edges_eq`:
  reticulation number `|E| - |V| + 1` and exact vertex/edge counting formulas.
- `Papers.arxiv_2508_21749.RawUnrootedNetwork.IsLeafConnecting`: predicate that every edge lies
  on a simple path between two leaves (`IsLeafConnecting.of_isTree` for unrooted trees).
- `Papers.arxiv_2508_21749.UnrootedNetwork`,
  `Papers.arxiv_2508_21749.LeafConnectingNetwork`, `Papers.arxiv_2508_21749.UnrootedTree`:
  finite isomorphism-class types for unrooted binary networks (`r` reticulations), leaf-connecting
  networks, and trees (`r = 0`) on `n` leaves.
- `Papers.arxiv_2508_21749.RawUnrootedNetwork.Displays`, `UnrootedNetwork.Displays`,
  `LeafConnectingNetwork.Displays`: simple-path subdivision embedding predicates.
- `Papers.arxiv_2508_21749.UnrootedNetwork.exists_le_retic_displays`,
  `Papers.arxiv_2508_21749.LeafConnectingNetwork.exists_le_retic_displays`: reticulation-number
  monotonicity of tree display for `3 ≤ n`.

## Source correspondence

- `main.tex` (`arXiv:2508.21749v3`):
  - Section 2 (`main.tex:390-398, 423-485`): unrooted phylogenetic networks, binary networks,
    leaf labellings, isomorphisms, subdivisions, and displaying.
  - Section 4 (`main.tex:969-972, 1008-1018`): reticulation number `r(N) = |E| - |V| + 1`,
    leaf-connecting unrooted networks, and existence of displaying networks with additional
    reticulations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_21749

open Finset Function SimpleGraph

/-! ### 1. Concrete Unrooted Binary Phylogenetic Networks -/

/-- A concrete unrooted binary phylogenetic network on a finite vertex type `V` with `n` leaves
uniquely labelled `1, ..., n` (`leafLab v = 0` on internal degree-3 nodes). -/
structure RawUnrootedNetwork (n : ℕ) (V : Type*) [Fintype V] where
  /-- Underlying undirected simple graph. -/
  adj : SimpleGraph V
  /-- Vertex labels: `0` for unlabelled internal nodes and `1, ..., n` bijectively for leaves. -/
  leafLab : V → ℕ
  /-- Connectedness of the network. -/
  connected : adj.Connected
  /-- Leaves (`degree = 1`) are precisely the vertices with positive label. -/
  leaf_iff_degree_one : ∀ v : V, leafLab v ≠ 0 ↔ (by classical exact adj.degree v = 1)
  /-- Every unlabelled (non-leaf) vertex has degree at least `3`. -/
  internal_three_le_degree : ∀ v : V, leafLab v = 0 → (by classical exact 3 ≤ adj.degree v)
  /-- Binary maximum degree `≤ 3`. -/
  binary_degree : ∀ v : V, (by classical exact adj.degree v ≤ 3)
  /-- Leaf labels stay within `0..n`. -/
  leafLab_le : ∀ v : V, leafLab v ≤ n
  /-- Every label `1 ≤ k ≤ n` occurs on a unique vertex. -/
  existsUnique_leafLab : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃! v : V, leafLab v = k

namespace RawUnrootedNetwork

section Basic

variable {n : ℕ} {V : Type*} [Fintype V]

@[ext]
theorem ext {N₁ N₂ : RawUnrootedNetwork n V} (hadj : N₁.adj = N₂.adj)
    (hlab : N₁.leafLab = N₂.leafLab) : N₁ = N₂ := by
  cases N₁; cases N₂; simp only at hadj hlab; subst hadj; subst hlab; rfl

/-- The vertex type of any concrete unrooted network is nonempty. -/
theorem nonempty (N : RawUnrootedNetwork n V) : Nonempty V := N.connected.nonempty

/-- A vertex has positive label if and only if its degree is `1`. -/
theorem leafLab_ne_zero_iff_degree_eq_one (N : RawUnrootedNetwork n V) (v : V)
    [Fintype (N.adj.neighborSet v)] : N.leafLab v ≠ 0 ↔ N.adj.degree v = 1 := by
  convert N.leaf_iff_degree_one v

/-- Every unlabelled internal vertex has degree `3`. -/
theorem degree_eq_three_of_leafLab_eq_zero (N : RawUnrootedNetwork n V) {v : V}
    [Fintype (N.adj.neighborSet v)] (hv : N.leafLab v = 0) : N.adj.degree v = 3 := by
  have h3 : 3 ≤ N.adj.degree v := by convert N.internal_three_le_degree v hv
  have hle : N.adj.degree v ≤ 3 := by convert N.binary_degree v
  omega

/-- Every vertex has degree either `1` (leaf) or `3` (internal node). -/
theorem degree_eq_one_or_three (N : RawUnrootedNetwork n V) (v : V)
    [Fintype (N.adj.neighborSet v)] : N.adj.degree v = 1 ∨ N.adj.degree v = 3 := by
  by_cases hv : N.leafLab v = 0
  · exact Or.inr (N.degree_eq_three_of_leafLab_eq_zero hv)
  · exact Or.inl ((N.leafLab_ne_zero_iff_degree_eq_one v).mp hv)

/-- Distinct leaves carry distinct positive labels. -/
theorem leaf_eq_of_leafLab_eq (N : RawUnrootedNetwork n V) {u v : V}
    (hu : N.leafLab u ≠ 0) (heq : N.leafLab u = N.leafLab v) : u = v := by
  obtain ⟨w, -, hw⟩ := N.existsUnique_leafLab (N.leafLab u) (Nat.pos_of_ne_zero hu) (N.leafLab_le u)
  exact (hw u rfl).trans (hw v heq.symm).symm

/-- Number of labelled leaves equals `n`. -/
theorem card_leaves_eq (N : RawUnrootedNetwork n V) : #{v : V | N.leafLab v ≠ 0} = n := by
  calc
    #{v : V | N.leafLab v ≠ 0} = #(Finset.Icc 1 n) :=
      Finset.card_bij (fun v _ ↦ N.leafLab v)
        (fun v hv ↦ Finset.mem_Icc.mpr
          ⟨Nat.pos_of_ne_zero (Finset.mem_filter.mp hv).2, N.leafLab_le v⟩)
        (fun _ hu _ hv heq ↦ N.leaf_eq_of_leafLab_eq (Finset.mem_filter.mp hu).2 heq)
        (fun k hk ↦ by
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          obtain ⟨v, hv, -⟩ := N.existsUnique_leafLab k hk1 (Finset.mem_Icc.mp hk).2
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩, hv⟩)
    _ = n := by simp

/-- Number of degree-one vertices equals `n`. -/
theorem card_degree_one_eq (N : RawUnrootedNetwork n V) [DecidableRel N.adj.Adj] :
    #{v : V | N.adj.degree v = 1} = n := by
  calc
    #{v : V | N.adj.degree v = 1} = #{v : V | N.leafLab v ≠ 0} := by
      congr 1; ext v; simp [N.leafLab_ne_zero_iff_degree_eq_one v]
    _ = n := N.card_leaves_eq

/-- Reticulation number `r(N) = |E(N)| - |V(N)| + 1` of a concrete unrooted network. -/
noncomputable def reticCount (N : RawUnrootedNetwork n V) : ℕ := by
  classical exact #N.adj.edgeFinset + 1 - Fintype.card V

/-- Expression of `N.reticCount` for an arbitrary `Fintype N.adj.edgeSet` instance. -/
theorem reticCount_eq (N : RawUnrootedNetwork n V) [Fintype N.adj.edgeSet] :
    N.reticCount = #N.adj.edgeFinset + 1 - Fintype.card V :=
  show N.reticCount = #N.adj.edgeFinset + 1 - Fintype.card V from by
    classical rw [reticCount]; congr!

/-- Every concrete unrooted network has at least two vertices. -/
theorem two_le_card_vertices (N : RawUnrootedNetwork n V) : 2 ≤ Fintype.card V := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr N.nonempty
  by_contra hlt
  have hcard1 : Fintype.card V = 1 := by omega
  obtain ⟨v⟩ := N.nonempty
  have hdeg0 : N.adj.degree v = 0 := by have := N.adj.degree_lt_card_verts v; omega
  have hlab0 : N.leafLab v = 0 := by
    by_contra hne
    have := (N.leafLab_ne_zero_iff_degree_eq_one v).mp hne
    omega
  have h3 := N.degree_eq_three_of_leafLab_eq_zero hlab0
  omega

/-- Connectedness implies `|V| ≤ |E| + 1`. -/
theorem card_vertices_le_card_edges_add_one (N : RawUnrootedNetwork n V)
    [Fintype N.adj.edgeSet] : Fintype.card V ≤ #N.adj.edgeFinset + 1 := by
  have h := N.connected.card_vert_le_card_edgeSet_add_one
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at h

/-- An unrooted network has `reticCount = 0` if and only if its underlying graph is a tree. -/
theorem reticCount_eq_zero_iff_isTree (N : RawUnrootedNetwork n V) :
    N.reticCount = 0 ↔ N.adj.IsTree := by
  classical
  rw [N.reticCount_eq, SimpleGraph.isTree_iff_connected_and_card,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  have hle := N.card_vertices_le_card_edges_add_one
  exact ⟨fun h ↦ ⟨N.connected, by omega⟩, fun ⟨_, h⟩ ↦ by omega⟩

/-- Exact vertex and edge count identities: `|V| = 2n + 2r - 2` and `|E| = 2n + 3r - 3`. -/
theorem card_vertices_and_edges_eq (N : RawUnrootedNetwork n V) [Fintype N.adj.edgeSet] :
    Fintype.card V = 2 * n + 2 * N.reticCount - 2 ∧
      #N.adj.edgeFinset = 2 * n + 3 * N.reticCount - 3 := by
  classical
  let leaves : Finset V := Finset.univ.filter fun v ↦ N.leafLab v ≠ 0
  let internals : Finset V := Finset.univ.filter fun v ↦ N.leafLab v = 0
  have hleaves : leaves.card = n := N.card_leaves_eq
  have hpart : leaves.card + internals.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint]
    · have hun : leaves ∪ internals = Finset.univ := by
        ext v; by_cases hv : N.leafLab v = 0 <;> simp [leaves, internals, hv]
      rw [hun, Finset.card_univ]
    · rw [Finset.disjoint_left]; intro v hv1 hv2; simp_all [leaves, internals]
  have hhand : 2 * #N.adj.edgeFinset = ∑ v : V, N.adj.degree v := by
    convert (SimpleGraph.sum_degrees_eq_twice_card_edges N.adj).symm
  have hsum_deg : 2 * #N.adj.edgeFinset = leaves.card + 3 * internals.card := by
    rw [hhand]
    calc
      ∑ v : V, N.adj.degree v
        = ∑ v : V, ((if v ∈ leaves then 1 else 0) + (if v ∈ internals then 3 else 0)) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hv : N.leafLab v = 0
          · simp [leaves, internals, hv, N.degree_eq_three_of_leafLab_eq_zero hv]
          · simp [leaves, internals, hv, (N.leafLab_ne_zero_iff_degree_eq_one v).mp hv]
      _ = leaves.card + 3 * internals.card := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_const, smul_eq_mul, mul_one]; omega
  have hret := N.reticCount_eq
  have hle := N.card_vertices_le_card_edges_add_one
  have hv2 := N.two_le_card_vertices
  constructor <;> omega

/-- Exact vertex count identity: `|V| = 2n + 2r - 2`. -/
theorem card_vertices_eq (N : RawUnrootedNetwork n V) :
    Fintype.card V = 2 * n + 2 * N.reticCount - 2 := by
  classical exact N.card_vertices_and_edges_eq.1

/-- Exact edge count identity: `|E| = 2n + 3r - 3`. -/
theorem card_edges_eq (N : RawUnrootedNetwork n V) [Fintype N.adj.edgeSet] :
    #N.adj.edgeFinset = 2 * n + 3 * N.reticCount - 3 :=
  N.card_vertices_and_edges_eq.2

/-- Every concrete unrooted network satisfies `2 ≤ n + N.reticCount`. -/
theorem two_le_n_add_reticCount (N : RawUnrootedNetwork n V) : 2 ≤ n + N.reticCount := by
  have h1 := N.two_le_card_vertices; have h2 := N.card_vertices_eq; omega

end Basic

/-! ### 2. Leaf-Connecting Property -/

section LeafConnecting

variable {n : ℕ} {V : Type*} [Fintype V]

/-- An unrooted network is leaf-connecting if every edge lies on a simple path between two
labelled leaves. -/
def IsLeafConnecting (N : RawUnrootedNetwork n V) : Prop :=
  ∀ e ∈ N.adj.edgeSet, ∃ x y : V,
    N.leafLab x ≠ 0 ∧ N.leafLab y ≠ 0 ∧ ∃ p : N.adj.Walk x y, p.IsPath ∧ e ∈ p.edges

lemma isLeafConnecting_def (N : RawUnrootedNetwork n V) :
    N.IsLeafConnecting ↔ ∀ e ∈ N.adj.edgeSet, ∃ x y : V,
      N.leafLab x ≠ 0 ∧ N.leafLab y ≠ 0 ∧ ∃ p : N.adj.Walk x y, p.IsPath ∧ e ∈ p.edges :=
  by rfl

private lemma exists_leaf_in_sector (N : RawUnrootedNetwork n V) (hT : N.adj.IsTree)
    {u v : V} (huv : N.adj.Adj u v) : ∃ y : V, N.leafLab y ≠ 0 ∧ hT.IsAncestor u v y := by
  classical
  let s : Finset V := (hT.sector u v).toFinset
  obtain ⟨y, hy_mem, hy_max⟩ :=
    s.exists_max_image (fun w ↦ N.adj.dist u w) ⟨v, Set.mem_toFinset.mpr (hT.self_mem_sector u v)⟩
  have hy_anc : hT.IsAncestor u v y := (hT.mem_sector_iff).mp (Set.mem_toFinset.mp hy_mem)
  have hy_ne_u : y ≠ u := fun h ↦ huv.ne (hT.isAncestor_root_iff.mp (h ▸ hy_anc)).symm
  have huniq : ∃! w : V, N.adj.Adj y w := by
    refine ⟨hT.treeParent u y, (hT.adj_treeParent hy_ne_u).symm, fun w hyw ↦ ?_⟩
    rcases (hT.adj_iff_isChild_or_isChild (o := u)).mp hyw with hcyw | hcwy
    · have hw_anc : hT.IsAncestor u v w := hT.isAncestor_trans hy_anc hcyw.isAncestor
      have hdist := (hT.isChild_iff_adj_and_dist_eq).mp hcyw
      have hle := hy_max w (Set.mem_toFinset.mpr ((hT.mem_sector_iff).mpr hw_anc))
      omega
    · exact ((hT.treeParent_eq_iff hy_ne_u).mpr hcwy).symm
  exact ⟨y, (N.leafLab_ne_zero_iff_degree_eq_one y).mpr
    (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr huniq), hy_anc⟩

omit [Fintype V] in
private lemma dist_eq_one_add_of_mem_sector_walk {G : SimpleGraph V} (hG : G.IsTree)
    {u v x w : V} (huv : G.Adj u v) (hanc : hG.IsAncestor v u x)
    (hw : w ∈ (hG.uniquePath x u).support) : G.dist v w = 1 + G.dist u w := by
  classical
  have hrev : w ∈ (hG.uniquePath u x).support := by
    rw [← hG.uniquePath_reverse x u, Walk.support_reverse]; exact List.mem_reverse.mpr hw
  have hv_not : v ∉ (hG.uniquePath u x).support := by
    have hvx_path : (hG.uniquePath v x).IsPath := hG.uniquePath_isPath v x
    rw [← hG.uniquePath_append_of_mem_support hanc] at hvx_path
    have hvu : hG.uniquePath v u = Walk.cons huv.symm .nil :=
      (hG.uniquePath_eq_of_isPath huv.symm.isPath_toWalk).symm
    rw [hvu, Walk.cons_append, Walk.nil_append, Walk.cons_isPath_iff] at hvx_path
    exact hvx_path.2
  have htake_path : ((hG.uniquePath u x).takeUntil w hrev).IsPath :=
    (hG.uniquePath_isPath u x).takeUntil hrev
  have hvw_eq : Walk.cons huv.symm ((hG.uniquePath u x).takeUntil w hrev) = hG.uniquePath v w :=
    hG.uniquePath_eq_of_isPath (htake_path.cons
      fun hv' ↦ hv_not (Walk.support_takeUntil_subset_support _ hrev hv'))
  have hlen : (hG.uniquePath v w).length =
      1 + ((hG.uniquePath u x).takeUntil w hrev).length := by
    rw [← hvw_eq, Walk.length_cons]; omega
  rwa [hG.uniquePath_eq_of_isPath htake_path, hG.uniquePath_length_eq_dist,
    hG.uniquePath_length_eq_dist] at hlen

/-- Every unrooted binary phylogenetic tree is leaf-connecting. -/
theorem IsLeafConnecting.of_isTree (N : RawUnrootedNetwork n V) (hT : N.adj.IsTree) :
    N.IsLeafConnecting := by
  intro e he
  refine Sym2.inductionOn e (fun u v huv ↦ ?_) he
  change N.adj.Adj u v at huv
  obtain ⟨y, hy_leaf, hy_anc⟩ := N.exists_leaf_in_sector hT huv
  obtain ⟨x, hx_leaf, hx_anc⟩ := N.exists_leaf_in_sector hT huv.symm
  let p₁ := hT.uniquePath x u
  let p₂ := hT.uniquePath v y
  let q := Walk.cons huv p₂
  have hq_path : q.IsPath := (hT.uniquePath_isPath v y).cons fun hu_mem ↦ by
    have hd1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hy_anc
    have hd2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hu_mem
    have h1 : N.adj.dist u v = 1 := dist_eq_one_iff_adj.mpr huv
    have h2 : N.adj.dist v u = 1 := dist_eq_one_iff_adj.mpr huv.symm
    omega
  have hdisj : p₁.support.Disjoint q.support.tail := List.disjoint_left.mpr fun w hw1 hw2 ↦ by
    have hw2' : w ∈ (hT.uniquePath y v).support := by
      rw [← hT.uniquePath_reverse v y, Walk.support_reverse]; exact List.mem_reverse.mpr hw2
    have h1 := dist_eq_one_add_of_mem_sector_walk hT huv hx_anc hw1
    have h2 := dist_eq_one_add_of_mem_sector_walk hT huv.symm hy_anc hw2'
    omega
  have hp_path : (p₁.append q).IsPath :=
    (Walk.isPath_append p₁ q).mpr
      ⟨hT.uniquePath_isPath x u, by simpa [q] using hT.uniquePath_isPath v y, hdisj⟩
  refine ⟨x, y, hx_leaf, hy_leaf, p₁.append q, hp_path, ?_⟩
  rw [Walk.edges_append]; exact List.mem_append_right _ List.mem_cons_self

/-- Every unrooted binary network with `reticCount = 0` is leaf-connecting. -/
theorem IsLeafConnecting.of_reticCount_eq_zero (N : RawUnrootedNetwork n V)
    (hr : N.reticCount = 0) : N.IsLeafConnecting :=
  IsLeafConnecting.of_isTree N (N.reticCount_eq_zero_iff_isTree.mp hr)

end LeafConnecting

/-! ### 3. Isomorphisms of Concrete Unrooted Networks -/

/-- Leaf-label-preserving graph isomorphism between concrete unrooted networks. -/
structure Iso {n : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (N₁ : RawUnrootedNetwork n V) (N₂ : RawUnrootedNetwork n W) where
  /-- Underlying simple graph isomorphism. -/
  toSimpleGraphIso : N₁.adj ≃g N₂.adj
  /-- Preservation of leaf labels. -/
  leafLab_map : ∀ v : V, N₂.leafLab (toSimpleGraphIso v) = N₁.leafLab v

namespace Iso

variable {n : ℕ} {V W U : Type*} [Fintype V] [Fintype W] [Fintype U]

/-- Reflexive isomorphism. -/
def refl (N : RawUnrootedNetwork n V) : Iso N N where
  toSimpleGraphIso := SimpleGraph.Iso.refl
  leafLab_map _ := rfl

/-- Symmetric isomorphism. -/
def symm {N₁ : RawUnrootedNetwork n V} {N₂ : RawUnrootedNetwork n W} (φ : Iso N₁ N₂) :
    Iso N₂ N₁ where
  toSimpleGraphIso := φ.toSimpleGraphIso.symm
  leafLab_map w := by
    have h := φ.leafLab_map (φ.toSimpleGraphIso.symm w)
    rw [φ.toSimpleGraphIso.apply_symm_apply] at h; exact h.symm

/-- Transitive composition of isomorphisms. -/
def trans {N₁ : RawUnrootedNetwork n V} {N₂ : RawUnrootedNetwork n W}
    {N₃ : RawUnrootedNetwork n U} (φ : Iso N₁ N₂) (ψ : Iso N₂ N₃) : Iso N₁ N₃ where
  toSimpleGraphIso := φ.toSimpleGraphIso.trans ψ.toSimpleGraphIso
  leafLab_map v := (ψ.leafLab_map (φ.toSimpleGraphIso v)).trans (φ.leafLab_map v)

/-- Isomorphic concrete unrooted networks have equal reticulation counts. -/
theorem reticCount_eq {N₁ : RawUnrootedNetwork n V} {N₂ : RawUnrootedNetwork n W}
    (φ : Iso N₁ N₂) : N₁.reticCount = N₂.reticCount := by
  classical
  rw [N₁.reticCount_eq, N₂.reticCount_eq, φ.toSimpleGraphIso.card_edgeFinset_eq,
    Fintype.card_congr φ.toSimpleGraphIso.toEquiv]

private lemma isLeafConnecting_of_iso {N₁ : RawUnrootedNetwork n V}
    {N₂ : RawUnrootedNetwork n W} (φ : Iso N₁ N₂) (h : N₁.IsLeafConnecting) :
    N₂.IsLeafConnecting := by
  intro e he
  refine Sym2.inductionOn e (fun u₂ v₂ huv₂ ↦ ?_) he
  change N₂.adj.Adj u₂ v₂ at huv₂
  let u₁ := φ.toSimpleGraphIso.symm u₂
  let v₁ := φ.toSimpleGraphIso.symm v₂
  obtain ⟨x₁, y₁, hx₁, hy₁, p, hp, hep⟩ :=
    h s(u₁, v₁) (φ.toSimpleGraphIso.symm.map_rel_iff.mpr huv₂)
  refine ⟨φ.toSimpleGraphIso x₁, φ.toSimpleGraphIso y₁, ?_, ?_,
    p.map φ.toSimpleGraphIso.toHom, hp.map φ.toSimpleGraphIso.injective, ?_⟩
  · rwa [φ.leafLab_map]
  · rwa [φ.leafLab_map]
  · rw [Walk.edges_map]; exact List.mem_map.mpr ⟨s(u₁, v₁), hep, by simp [u₁, v₁]⟩

/-- Leaf-connectingness is invariant under isomorphism. -/
theorem isLeafConnecting_iff {N₁ : RawUnrootedNetwork n V} {N₂ : RawUnrootedNetwork n W}
    (φ : Iso N₁ N₂) : N₁.IsLeafConnecting ↔ N₂.IsLeafConnecting :=
  ⟨isLeafConnecting_of_iso φ, isLeafConnecting_of_iso φ.symm⟩

private lemma mapEquiv_degree {V W : Type*} {G : SimpleGraph V} (e : V ≃ W) (w : W)
    [Fintype ((G.map e).neighborSet w)] [Fintype (G.neighborSet (e.symm w))] :
    (G.map e).degree w = G.degree (e.symm w) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ e.symm x) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.map_adj'] at hx
    obtain ⟨_, u, v, huv, huw, rfl⟩ := hx
    rw [SimpleGraph.mem_neighborFinset, e.symm_apply_apply, ← huw, e.symm_apply_apply]
    exact huv
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    refine ⟨e y, ?_, e.symm_apply_apply y⟩
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.map_adj']
    exact ⟨fun h ↦ hy.ne (e.symm_apply_eq.mpr h), e.symm w, y, hy, e.apply_symm_apply w, rfl⟩

/-- Transport a concrete unrooted network along a vertex equivalence `e : V ≃ W`. -/
def mapEquiv (N : RawUnrootedNetwork n V) (e : V ≃ W) : RawUnrootedNetwork n W where
  adj := N.adj.map e
  leafLab w := N.leafLab (e.symm w)
  connected :=
    { preconnected := (SimpleGraph.Iso.map e N.adj).preconnected_iff.mp N.connected.preconnected
      nonempty := Nonempty.map e N.nonempty }
  leaf_iff_degree_one w := by
    classical
    convert N.leaf_iff_degree_one (e.symm w) using 2
    convert mapEquiv_degree e w
  internal_three_le_degree w hw := by
    classical
    convert N.internal_three_le_degree (e.symm w) hw using 2
    convert mapEquiv_degree e w
  binary_degree w := by
    classical
    convert N.binary_degree (e.symm w) using 2
    convert mapEquiv_degree e w
  leafLab_le w := N.leafLab_le (e.symm w)
  existsUnique_leafLab k hk1 hkn := by
    obtain ⟨v, hv, huniq⟩ := N.existsUnique_leafLab k hk1 hkn
    refine ⟨e v, ?_, fun w hw ↦ (Equiv.symm_apply_eq e).mp (huniq _ hw)⟩
    dsimp only; rwa [e.symm_apply_apply]

/-- Canonical isomorphism between `N` and `mapEquiv N e`. -/
def mapEquivIso (N : RawUnrootedNetwork n V) (e : V ≃ W) : Iso N (mapEquiv N e) where
  toSimpleGraphIso := SimpleGraph.Iso.map e N.adj
  leafLab_map v := by change N.leafLab (e.symm (e v)) = N.leafLab v; rw [e.symm_apply_apply]

end Iso

end RawUnrootedNetwork

/-! ### 4. Quotient Isomorphism Classes -/

section QuotientClasses

/-- Setoid of concrete unrooted networks on `Fin (2 * n + 2 * r - 2)` with `r` reticulations
modulo leaf-preserving graph isomorphism. -/
def unrootedNetworkSetoid (n r : ℕ) :
    Setoid {N : RawUnrootedNetwork n (Fin (2 * n + 2 * r - 2)) // N.reticCount = r} where
  r N₁ N₂ := Nonempty (RawUnrootedNetwork.Iso N₁.1 N₂.1)
  iseqv :=
    ⟨fun N ↦ ⟨RawUnrootedNetwork.Iso.refl N.1⟩, fun ⟨φ⟩ ↦ ⟨φ.symm⟩,
     fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩

/-- The finite type of isomorphism classes of unrooted binary phylogenetic networks with `n` leaves
and reticulation number `r` (`\mathcal{N}^{\mathrm{u}}_{n,r}`). -/
def UnrootedNetwork (n r : ℕ) : Type := Quotient (unrootedNetworkSetoid n r)

/-- Canonical `Finite` instance on `UnrootedNetwork n r`. -/
noncomputable instance instFiniteUnrootedNetwork (n r : ℕ) : Finite (UnrootedNetwork n r) := by
  let S := {N : RawUnrootedNetwork n (Fin (2 * n + 2 * r - 2)) // N.reticCount = r}
  have hfinS : Finite S := by
    let emb : S → SimpleGraph (Fin (2 * n + 2 * r - 2)) ×
        (Fin (2 * n + 2 * r - 2) → Fin (n + 1)) :=
      fun N ↦ ⟨N.1.adj, fun v ↦ ⟨N.1.leafLab v, Nat.lt_succ_of_le (N.1.leafLab_le v)⟩⟩
    refine Finite.of_injective emb fun N₁ N₂ heq ↦ Subtype.ext (RawUnrootedNetwork.ext
      (congrArg Prod.fst heq)
      (funext fun v ↦ congrArg Fin.val (congrFun (congrArg Prod.snd heq) v)))
  exact Quotient.finite (unrootedNetworkSetoid n r)

/-- Noncomputable `Fintype` instance on `UnrootedNetwork n r`. -/
noncomputable instance instFintypeUnrootedNetwork (n r : ℕ) : Fintype (UnrootedNetwork n r) :=
  Fintype.ofFinite _

/-- The finite type of isomorphism classes of unrooted binary phylogenetic trees on `n` leaves
(`\mathcal{T}^{\mathrm{u}}_n`), realized as unrooted networks with `0` reticulations. -/
abbrev UnrootedTree (n : ℕ) : Type := UnrootedNetwork n 0

/-- Embed any concrete unrooted network `N` on `[Fintype V]` with `N.reticCount = r` into
`UnrootedNetwork n r`. -/
noncomputable def UnrootedNetwork.mk {n r : ℕ} {V : Type*} [Fintype V]
    (N : RawUnrootedNetwork n V) (hr : N.reticCount = r) : UnrootedNetwork n r :=
  let e : V ≃ Fin (2 * n + 2 * r - 2) :=
    Fintype.equivFinOfCardEq (by rw [N.card_vertices_eq, hr])
  let N' := RawUnrootedNetwork.Iso.mapEquiv N e
  have hr' : N'.reticCount = r :=
    ((RawUnrootedNetwork.Iso.mapEquivIso N e).reticCount_eq).symm.trans hr
  Quotient.mk (unrootedNetworkSetoid n r) ⟨N', hr'⟩

theorem UnrootedNetwork.mk_eq_mk_iff {n r : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {N₁ : RawUnrootedNetwork n V} (hr₁ : N₁.reticCount = r)
    {N₂ : RawUnrootedNetwork n W} (hr₂ : N₂.reticCount = r) :
    UnrootedNetwork.mk N₁ hr₁ = UnrootedNetwork.mk N₂ hr₂ ↔
      Nonempty (RawUnrootedNetwork.Iso N₁ N₂) := by
  dsimp only [UnrootedNetwork, UnrootedNetwork.mk]; rw [Quotient.eq]
  change Nonempty (RawUnrootedNetwork.Iso (RawUnrootedNetwork.Iso.mapEquiv N₁ _)
    (RawUnrootedNetwork.Iso.mapEquiv N₂ _)) ↔ Nonempty (RawUnrootedNetwork.Iso N₁ N₂)
  exact ⟨fun ⟨φ⟩ ↦ ⟨(RawUnrootedNetwork.Iso.mapEquivIso N₁ _).trans
      (φ.trans (RawUnrootedNetwork.Iso.mapEquivIso N₂ _).symm)⟩,
    fun ⟨ψ⟩ ↦ ⟨(RawUnrootedNetwork.Iso.mapEquivIso N₁ _).symm.trans
      (ψ.trans (RawUnrootedNetwork.Iso.mapEquivIso N₂ _))⟩⟩

/-- Concrete representative of an isomorphism class `N : UnrootedNetwork n r`. -/
noncomputable def UnrootedNetwork.rep {n r : ℕ} (N : UnrootedNetwork n r) :
    {R : RawUnrootedNetwork n (Fin (2 * n + 2 * r - 2)) // R.reticCount = r} :=
  Quotient.out N

@[simp]
theorem UnrootedNetwork.mk_rep {n r : ℕ} (N : UnrootedNetwork n r) :
    UnrootedNetwork.mk N.rep.1 N.rep.2 = N := by
  have hq : Quotient.mk (unrootedNetworkSetoid n r) N.rep = N := Quotient.out_eq N
  conv_rhs => rw [← hq]
  dsimp only [UnrootedNetwork, UnrootedNetwork.mk]; rw [Quotient.eq]
  exact ⟨(RawUnrootedNetwork.Iso.mapEquivIso N.rep.1 _).symm⟩

theorem UnrootedNetwork.mk_rep_out {n r : ℕ} {V : Type*} [Fintype V]
    {N : RawUnrootedNetwork n V} (hr : N.reticCount = r) :
    Nonempty (RawUnrootedNetwork.Iso N (UnrootedNetwork.mk N hr).rep.1) :=
  (UnrootedNetwork.mk_eq_mk_iff hr (UnrootedNetwork.mk N hr).rep.2).mp
    (UnrootedNetwork.mk_rep (UnrootedNetwork.mk N hr)).symm

/-- Leaf-connecting predicate lifted to isomorphism classes of unrooted networks. -/
def UnrootedNetwork.IsLeafConnecting {n r : ℕ} (N : UnrootedNetwork n r) : Prop :=
  Quotient.liftOn N (fun N₀ ↦ N₀.1.IsLeafConnecting)
    (fun _ _ ⟨φ⟩ ↦ propext φ.isLeafConnecting_iff)

theorem UnrootedNetwork.isLeafConnecting_mk_iff {n r : ℕ} {V : Type*} [Fintype V]
    {N : RawUnrootedNetwork n V} (hr : N.reticCount = r) :
    (UnrootedNetwork.mk N hr).IsLeafConnecting ↔ N.IsLeafConnecting := by
  change RawUnrootedNetwork.IsLeafConnecting _ ↔ N.IsLeafConnecting
  exact (RawUnrootedNetwork.Iso.mapEquivIso N _).isLeafConnecting_iff.symm

theorem UnrootedNetwork.isLeafConnecting_rep_iff {n r : ℕ} (N : UnrootedNetwork n r) :
    N.IsLeafConnecting ↔ N.rep.1.IsLeafConnecting := by
  conv_lhs => rw [← UnrootedNetwork.mk_rep N]
  exact UnrootedNetwork.isLeafConnecting_mk_iff N.rep.2

/-- Every unrooted binary phylogenetic tree class is leaf-connecting. -/
theorem UnrootedTree.isLeafConnecting {n : ℕ} (T : UnrootedTree n) : T.IsLeafConnecting := by
  rw [UnrootedNetwork.isLeafConnecting_rep_iff]
  exact RawUnrootedNetwork.IsLeafConnecting.of_reticCount_eq_zero T.rep.1 T.rep.2

/-- Isomorphism classes of leaf-connecting unrooted binary phylogenetic networks with `n` leaves
and reticulation number `r`. -/
@[ext]
structure LeafConnectingNetwork (n r : ℕ) : Type where
  /-- Underlying isomorphism class of an unrooted network. -/
  toUnrootedNetwork : UnrootedNetwork n r
  /-- Leaf-connecting condition: every edge lies on a simple path between two leaves. -/
  isLeafConnecting : toUnrootedNetwork.IsLeafConnecting

theorem LeafConnectingNetwork.toUnrootedNetwork_injective (n r : ℕ) :
    Function.Injective (LeafConnectingNetwork.toUnrootedNetwork (n := n) (r := r)) := by
  intro N₁ N₂ h; ext1; exact h

/-- Canonical `Finite` instance on `LeafConnectingNetwork n r`. -/
noncomputable instance instFiniteLeafConnectingNetwork (n r : ℕ) :
    Finite (LeafConnectingNetwork n r) :=
  Finite.of_injective LeafConnectingNetwork.toUnrootedNetwork
    (LeafConnectingNetwork.toUnrootedNetwork_injective n r)

/-- Noncomputable `Fintype` instance on `LeafConnectingNetwork n r`. -/
noncomputable instance instFintypeLeafConnectingNetwork (n r : ℕ) :
    Fintype (LeafConnectingNetwork n r) :=
  Fintype.ofFinite _

/-- Construct a `LeafConnectingNetwork n r` from a concrete leaf-connecting network. -/
noncomputable def LeafConnectingNetwork.ofRaw {n r : ℕ} {V : Type*} [Fintype V]
    (N : RawUnrootedNetwork n V) (hr : N.reticCount = r) (hlc : N.IsLeafConnecting) :
    LeafConnectingNetwork n r :=
  ⟨UnrootedNetwork.mk N hr, (UnrootedNetwork.isLeafConnecting_mk_iff hr).mpr hlc⟩

/-- Concrete representative of a leaf-connecting unrooted network class. -/
noncomputable def LeafConnectingNetwork.rep {n r : ℕ} (N : LeafConnectingNetwork n r) :
    {R : RawUnrootedNetwork n (Fin (2 * n + 2 * r - 2)) // R.reticCount = r} :=
  N.toUnrootedNetwork.rep

/-- Every unrooted tree class defines a `0`-reticulation leaf-connecting network. -/
noncomputable def UnrootedTree.toLeafConnecting {n : ℕ} (T : UnrootedTree n) :
    LeafConnectingNetwork n 0 :=
  ⟨T, T.isLeafConnecting⟩

end QuotientClasses

/-! ### 5. Subdivisions and Displaying -/

namespace RawUnrootedNetwork

/-- A concrete unrooted network `N` displays a concrete unrooted tree `T` if `N` contains a
subdivision of `T`: an injection `ι` preserving leaf labels and pairwise internally vertex-disjoint
simple paths `ι u :: mid h ++ [ι v]` for every undirected edge `s(u, v)` of `T` (satisfying
`mid h.symm = (mid h).reverse`), whose internal vertices are unlabelled and outside
`Set.range ι`. -/
def Displays {n : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (N : RawUnrootedNetwork n V) (T : RawUnrootedNetwork n W) : Prop :=
  ∃ (ι : W → V) (mid : ∀ ⦃u v : W⦄, T.adj.Adj u v → List V),
    Function.Injective ι ∧
    (∀ w : W, N.leafLab (ι w) = T.leafLab w) ∧
    (∀ ⦃u v : W⦄ (h : T.adj.Adj u v), (ι u :: mid h ++ [ι v]).IsChain N.adj.Adj) ∧
    (∀ ⦃u v : W⦄ (h : T.adj.Adj u v), (ι u :: mid h ++ [ι v]).Nodup) ∧
    (∀ ⦃u v : W⦄ (h : T.adj.Adj u v), mid h.symm = (mid h).reverse) ∧
    (∀ ⦃u v : W⦄ (h : T.adj.Adj u v) (z : V), z ∈ mid h →
      N.leafLab z = 0 ∧ z ∉ Set.range ι) ∧
    (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : T.adj.Adj u₁ v₁) (h₂ : T.adj.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → (mid h₁).Disjoint (mid h₂))

lemma displays_def {n : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (N : RawUnrootedNetwork n V) (T : RawUnrootedNetwork n W) :
    N.Displays T ↔ ∃ (ι : W → V) (mid : ∀ ⦃u v : W⦄, T.adj.Adj u v → List V),
      Function.Injective ι ∧ (∀ w : W, N.leafLab (ι w) = T.leafLab w) ∧
      (∀ ⦃u v : W⦄ (h : T.adj.Adj u v), (ι u :: mid h ++ [ι v]).IsChain N.adj.Adj) ∧
      (∀ ⦃u v : W⦄ (h : T.adj.Adj u v), (ι u :: mid h ++ [ι v]).Nodup) ∧
      (∀ ⦃u v : W⦄ (h : T.adj.Adj u v), mid h.symm = (mid h).reverse) ∧
      (∀ ⦃u v : W⦄ (h : T.adj.Adj u v) (z : V), z ∈ mid h → N.leafLab z = 0 ∧ z ∉ Set.range ι) ∧
      (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : T.adj.Adj u₁ v₁) (h₂ : T.adj.Adj u₂ v₂),
        s(u₁, v₁) ≠ s(u₂, v₂) → (mid h₁).Disjoint (mid h₂)) :=
  by rfl

/-- Every concrete unrooted network displays itself. -/
theorem Displays.refl {n : ℕ} {V : Type*} [Fintype V] (N : RawUnrootedNetwork n V) :
    N.Displays N :=
  ⟨id, fun _ _ _ ↦ [], Function.injective_id, fun _ ↦ rfl, fun _ _ h ↦ by simp [h],
    fun _ _ h ↦ by simp [h.ne], fun _ _ _ ↦ by simp, fun _ _ _ _ hz ↦ by simp at hz,
    fun _ _ _ _ _ _ _ ↦ by simp⟩

private lemma isChain_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    {f : α → β} (hf : ∀ ⦃a b⦄, r a b → s (f a) (f b)) {l : List α} (hl : l.IsChain r) :
    (l.map f).IsChain s := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [List.isChain_cons_cons] at hl
      rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
      exact ⟨hf hl.1, ih hl.2⟩

private lemma displays_of_iso {n : ℕ} {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W₁] [Fintype W₂]
    {N₁ : RawUnrootedNetwork n V₁} {N₂ : RawUnrootedNetwork n V₂} (φN : Iso N₁ N₂)
    {T₁ : RawUnrootedNetwork n W₁} {T₂ : RawUnrootedNetwork n W₂} (φT : Iso T₁ T₂)
    (hdisp : N₁.Displays T₁) : N₂.Displays T₂ := by
  rcases hdisp with ⟨ι, mid, hinj, hlab, hch, hnd, hsymm, hmid, hdisj⟩
  refine ⟨fun w ↦ φN.toSimpleGraphIso (ι (φT.toSimpleGraphIso.symm w)),
    fun u v huv ↦ (mid (φT.toSimpleGraphIso.symm.map_rel_iff.mpr huv)).map φN.toSimpleGraphIso,
    φN.toSimpleGraphIso.injective.comp (hinj.comp φT.toSimpleGraphIso.symm.injective),
    fun w ↦ by rw [φN.leafLab_map, hlab, ← φT.leafLab_map, φT.toSimpleGraphIso.apply_symm_apply],
    fun u v huv ↦ by
      simpa [List.map_cons, List.map_append] using isChain_map
        (fun a b hab ↦ φN.toSimpleGraphIso.map_rel_iff.mpr hab)
        (hch (φT.toSimpleGraphIso.symm.map_rel_iff.mpr huv)),
    fun u v huv ↦ by
      simpa [List.map_cons, List.map_append] using
        (hnd (φT.toSimpleGraphIso.symm.map_rel_iff.mpr huv)).map φN.toSimpleGraphIso.injective,
    fun u v huv ↦ by
      dsimp only; rw [hsymm (φT.toSimpleGraphIso.symm.map_rel_iff.mpr huv), List.map_reverse],
    fun u v huv z hz ↦ by
      obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.mp hz
      obtain ⟨hz₀_lab, hz₀_rng⟩ := hmid (φT.toSimpleGraphIso.symm.map_rel_iff.mpr huv) z₀ hz₀
      exact ⟨(φN.leafLab_map z₀).trans hz₀_lab, fun ⟨w, hw⟩ ↦
        hz₀_rng ⟨φT.toSimpleGraphIso.symm w, φN.toSimpleGraphIso.injective hw⟩⟩,
    fun u₁ v₁ u₂ v₂ h₁ h₂ hne ↦ List.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      obtain ⟨z₁, hz₁', rfl⟩ := List.mem_map.mp hz₁
      obtain ⟨z₂, hz₂', hzeq⟩ := List.mem_map.mp hz₂
      obtain rfl := φN.toSimpleGraphIso.injective hzeq
      have hne' : s(φT.toSimpleGraphIso.symm u₁, φT.toSimpleGraphIso.symm v₁) ≠
          s(φT.toSimpleGraphIso.symm u₂, φT.toSimpleGraphIso.symm v₂) := fun heq ↦ hne <|
        Sym2.map.injective φT.toSimpleGraphIso.symm.injective (by simpa [Sym2.map_mk] using heq)
      exact List.disjoint_left.mp (hdisj _ _ hne') hz₁' hz₂'⟩

/-- The tree-display relation is invariant under network and tree isomorphisms. -/
theorem Iso.displays_iff {n : ℕ} {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W₁] [Fintype W₂]
    {N₁ : RawUnrootedNetwork n V₁} {N₂ : RawUnrootedNetwork n V₂} (φN : Iso N₁ N₂)
    {T₁ : RawUnrootedNetwork n W₁} {T₂ : RawUnrootedNetwork n W₂} (φT : Iso T₁ T₂) :
    N₁.Displays T₁ ↔ N₂.Displays T₂ :=
  ⟨displays_of_iso φN φT, displays_of_iso φN.symm φT.symm⟩

end RawUnrootedNetwork

/-- Isomorphism-class tree-display relation: `N` displays `T`. -/
def UnrootedNetwork.Displays {n r : ℕ} (N : UnrootedNetwork n r) (T : UnrootedTree n) : Prop :=
  Quotient.liftOn₂ N T (fun N₀ T₀ ↦ N₀.1.Displays T₀.1)
    (fun _ _ _ _ ⟨φN⟩ ⟨φT⟩ ↦ propext (RawUnrootedNetwork.Iso.displays_iff φN φT))

theorem UnrootedNetwork.displays_mk_iff {n r : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {N : RawUnrootedNetwork n V} (hr : N.reticCount = r)
    {T : RawUnrootedNetwork n W} (hT : T.reticCount = 0) :
    (UnrootedNetwork.mk N hr).Displays (UnrootedNetwork.mk T hT) ↔ N.Displays T :=
  RawUnrootedNetwork.Iso.displays_iff (RawUnrootedNetwork.Iso.mapEquivIso N _).symm
    (RawUnrootedNetwork.Iso.mapEquivIso T _).symm

theorem UnrootedNetwork.displays_rep_iff {n r : ℕ} (N : UnrootedNetwork n r) (T : UnrootedTree n) :
    N.Displays T ↔ N.rep.1.Displays T.rep.1 := by
  conv_lhs => rw [← UnrootedNetwork.mk_rep N, ← UnrootedNetwork.mk_rep T]
  exact UnrootedNetwork.displays_mk_iff N.rep.2 T.rep.2

/-- Every unrooted binary phylogenetic tree displays itself. -/
theorem UnrootedTree.displays_self {n : ℕ} (T : UnrootedTree n) : T.Displays T := by
  rw [UnrootedNetwork.displays_rep_iff]; exact RawUnrootedNetwork.Displays.refl T.rep.1

/-- Tree-display relation on leaf-connecting unrooted networks. -/
def LeafConnectingNetwork.Displays {n r : ℕ} (N : LeafConnectingNetwork n r)
    (T : UnrootedTree n) : Prop :=
  N.toUnrootedNetwork.Displays T

lemma LeafConnectingNetwork.displays_def {n r : ℕ} (N : LeafConnectingNetwork n r)
    (T : UnrootedTree n) : N.Displays T ↔ N.toUnrootedNetwork.Displays T := by rfl

theorem LeafConnectingNetwork.displays_ofRaw_iff {n r : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {N : RawUnrootedNetwork n V} (hr : N.reticCount = r) (hlc : N.IsLeafConnecting)
    {T : RawUnrootedNetwork n W} (hT : T.reticCount = 0) :
    (LeafConnectingNetwork.ofRaw N hr hlc).Displays (UnrootedNetwork.mk T hT) ↔ N.Displays T :=
  UnrootedNetwork.displays_mk_iff hr hT

/-! ### 6. Reticulation-Number Monotonicity (`3 ≤ n`) -/

section SubdivideRetic

private lemma exists_two_edges_on_leaf_path {n : ℕ} {V : Type*} [Fintype V]
    (hn : 3 ≤ n) (N : RawUnrootedNetwork n V) :
    ∃ (x y : V) (p : N.adj.Walk x y) (a₁ b₁ a₂ b₂ : V),
      N.leafLab x ≠ 0 ∧ N.leafLab y ≠ 0 ∧ p.IsPath ∧ N.adj.Adj a₁ b₁ ∧ N.adj.Adj a₂ b₂ ∧
      s(a₁, b₁) ∈ p.edges ∧ s(a₂, b₂) ∈ p.edges ∧ s(a₁, b₁) ≠ s(a₂, b₂) := by
  classical
  obtain ⟨x, hx1, -⟩ := N.existsUnique_leafLab 1 (by omega) (by omega)
  obtain ⟨y, hy2, -⟩ := N.existsUnique_leafLab 2 (by omega) (by omega)
  obtain ⟨z, hz3, -⟩ := N.existsUnique_leafLab 3 (by omega) (by omega)
  have hne_xy : x ≠ y := fun h ↦ by rw [h] at hx1; omega
  have hne_xz : x ≠ z := fun h ↦ by rw [h] at hx1; omega
  have hne_yz : y ≠ z := fun h ↦ by rw [h] at hy2; omega
  have hxl : N.leafLab x ≠ 0 := by omega
  have hyl : N.leafLab y ≠ 0 := by omega
  obtain ⟨p, hp⟩ := (N.connected x y).exists_isPath
  by_cases hlen1 : p.length = 1
  · have hxy : N.adj.Adj x y := Walk.adj_of_length_eq_one hlen1
    obtain ⟨q, hq⟩ := (N.connected x z).exists_isPath
    obtain ⟨w₁, hxz, q₁, hq_eq⟩ := Walk.exists_eq_cons_of_ne hne_xz q
    have hux := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp
      ((N.leafLab_ne_zero_iff_degree_eq_one x).mp hxl)
    have hw1 : w₁ = y := hux.unique hxz hxy
    obtain ⟨w₂, hyw, q₂, hq1_eq⟩ := Walk.exists_eq_cons_of_ne (hw1 ▸ hne_yz) q₁
    have huy := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp
      ((N.leafLab_ne_zero_iff_degree_eq_one y).mp hyl)
    have hw2 : w₂ = x := huy.unique (hw1 ▸ hyw) hxy.symm
    have hx_mem : x ∈ q₁.support := by
      rw [hq1_eq, Walk.support_cons]
      exact List.mem_cons_of_mem w₁ (by rw [← hw2]; exact Walk.start_mem_support q₂)
    rw [hq_eq] at hq
    exact absurd hx_mem ((Walk.cons_isPath_iff hxz q₁).mp hq).2
  · obtain ⟨w, h₁, p₁, hp_eq⟩ := Walk.exists_eq_cons_of_ne hne_xy p
    rw [hp_eq] at hp
    have hwy : w ≠ y := by
      intro h; subst h
      cases p₁ with
      | nil => exact hlen1 (by simp [hp_eq])
      | @cons _ z' _ hz q' =>
        have hnd : (Walk.cons hz q').support.Nodup := hp.of_cons.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (Walk.end_mem_support q')
    obtain ⟨u, h₂, q, hp₁_eq⟩ := Walk.exists_eq_cons_of_ne hwy p₁
    rw [hp₁_eq] at hp
    have hne_xu : x ≠ u := fun h ↦
      ((Walk.cons_isPath_iff h₁ (Walk.cons h₂ q)).mp hp).2
        (List.mem_cons_of_mem w (by rw [h]; exact Walk.start_mem_support q))
    have hne_edge : s(x, w) ≠ s(w, u) := fun heq ↦ by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hxw, _⟩ | ⟨hxu, _⟩ <;> [exact h₁.ne hxw; exact hne_xu hxu]
    exact ⟨x, y, Walk.cons h₁ (Walk.cons h₂ q), x, w, w, u, hxl, hyl, hp, h₁, h₂,
      List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, hne_edge⟩

private def subdivideAdj {V : Type*} (G : SimpleGraph V) (a₁ b₁ a₂ b₂ : V) :
    SimpleGraph (V ⊕ Bool) where
  Adj
  | .inl u, .inl v => G.Adj u v ∧ s(u, v) ≠ s(a₁, b₁) ∧ s(u, v) ≠ s(a₂, b₂)
  | .inl u, .inr false => u = a₁ ∨ u = b₁
  | .inr false, .inl u => u = a₁ ∨ u = b₁
  | .inl u, .inr true => u = a₂ ∨ u = b₂
  | .inr true, .inl u => u = a₂ ∨ u = b₂
  | .inr false, .inr true => True
  | .inr true, .inr false => True
  | .inr _, .inr _ => False
  symm := ⟨by
    rintro (u | (_ | _)) (v | (_ | _)) h <;> simp only [Sym2.eq_swap] at h ⊢
    · exact ⟨h.1.symm, h.2.1, h.2.2⟩
    all_goals exact h⟩
  loopless := ⟨by
    rintro (u | (_ | _)) h
    · exact G.ne_of_adj h.1 rfl
    all_goals exact h⟩

private lemma sym2_cancel_left {α : Type*} {v w₁ w₂ : α} (h : s(v, w₁) = s(v, w₂)) :
    w₁ = w₂ := by
  rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨rfl, rfl⟩ <;> [exact h; rfl]

private lemma subdivideAdj_degree_inl {V : Type*} {G : SimpleGraph V} {a₁ b₁ a₂ b₂ : V}
    (h₁ : G.Adj a₁ b₁) (h₂ : G.Adj a₂ b₂) (hne : s(a₁, b₁) ≠ s(a₂, b₂)) (v : V)
    [Fintype (G.neighborSet v)] [Fintype ((subdivideAdj G a₁ b₁ a₂ b₂).neighborSet (.inl v))] :
    (subdivideAdj G a₁ b₁ a₂ b₂).degree (.inl v) = G.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let f : V → V ⊕ Bool := fun w ↦
    if s(v, w) = s(a₁, b₁) then .inr false else if s(v, w) = s(a₂, b₂) then .inr true else .inl w
  refine (Finset.card_bij (fun w _ ↦ f w) ?_ ?_ ?_).symm
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢; dsimp only [f]
    split_ifs with hs₁ hs₂
    · exact Sym2.mem_iff.mp (hs₁ ▸ Sym2.mem_mk_left v w)
    · exact Sym2.mem_iff.mp (hs₂ ▸ Sym2.mem_mk_left v w)
    · exact ⟨hw, hs₁, hs₂⟩
  · intro w₁ _ w₂ _ heq
    by_cases h1 : s(v, w₁) = s(a₁, b₁) <;> by_cases h2 : s(v, w₂) = s(a₁, b₁)
    · exact sym2_cancel_left (h1.trans h2.symm)
    · dsimp only [f] at heq; rw [ite_eq_left h1, ite_eq_right h2] at heq
      by_cases h2' : s(v, w₂) = s(a₂, b₂)
      · rw [ite_eq_left h2'] at heq; cases heq
      · rw [ite_eq_right h2'] at heq; cases heq
    · dsimp only [f] at heq; rw [ite_eq_right h1, ite_eq_left h2] at heq
      by_cases h1' : s(v, w₁) = s(a₂, b₂)
      · rw [ite_eq_left h1'] at heq; cases heq
      · rw [ite_eq_right h1'] at heq; cases heq
    · dsimp only [f] at heq; rw [ite_eq_right h1, ite_eq_right h2] at heq
      by_cases h1' : s(v, w₁) = s(a₂, b₂) <;> by_cases h2' : s(v, w₂) = s(a₂, b₂)
      · exact sym2_cancel_left (h1'.trans h2'.symm)
      · rw [ite_eq_left h1', ite_eq_right h2'] at heq; cases heq
      · rw [ite_eq_right h1', ite_eq_left h2'] at heq; cases heq
      · rw [ite_eq_right h1', ite_eq_right h2'] at heq; exact Sum.inl.inj heq
  · rintro (w | (_ | _)) hx <;> rw [SimpleGraph.mem_neighborFinset] at hx
    · refine ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hx.1, ?_⟩
      dsimp only [f]; rw [ite_eq_right hx.2.1, ite_eq_right hx.2.2]
    · let w := if v = a₁ then b₁ else a₁
      have hw : G.Adj v w := by rcases hx with rfl | rfl <;> simp [w, h₁, h₁.symm, h₁.ne.symm]
      have hs : s(v, w) = s(a₁, b₁) := by
        rcases hx with rfl | rfl <;> simp [w, Sym2.eq_swap, h₁.ne.symm]
      refine ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw, ?_⟩
      dsimp only [f]; rw [ite_eq_left hs]
    · let w := if v = a₂ then b₂ else a₂
      have hw : G.Adj v w := by rcases hx with rfl | rfl <;> simp [w, h₂, h₂.symm, h₂.ne.symm]
      have hs : s(v, w) = s(a₂, b₂) := by
        rcases hx with rfl | rfl <;> simp [w, Sym2.eq_swap, h₂.ne.symm]
      have hs1 : s(v, w) ≠ s(a₁, b₁) := hs ▸ hne.symm
      refine ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw, ?_⟩
      dsimp only [f]; rw [ite_eq_right hs1, ite_eq_left hs]

private lemma subdivideAdj_degree_inr {V : Type*} {G : SimpleGraph V} {a₁ b₁ a₂ b₂ : V}
    (h₁ : G.Adj a₁ b₁) (h₂ : G.Adj a₂ b₂) (b : Bool)
    [Fintype ((subdivideAdj G a₁ b₁ a₂ b₂).neighborSet (.inr b))] :
    (subdivideAdj G a₁ b₁ a₂ b₂).degree (.inr b) = 3 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases b
  · have heq : (subdivideAdj G a₁ b₁ a₂ b₂).neighborFinset (.inr false) =
        {.inl a₁, .inl b₁, .inr true} := by
      ext x; rw [SimpleGraph.mem_neighborFinset]
      rcases x with u | (_ | _) <;> simp [subdivideAdj]
    rw [heq, Finset.card_insert_of_notMem (by simp [h₁.ne]),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  · have heq : (subdivideAdj G a₁ b₁ a₂ b₂).neighborFinset (.inr true) =
        {.inl a₂, .inl b₂, .inr false} := by
      ext x; rw [SimpleGraph.mem_neighborFinset]
      rcases x with u | (_ | _) <;> simp [subdivideAdj]
    rw [heq, Finset.card_insert_of_notMem (by simp [h₂.ne]),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]

private def stepMid {V : Type*} [DecidableEq V] (a₁ b₁ a₂ b₂ x y : V) : List (V ⊕ Bool) :=
  if s(x, y) = s(a₁, b₁) then [.inr false]
  else if s(x, y) = s(a₂, b₂) then [.inr true] else []

private def expandMid {V : Type*} [DecidableEq V] (a₁ b₁ a₂ b₂ : V) :
    V → List V → V → List (V ⊕ Bool)
  | u, [], v => stepMid a₁ b₁ a₂ b₂ u v
  | u, z :: rest, v => stepMid a₁ b₁ a₂ b₂ u z ++ [.inl z] ++ expandMid a₁ b₁ a₂ b₂ z rest v

private def AdjInList {V : Type*} (e : Sym2 V) : List V → Prop
  | x :: y :: rest => s(x, y) = e ∨ AdjInList e (y :: rest)
  | _ => False

private lemma mem_of_adjInList {V : Type*} {x y : V} {L : List V}
    (h : AdjInList s(x, y) L) : x ∈ L ∧ y ∈ L := by
  induction L with
  | nil => exact False.elim h
  | cons a t ih =>
    cases t with
    | nil => exact False.elim h
    | cons b rest =>
      rcases h with heq | ht
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · obtain ⟨hx, hy⟩ := ih ht; exact ⟨List.mem_cons_of_mem a hx, List.mem_cons_of_mem a hy⟩

private lemma adjInList_iff_mem_edges {V : Type*} {G : SimpleGraph V}
    {x y : V} (p : G.Walk x y) (e : Sym2 V) : AdjInList e p.support ↔ e ∈ p.edges := by
  induction p with
  | nil => simp [AdjInList]
  | @cons u v w h q ih =>
    cases q with
    | nil => simp [AdjInList, eq_comm]
    | cons h₂ q₂ =>
      rw [Walk.support_cons, Walk.support_cons, AdjInList, ← Walk.support_cons h₂ q₂, ih]
      conv_rhs => rw [Walk.edges_cons, List.mem_cons]
      rw [or_congr_left eq_comm]

private lemma mem_expandMid_inl_iff {V : Type*} [DecidableEq V] {a₁ b₁ a₂ b₂ : V}
    (u : V) (l : List V) (v z : V) : Sum.inl z ∈ expandMid a₁ b₁ a₂ b₂ u l v ↔ z ∈ l := by
  induction l generalizing u with
  | nil => simp [expandMid, stepMid]; split_ifs <;> simp
  | cons w rest ih =>
    simp only [expandMid, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ih]
    constructor
    · rintro ((h | h) | h)
      · exfalso; dsimp only [stepMid] at h; split_ifs at h <;> simp at h
      · exact Or.inl (Sum.inl.inj h)
      · exact Or.inr h
    · rintro (rfl | hz) <;> [exact Or.inl (Or.inr rfl); exact Or.inr hz]

private lemma mem_stepMid_inr_false_iff {V : Type*} [DecidableEq V] (a₁ b₁ a₂ b₂ x y : V) :
    Sum.inr false ∈ stepMid a₁ b₁ a₂ b₂ x y ↔ s(x, y) = s(a₁, b₁) := by
  dsimp only [stepMid]; split_ifs with h1 h2
  · simp [h1]
  · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h h1⟩
  · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h h1⟩

private lemma mem_stepMid_inr_true_iff {V : Type*} [DecidableEq V] {a₁ b₁ a₂ b₂ : V}
    (hne : s(a₁, b₁) ≠ s(a₂, b₂)) (x y : V) :
    Sum.inr true ∈ stepMid a₁ b₁ a₂ b₂ x y ↔ s(x, y) = s(a₂, b₂) := by
  dsimp only [stepMid]; split_ifs with h1 h2
  · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd (h1.symm.trans h) hne⟩
  · simp [h2]
  · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h h2⟩

private lemma mem_expandMid_inr_false_iff {V : Type*} [DecidableEq V] {a₁ b₁ a₂ b₂ : V}
    (u : V) (l : List V) (v : V) :
    Sum.inr false ∈ expandMid a₁ b₁ a₂ b₂ u l v ↔ AdjInList s(a₁, b₁) (u :: l ++ [v]) := by
  induction l generalizing u with
  | nil =>
    rw [expandMid, mem_stepMid_inr_false_iff]
    change s(u, v) = s(a₁, b₁) ↔ AdjInList s(a₁, b₁) [u, v]
    simp only [AdjInList, or_false]
  | cons w rest ih =>
    rw [expandMid, List.mem_append, List.mem_append, mem_stepMid_inr_false_iff, ih]
    simp only [List.mem_singleton, reduceCtorEq, or_false]
    have heq : (u :: w :: rest ++ [v]) = u :: w :: (rest ++ [v]) := by simp
    rw [heq, AdjInList, List.cons_append]

private lemma mem_expandMid_inr_true_iff {V : Type*} [DecidableEq V] {a₁ b₁ a₂ b₂ : V}
    (hne : s(a₁, b₁) ≠ s(a₂, b₂)) (u : V) (l : List V) (v : V) :
    Sum.inr true ∈ expandMid a₁ b₁ a₂ b₂ u l v ↔ AdjInList s(a₂, b₂) (u :: l ++ [v]) := by
  induction l generalizing u with
  | nil =>
    rw [expandMid, mem_stepMid_inr_true_iff hne]
    change s(u, v) = s(a₂, b₂) ↔ AdjInList s(a₂, b₂) [u, v]
    simp only [AdjInList, or_false]
  | cons w rest ih =>
    rw [expandMid, List.mem_append, List.mem_append, mem_stepMid_inr_true_iff hne, ih]
    simp only [List.mem_singleton, reduceCtorEq, or_false]
    have heq : (u :: w :: rest ++ [v]) = u :: w :: (rest ++ [v]) := by simp
    rw [heq, AdjInList, List.cons_append]

private lemma expandMid_append {V : Type*} [DecidableEq V] (a₁ b₁ a₂ b₂ : V)
    (u : V) (l₁ : List V) (w : V) (l₂ : List V) (v : V) :
    expandMid a₁ b₁ a₂ b₂ u (l₁ ++ w :: l₂) v =
      expandMid a₁ b₁ a₂ b₂ u l₁ w ++ [.inl w] ++ expandMid a₁ b₁ a₂ b₂ w l₂ v := by
  induction l₁ generalizing u with
  | nil => simp [expandMid]
  | cons a t ih => simp [expandMid, ih, List.append_assoc]

private lemma stepMid_symm {V : Type*} [DecidableEq V] (a₁ b₁ a₂ b₂ x y : V) :
    stepMid a₁ b₁ a₂ b₂ y x = (stepMid a₁ b₁ a₂ b₂ x y).reverse := by
  dsimp only [stepMid]; rw [Sym2.eq_swap]; split_ifs <;> simp

private lemma expandMid_reverse {V : Type*} [DecidableEq V] (a₁ b₁ a₂ b₂ : V)
    (u : V) (l : List V) (v : V) :
    expandMid a₁ b₁ a₂ b₂ v l.reverse u = (expandMid a₁ b₁ a₂ b₂ u l v).reverse := by
  induction l generalizing u with
  | nil => dsimp only [List.reverse_nil, expandMid]; exact stepMid_symm a₁ b₁ a₂ b₂ u v
  | cons z rest ih =>
    rw [List.reverse_cons, expandMid_append]
    dsimp only [expandMid]
    rw [List.reverse_append, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.append_assoc, ← ih z, stepMid_symm]

private lemma isChain_expandMid {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a₁ b₁ a₂ b₂ : V} (u : V) (l : List V) (v : V) (hc : (u :: l ++ [v]).IsChain G.Adj) :
    (Sum.inl u :: expandMid a₁ b₁ a₂ b₂ u l v ++ [Sum.inl v]).IsChain
      (subdivideAdj G a₁ b₁ a₂ b₂).Adj := by
  induction l generalizing u with
  | nil =>
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
      List.isChain_singleton, and_true] at hc
    dsimp only [expandMid, stepMid]; split_ifs with hs₁ hs₂
    · have hu := Sym2.mem_iff.mp (hs₁ ▸ Sym2.mem_mk_left u v)
      have hv := Sym2.mem_iff.mp (hs₁ ▸ Sym2.mem_mk_right u v)
      simp [subdivideAdj, hu, hv]
    · have hu := Sym2.mem_iff.mp (hs₂ ▸ Sym2.mem_mk_left u v)
      have hv := Sym2.mem_iff.mp (hs₂ ▸ Sym2.mem_mk_right u v)
      simp [subdivideAdj, hu, hv]
    · change ([Sum.inl u, Sum.inl v]).IsChain _
      rw [List.isChain_cons_cons]
      exact ⟨⟨hc, hs₁, hs₂⟩, List.isChain_singleton _⟩
  | cons z rest ih =>
    simp only [List.cons_append, List.isChain_cons_cons] at hc
    have hrest := ih z hc.2
    simp only [List.cons_append] at hrest ⊢
    dsimp only [expandMid, stepMid]; split_ifs with hs₁ hs₂
    · have hu := Sym2.mem_iff.mp (hs₁ ▸ Sym2.mem_mk_left u z)
      have hz := Sym2.mem_iff.mp (hs₁ ▸ Sym2.mem_mk_right u z)
      simp only [List.nil_append, List.cons_append, List.isChain_cons_cons]
      exact ⟨by simp [subdivideAdj, hu], by simp [subdivideAdj, hz], hrest⟩
    · have hu := Sym2.mem_iff.mp (hs₂ ▸ Sym2.mem_mk_left u z)
      have hz := Sym2.mem_iff.mp (hs₂ ▸ Sym2.mem_mk_right u z)
      simp only [List.nil_append, List.cons_append, List.isChain_cons_cons]
      exact ⟨by simp [subdivideAdj, hu], by simp [subdivideAdj, hz], hrest⟩
    · simp only [List.nil_append, List.cons_append, List.isChain_cons_cons]
      exact ⟨⟨hc.1, hs₁, hs₂⟩, hrest⟩

private lemma nodup_expandMid {V : Type*} [DecidableEq V] {a₁ b₁ a₂ b₂ : V}
    (hne : s(a₁, b₁) ≠ s(a₂, b₂)) (u : V) (l : List V) (v : V) (hnd : (u :: l ++ [v]).Nodup) :
    (Sum.inl u :: expandMid a₁ b₁ a₂ b₂ u l v ++ [Sum.inl v]).Nodup := by
  induction l generalizing u with
  | nil =>
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_singleton] at hnd
    dsimp only [expandMid, stepMid]; split_ifs <;> simp [hnd.1]
  | cons z rest ih =>
    simp only [List.cons_append] at hnd ⊢
    have hnd' : (z :: rest ++ [v]).Nodup := by
      simpa only [List.cons_append] using (List.nodup_cons.mp hnd).2
    simp only [List.nodup_cons, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hnd
    obtain ⟨⟨huz, hu_rest, huv⟩, -⟩ := hnd
    have hrest := ih z hnd'
    simp only [List.cons_append] at hrest
    have hu_not : Sum.inl u ∉ expandMid a₁ b₁ a₂ b₂ z rest v := by
      rw [mem_expandMid_inl_iff]; exact hu_rest
    dsimp only [expandMid, stepMid]; split_ifs with hs₁ hs₂
    · have hf_not : Sum.inr false ∉ expandMid a₁ b₁ a₂ b₂ z rest v := fun hf ↦ by
        rw [mem_expandMid_inr_false_iff, ← hs₁] at hf
        obtain ⟨hu', _⟩ := mem_of_adjInList hf
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu'
        rcases hu' with (rfl | hmem) | rfl
        · exact huz rfl
        · exact hu_rest hmem
        · exact huv rfl
      simp [List.nodup_cons, huz, huv, hu_not, hf_not, hrest]
    · have ht_not : Sum.inr true ∉ expandMid a₁ b₁ a₂ b₂ z rest v := fun ht ↦ by
        rw [mem_expandMid_inr_true_iff hne, ← hs₂] at ht
        obtain ⟨hu', _⟩ := mem_of_adjInList ht
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu'
        rcases hu' with (rfl | hmem) | rfl
        · exact huz rfl
        · exact hu_rest hmem
        · exact huv rfl
      simp [List.nodup_cons, huz, huv, hu_not, ht_not, hrest]
    · simp [List.nodup_cons, huz, huv, hu_not, hrest]

private def walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ (u : V) (l : List V) (v : V), (u :: l ++ [v]).IsChain G.Adj → G.Walk u v
  | u, [], v, h => Walk.cons (List.isChain_cons_cons.mp h).1 .nil
  | u, z :: rest, v, h =>
    have h' := List.isChain_cons_cons.mp (by simpa only [List.cons_append] using h)
    Walk.cons h'.1 (walkOfChain z rest v (by simpa only [List.cons_append] using h'.2))

private lemma support_walkOfChain {V : Type*} {G : SimpleGraph V}
    (u : V) (l : List V) (v : V) (h : (u :: l ++ [v]).IsChain G.Adj) :
    (walkOfChain u l v h).support = u :: l ++ [v] := by
  induction l generalizing u with
  | nil => simp [walkOfChain]
  | cons z rest ih => simp only [walkOfChain, Walk.support_cons, ih, List.cons_append]

private def walkMid {V : Type*} {G : SimpleGraph V} : ∀ {x y : V}, G.Walk x y → List V
  | _, _, .nil => []
  | _, _, .cons _ .nil => []
  | _, _, .cons _ (.cons (u := v) h₂ q₂) => v :: walkMid (Walk.cons h₂ q₂)

private lemma support_eq_walkMid {V : Type*} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (hnil : ¬ p.Nil) : x :: walkMid p ++ [y] = p.support := by
  induction p with
  | nil => exact absurd Walk.Nil.nil hnil
  | @cons u v w h q ih =>
    cases q with
    | nil => simp [walkMid]
    | cons h₂ q₂ =>
      simp only [walkMid, Walk.support_cons, List.cons_append]
      rw [← List.cons_append, ih (by simp), Walk.support_cons]

private lemma adjInList_append_right {V : Type*} {e : Sym2 V} (L₁ : List V) (a : V) (L₂ : List V)
    (h : AdjInList e (a :: L₂)) : AdjInList e (L₁ ++ a :: L₂) := by
  induction L₁ with
  | nil => exact h
  | cons b t ih => cases t <;> [exact Or.inr h; exact Or.inr ih]

private lemma adjInList_append_left {V : Type*} {e : Sym2 V} (L₁ : List V) (a : V) (L₂ : List V)
    (h : AdjInList e (L₁ ++ [a])) : AdjInList e (L₁ ++ a :: L₂) := by
  induction L₁ with
  | nil => exact False.elim h
  | cons b t ih =>
    cases t with
    | nil => simp only [List.singleton_append, AdjInList, or_false] at h; exact Or.inl h
    | cons c t' => rcases h with heq | ht <;> [exact Or.inl heq; exact Or.inr (ih ht)]

private lemma adjInList_stepMid_symm {V : Type*} [DecidableEq V] {a₁ b₁ a₂ b₂ x y : V}
    {e' : Sym2 (V ⊕ Bool)}
    (he' : AdjInList e' (Sum.inl x :: stepMid a₁ b₁ a₂ b₂ x y ++ [Sum.inl y])) :
    AdjInList e' (Sum.inl y :: stepMid a₁ b₁ a₂ b₂ y x ++ [Sum.inl x]) := by
  rw [stepMid_symm]
  dsimp only [stepMid] at he' ⊢
  split_ifs at he' ⊢ <;> simp_all [AdjInList, Sym2.eq_swap, or_comm]

private lemma adjInList_expandMid_of_adjInList {V : Type*} [DecidableEq V] {a₁ b₁ a₂ b₂ : V}
    (u : V) (l : List V) (v : V) {x y : V} (hadj : AdjInList s(x, y) (u :: l ++ [v]))
    {e' : Sym2 (V ⊕ Bool)}
    (he' : AdjInList e' (Sum.inl x :: stepMid a₁ b₁ a₂ b₂ x y ++ [Sum.inl y])) :
    AdjInList e' (Sum.inl u :: expandMid a₁ b₁ a₂ b₂ u l v ++ [Sum.inl v]) := by
  induction l generalizing u with
  | nil =>
    simp only [List.cons_append, List.nil_append, AdjInList, or_false] at hadj
    rw [Sym2.eq_iff] at hadj
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact he'; exact adjInList_stepMid_symm he']
  | cons z rest ih =>
    have heq_list : Sum.inl u :: expandMid a₁ b₁ a₂ b₂ u (z :: rest) v ++ [Sum.inl v] =
        (Sum.inl u :: stepMid a₁ b₁ a₂ b₂ u z) ++
          Sum.inl z :: (expandMid a₁ b₁ a₂ b₂ z rest v ++ [Sum.inl v]) := by
      simp [expandMid, List.append_assoc]
    rw [heq_list]
    rcases hadj with heq | hrest
    · have hleft : AdjInList e' (Sum.inl u :: stepMid a₁ b₁ a₂ b₂ u z ++ [Sum.inl z]) := by
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact he'; exact adjInList_stepMid_symm he']
      exact adjInList_append_left _ (Sum.inl z) _ (by simpa [List.append_assoc] using hleft)
    · exact adjInList_append_right _ (Sum.inl z) _ (ih z hrest)

private lemma exists_isPath_mem_edges_of_append {V : Type*} {G : SimpleGraph V}
    {x y a b : V} (p₁ : G.Walk x a) (p₂ : G.Walk a y) (hp : (p₁.append p₂).IsPath)
    (hb : b ∈ p₂.support) (hab : G.Adj a b) :
    ∃ q : G.Walk x y, q.IsPath ∧ s(a, b) ∈ q.edges := by
  obtain ⟨r₁, r₂, -, hr₂, hp₂_eq⟩ :=
    (Walk.IsPath.mem_support_iff_exists_append hp.of_append_right).mp hb
  have hdisj : p₁.support.Disjoint r₂.support := List.disjoint_left.mpr fun w hw1 hw2 ↦ by
    by_cases hwa : w = a
    · subst hwa
      have ha_drop : w ∈ r₁.support.dropLast := by
        cases r₁ with
        | nil => exact absurd rfl hab.ne
        | cons _ q' => cases q' <;> simp
      have hp₂' := hp.of_append_right
      rw [hp₂_eq, Walk.isPath_append'] at hp₂'
      exact List.disjoint_left.mp hp₂'.2.2 ha_drop hw2
    · have hw2' : w ∈ p₂.support := by
        rw [hp₂_eq, Walk.mem_support_append_iff]; exact Or.inr hw2
      have hwt : w ∈ p₂.support.tail := (Walk.mem_support_iff p₂).mp hw2' |>.resolve_left hwa
      exact List.disjoint_left.mp ((Walk.isPath_append p₁ p₂).mp hp).2.2 hw1 hwt
  refine ⟨p₁.append (Walk.cons hab r₂),
    (Walk.isPath_append p₁ (Walk.cons hab r₂)).mpr
      ⟨hp.of_append_left, by simpa using hr₂, hdisj⟩, ?_⟩
  rw [Walk.edges_append]; exact List.mem_append_right _ List.mem_cons_self

private lemma exists_isPath_mem_edges_of_adj_of_mem_support {V : Type*} {G : SimpleGraph V}
    {x y a b : V} (p : G.Walk x y) (hp : p.IsPath) (ha : a ∈ p.support) (hb : b ∈ p.support)
    (hab : G.Adj a b) : ∃ q : G.Walk x y, q.IsPath ∧ s(a, b) ∈ q.edges := by
  obtain ⟨p₁, p₂, -, -, rfl⟩ := (Walk.IsPath.mem_support_iff_exists_append hp).mp ha
  rw [Walk.mem_support_append_iff] at hb
  rcases hb with hba | hbb
  · have hp_rev : (p₂.reverse.append p₁.reverse).IsPath := by
      rw [← Walk.reverse_append]; exact hp.reverse
    have hb_rev : b ∈ p₁.reverse.support := by
      rw [Walk.support_reverse]; exact List.mem_reverse.mpr hba
    obtain ⟨q', hq', he'⟩ :=
      exists_isPath_mem_edges_of_append p₂.reverse p₁.reverse hp_rev hb_rev hab
    refine ⟨q'.reverse, hq'.reverse, ?_⟩
    rw [Walk.edges_reverse, List.mem_reverse]; exact he'
  · exact exists_isPath_mem_edges_of_append p₁ p₂ hp hbb hab

private def subdivideNet {n : ℕ} {V : Type*} [Fintype V] (N : RawUnrootedNetwork n V)
    {a₁ b₁ a₂ b₂ : V} (h₁ : N.adj.Adj a₁ b₁) (h₂ : N.adj.Adj a₂ b₂)
    (hne : s(a₁, b₁) ≠ s(a₂, b₂)) : RawUnrootedNetwork n (V ⊕ Bool) where
  adj := subdivideAdj N.adj a₁ b₁ a₂ b₂
  leafLab := Sum.elim N.leafLab (fun _ ↦ 0)
  connected := by
    classical
    have hreach : ∀ u v : V, (subdivideAdj N.adj a₁ b₁ a₂ b₂).Reachable (.inl u) (.inl v) := by
      intro u v
      by_cases huv : u = v
      · subst huv; exact Reachable.rfl
      · obtain ⟨p, hp⟩ := (N.connected u v).exists_isPath
        have hnil : ¬ p.Nil := fun hn ↦ huv (Walk.Nil.eq hn)
        have hch_orig : (u :: walkMid p ++ [v]).IsChain N.adj.Adj := by
          rw [support_eq_walkMid p hnil]; exact p.isChain_adj_support
        exact (walkOfChain (.inl u) (expandMid a₁ b₁ a₂ b₂ u (walkMid p) v) (.inl v)
          (isChain_expandMid u (walkMid p) v hch_orig)).reachable
    have hf : (subdivideAdj N.adj a₁ b₁ a₂ b₂).Reachable (.inr false) (.inl a₁) :=
      Adj.reachable (by simp [subdivideAdj])
    have ht : (subdivideAdj N.adj a₁ b₁ a₂ b₂).Reachable (.inr true) (.inl a₂) :=
      Adj.reachable (by simp [subdivideAdj])
    refine SimpleGraph.Connected.mk (nonempty := ⟨.inr false⟩) fun x y ↦ ?_
    rcases x with u | (_ | _) <;> rcases y with v | (_ | _)
    · exact hreach u v
    · exact (hreach u a₁).trans hf.symm
    · exact (hreach u a₂).trans ht.symm
    · exact hf.trans (hreach a₁ v)
    · exact Reachable.rfl
    · exact hf.trans ((hreach a₁ a₂).trans ht.symm)
    · exact ht.trans (hreach a₂ v)
    · exact ht.trans ((hreach a₂ a₁).trans hf.symm)
    · exact Reachable.rfl
  leaf_iff_degree_one := by
    rintro (v | b)
    · classical
      dsimp only [Sum.elim]
      rw [subdivideAdj_degree_inl h₁ h₂ hne v]
      convert N.leaf_iff_degree_one v
    · classical
      dsimp only [Sum.elim]
      rw [subdivideAdj_degree_inr h₁ h₂ b]
      simp
  internal_three_le_degree := by
    rintro (v | b) hv
    · classical
      dsimp only [Sum.elim] at hv ⊢
      rw [subdivideAdj_degree_inl h₁ h₂ hne v]
      convert N.internal_three_le_degree v hv
    · classical
      rw [subdivideAdj_degree_inr h₁ h₂ b]
  binary_degree := by
    rintro (v | b)
    · classical
      rw [subdivideAdj_degree_inl h₁ h₂ hne v]
      convert N.binary_degree v
    · classical
      rw [subdivideAdj_degree_inr h₁ h₂ b]
  leafLab_le := by rintro (v | _) <;> [exact N.leafLab_le v; exact Nat.zero_le n]
  existsUnique_leafLab k hk1 hkn := by
    obtain ⟨v, hv, huniq⟩ := N.existsUnique_leafLab k hk1 hkn
    refine ⟨.inl v, hv, ?_⟩
    rintro (w | _) hw <;>
      [exact congrArg Sum.inl (huniq w hw); exact absurd (by simpa using hw) (by omega)]

private lemma reticCount_subdivideNet {n : ℕ} {V : Type*} [Fintype V]
    (N : RawUnrootedNetwork n V) {a₁ b₁ a₂ b₂ : V} (h₁ : N.adj.Adj a₁ b₁)
    (h₂ : N.adj.Adj a₂ b₂) (hne : s(a₁, b₁) ≠ s(a₂, b₂)) :
    (subdivideNet N h₁ h₂ hne).reticCount = N.reticCount + 1 := by
  have hv₁ := N.card_vertices_eq
  have hv₂ := (subdivideNet N h₁ h₂ hne).card_vertices_eq
  have h2₁ := N.two_le_card_vertices
  have h2₂ := (subdivideNet N h₁ h₂ hne).two_le_card_vertices
  have hcard : Fintype.card (V ⊕ Bool) = Fintype.card V + 2 := by simp
  omega

private lemma liftPath_subdivideNet {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (N : RawUnrootedNetwork n V) {a₁ b₁ a₂ b₂ : V} (h₁ : N.adj.Adj a₁ b₁)
    (h₂ : N.adj.Adj a₂ b₂) (hne : s(a₁, b₁) ≠ s(a₂, b₂)) {x y : V} (p : N.adj.Walk x y)
    (hp : p.IsPath) (hnil : ¬ p.Nil) :
    ∃ p' : (subdivideNet N h₁ h₂ hne).adj.Walk (.inl x) (.inl y), p'.IsPath ∧
      p'.support = Sum.inl x :: expandMid a₁ b₁ a₂ b₂ x (walkMid p) y ++ [Sum.inl y] := by
  have hch_orig : (x :: walkMid p ++ [y]).IsChain N.adj.Adj := by
    rw [support_eq_walkMid p hnil]; exact p.isChain_adj_support
  have hnd_orig : (x :: walkMid p ++ [y]).Nodup := by
    rw [support_eq_walkMid p hnil]; exact hp.support_nodup
  have hch' := isChain_expandMid (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
    x (walkMid p) y hch_orig
  refine ⟨walkOfChain (.inl x) (expandMid a₁ b₁ a₂ b₂ x (walkMid p) y) (.inl y) hch', ?_,
    support_walkOfChain _ _ _ hch'⟩
  change (walkOfChain (.inl x) (expandMid a₁ b₁ a₂ b₂ x (walkMid p) y) (.inl y) hch').IsPath
  rw [Walk.isPath_def, support_walkOfChain]; exact nodup_expandMid hne x (walkMid p) y hnd_orig

private lemma isLeafConnecting_subdivideNet {n : ℕ} {V : Type*} [Fintype V]
    (N : RawUnrootedNetwork n V) (hlc : N.IsLeafConnecting)
    {x₀ y₀ a₁ b₁ a₂ b₂ : V} (p₀ : N.adj.Walk x₀ y₀) (hx₀ : N.leafLab x₀ ≠ 0)
    (hy₀ : N.leafLab y₀ ≠ 0) (hp₀ : p₀.IsPath) (h₁ : N.adj.Adj a₁ b₁) (h₂ : N.adj.Adj a₂ b₂)
    (he₁ : s(a₁, b₁) ∈ p₀.edges) (he₂ : s(a₂, b₂) ∈ p₀.edges) (hne : s(a₁, b₁) ≠ s(a₂, b₂)) :
    (subdivideNet N h₁ h₂ hne).IsLeafConnecting := by
  classical
  let N' := subdivideNet N h₁ h₂ hne
  have lift_edge : ∀ {u v : V} (hadj : N.adj.Adj u v),
      ∃ x y : V, N.leafLab x ≠ 0 ∧ N.leafLab y ≠ 0 ∧
        ∃ p' : N'.adj.Walk (.inl x) (.inl y), p'.IsPath ∧ ∀ {e' : Sym2 (V ⊕ Bool)},
          AdjInList e' (Sum.inl u :: stepMid a₁ b₁ a₂ b₂ u v ++ [Sum.inl v]) → e' ∈ p'.edges := by
    intro u v hadj
    obtain ⟨x, y, hx, hy, p, hp, hep⟩ := hlc s(u, v) hadj
    have hnil : ¬ p.Nil := by rintro ⟨rfl⟩; simp at hep
    obtain ⟨p', hp', hsupp⟩ := liftPath_subdivideNet N h₁ h₂ hne p hp hnil
    refine ⟨x, y, hx, hy, p', hp', fun {e'} he' ↦ ?_⟩
    rw [← adjInList_iff_mem_edges, hsupp]
    have hadj_in : AdjInList s(u, v) (x :: walkMid p ++ [y]) := by
      rw [support_eq_walkMid p hnil, adjInList_iff_mem_edges]; exact hep
    exact adjInList_expandMid_of_adjInList x (walkMid p) y hadj_in he'
  have chord : ∀ b : Bool, N'.adj.Adj (.inr b) (.inr (!b)) →
      ∃ p : N'.adj.Walk (.inl x₀) (.inl y₀), p.IsPath ∧ s(Sum.inr b, Sum.inr (!b)) ∈ p.edges := by
    intro b hadj_b
    have hnil₀ : ¬ p₀.Nil := by rintro ⟨rfl⟩; simp at he₁
    obtain ⟨p₀', hp₀', hsupp₀⟩ := liftPath_subdivideNet N h₁ h₂ hne p₀ hp₀ hnil₀
    have hf : Sum.inr false ∈ p₀'.support := by
      rw [hsupp₀, List.mem_append, List.mem_cons]; left; right
      rw [mem_expandMid_inr_false_iff, support_eq_walkMid p₀ hnil₀, adjInList_iff_mem_edges]
      exact he₁
    have ht : Sum.inr true ∈ p₀'.support := by
      rw [hsupp₀, List.mem_append, List.mem_cons]; left; right
      rw [mem_expandMid_inr_true_iff hne, support_eq_walkMid p₀ hnil₀, adjInList_iff_mem_edges]
      exact he₂
    cases b
    · exact exists_isPath_mem_edges_of_adj_of_mem_support p₀' hp₀' hf ht hadj_b
    · exact exists_isPath_mem_edges_of_adj_of_mem_support p₀' hp₀' ht hf hadj_b
  intro e he
  refine Sym2.inductionOn e (fun c₁ c₂ hadj ↦ ?_) he
  change N'.adj.Adj c₁ c₂ at hadj
  rcases c₁ with u | (_ | _) <;> rcases c₂ with v | (_ | _)
  · obtain ⟨x, y, hx, hy, p', hp', hed⟩ := lift_edge hadj.1
    refine ⟨.inl x, .inl y, hx, hy, p', hp', hed ?_⟩
    dsimp only [stepMid]; rw [ite_eq_right hadj.2.1, ite_eq_right hadj.2.2]
    simp only [List.cons_append, List.nil_append, AdjInList, true_or]
  · obtain ⟨x, y, hx, hy, p', hp', hed⟩ := lift_edge h₁
    refine ⟨.inl x, .inl y, hx, hy, p', hp', hed ?_⟩
    dsimp only [stepMid]; rw [ite_eq_left rfl]
    rcases hadj with rfl | rfl <;>
      simp only [List.cons_append, List.nil_append, AdjInList, Sym2.eq_swap, true_or, or_true]
  · obtain ⟨x, y, hx, hy, p', hp', hed⟩ := lift_edge h₂
    refine ⟨.inl x, .inl y, hx, hy, p', hp', hed ?_⟩
    dsimp only [stepMid]; rw [ite_eq_right hne.symm, ite_eq_left rfl]
    rcases hadj with rfl | rfl <;>
      simp only [List.cons_append, List.nil_append, AdjInList, Sym2.eq_swap, true_or, or_true]
  · obtain ⟨x, y, hx, hy, p', hp', hed⟩ := lift_edge h₁
    refine ⟨.inl x, .inl y, hx, hy, p', hp', hed ?_⟩
    dsimp only [stepMid]; rw [ite_eq_left rfl]
    rcases hadj with rfl | rfl <;>
      simp only [List.cons_append, List.nil_append, AdjInList, Sym2.eq_swap, true_or, or_true]
  · exact False.elim hadj
  · obtain ⟨q, hq, hqe⟩ := chord false hadj
    exact ⟨.inl x₀, .inl y₀, hx₀, hy₀, q, hq, hqe⟩
  · obtain ⟨x, y, hx, hy, p', hp', hed⟩ := lift_edge h₂
    refine ⟨.inl x, .inl y, hx, hy, p', hp', hed ?_⟩
    dsimp only [stepMid]; rw [ite_eq_right hne.symm, ite_eq_left rfl]
    rcases hadj with rfl | rfl <;>
      simp only [List.cons_append, List.nil_append, AdjInList, Sym2.eq_swap, true_or, or_true]
  · obtain ⟨q, hq, hqe⟩ := chord true hadj
    exact ⟨.inl x₀, .inl y₀, hx₀, hy₀, q, hq, hqe⟩
  · exact False.elim hadj

private lemma ne_of_mem_both_display {V W : Type*} {a b : V} (hab : a ≠ b)
    {ι : W → V} (hinj : Function.Injective ι) {u₁ v₁ u₂ v₂ : W} {m₁ m₂ : List V}
    (hmid₁ : ∀ z ∈ m₁, z ∉ Set.range ι) (hmid₂ : ∀ z ∈ m₂, z ∉ Set.range ι)
    (hdisj : m₁.Disjoint m₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (ha₁ : a ∈ ι u₁ :: m₁ ++ [ι v₁]) (hb₁ : b ∈ ι u₁ :: m₁ ++ [ι v₁])
    (ha₂ : a ∈ ι u₂ :: m₂ ++ [ι v₂]) (hb₂ : b ∈ ι u₂ :: m₂ ++ [ι v₂]) : False := by
  have mem_ends : ∀ {u₁ v₁ u₂ v₂ : W} {m₁ m₂ : List V},
      (∀ z ∈ m₁, z ∉ Set.range ι) → m₁.Disjoint m₂ →
      ∀ x, x ∈ ι u₁ :: m₁ ++ [ι v₁] → x ∈ ι u₂ :: m₂ ++ [ι v₂] → x = ι u₁ ∨ x = ι v₁ := by
    intro u₁ v₁ u₂ v₂ m₁ m₂ hm₁ hd x hx1 hx2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
    rcases hx1 with (rfl | hx1m) | rfl
    · exact Or.inl rfl
    · exfalso; rcases hx2 with (rfl | hx2m) | rfl
      · exact hm₁ _ hx1m ⟨u₂, rfl⟩
      · exact List.disjoint_left.mp hd hx1m hx2m
      · exact hm₁ _ hx1m ⟨v₂, rfl⟩
    · exact Or.inr rfl
  have pair_eq : ∀ {u v : W}, (a = ι u ∨ a = ι v) → (b = ι u ∨ b = ι v) →
      (s(a, b) : Sym2 V) = s(ι u, ι v) := by
    intro u v ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hab
  have hs1 := pair_eq (mem_ends hmid₁ hdisj a ha₁ ha₂) (mem_ends hmid₁ hdisj b hb₁ hb₂)
  have hs2 := pair_eq (mem_ends hmid₂ hdisj.symm a ha₂ ha₁) (mem_ends hmid₂ hdisj.symm b hb₂ hb₁)
  exact hne (Sym2.map.injective hinj (by simpa [Sym2.map_mk] using hs1.symm.trans hs2))

private lemma displays_subdivideNet {n : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (N : RawUnrootedNetwork n V) {a₁ b₁ a₂ b₂ : V} (h₁ : N.adj.Adj a₁ b₁)
    (h₂ : N.adj.Adj a₂ b₂) (hne : s(a₁, b₁) ≠ s(a₂, b₂))
    {T : RawUnrootedNetwork n W} (hdisp : N.Displays T) :
    (subdivideNet N h₁ h₂ hne).Displays T := by
  classical
  rcases hdisp with ⟨ι, mid, hinj, hlab, hch, hnd, hsymm, hmid, hdisj⟩
  refine ⟨fun w ↦ .inl (ι w), fun u v huv ↦ expandMid a₁ b₁ a₂ b₂ (ι u) (mid huv) (ι v),
    Sum.inl_injective.comp hinj, hlab,
    fun u v huv ↦ isChain_expandMid (ι u) (mid huv) (ι v) (hch huv),
    fun u v huv ↦ nodup_expandMid hne (ι u) (mid huv) (ι v) (hnd huv),
    fun u v huv ↦ by dsimp only; rw [hsymm huv, expandMid_reverse],
    ?_, ?_⟩
  · rintro u v huv (z | b) hz
    · rw [mem_expandMid_inl_iff] at hz
      obtain ⟨hz_lab, hz_rng⟩ := hmid huv z hz
      exact ⟨hz_lab, fun ⟨w, hw⟩ ↦ hz_rng ⟨w, Sum.inl.inj hw⟩⟩
    · exact ⟨rfl, fun ⟨w, hw⟩ ↦ Sum.inl_ne_inr hw⟩
  · intro u₁ v₁ u₂ v₂ huv₁ huv₂ hne_e
    rw [List.disjoint_left]
    rintro (z | (_ | _)) hz₁ hz₂
    · rw [mem_expandMid_inl_iff] at hz₁ hz₂
      exact List.disjoint_left.mp (hdisj huv₁ huv₂ hne_e) hz₁ hz₂
    · rw [mem_expandMid_inr_false_iff] at hz₁ hz₂
      obtain ⟨ha₁, hb₁⟩ := mem_of_adjInList hz₁
      obtain ⟨ha₂, hb₂⟩ := mem_of_adjInList hz₂
      exact ne_of_mem_both_display h₁.ne hinj (fun z hz ↦ (hmid huv₁ z hz).2)
        (fun z hz ↦ (hmid huv₂ z hz).2) (hdisj huv₁ huv₂ hne_e) hne_e ha₁ hb₁ ha₂ hb₂
    · rw [mem_expandMid_inr_true_iff hne] at hz₁ hz₂
      obtain ⟨ha₁, hb₁⟩ := mem_of_adjInList hz₁
      obtain ⟨ha₂, hb₂⟩ := mem_of_adjInList hz₂
      exact ne_of_mem_both_display h₂.ne hinj (fun z hz ↦ (hmid huv₁ z hz).2)
        (fun z hz ↦ (hmid huv₂ z hz).2) (hdisj huv₁ huv₂ hne_e) hne_e ha₁ hb₁ ha₂ hb₂

end SubdivideRetic

/-- For `3 ≤ n` and `r₁ ≤ r₂`, every `r₁`-reticulation unrooted network can be extended to an
`r₂`-reticulation unrooted network displaying at least the same trees. -/
theorem UnrootedNetwork.exists_le_retic_displays {n r₁ r₂ : ℕ} (hn : 3 ≤ n)
    (hr : r₁ ≤ r₂) (N₁ : UnrootedNetwork n r₁) :
    ∃ N₂ : UnrootedNetwork n r₂, ∀ T : UnrootedTree n, N₁.Displays T → N₂.Displays T := by
  induction r₂, hr using Nat.le_induction with
  | base => exact ⟨N₁, fun _ h ↦ h⟩
  | succ k hk ih =>
    obtain ⟨Nk, hNk⟩ := ih
    obtain ⟨_, _, _, a₁, b₁, a₂, b₂, _, _, _, h₁, h₂, _, _, hne⟩ :=
      exists_two_edges_on_leaf_path hn Nk.rep.1
    let N' := subdivideNet Nk.rep.1 h₁ h₂ hne
    have hret : N'.reticCount = k + 1 := by rw [reticCount_subdivideNet, Nk.rep.2]
    refine ⟨UnrootedNetwork.mk N' hret, fun T hT ↦ ?_⟩
    have hNkT : Nk.rep.1.Displays T.rep.1 :=
      (UnrootedNetwork.displays_rep_iff Nk T).mp (hNk T hT)
    rw [← UnrootedNetwork.mk_rep T]
    exact (UnrootedNetwork.displays_mk_iff hret T.rep.2).mpr
      (displays_subdivideNet Nk.rep.1 h₁ h₂ hne hNkT)

/-- For `3 ≤ n` and `r₁ ≤ r₂`, every `r₁`-reticulation leaf-connecting unrooted network can be
extended to an `r₂`-reticulation leaf-connecting network displaying at least the same trees. -/
theorem LeafConnectingNetwork.exists_le_retic_displays {n r₁ r₂ : ℕ} (hn : 3 ≤ n)
    (hr : r₁ ≤ r₂) (N₁ : LeafConnectingNetwork n r₁) :
    ∃ N₂ : LeafConnectingNetwork n r₂, ∀ T : UnrootedTree n, N₁.Displays T → N₂.Displays T := by
  induction r₂, hr using Nat.le_induction with
  | base => exact ⟨N₁, fun _ h ↦ h⟩
  | succ k hk ih =>
    obtain ⟨Nk, hNk⟩ := ih
    have hlc_k : Nk.rep.1.IsLeafConnecting :=
      (UnrootedNetwork.isLeafConnecting_rep_iff Nk.toUnrootedNetwork).mp Nk.isLeafConnecting
    obtain ⟨x₀, y₀, p₀, a₁, b₁, a₂, b₂, hx₀, hy₀, hp₀, h₁, h₂, he₁, he₂, hne⟩ :=
      exists_two_edges_on_leaf_path hn Nk.rep.1
    let N' := subdivideNet Nk.rep.1 h₁ h₂ hne
    have hret : N'.reticCount = k + 1 := by rw [reticCount_subdivideNet, Nk.rep.2]
    have hlc' : N'.IsLeafConnecting :=
      isLeafConnecting_subdivideNet Nk.rep.1 hlc_k p₀ hx₀ hy₀ hp₀ h₁ h₂ he₁ he₂ hne
    refine ⟨LeafConnectingNetwork.ofRaw N' hret hlc', fun T hT ↦ ?_⟩
    have hNkT : Nk.rep.1.Displays T.rep.1 :=
      (UnrootedNetwork.displays_rep_iff Nk.toUnrootedNetwork T).mp (hNk T hT)
    rw [← UnrootedNetwork.mk_rep T]
    exact (LeafConnectingNetwork.displays_ofRaw_iff hret hlc' T.rep.2).mpr
      (displays_subdivideNet Nk.rep.1 h₁ h₂ hne hNkT)

end Papers.arxiv_2508_21749
