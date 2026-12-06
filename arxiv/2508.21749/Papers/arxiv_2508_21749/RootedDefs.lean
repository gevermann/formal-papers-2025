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

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Data.Finset.Card

/-!
# Rooted Binary Phylogenetic Networks, Trees, and Subdivisions

This file defines concrete and isomorphism-class carriers for rooted binary phylogenetic networks
and trees, vertex and arc counts (`|V| = 2n + 2r - 1`, `|E| = 2n + 3r - 2`), and subdivisions and
the tree-display relation (`Displays`).

## Main declarations

- `Papers.arxiv_2508_21749.RawRootedNetwork`: concrete rooted binary phylogenetic network on a
  finite vertex type `V` with `n` leaves labelled `1, ..., n` (`0` on internal nodes).
- `Papers.arxiv_2508_21749.RawRootedNetwork.reticCount`, `card_vertices_eq`, `arcCount_eq`:
  reticulation count and exact vertex/arc counting formulas.
- `Papers.arxiv_2508_21749.RootedNetwork`, `Papers.arxiv_2508_21749.RootedTree`:
  finite quotient types of isomorphism classes of rooted binary networks (`r` reticulations) and
  trees (`r = 0`) on `n` leaves.
- `Papers.arxiv_2508_21749.RawRootedNetwork.Displays`, `RootedNetwork.Displays`:
  subdivision embedding predicate formalizing when a network displays a tree.

## Source correspondence

- `main.tex` (`arXiv:2508.21749v3`):
  - Section 2 (`main.tex:399-485`): rooted phylogenetic networks, binary networks, leaf labellings,
    isomorphisms, subdivisions, and displaying.

## Formalization Notes

- Binary rooted networks with `|V| > 1` satisfy the standard phylogenetics degree conventions
  (`outDegree root = 2` and `inDegree leaf = 1`), needed for the paper's `|V| = 2n + 2r - 1`,
  `|E| = 2n + 3r - 2`, and tree-reduction `τ : Λ_{n,r} → T_{n+2r}` counts in Section 3.
-/

public section

open Finset Function

namespace Papers.arxiv_2508_21749

/-! ### 1. Concrete Rooted Binary Phylogenetic Networks -/

/-- A concrete rooted binary phylogenetic network on a finite vertex type `V` with `n` leaves
uniquely labelled `1, ..., n` (`leafLab v = 0` on non-leaves). -/
structure RawRootedNetwork (n : ℕ) (V : Type*) [Fintype V] where
  /-- Underlying directed graph. -/
  adj : Digraph V
  /-- Vertex labels: `0` for unlabelled non-leaves and `1, ..., n` bijectively for leaves. -/
  leafLab : V → ℕ
  /-- Directed acyclicity of the network. -/
  acyclic : adj.IsAcyclic
  /-- Unique source (the root). -/
  existsUnique_source : ∃! ρ : V, adj.IsSource ρ
  /-- When `|V| > 1`, the root has out-degree `2`. -/
  source_outDegree : ∀ ρ : V, adj.IsSource ρ → 1 < Fintype.card V → adj.outDegree ρ = 2
  /-- Leaves (`outDegree = 0`) are precisely the vertices with positive label. -/
  leaf_iff_outDegree_zero : ∀ v : V, leafLab v ≠ 0 ↔ adj.outDegree v = 0
  /-- When `|V| > 1`, every leaf has in-degree `1`. -/
  leaf_inDegree : ∀ v : V, adj.outDegree v = 0 → 1 < Fintype.card V → adj.inDegree v = 1
  /-- Leaf labels stay within `0..n`. -/
  leafLab_le : ∀ v : V, leafLab v ≤ n
  /-- Every label `1 ≤ k ≤ n` occurs on a unique vertex. -/
  existsUnique_leafLab : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃! v : V, leafLab v = k
  /-- Every non-root, non-leaf vertex is either a tree node (`in = 1, out ≥ 2`) or a reticulation
  (`in ≥ 2, out = 1`). -/
  internal_deg : ∀ v : V, ¬ adj.IsSource v → adj.outDegree v ≠ 0 →
    (adj.inDegree v = 1 ∧ 2 ≤ adj.outDegree v) ∨ (2 ≤ adj.inDegree v ∧ adj.outDegree v = 1)
  /-- Binary maximum in-degree `≤ 2`. -/
  binary_in : ∀ v : V, adj.inDegree v ≤ 2
  /-- Binary maximum out-degree `≤ 2`. -/
  binary_out : ∀ v : V, adj.outDegree v ≤ 2

namespace RawRootedNetwork

section Basic

variable {n : ℕ} {V : Type*} [Fintype V]

@[ext]
theorem ext {N₁ N₂ : RawRootedNetwork n V} (hadj : N₁.adj = N₂.adj)
    (hlab : N₁.leafLab = N₂.leafLab) : N₁ = N₂ := by
  cases N₁; cases N₂; simp only at hadj hlab; subst hadj; subst hlab; rfl

/-- The unique root (source) of a concrete rooted network. -/
noncomputable def root (N : RawRootedNetwork n V) : V :=
  Classical.choose N.existsUnique_source

theorem root_isSource (N : RawRootedNetwork n V) : N.adj.IsSource N.root :=
  (Classical.choose_spec N.existsUnique_source).1

theorem isSource_iff_eq_root (N : RawRootedNetwork n V) {v : V} :
    N.adj.IsSource v ↔ v = N.root :=
  ⟨fun hv ↦ (Classical.choose_spec N.existsUnique_source).2 v hv,
   fun hv ↦ hv ▸ N.root_isSource⟩

@[simp]
theorem inDegree_root (N : RawRootedNetwork n V) : N.adj.inDegree N.root = 0 :=
  Digraph.isSource_iff_inDegree_eq_zero.mp N.root_isSource

theorem isSource_iff_inDegree_zero (N : RawRootedNetwork n V) {v : V} :
    N.adj.IsSource v ↔ N.adj.inDegree v = 0 :=
  @Digraph.isSource_iff_inDegree_eq_zero V _ N.adj v

theorem nonempty (N : RawRootedNetwork n V) : Nonempty V :=
  ⟨N.root⟩

/-- Number of reticulation vertices (`inDegree = 2`) in `N`. -/
noncomputable def reticCount (N : RawRootedNetwork n V) : ℕ := by
  classical exact #{v : V | N.adj.inDegree v = 2}

lemma reticCount_def (N : RawRootedNetwork n V) :
    N.reticCount = @Finset.card V (@Finset.univ V _ |>.filter fun v ↦ N.adj.inDegree v = 2) :=
  show N.reticCount =
      @Finset.card V (@Finset.univ V _ |>.filter fun v ↦ N.adj.inDegree v = 2) from by
    classical rfl

theorem mem_retic_iff (N : RawRootedNetwork n V) (v : V) :
    N.adj.inDegree v = 2 ↔ ¬ N.adj.IsSource v ∧ N.adj.outDegree v ≠ 0 ∧ 2 ≤ N.adj.inDegree v := by
  constructor
  · intro hin
    have hns : ¬ N.adj.IsSource v := by
      intro hs
      rw [N.isSource_iff_inDegree_zero] at hs
      omega
    have hout : N.adj.outDegree v ≠ 0 := by
      intro ho
      have hcard : 1 < Fintype.card V := by
        rw [Digraph.inDegree_def] at hin
        have hex : (N.adj.inNeighborSet v).Nonempty := by
          rw [← Set.ncard_pos (Set.toFinite _)]
          omega
        obtain ⟨u, hu⟩ := hex
        have hne : u ≠ v := N.acyclic.isLoopless.ne_of_adj hu
        exact Fintype.one_lt_card_iff.mpr ⟨u, v, hne⟩
      have hleaf := N.leaf_inDegree v ho hcard
      omega
    exact ⟨hns, hout, by omega⟩
  · rintro ⟨_, _, h2⟩
    exact le_antisymm (N.binary_in v) h2

theorem degree_dichotomy_internal (N : RawRootedNetwork n V) {v : V}
    (hns : ¬ N.adj.IsSource v) (hout : N.adj.outDegree v ≠ 0) :
    (N.adj.inDegree v = 1 ∧ N.adj.outDegree v = 2) ∨
      (N.adj.inDegree v = 2 ∧ N.adj.outDegree v = 1) := by
  rcases N.internal_deg v hns hout with ⟨hi, ho⟩ | ⟨hi, ho⟩
  · exact Or.inl ⟨hi, le_antisymm (N.binary_out v) ho⟩
  · exact Or.inr ⟨le_antisymm (N.binary_in v) hi, ho⟩

theorem leaf_eq_of_leafLab_eq (N : RawRootedNetwork n V) {u v : V}
    (hu : N.leafLab u ≠ 0) (heq : N.leafLab u = N.leafLab v) : u = v := by
  have h1 : 1 ≤ N.leafLab u := Nat.pos_of_ne_zero hu
  have hn : N.leafLab u ≤ n := N.leafLab_le u
  obtain ⟨w, -, hw⟩ := N.existsUnique_leafLab (N.leafLab u) h1 hn
  exact (hw u rfl).trans (hw v heq.symm).symm

/-- Number of leaves equals `n`. -/
theorem card_leaves_eq (N : RawRootedNetwork n V) : by
    classical exact #{v : V | N.adj.outDegree v = 0} = n := by
  classical
  calc
    #{v : V | N.adj.outDegree v = 0} = #(Finset.Icc 1 n) := by
      refine Finset.card_bij (fun v _ ↦ N.leafLab v)
        (fun v hv ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have hne : N.leafLab v ≠ 0 := (N.leaf_iff_outDegree_zero v).mpr hv
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne, N.leafLab_le v⟩)
        (fun u hu v hv heq ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
          exact N.leaf_eq_of_leafLab_eq ((N.leaf_iff_outDegree_zero u).mpr hu) heq)
        (fun k hk ↦ by
          obtain ⟨h1, hn⟩ := Finset.mem_Icc.mp hk
          obtain ⟨v, hv, -⟩ := N.existsUnique_leafLab k h1 hn
          have hne : N.leafLab v ≠ 0 := by omega
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v,
            (N.leaf_iff_outDegree_zero v).mp hne⟩, hv⟩)
    _ = n := by simp

theorem one_le_n_of_nonempty (N : RawRootedNetwork n V) : 1 ≤ n := by
  classical
  by_contra hn
  have hn0 : n = 0 := by omega
  have hleaves : #{v : V | N.adj.outDegree v = 0} = 0 := by
    rw [N.card_leaves_eq, hn0]
  have hemp : ({v : V | N.adj.outDegree v = 0} : Finset V) = ∅ :=
    Finset.card_eq_zero.mp hleaves
  let inst : Nonempty V := N.nonempty
  obtain ⟨v, hv⟩ := N.acyclic.exists_isSink
  have hout : N.adj.outDegree v = 0 := Digraph.isSink_iff_outDegree_eq_zero.mp hv
  have hmem : v ∈ ({v : V | N.adj.outDegree v = 0} : Finset V) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, hout⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty v hmem

/-- Exact vertex and arc count identities: `|V| = 2n + 2r - 1` and `|E| = 2n + 3r - 2`. -/
theorem card_vertices_and_arcCount_eq (N : RawRootedNetwork n V) :
    Fintype.card V = 2 * n + 2 * N.reticCount - 1 ∧
      N.adj.arcCount = 2 * n + 3 * N.reticCount - 2 := by
  classical
  have hn1 : 1 ≤ n := N.one_le_n_of_nonempty
  by_cases hcard1 : Fintype.card V ≤ 1
  · have hcard : Fintype.card V = 1 := by
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr N.nonempty
      omega
    have harc : N.adj.arcCount = 0 := by
      by_contra hne
      obtain ⟨u, v, huv⟩ := Digraph.arcCount_pos_iff.mp (Nat.pos_of_ne_zero hne)
      have hne_uv : u ≠ v := N.acyclic.isLoopless.ne_of_adj huv
      have h2 : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, hne_uv⟩
      omega
    have hret : N.reticCount = 0 := by
      rw [reticCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ h2
      have hpos : 0 < N.adj.inDegree v := by omega
      obtain ⟨u, huv⟩ := Digraph.inDegree_pos_iff.mp hpos
      have h2' : 1 < Fintype.card V :=
        Fintype.one_lt_card_iff.mpr ⟨u, v, N.acyclic.isLoopless.ne_of_adj huv⟩
      omega
    have hn_eq : n = 1 := by
      have hle : #{v : V | N.adj.outDegree v = 0} ≤ Fintype.card V :=
        Finset.card_filter_le _ _
      rw [N.card_leaves_eq, hcard] at hle
      omega
    rw [hcard, hret, harc]
    exact ⟨by omega, by omega⟩
  · have hlt1 : 1 < Fintype.card V := by omega
    let leaves : Finset V := Finset.univ.filter fun v ↦ N.adj.outDegree v = 0
    let trees : Finset V := Finset.univ.filter fun v ↦
      ¬ N.adj.IsSource v ∧ N.adj.outDegree v ≠ 0 ∧ N.adj.inDegree v = 1
    let retics : Finset V := Finset.univ.filter fun v ↦ N.adj.inDegree v = 2
    have hroot_out : N.adj.outDegree N.root = 2 :=
      N.source_outDegree N.root N.root_isSource hlt1
    have hroot_not_leaf : N.root ∉ leaves := by
      simp [leaves, hroot_out]
    have hpart : ∀ v : V,
        (v = N.root ∧ v ∉ leaves ∧ v ∉ trees ∧ v ∉ retics) ∨
        (v ≠ N.root ∧ v ∈ leaves ∧ v ∉ trees ∧ v ∉ retics) ∨
        (v ≠ N.root ∧ v ∉ leaves ∧ v ∈ trees ∧ v ∉ retics) ∨
        (v ≠ N.root ∧ v ∉ leaves ∧ v ∉ trees ∧ v ∈ retics) := by
      intro v
      by_cases hv : v = N.root
      · refine Or.inl ⟨hv, hv ▸ hroot_not_leaf, ?_, ?_⟩
        · simp [trees, hv, N.root_isSource]
        · simp [retics, hv, N.inDegree_root]
      · have hns : ¬ N.adj.IsSource v := fun hs ↦ hv ((N.isSource_iff_eq_root).mp hs)
        by_cases ho : N.adj.outDegree v = 0
        · have hin : N.adj.inDegree v = 1 := N.leaf_inDegree v ho hlt1
          refine Or.inr (Or.inl ⟨hv, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ho⟩, ?_, ?_⟩)
          · simp [trees, ho]
          · simp [retics, hin]
        · rcases N.degree_dichotomy_internal hns ho with ⟨hi, _⟩ | ⟨hi, _⟩
          · refine Or.inr (Or.inr (Or.inl ⟨hv, ?_, ?_, ?_⟩))
            · simp [leaves, ho]
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hns, ho, hi⟩
            · simp [retics, hi]
          · refine Or.inr (Or.inr (Or.inr ⟨hv, ?_, ?_, ?_⟩))
            · simp [leaves, ho]
            · simp [trees, hi]
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hi⟩
    have hsum_one : Fintype.card V = 1 + leaves.card + trees.card + retics.card := by
      calc Fintype.card V
          = ∑ _v : V, 1 := by simp
        _ = ∑ v : V, ((if v = N.root then 1 else 0) + (if v ∈ leaves then 1 else 0) +
              (if v ∈ trees then 1 else 0) + (if v ∈ retics then 1 else 0)) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rcases hpart v with ⟨rfl, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
              ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
            · simp [h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
        _ = 1 + leaves.card + trees.card + retics.card := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
    have hsum_in : N.adj.arcCount = leaves.card + trees.card + 2 * retics.card := by
      rw [← Digraph.sum_inDegree_eq_arcCount]
      calc ∑ v : V, N.adj.inDegree v
          = ∑ v : V, ((if v ∈ leaves then 1 else 0) + (if v ∈ trees then 1 else 0) +
              (if v ∈ retics then 2 else 0)) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rcases hpart v with ⟨rfl, h2, h3, h4⟩ | ⟨_, h2, h3, h4⟩ |
              ⟨_, h2, h3, h4⟩ | ⟨_, h2, h3, h4⟩
            · simp [h2, h3, h4, N.inDegree_root]
            · have ho := (Finset.mem_filter.mp h2).2
              simp [h2, h3, h4, N.leaf_inDegree v ho hlt1]
            · have hi := (Finset.mem_filter.mp h3).2.2.2
              simp [h2, h3, h4, hi]
            · have hi := (Finset.mem_filter.mp h4).2
              simp [h2, h3, h4, hi]
        _ = leaves.card + trees.card + 2 * retics.card := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
              Finset.sum_const, smul_eq_mul, mul_one]
            ring
    have hsum_out : N.adj.arcCount = 2 + 2 * trees.card + retics.card := by
      rw [← Digraph.sum_outDegree_eq_arcCount]
      calc ∑ v : V, N.adj.outDegree v
          = ∑ v : V, ((if v = N.root then 2 else 0) + (if v ∈ trees then 2 else 0) +
              (if v ∈ retics then 1 else 0)) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rcases hpart v with ⟨rfl, _, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
              ⟨h1, _, h3, h4⟩ | ⟨h1, _, h3, h4⟩
            · simp [h3, h4, hroot_out]
            · have ho := (Finset.mem_filter.mp h2).2
              simp [h1, h3, h4, ho]
            · have ht := (Finset.mem_filter.mp h3).2
              have ho := (N.degree_dichotomy_internal ht.1 ht.2.1).resolve_right
                (fun h ↦ by have := ht.2.2; omega)
              simp [h1, h3, h4, ho.2]
            · have hr := (N.mem_retic_iff v).mp (Finset.mem_filter.mp h4).2
              have ho := (N.degree_dichotomy_internal hr.1 hr.2.1).resolve_left
                (fun h ↦ by have := (Finset.mem_filter.mp h4).2; omega)
              simp [h1, h3, h4, ho.2]
        _ = 2 + 2 * trees.card + retics.card := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
            ring
    have hleaves : leaves.card = n := N.card_leaves_eq
    have hret : retics.card = N.reticCount := by rw [reticCount]
    omega

theorem card_vertices_eq (N : RawRootedNetwork n V) :
    Fintype.card V = 2 * n + 2 * N.reticCount - 1 :=
  N.card_vertices_and_arcCount_eq.1

theorem arcCount_eq (N : RawRootedNetwork n V) :
    N.adj.arcCount = 2 * n + 3 * N.reticCount - 2 :=
  N.card_vertices_and_arcCount_eq.2

end Basic

/-! ### 2. Isomorphisms of Concrete Rooted Networks -/

/-- Leaf-label-preserving digraph isomorphism between concrete rooted networks. -/
structure Iso {n : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (N₁ : RawRootedNetwork n V) (N₂ : RawRootedNetwork n W) where
  /-- Underlying digraph isomorphism. -/
  toDigraphIso : N₁.adj.Iso N₂.adj
  /-- Preservation of leaf labels. -/
  leafLab_map : ∀ v : V, N₂.leafLab (toDigraphIso v) = N₁.leafLab v

namespace Iso

variable {n : ℕ} {V W U : Type*} [Fintype V] [Fintype W] [Fintype U]

/-- Reflexive isomorphism. -/
def refl (N : RawRootedNetwork n V) : Iso N N where
  toDigraphIso := RelIso.refl _
  leafLab_map _ := rfl

/-- Symmetric isomorphism. -/
def symm {N₁ : RawRootedNetwork n V} {N₂ : RawRootedNetwork n W} (φ : Iso N₁ N₂) : Iso N₂ N₁ where
  toDigraphIso := φ.toDigraphIso.symm
  leafLab_map w := by
    have h := φ.leafLab_map (φ.toDigraphIso.symm w)
    rw [φ.toDigraphIso.apply_symm_apply] at h
    exact h.symm

/-- Transitive composition of isomorphisms. -/
def trans {N₁ : RawRootedNetwork n V} {N₂ : RawRootedNetwork n W} {N₃ : RawRootedNetwork n U}
    (φ : Iso N₁ N₂) (ψ : Iso N₂ N₃) : Iso N₁ N₃ where
  toDigraphIso := φ.toDigraphIso.trans ψ.toDigraphIso
  leafLab_map v := (ψ.leafLab_map (φ.toDigraphIso v)).trans (φ.leafLab_map v)

theorem reticCount_eq {N₁ : RawRootedNetwork n V} {N₂ : RawRootedNetwork n W}
    (φ : Iso N₁ N₂) : N₁.reticCount = N₂.reticCount := by
  classical
  rw [reticCount_def, reticCount_def]
  refine Finset.card_bij (fun v _ ↦ φ.toDigraphIso v)
    (fun v hv ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [φ.toDigraphIso.inDegree_eq, hv])
    (fun _ _ _ _ h ↦ φ.toDigraphIso.injective h)
    (fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨v, rfl⟩ := φ.toDigraphIso.surjective w
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩, rfl⟩
      rwa [← φ.toDigraphIso.inDegree_eq])

private def mapEquivAdj (N : RawRootedNetwork n V) (e : V ≃ W) : Digraph W :=
  ⟨fun w₁ w₂ ↦ N.adj.Adj (e.symm w₁) (e.symm w₂)⟩

private def mapEquivAdjIso (N : RawRootedNetwork n V) (e : V ≃ W) :
    N.adj.Iso (mapEquivAdj N e) where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    dsimp [mapEquivAdj]
    rw [e.symm_apply_apply, e.symm_apply_apply]

omit [Fintype W] in
private lemma mapEquivAdjIso_symm_apply (N : RawRootedNetwork n V) (e : V ≃ W) (w : W) :
    (mapEquivAdjIso N e) (e.symm w) = w :=
  e.apply_symm_apply w

omit [Fintype W] in
private lemma mapEquivAdj_isSource (N : RawRootedNetwork n V) (e : V ≃ W) (w : W) :
    (mapEquivAdj N e).IsSource w ↔ N.adj.IsSource (e.symm w) := by
  have h := (mapEquivAdjIso N e).isSource_iff (v := e.symm w)
  rw [mapEquivAdjIso_symm_apply] at h
  exact h

private lemma mapEquivAdj_inDegree (N : RawRootedNetwork n V) (e : V ≃ W) (w : W) :
    (mapEquivAdj N e).inDegree w = N.adj.inDegree (e.symm w) := by
  have h := (mapEquivAdjIso N e).inDegree_eq (v := e.symm w)
  rw [mapEquivAdjIso_symm_apply] at h
  exact h

private lemma mapEquivAdj_outDegree (N : RawRootedNetwork n V) (e : V ≃ W) (w : W) :
    (mapEquivAdj N e).outDegree w = N.adj.outDegree (e.symm w) := by
  have h := (mapEquivAdjIso N e).outDegree_eq (v := e.symm w)
  rw [mapEquivAdjIso_symm_apply] at h
  exact h

/-- Transport a concrete rooted network along an arbitrary vertex equivalence `e : V ≃ W`. -/
def mapEquiv (N : RawRootedNetwork n V) (e : V ≃ W) : RawRootedNetwork n W where
  adj := mapEquivAdj N e
  leafLab w := N.leafLab (e.symm w)
  acyclic := ((mapEquivAdjIso N e).isAcyclic_iff).mp N.acyclic
  existsUnique_source := by
    obtain ⟨ρ, hρ, huniq⟩ := N.existsUnique_source
    refine ⟨e ρ, ?_, ?_⟩
    · intro w hw
      have h' : N.adj.Adj (e.symm w) (e.symm (e ρ)) := hw
      rw [e.symm_apply_apply] at h'
      exact hρ (e.symm w) h'
    · intro w hw
      have hs : N.adj.IsSource (e.symm w) := (mapEquivAdj_isSource N e w).mp hw
      exact (Equiv.symm_apply_eq e).mp (huniq _ hs)
  source_outDegree := by
    intro w hw hcard
    rw [mapEquivAdj_outDegree]
    exact N.source_outDegree (e.symm w) ((mapEquivAdj_isSource N e w).mp hw)
      (by simpa [Fintype.card_congr e] using hcard)
  leaf_iff_outDegree_zero := by
    intro w
    rw [mapEquivAdj_outDegree]
    exact N.leaf_iff_outDegree_zero (e.symm w)
  leaf_inDegree := by
    intro w ho hcard
    rw [mapEquivAdj_inDegree]
    rw [mapEquivAdj_outDegree] at ho
    exact N.leaf_inDegree (e.symm w) ho (by simpa [Fintype.card_congr e] using hcard)
  leafLab_le w := N.leafLab_le (e.symm w)
  existsUnique_leafLab k hk1 hkn := by
    obtain ⟨v, hv, huniq⟩ := N.existsUnique_leafLab k hk1 hkn
    refine ⟨e v, ?_, fun w hw ↦ (Equiv.symm_apply_eq e).mp (huniq _ hw)⟩
    dsimp only
    rwa [e.symm_apply_apply]
  internal_deg := by
    intro w hns ho
    rw [mapEquivAdj_isSource] at hns
    rw [mapEquivAdj_outDegree] at ho ⊢
    rw [mapEquivAdj_inDegree]
    exact N.internal_deg (e.symm w) hns ho
  binary_in w := by
    rw [mapEquivAdj_inDegree]
    exact N.binary_in (e.symm w)
  binary_out w := by
    rw [mapEquivAdj_outDegree]
    exact N.binary_out (e.symm w)

/-- Canonical isomorphism between `N` and `mapEquiv N e`. -/
def mapEquivIso (N : RawRootedNetwork n V) (e : V ≃ W) : Iso N (mapEquiv N e) where
  toDigraphIso :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        dsimp [mapEquiv, mapEquivAdj]
        rw [e.symm_apply_apply, e.symm_apply_apply] }
  leafLab_map v := by
    change N.leafLab (e.symm (e v)) = N.leafLab v
    rw [e.symm_apply_apply]

end Iso

end RawRootedNetwork

/-! ### 3. Quotient Isomorphism Classes -/

section QuotientClasses

/-- Setoid of concrete rooted networks on `Fin (2 * n + 2 * r - 1)` with `r` reticulations modulo
leaf-preserving digraph isomorphism. -/
def rootedNetworkSetoid (n r : ℕ) :
    Setoid {N : RawRootedNetwork n (Fin (2 * n + 2 * r - 1)) // N.reticCount = r} where
  r N₁ N₂ := Nonempty (RawRootedNetwork.Iso N₁.1 N₂.1)
  iseqv :=
    ⟨fun N ↦ ⟨RawRootedNetwork.Iso.refl N.1⟩,
     fun ⟨φ⟩ ↦ ⟨φ.symm⟩,
     fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩

/-- The finite type of isomorphism classes of rooted binary phylogenetic networks with `n` leaves
and `r` reticulations (`\mathcal{N}_{n,r}`). -/
def RootedNetwork (n r : ℕ) : Type :=
  Quotient (rootedNetworkSetoid n r)

/-- Canonical `Finite` instance on `RootedNetwork n r`. -/
noncomputable instance instFiniteRootedNetwork (n r : ℕ) : Finite (RootedNetwork n r) := by
  let S := {N : RawRootedNetwork n (Fin (2 * n + 2 * r - 1)) // N.reticCount = r}
  have hfinS : Finite S := by
    let emb : S → Digraph (Fin (2 * n + 2 * r - 1)) ×
        (Fin (2 * n + 2 * r - 1) → Fin (n + 1)) :=
      fun N ↦ ⟨N.1.adj, fun v ↦ ⟨N.1.leafLab v, Nat.lt_succ_of_le (N.1.leafLab_le v)⟩⟩
    refine Finite.of_injective emb fun N₁ N₂ heq ↦ ?_
    have h1 : N₁.1.adj = N₂.1.adj := congrArg Prod.fst heq
    have h2 : N₁.1.leafLab = N₂.1.leafLab := by
      ext v
      exact congrArg Fin.val (congrFun (congrArg Prod.snd heq) v)
    exact Subtype.ext (RawRootedNetwork.ext h1 h2)
  exact Quotient.finite (rootedNetworkSetoid n r)

/-- Noncomputable `Fintype` instance on `RootedNetwork n r`. -/
noncomputable instance instFintypeRootedNetwork (n r : ℕ) : Fintype (RootedNetwork n r) :=
  Fintype.ofFinite _

/-- The finite type of isomorphism classes of rooted binary phylogenetic trees on `n` leaves
(`\mathcal{T}_n`), realized as rooted networks with `0` reticulations. -/
abbrev RootedTree (n : ℕ) : Type :=
  RootedNetwork n 0

/-- Embed any concrete rooted network `N` on `[Fintype V]` with `N.reticCount = r` into
`RootedNetwork n r`. -/
noncomputable def RootedNetwork.mk {n r : ℕ} {V : Type*} [Fintype V]
    (N : RawRootedNetwork n V) (hr : N.reticCount = r) : RootedNetwork n r :=
  let e : V ≃ Fin (2 * n + 2 * r - 1) :=
    Fintype.equivFinOfCardEq (by rw [N.card_vertices_eq, hr])
  let N' := RawRootedNetwork.Iso.mapEquiv N e
  have hr' : N'.reticCount = r :=
    ((RawRootedNetwork.Iso.mapEquivIso N e).reticCount_eq).symm.trans hr
  Quotient.mk (rootedNetworkSetoid n r) ⟨N', hr'⟩

theorem RootedNetwork.mk_eq_mk_iff {n r : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {N₁ : RawRootedNetwork n V} (hr₁ : N₁.reticCount = r)
    {N₂ : RawRootedNetwork n W} (hr₂ : N₂.reticCount = r) :
    RootedNetwork.mk N₁ hr₁ = RootedNetwork.mk N₂ hr₂ ↔
      Nonempty (RawRootedNetwork.Iso N₁ N₂) := by
  dsimp only [RootedNetwork, RootedNetwork.mk]
  rw [Quotient.eq]
  change Nonempty (RawRootedNetwork.Iso (RawRootedNetwork.Iso.mapEquiv N₁ _)
    (RawRootedNetwork.Iso.mapEquiv N₂ _)) ↔ Nonempty (RawRootedNetwork.Iso N₁ N₂)
  constructor
  · rintro ⟨φ⟩
    exact ⟨(RawRootedNetwork.Iso.mapEquivIso N₁ _).trans
      (φ.trans (RawRootedNetwork.Iso.mapEquivIso N₂ _).symm)⟩
  · rintro ⟨ψ⟩
    exact ⟨(RawRootedNetwork.Iso.mapEquivIso N₁ _).symm.trans
      (ψ.trans (RawRootedNetwork.Iso.mapEquivIso N₂ _))⟩

/-- Concrete representative of an isomorphism class `N : RootedNetwork n r`. -/
noncomputable def RootedNetwork.rep {n r : ℕ} (N : RootedNetwork n r) :
    {R : RawRootedNetwork n (Fin (2 * n + 2 * r - 1)) // R.reticCount = r} :=
  Quotient.out N

@[simp]
theorem RootedNetwork.mk_rep {n r : ℕ} (N : RootedNetwork n r) :
    RootedNetwork.mk N.rep.1 N.rep.2 = N := by
  have hq : Quotient.mk (rootedNetworkSetoid n r) N.rep = N := Quotient.out_eq N
  conv_rhs => rw [← hq]
  dsimp only [RootedNetwork, RootedNetwork.mk]
  rw [Quotient.eq]
  exact ⟨(RawRootedNetwork.Iso.mapEquivIso N.rep.1 _).symm⟩

theorem RootedNetwork.mk_rep_out {n r : ℕ} {V : Type*} [Fintype V]
    {N : RawRootedNetwork n V} (hr : N.reticCount = r) :
    Nonempty (RawRootedNetwork.Iso N (RootedNetwork.mk N hr).rep.1) :=
  (RootedNetwork.mk_eq_mk_iff hr (RootedNetwork.mk N hr).rep.2).mp
    (RootedNetwork.mk_rep (RootedNetwork.mk N hr)).symm

end QuotientClasses

/-! ### 4. Subdivisions and Displaying -/

namespace RawRootedNetwork

/-- A concrete rooted network `N` displays a concrete rooted tree `T` if `N` contains a
subdivision of `T`: an injection `ι` preserving leaf labels and pairwise internally vertex-disjoint
directed paths `ι u :: mid h ++ [ι v]` for every arc `(u, v)` of `T` whose internal vertices are
unlabelled and outside `Set.range ι`. -/
def Displays {n : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (N : RawRootedNetwork n V) (T : RawRootedNetwork n W) : Prop :=
  ∃ (ι : W → V) (mid : ∀ ⦃u v : W⦄, T.adj.Adj u v → List V),
    Function.Injective ι ∧
    (∀ w : W, N.leafLab (ι w) = T.leafLab w) ∧
    (∀ ⦃u v : W⦄ (h : T.adj.Adj u v), (ι u :: mid h ++ [ι v]).IsChain N.adj.Adj) ∧
    (∀ ⦃u v : W⦄ (h : T.adj.Adj u v) (z : V), z ∈ mid h →
      N.leafLab z = 0 ∧ z ∉ Set.range ι) ∧
    (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : T.adj.Adj u₁ v₁) (h₂ : T.adj.Adj u₂ v₂),
      (u₁, v₁) ≠ (u₂, v₂) → (mid h₁).Disjoint (mid h₂))

lemma displays_def {n : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (N : RawRootedNetwork n V) (T : RawRootedNetwork n W) :
    N.Displays T ↔
      ∃ (ι : W → V) (mid : ∀ ⦃u v : W⦄, T.adj.Adj u v → List V),
        Function.Injective ι ∧
        (∀ w : W, N.leafLab (ι w) = T.leafLab w) ∧
        (∀ ⦃u v : W⦄ (h : T.adj.Adj u v), (ι u :: mid h ++ [ι v]).IsChain N.adj.Adj) ∧
        (∀ ⦃u v : W⦄ (h : T.adj.Adj u v) (z : V), z ∈ mid h →
          N.leafLab z = 0 ∧ z ∉ Set.range ι) ∧
        (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : T.adj.Adj u₁ v₁) (h₂ : T.adj.Adj u₂ v₂),
          (u₁, v₁) ≠ (u₂, v₂) → (mid h₁).Disjoint (mid h₂)) :=
  by rfl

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
    {N₁ : RawRootedNetwork n V₁} {N₂ : RawRootedNetwork n V₂} (φN : Iso N₁ N₂)
    {T₁ : RawRootedNetwork n W₁} {T₂ : RawRootedNetwork n W₂} (φT : Iso T₁ T₂)
    (hdisp : N₁.Displays T₁) : N₂.Displays T₂ := by
  rcases hdisp with ⟨ι, mid, hinj, hlab, hch, hmid, hdisj⟩
  refine ⟨fun w ↦ φN.toDigraphIso (ι (φT.toDigraphIso.symm w)),
    fun u v huv ↦ (mid (φT.toDigraphIso.symm.map_rel_iff.mpr huv)).map φN.toDigraphIso,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact φN.toDigraphIso.injective.comp (hinj.comp φT.toDigraphIso.symm.injective)
  · intro w
    rw [φN.leafLab_map, hlab, ← φT.leafLab_map, φT.toDigraphIso.apply_symm_apply]
  · intro u v huv
    have hc := hch (φT.toDigraphIso.symm.map_rel_iff.mpr huv)
    have hmp := isChain_map (fun a b hab ↦ φN.toDigraphIso.map_rel_iff.mpr hab) hc
    simpa [List.map_cons, List.map_append] using hmp
  · intro u v huv z hz
    rw [List.mem_map] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    obtain ⟨hz₀_lab, hz₀_rng⟩ := hmid (φT.toDigraphIso.symm.map_rel_iff.mpr huv) z₀ hz₀
    refine ⟨(φN.leafLab_map z₀).trans hz₀_lab, ?_⟩
    rintro ⟨w, hw⟩
    apply hz₀_rng
    exact ⟨φT.toDigraphIso.symm w, φN.toDigraphIso.injective hw⟩
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    refine List.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rw [List.mem_map] at hz₁ hz₂
    obtain ⟨z₁, hz₁', rfl⟩ := hz₁
    obtain ⟨z₂, hz₂', hzeq⟩ := hz₂
    obtain rfl := φN.toDigraphIso.injective hzeq
    have hne' : (φT.toDigraphIso.symm u₁, φT.toDigraphIso.symm v₁) ≠
        (φT.toDigraphIso.symm u₂, φT.toDigraphIso.symm v₂) := by
      intro heq
      apply hne
      ext
      · exact φT.toDigraphIso.symm.injective (congrArg Prod.fst heq)
      · exact φT.toDigraphIso.symm.injective (congrArg Prod.snd heq)
    exact List.disjoint_left.mp (hdisj _ _ hne') hz₁' hz₂'

theorem Iso.displays_iff {n : ℕ} {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W₁] [Fintype W₂]
    {N₁ : RawRootedNetwork n V₁} {N₂ : RawRootedNetwork n V₂} (φN : Iso N₁ N₂)
    {T₁ : RawRootedNetwork n W₁} {T₂ : RawRootedNetwork n W₂} (φT : Iso T₁ T₂) :
    N₁.Displays T₁ ↔ N₂.Displays T₂ :=
  ⟨displays_of_iso φN φT, displays_of_iso φN.symm φT.symm⟩

end RawRootedNetwork

/-- Isomorphism-class tree-display relation: `N` displays `T`. -/
def RootedNetwork.Displays {n r : ℕ} (N : RootedNetwork n r) (T : RootedTree n) : Prop :=
  Quotient.liftOn₂ N T (fun N₀ T₀ ↦ N₀.1.Displays T₀.1)
    (fun _ _ _ _ ⟨φN⟩ ⟨φT⟩ ↦ propext (RawRootedNetwork.Iso.displays_iff φN φT))

theorem RootedNetwork.displays_mk_iff {n r : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {N : RawRootedNetwork n V} (hr : N.reticCount = r)
    {T : RawRootedNetwork n W} (hT : T.reticCount = 0) :
    (RootedNetwork.mk N hr).Displays (RootedNetwork.mk T hT) ↔ N.Displays T := by
  change RawRootedNetwork.Displays _ _ ↔ N.Displays T
  exact RawRootedNetwork.Iso.displays_iff
    (RawRootedNetwork.Iso.mapEquivIso N _).symm
    (RawRootedNetwork.Iso.mapEquivIso T _).symm

theorem RootedNetwork.displays_rep_iff {n r : ℕ} (N : RootedNetwork n r) (T : RootedTree n) :
    N.Displays T ↔ N.rep.1.Displays T.rep.1 := by
  conv_lhs => rw [← RootedNetwork.mk_rep N, ← RootedNetwork.mk_rep T]
  exact RootedNetwork.displays_mk_iff N.rep.2 T.rep.2

end Papers.arxiv_2508_21749
