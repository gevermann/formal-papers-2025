module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, Peter F. Stadler,
   "Forbidden configurations and dominating bicliques in undirected 2-quasi best match graphs",
   arXiv:2502.11791, https://arxiv.org/abs/2502.11791. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTreeAut
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2502_11791.GraphPrelims

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Rooted Phylogenetic Trees, Quasi-Best Match Graphs, and Two-Colored Characterization

Formalizes rooted phylogenetic trees, ancestor order, least common ancestors, truncation maps,
qBMGs, BMGs, 2qBMGs, and un2qBMGs together with the complete tree-free characterization from
Sections 1 and 2 of Korchmaros and Stadler, *Forbidden configurations and dominating bicliques in
undirected 2-quasi best match graphs* (`arXiv:2502.11791`), under standard Lean axioms:

1. **Rooted phylogenetic trees, LCA, truncation maps, qBMGs, BMGs, and 2qBMGs**:
   ancestor partial order `treeLe`, phylogenetic condition `IsRootedPhylogeneticTree` (with its
   degree-1 leaf equivalence on trees of order at least `2` and the 1-vertex tree case), least
   common ancestor `treeLca` and `treeLcaPair`, truncation maps `IsTruncationMap`,
   `IsBestMatch`, `IsQuasiBestMatch`, `qBMG`, `IsColoredQBMG`, `IsBMG`, `IsTwoQBMG`, and
   `IsUnTwoQBMG`.
2. **Forward necessity of `(N1)`–`(N3)`**:
   every finite two-colored qBMG satisfies `(N1)`, `(N2)`, and `(N3)`.

## Main declarations

- `treeLe`, `IsRootedPhylogeneticTree`, `treeLca`, `treeLcaPair`, `IsTruncationMap`,
  `IsBestMatch`, `IsQuasiBestMatch`, `qBMG`, `IsColoredQBMG`, `IsBMG`, `IsTwoQBMG`, `IsUnTwoQBMG`
- `n1_n2_n3_of_isColoredQBMG`

## Source correspondence

- `\label{pro23112025}` (Section 1): forward direction `n1_n2_n3_of_isColoredQBMG` (the converse
  and full `iff` characterization live in `Papers.arxiv_2502_11791.QuasiBestMatch`).
- Section 2 (`\label{sec:background}`, Definition 2.1): rooted phylogenetic trees, ancestor order,
  LCA, truncation maps, qBMGs, BMGs, 2qBMGs, and un2qBMGs.

## Formalization notes

- In Section 2, a leaf of a tree is introduced as a degree-`1` vertex, and a tree is defined to be
  phylogenetic when every vertex is either a leaf or has at least two children. On a `1`-vertex
  tree, the sole vertex has `0` children and degree `0`; we use the standard rooted leaf predicate
  `hT.IsLeaf ρ w` (no children) and prove equivalence with `T.degree w = 1` whenever
  `2 ≤ Fintype.card W`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_11791

universe u v w

/-! ### 1. Rooted Phylogenetic Trees, Ancestor Order, LCA, Truncation Maps, qBMGs, and 2qBMGs -/

section PhylogeneticAndQBMG

variable {W V L S : Type*} {T : SimpleGraph W}

/-- Ancestor partial order on a rooted tree `(T, ρ)` matching `v ≼_T u`: "`u` lies on the unique
path from `ρ` to `v`". Thus `ρ` is the maximum element and leaves are minimal elements. -/
def treeLe (hT : T.IsTree) (ρ v u : W) : Prop :=
  hT.IsAncestor ρ u v

/-- Definitional unfolding of `treeLe`. -/
lemma treeLe_def (hT : T.IsTree) (ρ v u : W) :
    treeLe hT ρ v u = hT.IsAncestor ρ u v := rfl

/-- Logical characterization of `treeLe`. -/
@[grind =]
theorem treeLe_iff {hT : T.IsTree} {ρ v u : W} :
    treeLe hT ρ v u ↔ hT.IsAncestor ρ u v := Iff.rfl

/-- Reflexivity of the ancestor order `treeLe`. -/
@[simp]
theorem treeLe_refl (hT : T.IsTree) (ρ v : W) : treeLe hT ρ v v :=
  hT.isAncestor_refl ρ v

/-- Every vertex has the root `ρ` as an ancestor in `treeLe`. -/
@[simp]
theorem treeLe_root (hT : T.IsTree) (ρ v : W) : treeLe hT ρ v ρ :=
  hT.isAncestor_root ρ v

/-- The only ancestor of the root `ρ` is `ρ` itself. -/
theorem treeLe_root_iff {hT : T.IsTree} {ρ u : W} : treeLe hT ρ ρ u ↔ u = ρ :=
  hT.isAncestor_root_iff

/-- Antisymmetry of the ancestor order `treeLe`. -/
theorem treeLe_antisymm {hT : T.IsTree} {ρ u v : W}
    (huv : treeLe hT ρ u v) (hvu : treeLe hT ρ v u) : u = v :=
  hT.isAncestor_antisymm hvu huv

/-- Transitivity of the ancestor order `treeLe`. -/
theorem treeLe_trans {hT : T.IsTree} {ρ u v w : W}
    (huv : treeLe hT ρ u v) (hvw : treeLe hT ρ v w) : treeLe hT ρ u w :=
  hT.isAncestor_trans hvw huv

/-- Ancestors of a common vertex `x` are linearly ordered by `treeLe`. -/
theorem treeLe_comparable_of_treeLe {hT : T.IsTree} {ρ x u v : W}
    (hu : treeLe hT ρ x u) (hv : treeLe hT ρ x v) :
    treeLe hT ρ u v ∨ treeLe hT ρ v u := by
  have hux : u ∈ (hT.uniquePath ρ x).support := hu
  have hvx : v ∈ (hT.uniquePath ρ x).support := hv
  have split : ∀ (y z : W), y ∈ (hT.uniquePath ρ x).support → z ∈ (hT.uniquePath ρ x).support →
      T.dist ρ y ≤ T.dist ρ z → treeLe hT ρ z y := by
    intro y z hy hz hdist
    have hsplit : (hT.uniquePath ρ z).append (hT.uniquePath z x) = hT.uniquePath ρ x :=
      hT.uniquePath_append_of_mem_support hz
    have hy' : y ∈ ((hT.uniquePath ρ z).append (hT.uniquePath z x)).support := by
      rw [hsplit]; exact hy
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hy' with hy1 | hy2
    · exact hy1
    · have hy_anc : hT.IsAncestor ρ y x := hy
      have hzx : T.dist ρ z + T.dist z x = T.dist ρ x := hT.isAncestor_iff_dist_add_dist_eq.mp hz
      have hzyx : T.dist z y + T.dist y x = T.dist z x :=
        hT.dist_add_dist_eq_of_mem_uniquePath_support hy2
      have hyx_pos : T.dist ρ y + T.dist y x = T.dist ρ x :=
        hT.isAncestor_iff_dist_add_dist_eq.mp hy_anc
      have hdyz : T.dist z y = 0 := by omega
      obtain rfl : z = y := hT.connected.dist_eq_zero_iff.mp hdyz
      exact treeLe_refl hT ρ z
  rcases le_total (T.dist ρ u) (T.dist ρ v) with hle | hle
  · exact .inr (split u v hux hvx hle)
  · exact .inl (split v u hvx hux hle)

/-- Every vertex in a sector `hT.sector ρ u` satisfies `treeLe hT ρ x u`. -/
theorem mem_sector_iff_treeLe {hT : T.IsTree} {ρ u x : W} :
    x ∈ hT.sector ρ u ↔ treeLe hT ρ x u :=
  hT.mem_sector_iff

/-- Any two sectors in a rooted tree are either disjoint or nested. -/
theorem disjoint_or_subset_sector {hT : T.IsTree} (ρ u v : W) :
    Disjoint (hT.sector ρ u) (hT.sector ρ v) ∨
      hT.sector ρ u ⊆ hT.sector ρ v ∨ hT.sector ρ v ⊆ hT.sector ρ u := by
  by_cases h : ∃ x, x ∈ hT.sector ρ u ∧ x ∈ hT.sector ρ v
  · rcases h with ⟨x, hxu, hxv⟩
    rcases treeLe_comparable_of_treeLe hxu hxv with huv | hvu
    · exact .inr (.inl fun _ hz ↦ treeLe_trans hz huv)
    · exact .inr (.inr fun _ hz ↦ treeLe_trans hz hvu)
  · refine .inl (Set.disjoint_left.mpr fun x hxu hxv ↦ h ⟨x, hxu, hxv⟩)

/-- A rooted tree `(T, ρ)` is **phylogenetic** if every vertex is either a rooted leaf (zero
children) or has at least two children. -/
def IsRootedPhylogeneticTree (hT : T.IsTree) (ρ : W) : Prop :=
  ∀ w : W, hT.IsLeaf ρ w ∨ 2 ≤ (hT.children ρ w).ncard

/-- Definitional unfolding of `IsRootedPhylogeneticTree`. -/
lemma isRootedPhylogeneticTree_def (hT : T.IsTree) (ρ : W) :
    IsRootedPhylogeneticTree hT ρ = ∀ w : W, hT.IsLeaf ρ w ∨ 2 ≤ (hT.children ρ w).ncard := rfl

/-- Logical characterization of `IsRootedPhylogeneticTree`. -/
@[simp, grind =]
theorem isRootedPhylogeneticTree_iff {hT : T.IsTree} {ρ : W} :
    IsRootedPhylogeneticTree hT ρ ↔ ∀ w : W, hT.IsLeaf ρ w ∨ 2 ≤ (hT.children ρ w).ncard :=
  Iff.rfl

/-- Every finite rooted tree has at least one rooted leaf (e.g., a vertex of maximum depth). -/
theorem exists_isLeaf [Finite W] (hT : T.IsTree) (ρ : W) : ∃ w : W, hT.IsLeaf ρ w := by
  obtain ⟨w, hw⟩ := hT.exists_vertexLength_eq_height ρ
  refine ⟨w, (hT.isLeaf_iff).mpr fun c hc ↦ ?_⟩
  have hle := hT.vertexLength_le_height ρ c
  have hlen := hc.vertexLength_eq
  omega

/-- The single-vertex tree on `Unit` is a rooted phylogenetic tree with one leaf. -/
theorem isRootedPhylogeneticTree_bot_unit :
    IsRootedPhylogeneticTree (SimpleGraph.IsTree.of_subsingleton (G := (⊥ : SimpleGraph Unit)))
      () := by
  intro w
  left
  rw [SimpleGraph.IsTree.isLeaf_iff]
  intro c hc
  exact hc.ne rfl

/-- On any finite rooted phylogenetic tree of order at least `2`, rooted leaves (`IsLeaf ρ w`)
coincide with vertices of undirected degree `1`. -/
theorem IsRootedPhylogeneticTree.isLeaf_iff_degree_eq_one [Fintype W] [DecidableRel T.Adj]
    {hT : T.IsTree} {ρ : W} (hP : IsRootedPhylogeneticTree hT ρ) (hcard : 2 ≤ Fintype.card W)
    {w : W} : hT.IsLeaf ρ w ↔ T.degree w = 1 := by
  classical
  have hpart : T.neighborFinset w =
      (if w = ρ then ∅ else {hT.treeParent ρ w}) ∪ hT.childrenFinset ρ w := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, hT.mem_childrenFinset_iff,
      hT.adj_iff_isChild_or_isChild (o := ρ)]
    by_cases hw : w = ρ
    · subst hw
      simp only [↓reduceIte, Finset.notMem_empty, false_or]
      exact ⟨fun h ↦ h.elim id fun hu ↦ (hu.ne_root rfl).elim, .inl⟩
    · simp only [hw, ↓reduceIte, Finset.mem_singleton]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with hu | hu
        · exact .inr hu
        · exact .inl ((hT.treeParent_eq_iff hw).mpr hu).symm
      · rcases h with hu | hu
        · exact .inr (hu ▸ hT.isChild_treeParent hw)
        · exact .inl hu
  have hdisj : Disjoint (if w = ρ then ∅ else {hT.treeParent ρ w}) (hT.childrenFinset ρ w) := by
    by_cases hw : w = ρ
    · simp [hw]
    · simp only [hw, ↓reduceIte, Finset.disjoint_singleton_left, hT.mem_childrenFinset_iff]
      intro hchild
      exact hT.notMem_sector_of_isChild (hT.isChild_treeParent hw) hchild.isAncestor
  have hdeg : T.degree w = (if w = ρ then 0 else 1) + (hT.childrenFinset ρ w).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj]
    split_ifs <;> simp
  have hncard : (hT.children ρ w).ncard = (hT.childrenFinset ρ w).card := by
    rw [← hT.coe_childrenFinset ρ w, Set.ncard_coe_finset]
  by_cases hw : w = ρ
  · subst hw
    have hnotLeaf : ¬ hT.IsLeaf w w := by
      intro hleaf
      have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, hv⟩ := exists_ne w
      have hv_mem : v ∈ hT.sector w w ∧ v ≠ w := ⟨hT.isAncestor_root w v, hv⟩
      obtain ⟨c, ⟨hc, -⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp hv_mem
      exact (hT.isLeaf_iff.mp hleaf) c hc
    have hge2 : 2 ≤ (hT.childrenFinset w w).card := by
      rcases hP w with hl | hc
      · exact (hnotLeaf hl).elim
      · omega
    simp only [hnotLeaf, false_iff]
    rw [hdeg]
    simp only [↓reduceIte, zero_add]
    omega
  · simp only [hw, ↓reduceIte] at hdeg
    rcases hP w with hl | hc
    · have hzero : (hT.childrenFinset ρ w).card = 0 := by
        rw [← hncard, (hT.isLeaf_def ρ w).mp hl, Set.ncard_empty]
      simp [hl, hdeg, hzero]
    · have hnotLeaf : ¬ hT.IsLeaf ρ w := by
        intro hl
        rw [(hT.isLeaf_def ρ w).mp hl, Set.ncard_empty] at hc
        omega
      simp only [hnotLeaf, false_iff]
      omega

/-- Existence and uniqueness of the least common ancestor (`treeLe`-minimum common ancestor)
of any nonempty vertex subset `A ⊆ W` in a rooted tree `(T, ρ)`. -/
theorem existsUnique_treeLca (hT : T.IsTree) (ρ : W) (A : Set W) (hA : A.Nonempty) :
    ∃! m : W,
      (∀ a ∈ A, treeLe hT ρ a m) ∧ ∀ z : W, (∀ a ∈ A, treeLe hT ρ a z) → treeLe hT ρ m z := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA
  let S : Finset W := (hT.ancestorFinset ρ a₀).filter fun z ↦ ∀ a ∈ A, treeLe hT ρ a z
  have hρ : ρ ∈ S := Finset.mem_filter.mpr
    ⟨hT.mem_ancestorFinset_iff.mpr (hT.isAncestor_root ρ a₀), fun a _ ↦ treeLe_root hT ρ a⟩
  obtain ⟨m, hmS, hm_max⟩ := S.exists_max_image (T.dist ρ) ⟨ρ, hρ⟩
  have hm_common : ∀ a ∈ A, treeLe hT ρ a m := (Finset.mem_filter.mp hmS).2
  have hm_min : ∀ z : W, (∀ a ∈ A, treeLe hT ρ a z) → treeLe hT ρ m z := by
    intro z hz
    have hma₀ : treeLe hT ρ a₀ m := hm_common a₀ ha₀
    have hza₀ : treeLe hT ρ a₀ z := hz a₀ ha₀
    rcases treeLe_comparable_of_treeLe hma₀ hza₀ with hmz | hzm
    · exact hmz
    · have hzS : z ∈ S := Finset.mem_filter.mpr ⟨hT.mem_ancestorFinset_iff.mpr hza₀, hz⟩
      have hle := hm_max z hzS
      have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp hzm
      have hdzm : T.dist m z = 0 := by omega
      obtain rfl : m = z := hT.connected.dist_eq_zero_iff.mp hdzm
      exact treeLe_refl hT ρ m
  refine ⟨m, ⟨hm_common, hm_min⟩, fun m' hm' ↦ ?_⟩
  exact treeLe_antisymm (hm'.2 m hm_common) (hm_min m' hm'.1)

/-- The **least common ancestor** `lca_T(A)` of a nonempty vertex subset `A ⊆ W` in `(T, ρ)`. -/
noncomputable def treeLca (hT : T.IsTree) (ρ : W) (A : Set W) (hA : A.Nonempty) : W :=
  Classical.choose (existsUnique_treeLca hT ρ A hA)

/-- Universal property of `treeLca`: `treeLca hT ρ A hA ≼_T z` iff `z` is a common ancestor of
all vertices in `A`. -/
theorem treeLe_treeLca_iff {hT : T.IsTree} {ρ : W} {A : Set W} {hA : A.Nonempty} {z : W} :
    treeLe hT ρ (treeLca hT ρ A hA) z ↔ ∀ a ∈ A, treeLe hT ρ a z := by
  have hspec := (Classical.choose_spec (existsUnique_treeLca hT ρ A hA)).1
  exact ⟨fun hmz a ha ↦ treeLe_trans (hspec.1 a ha) hmz, hspec.2 z⟩

/-- Every element of `A` satisfies `a ≼_T treeLca hT ρ A hA`. -/
theorem treeLe_of_mem_treeLca {hT : T.IsTree} {ρ : W} {A : Set W} {hA : A.Nonempty} {a : W}
    (ha : a ∈ A) : treeLe hT ρ a (treeLca hT ρ A hA) :=
  (Classical.choose_spec (existsUnique_treeLca hT ρ A hA)).1.1 a ha

/-- Uniqueness characterization of `treeLca`. -/
theorem treeLca_eq_iff {hT : T.IsTree} {ρ : W} {A : Set W} {hA : A.Nonempty} {m : W} :
    treeLca hT ρ A hA = m ↔
      (∀ a ∈ A, treeLe hT ρ a m) ∧ ∀ z : W, (∀ a ∈ A, treeLe hT ρ a z) → treeLe hT ρ m z := by
  constructor
  · rintro rfl
    exact (Classical.choose_spec (existsUnique_treeLca hT ρ A hA)).1
  · intro hm
    exact (Classical.choose_spec (existsUnique_treeLca hT ρ A hA)).2 m hm |>.symm

/-- Binary least common ancestor `lca_T(x, y)` in a rooted tree `(T, ρ)`. -/
noncomputable def treeLcaPair (hT : T.IsTree) (ρ x y : W) : W :=
  treeLca hT ρ {x, y} ⟨x, Set.mem_insert x {y}⟩

/-- Universal property of `treeLcaPair`. -/
@[simp, grind =]
theorem treeLe_treeLcaPair_iff {hT : T.IsTree} {ρ x y z : W} :
    treeLe hT ρ (treeLcaPair hT ρ x y) z ↔ treeLe hT ρ x z ∧ treeLe hT ρ y z := by
  have hspec := @treeLe_treeLca_iff W T hT ρ {x, y} ⟨x, Set.mem_insert x {y}⟩ z
  change treeLe hT ρ (treeLca hT ρ {x, y} ⟨x, Set.mem_insert x {y}⟩) z ↔ _
  rw [hspec]
  simp

/-- Every vertex `x` has `treeLcaPair hT ρ x y` as an ancestor. -/
theorem treeLe_left_treeLcaPair (hT : T.IsTree) (ρ x y : W) :
    treeLe hT ρ x (treeLcaPair hT ρ x y) :=
  (treeLe_treeLcaPair_iff.mp (treeLe_refl hT ρ _)).1

/-- Every vertex `y` has `treeLcaPair hT ρ x y` as an ancestor. -/
theorem treeLe_right_treeLcaPair (hT : T.IsTree) (ρ x y : W) :
    treeLe hT ρ y (treeLcaPair hT ρ x y) :=
  (treeLe_treeLcaPair_iff.mp (treeLe_refl hT ρ _)).2

/-- Symmetry of binary least common ancestor `treeLcaPair`. -/
theorem treeLcaPair_comm (hT : T.IsTree) (ρ x y : W) :
    treeLcaPair hT ρ x y = treeLcaPair hT ρ y x :=
  treeLe_antisymm
    (treeLe_treeLcaPair_iff.mpr ⟨treeLe_right_treeLcaPair hT ρ y x,
      treeLe_left_treeLcaPair hT ρ y x⟩)
    (treeLe_treeLcaPair_iff.mpr ⟨treeLe_right_treeLcaPair hT ρ x y,
      treeLe_left_treeLcaPair hT ρ x y⟩)

/-- Idempotence of binary least common ancestor `treeLcaPair`. -/
@[simp]
theorem treeLcaPair_self (hT : T.IsTree) (ρ x : W) : treeLcaPair hT ρ x x = x :=
  treeLe_antisymm (treeLe_treeLcaPair_iff.mpr ⟨treeLe_refl hT ρ x, treeLe_refl hT ρ x⟩)
    (treeLe_left_treeLcaPair hT ρ x x)

/-- If `x` and `y` belong to sectors of distinct children `c₁ ≠ c₂` of `u`, then
`treeLcaPair hT ρ x y = u`. -/
theorem treeLcaPair_eq_of_isChild_ne {hT : T.IsTree} {ρ u c₁ c₂ x y : W}
    (hc₁ : hT.IsChild ρ u c₁) (hc₂ : hT.IsChild ρ u c₂) (hne : c₁ ≠ c₂)
    (hx : x ∈ hT.sector ρ c₁) (hy : y ∈ hT.sector ρ c₂) :
    treeLcaPair hT ρ x y = u := by
  refine @treeLe_antisymm W T hT ρ (treeLcaPair hT ρ x y) u ?_ ?_
  · exact treeLe_treeLcaPair_iff.mpr
      ⟨treeLe_trans hx hc₁.isAncestor, treeLe_trans hy hc₂.isAncestor⟩
  · have hm_mem : treeLcaPair hT ρ x y ∈ hT.sector ρ u :=
      treeLe_treeLcaPair_iff.mpr
        ⟨treeLe_trans hx hc₁.isAncestor, treeLe_trans hy hc₂.isAncestor⟩
    by_contra hnot
    have hne_u : treeLcaPair hT ρ x y ≠ u := fun heq ↦ hnot (heq ▸ treeLe_refl hT ρ u)
    obtain ⟨c, ⟨huc, hmc⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hm_mem, hne_u⟩
    have hxc : x ∈ hT.sector ρ c := treeLe_trans (treeLe_left_treeLcaPair hT ρ x y) hmc
    have hyc : y ∈ hT.sector ρ c := treeLe_trans (treeLe_right_treeLcaPair hT ρ x y) hmc
    by_cases hcc₁ : c = c₁
    · subst hcc₁
      exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) hyc hy
    · exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne huc hc₁ hcc₁) hxc hx

/-- A **truncation map** `u_T : L × S → V(T)` on a leaf-colored tree `(T, σ)` maps `(x, s)` to an
ancestor of `x` along the path from `ρ` to `x`, with `u_T(x, σ(x)) = x`. -/
def IsTruncationMap (hT : T.IsTree) (ρ : W) (leaf : L ↪ W) (σ : L → S)
    (uT : L → S → W) : Prop :=
  (∀ x : L, ∀ s : S, treeLe hT ρ (leaf x) (uT x s)) ∧ ∀ x : L, uT x (σ x) = leaf x

/-- Definitional unfolding of `IsTruncationMap`. -/
lemma isTruncationMap_def (hT : T.IsTree) (ρ : W) (leaf : L ↪ W) (σ : L → S)
    (uT : L → S → W) :
    IsTruncationMap hT ρ leaf σ uT =
      ((∀ x : L, ∀ s : S, treeLe hT ρ (leaf x) (uT x s)) ∧ ∀ x : L, uT x (σ x) = leaf x) := rfl

/-- Logical characterization of `IsTruncationMap`. -/
@[simp, grind =]
theorem isTruncationMap_iff {hT : T.IsTree} {ρ : W} {leaf : L ↪ W} {σ : L → S}
    {uT : L → S → W} :
    IsTruncationMap hT ρ leaf σ uT ↔
      (∀ x : L, ∀ s : S, treeLe hT ρ (leaf x) (uT x s)) ∧ ∀ x : L, uT x (σ x) = leaf x :=
  Iff.rfl

/-- Leaf `y` is a **best match** of leaf `x` in `(T, σ)` if `σ x ≠ σ y` and
`lca(x, y) ≼_T lca(x, y')` for every leaf `y'` of color `σ y`. -/
def IsBestMatch (hT : T.IsTree) (ρ : W) (leaf : L ↪ W) (σ : L → S) (x y : L) : Prop :=
  σ x ≠ σ y ∧
    ∀ y' : L, σ y' = σ y → treeLe hT ρ (treeLcaPair hT ρ (leaf x) (leaf y))
      (treeLcaPair hT ρ (leaf x) (leaf y'))

/-- Definitional unfolding of `IsBestMatch`. -/
lemma isBestMatch_def (hT : T.IsTree) (ρ : W) (leaf : L ↪ W) (σ : L → S) (x y : L) :
    IsBestMatch hT ρ leaf σ x y =
      (σ x ≠ σ y ∧
        ∀ y' : L, σ y' = σ y → treeLe hT ρ (treeLcaPair hT ρ (leaf x) (leaf y))
          (treeLcaPair hT ρ (leaf x) (leaf y'))) := rfl

/-- Logical characterization of `IsBestMatch`. -/
theorem isBestMatch_iff {hT : T.IsTree} {ρ : W} {leaf : L ↪ W} {σ : L → S} {x y : L} :
    IsBestMatch hT ρ leaf σ x y ↔
      σ x ≠ σ y ∧
        ∀ y' : L, σ y' = σ y → treeLe hT ρ (treeLcaPair hT ρ (leaf x) (leaf y))
          (treeLcaPair hT ρ (leaf x) (leaf y')) := Iff.rfl

/-- Leaf `y` is a **quasi-best match** of leaf `x` w.r.t. `(T, σ)` and `u_T` if `y` is a best match
of `x` and `lca_T(x, y) ≼_T u_T(x, σ(y))`. -/
def IsQuasiBestMatch (hT : T.IsTree) (ρ : W) (leaf : L ↪ W) (σ : L → S)
    (uT : L → S → W) (x y : L) : Prop :=
  IsBestMatch hT ρ leaf σ x y ∧ treeLe hT ρ (treeLcaPair hT ρ (leaf x) (leaf y)) (uT x (σ y))

/-- Definitional unfolding of `IsQuasiBestMatch`. -/
lemma isQuasiBestMatch_def (hT : T.IsTree) (ρ : W) (leaf : L ↪ W) (σ : L → S)
    (uT : L → S → W) (x y : L) :
    IsQuasiBestMatch hT ρ leaf σ uT x y =
      (IsBestMatch hT ρ leaf σ x y ∧
        treeLe hT ρ (treeLcaPair hT ρ (leaf x) (leaf y)) (uT x (σ y))) := rfl

/-- Logical characterization of `IsQuasiBestMatch`. -/
theorem isQuasiBestMatch_iff {hT : T.IsTree} {ρ : W} {leaf : L ↪ W} {σ : L → S}
    {uT : L → S → W} {x y : L} :
    IsQuasiBestMatch hT ρ leaf σ uT x y ↔
      IsBestMatch hT ρ leaf σ x y ∧
        treeLe hT ρ (treeLcaPair hT ρ (leaf x) (leaf y)) (uT x (σ y)) := Iff.rfl

/-- The **quasi-best match graph** `qBMG(T, σ, u_T)` on vertex set `L`. -/
def qBMG (hT : T.IsTree) (ρ : W) (leaf : L ↪ W) (σ : L → S) (uT : L → S → W) : Digraph L where
  Adj := IsQuasiBestMatch hT ρ leaf σ uT

/-- Definitional unfolding of `qBMG`. -/
lemma qBMG_def (hT : T.IsTree) (ρ : W) (leaf : L ↪ W) (σ : L → S) (uT : L → S → W) :
    qBMG hT ρ leaf σ uT = ⟨IsQuasiBestMatch hT ρ leaf σ uT⟩ := rfl

/-- Adjacency characterization for `qBMG`. -/
@[simp, grind =]
theorem qBMG_adj {hT : T.IsTree} {ρ : W} {leaf : L ↪ W} {σ : L → S} {uT : L → S → W}
    {x y : L} :
    (qBMG hT ρ leaf σ uT).Adj x y ↔ IsQuasiBestMatch hT ρ leaf σ uT x y := Iff.rfl

/-- Every two-colored `qBMG` is properly colored by `σ`. -/
theorem isProperTwoColoring_qBMG (hT : T.IsTree) (ρ : W) (leaf : L ↪ W) (σ : L → Bool)
    (uT : L → Bool → W) : IsProperTwoColoring (qBMG hT ρ leaf σ uT) σ :=
  fun _ _ hadj ↦ hadj.1.1

/-- Every `qBMG` is loopless. -/
theorem isLoopless_qBMG (hT : T.IsTree) (ρ : W) (leaf : L ↪ W) (σ : L → S) (uT : L → S → W) :
    (qBMG hT ρ leaf σ uT).IsLoopless :=
  fun _ hadj ↦ hadj.1.1 rfl

/-- When `u_T(x, s) = ρ` for every `s ≠ σ(x)`, the quasi-best match graph coincides with the
best match relation (best match graph, BMG). -/
theorem qBMG_eq_bestMatch_of_eq_root {hT : T.IsTree} {ρ : W} {leaf : L ↪ W} {σ : L → S}
    {uT : L → S → W} (hu : ∀ x : L, ∀ s : S, s ≠ σ x → uT x s = ρ) {x y : L} :
    (qBMG hT ρ leaf σ uT).Adj x y ↔ IsBestMatch hT ρ leaf σ x y := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rw [hu x (σ y) h.1.symm]
  exact treeLe_root hT ρ _

/-- A vertex-colored digraph `(D, σ)` is a **colored quasi-best match graph (qBMG)** if it is
realized by a finite rooted phylogenetic tree `(T, ρ)`, a bijection from `V` onto its leaves, and
a truncation map `u_T`. -/
def IsColoredQBMG {V : Type u} {S : Type v} (D : Digraph V) (σ : V → S) : Prop :=
  ∃ (W : Type u) (_ : Fintype W) (T : SimpleGraph W) (hT : T.IsTree) (ρ : W)
    (leaf : V ↪ W) (uT : V → S → W),
    IsRootedPhylogeneticTree hT ρ ∧
      Set.range leaf = {w : W | hT.IsLeaf ρ w} ∧
      IsTruncationMap hT ρ leaf σ uT ∧
      D = qBMG hT ρ leaf σ uT

/-- Definitional unfolding of `IsColoredQBMG`. -/
lemma isColoredQBMG_def {V : Type u} {S : Type v} (D : Digraph V) (σ : V → S) :
    IsColoredQBMG D σ =
      (∃ (W : Type u) (_ : Fintype W) (T : SimpleGraph W) (hT : T.IsTree) (ρ : W)
        (leaf : V ↪ W) (uT : V → S → W),
        IsRootedPhylogeneticTree hT ρ ∧
          Set.range leaf = {w : W | hT.IsLeaf ρ w} ∧
          IsTruncationMap hT ρ leaf σ uT ∧
          D = qBMG hT ρ leaf σ uT) := rfl

/-- A vertex-colored digraph `(D, σ)` is a **best match graph (BMG)** if it is realized as `qBMG`
with trivial truncation `u_T(x, s) = ρ` for all `s ≠ σ(x)`. -/
def IsBMG {V : Type u} {S : Type v} (D : Digraph V) (σ : V → S) : Prop :=
  ∃ (W : Type u) (_ : Fintype W) (T : SimpleGraph W) (hT : T.IsTree) (ρ : W)
    (leaf : V ↪ W),
    IsRootedPhylogeneticTree hT ρ ∧
      Set.range leaf = {w : W | hT.IsLeaf ρ w} ∧
      D = ⟨IsBestMatch hT ρ leaf σ⟩

/-- Definitional unfolding of `IsBMG`. -/
lemma isBMG_def {V : Type u} {S : Type v} (D : Digraph V) (σ : V → S) :
    IsBMG D σ =
      (∃ (W : Type u) (_ : Fintype W) (T : SimpleGraph W) (hT : T.IsTree) (ρ : W)
        (leaf : V ↪ W),
        IsRootedPhylogeneticTree hT ρ ∧
          Set.range leaf = {w : W | hT.IsLeaf ρ w} ∧
          D = ⟨IsBestMatch hT ρ leaf σ⟩) := rfl

/-- Logical characterization of `IsBMG`. -/
theorem isBMG_iff {V : Type u} {S : Type v} {D : Digraph V} {σ : V → S} :
    IsBMG D σ ↔
      ∃ (W : Type u) (_ : Fintype W) (T : SimpleGraph W) (hT : T.IsTree) (ρ : W)
        (leaf : V ↪ W),
        IsRootedPhylogeneticTree hT ρ ∧
          Set.range leaf = {w : W | hT.IsLeaf ρ w} ∧
          D = ⟨IsBestMatch hT ρ leaf σ⟩ := Iff.rfl

/-- Every BMG is a colored qBMG. -/
theorem IsBMG.isColoredQBMG {V : Type u} {S : Type v} {D : Digraph V} {σ : V → S}
    (h : IsBMG D σ) : IsColoredQBMG D σ := by
  classical
  rcases h with ⟨W, hfin, T, hT, ρ, leaf, hP, hrange, rfl⟩
  let uT : V → S → W := fun x s ↦ if s = σ x then leaf x else ρ
  refine ⟨W, hfin, T, hT, ρ, leaf, uT, hP, hrange, ?_, ?_⟩
  · refine ⟨fun x s ↦ ?_, fun x ↦ by simp [uT]⟩
    dsimp only [uT]
    split_ifs
    · exact treeLe_refl hT ρ (leaf x)
    · exact treeLe_root hT ρ (leaf x)
  · ext x y
    change IsBestMatch hT ρ leaf σ x y ↔
      IsBestMatch hT ρ leaf σ x y ∧ treeLe hT ρ (treeLcaPair hT ρ (leaf x) (leaf y)) (uT x (σ y))
    refine ⟨fun hbm ↦ ⟨hbm, ?_⟩, fun hqbm ↦ hqbm.1⟩
    dsimp only [uT]
    simp only [hbm.1.symm, ↓reduceIte]
    exact treeLe_root hT ρ _

/-- Every colored qBMG has a finite vertex type. -/
theorem IsColoredQBMG.finite {V : Type u} {S : Type v} {D : Digraph V} {σ : V → S}
    (h : IsColoredQBMG D σ) : Finite V := by
  rcases h with ⟨W, _, T, hT, ρ, leaf, uT, _⟩
  exact Finite.of_injective leaf leaf.injective

/-- Every colored qBMG has a nonempty vertex type (since every finite rooted tree has a leaf). -/
theorem IsColoredQBMG.nonempty {V : Type u} {S : Type v} {D : Digraph V} {σ : V → S}
    (h : IsColoredQBMG D σ) : Nonempty V := by
  rcases h with ⟨W, _, T, hT, ρ, leaf, uT, _, hrange, _⟩
  obtain ⟨w, hw⟩ := exists_isLeaf hT ρ
  have hw_mem : w ∈ Set.range leaf := hrange.symm ▸ hw
  obtain ⟨v, _⟩ := hw_mem
  exact ⟨v⟩

/-- Every colored qBMG is loopless. -/
theorem IsColoredQBMG.isLoopless {V : Type u} {S : Type v} {D : Digraph V} {σ : V → S}
    (h : IsColoredQBMG D σ) : D.IsLoopless := by
  rcases h with ⟨W, _, T, hT, ρ, leaf, uT, _, _, _, rfl⟩
  exact isLoopless_qBMG hT ρ leaf σ uT

/-- Every two-colored qBMG is properly two-colored. -/
theorem IsColoredQBMG.isProperTwoColoring {V : Type u} {D : Digraph V} {σ : V → Bool}
    (h : IsColoredQBMG D σ) : IsProperTwoColoring D σ := by
  rcases h with ⟨W, _, T, hT, ρ, leaf, uT, _, _, _, rfl⟩
  exact isProperTwoColoring_qBMG hT ρ leaf σ uT

/-- A digraph `D` is a **2-quasi best match graph (2qBMG)** if it admits a Boolean leaf coloring
`σ : V → Bool` making `(D, σ)` a colored qBMG. -/
def IsTwoQBMG {V : Type u} (D : Digraph V) : Prop :=
  ∃ σ : V → Bool, IsColoredQBMG D σ

/-- Definitional unfolding of `IsTwoQBMG`. -/
lemma isTwoQBMG_def {V : Type u} (D : Digraph V) :
    IsTwoQBMG D = (∃ σ : V → Bool, IsColoredQBMG D σ) := rfl

/-- Logical characterization of `IsTwoQBMG`. -/
@[simp, grind =]
theorem isTwoQBMG_iff_exists {V : Type u} {D : Digraph V} :
    IsTwoQBMG D ↔ ∃ σ : V → Bool, IsColoredQBMG D σ := Iff.rfl

/-- Every 2qBMG has a finite vertex type. -/
theorem IsTwoQBMG.finite {V : Type u} {D : Digraph V} (h : IsTwoQBMG D) : Finite V :=
  let ⟨_, hσ⟩ := h; hσ.finite

/-- Every 2qBMG has a nonempty vertex type. -/
theorem IsTwoQBMG.nonempty {V : Type u} {D : Digraph V} (h : IsTwoQBMG D) : Nonempty V :=
  let ⟨_, hσ⟩ := h; hσ.nonempty

/-- Every 2qBMG is loopless. -/
theorem IsTwoQBMG.isLoopless {V : Type u} {D : Digraph V} (h : IsTwoQBMG D) : D.IsLoopless :=
  let ⟨_, hσ⟩ := h; hσ.isLoopless

/-- Every 2qBMG has a bipartite underlying undirected graph. -/
theorem IsTwoQBMG.isBipartite {V : Type u} {D : Digraph V} (h : IsTwoQBMG D) :
    D.toSimpleGraphInclusive.IsBipartite :=
  let ⟨_, hσ⟩ := h; hσ.isProperTwoColoring.isBipartite

/-- An undirected simple graph `G` is an **undirected 2-quasi best match graph (un2qBMG)** if it
is the inclusive underlying simple graph of some 2qBMG `D`. -/
def IsUnTwoQBMG {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ D : Digraph V, IsTwoQBMG D ∧ D.toSimpleGraphInclusive = G

/-- Definitional unfolding of `IsUnTwoQBMG`. -/
lemma isUnTwoQBMG_def {V : Type u} (G : SimpleGraph V) :
    IsUnTwoQBMG G = (∃ D : Digraph V, IsTwoQBMG D ∧ D.toSimpleGraphInclusive = G) := rfl

/-- Logical characterization of `IsUnTwoQBMG`. -/
@[simp, grind =]
theorem isUnTwoQBMG_iff {V : Type u} {G : SimpleGraph V} :
    IsUnTwoQBMG G ↔ ∃ D : Digraph V, IsTwoQBMG D ∧ D.toSimpleGraphInclusive = G := Iff.rfl

/-- Every un2qBMG has a finite vertex type. -/
theorem IsUnTwoQBMG.finite {V : Type u} {G : SimpleGraph V} (h : IsUnTwoQBMG G) : Finite V :=
  let ⟨_, hD, _⟩ := h; hD.finite

/-- Every un2qBMG has a nonempty vertex type. -/
theorem IsUnTwoQBMG.nonempty {V : Type u} {G : SimpleGraph V} (h : IsUnTwoQBMG G) : Nonempty V :=
  let ⟨_, hD, _⟩ := h; hD.nonempty

/-- Every un2qBMG is bipartite. -/
theorem IsUnTwoQBMG.isBipartite {V : Type u} {G : SimpleGraph V} (h : IsUnTwoQBMG G) :
    G.IsBipartite := by
  rcases h with ⟨D, hD, rfl⟩
  exact hD.isBipartite

end PhylogeneticAndQBMG

/-! ### 2. Forward Proof of `(N1)`–`(N3)` for Two-Colored qBMGs -/

section ForwardProposition

private lemma bestMatch_sector_eq_filter {V : Type u} {W : Type*} {T : SimpleGraph W}
    {hT : T.IsTree} {ρ : W} {leaf : V ↪ W}
    {σ : V → Bool} {x y : V} (hbm : IsBestMatch hT ρ leaf σ x y) :
    ∀ z : V, IsBestMatch hT ρ leaf σ x z ↔
      σ z = σ y ∧ leaf z ∈ hT.sector ρ (treeLcaPair hT ρ (leaf x) (leaf y)) := by
  intro z
  constructor
  · intro hbmz
    refine ⟨?_, ?_⟩
    · have hx := hbm.1; have hz := hbmz.1
      cases hcx : σ x <;> cases hcy : σ y <;> cases hcz : σ z <;> simp_all
    · have hcz : σ z = σ y := by
        have hx := hbm.1; have hz := hbmz.1
        cases hcx : σ x <;> cases hcy : σ y <;> cases hcz : σ z <;> simp_all
      have hle1 := hbm.2 z hcz
      have hle2 := hbmz.2 y hcz.symm
      have heq : treeLcaPair hT ρ (leaf x) (leaf z) = treeLcaPair hT ρ (leaf x) (leaf y) :=
        treeLe_antisymm hle2 hle1
      rw [← heq]
      exact treeLe_right_treeLcaPair hT ρ (leaf x) (leaf z)
  · rintro ⟨hcz, hsec⟩
    refine ⟨hcz ▸ hbm.1, fun y' hy' ↦ ?_⟩
    have hle1 : treeLe hT ρ (treeLcaPair hT ρ (leaf x) (leaf z))
        (treeLcaPair hT ρ (leaf x) (leaf y)) :=
      treeLe_treeLcaPair_iff.mpr ⟨treeLe_left_treeLcaPair hT ρ (leaf x) (leaf y), hsec⟩
    exact treeLe_trans hle1 (hbm.2 y' (hy'.trans hcz))

/-- Every two-colored `qBMG` satisfies `(N1)`, `(N2)`, and `(N3)`. -/
theorem n1_n2_n3_of_isColoredQBMG {V : Type u} {D : Digraph V} {σ : V → Bool}
    (h : IsColoredQBMG D σ) :
    IsN1Free D ∧ IsBiTransitive D ∧ HasNestedOutNeighbors D := by
  rcases h with ⟨W, _, T, hT, ρ, leaf, uT, _, _, _, rfl⟩
  let m : ∀ x y : V, W := fun x y ↦ treeLcaPair hT ρ (leaf x) (leaf y)
  have adj_sector : ∀ {x y z : V}, (qBMG hT ρ leaf σ uT).Adj x y →
      ((qBMG hT ρ leaf σ uT).Adj x z ↔ σ z ≠ σ x ∧ leaf z ∈ hT.sector ρ (m x y)) := by
    intro x y z hxy
    have hbm := bestMatch_sector_eq_filter hxy.1 z
    constructor
    · intro hxz
      have hmem := (hbm.mp hxz.1).2
      exact ⟨hxz.1.1.symm, hmem⟩
    · rintro ⟨hcz, hsec⟩
      have hzy : σ z = σ y := by
        have hxy_c := hxy.1.1
        cases h1 : σ x <;> cases h2 : σ y <;> cases h3 : σ z <;> simp_all
      have hbmz : IsBestMatch hT ρ leaf σ x z := hbm.mpr ⟨hzy, hsec⟩
      have hle_eq : m x z = m x y := treeLe_antisymm (hbmz.2 y hzy.symm) (hxy.1.2 z hzy)
      refine ⟨hbmz, ?_⟩
      change treeLe hT ρ (m x z) (uT x (σ z))
      rw [hle_eq, hzy]
      exact hxy.2
  have sector_subset_of_adj : ∀ {x y : V}, (qBMG hT ρ leaf σ uT).Adj x y →
      ∀ {w : V}, (qBMG hT ρ leaf σ uT).Adj y w → hT.sector ρ (m y w) ⊆ hT.sector ρ (m x y) := by
    intro x y hxy w hyw
    have hm_le : treeLe hT ρ (m y w) (m x y) := by
      have hcm_eq : σ x = σ w := by
        have h1 := hxy.1.1; have h2 := hyw.1.1
        cases c1 : σ x <;> cases c2 : σ y <;> cases c3 : σ w <;> simp_all
      have hbm_yx : treeLe hT ρ (m y w) (m y x) := hyw.1.2 x hcm_eq
      have hm_yx_le : treeLe hT ρ (m y x) (m x y) := by
        dsimp only [m]
        rw [treeLcaPair_comm]
        exact treeLe_refl hT ρ _
      exact treeLe_trans hbm_yx hm_yx_le
    exact fun z hz ↦ treeLe_trans hz hm_le
  refine ⟨?_, ?_, ?_⟩
  · intro u v _ huv hvu
    have aux : ∀ ⦃a b : V⦄, ¬ (qBMG hT ρ leaf σ uT).Adj a b → ¬ (qBMG hT ρ leaf σ uT).Adj b a →
        Disjoint ((qBMG hT ρ leaf σ uT).outNeighborSet b)
          (⋃ t ∈ (qBMG hT ρ leaf σ uT).outNeighborSet a,
            (qBMG hT ρ leaf σ uT).outNeighborSet t) := by
      intro a b hab hba
      rw [Set.disjoint_left]
      intro w hbw hw2
      simp only [Set.mem_iUnion, Digraph.mem_outNeighborSet_iff] at hw2
      obtain ⟨t, hat, htw⟩ := hw2
      have hsub : hT.sector ρ (m t w) ⊆ hT.sector ρ (m a t) := sector_subset_of_adj hat htw
      have hwa : leaf w ∈ hT.sector ρ (m a t) :=
        hsub (treeLe_right_treeLcaPair hT ρ (leaf t) (leaf w))
      have hwb : leaf w ∈ hT.sector ρ (m b w) := treeLe_right_treeLcaPair hT ρ (leaf b) (leaf w)
      rcases disjoint_or_subset_sector ρ (m a t) (m b w) with hdisj | hsub1 | hsub2
      · exact Set.disjoint_left.mp hdisj hwa hwb
      · have hba_col : σ a ≠ σ b := by
          have := hat.1.1; have := htw.1.1; have := hbw.1.1
          cases c1 : σ a <;> cases c2 : σ t <;> cases c3 : σ w <;> cases c4 : σ b <;> simp_all
        have ha_sec : leaf a ∈ hT.sector ρ (m b w) :=
          hsub1 (mem_sector_iff_treeLe.mpr (treeLe_left_treeLcaPair hT ρ (leaf a) (leaf t)))
        exact hba ((adj_sector hbw).mpr ⟨hba_col, ha_sec⟩)
      · have hba_col : σ a ≠ σ b := by
          have := hat.1.1; have := htw.1.1; have := hbw.1.1
          cases c1 : σ a <;> cases c2 : σ t <;> cases c3 : σ w <;> cases c4 : σ b <;> simp_all
        have hbm_in : leaf b ∈ hT.sector ρ (m a t) :=
          hsub2 (mem_sector_iff_treeLe.mpr (treeLe_left_treeLcaPair hT ρ (leaf b) (leaf w)))
        exact hab ((adj_sector hat).mpr ⟨hba_col.symm, hbm_in⟩)
    exact ⟨aux hvu huv, aux huv hvu⟩
  · rw [isBiTransitive_iff]
    intro u v w t huv hvw hwt
    have hsub1 : hT.sector ρ (m v w) ⊆ hT.sector ρ (m u v) := sector_subset_of_adj huv hvw
    have hsub2 : hT.sector ρ (m w t) ⊆ hT.sector ρ (m v w) := sector_subset_of_adj hvw hwt
    have ht_sec : leaf t ∈ hT.sector ρ (m u v) :=
      hsub1 (hsub2 (treeLe_right_treeLcaPair hT ρ (leaf w) (leaf t)))
    have hct : σ t ≠ σ u := by
      have h1 := huv.1.1; have h2 := hvw.1.1; have h3 := hwt.1.1
      cases c1 : σ u <;> cases c2 : σ v <;> cases c3 : σ w <;> cases c4 : σ t <;> simp_all
    exact (adj_sector huv).mpr ⟨hct, ht_sec⟩
  · intro u v _ ⟨w, huw, hvw⟩
    rcases disjoint_or_subset_sector ρ (m u w) (m v w) with hdisj | hsub | hsub
    · exact (Set.disjoint_left.mp hdisj
        (treeLe_right_treeLcaPair hT ρ (leaf u) (leaf w))
        (treeLe_right_treeLcaPair hT ρ (leaf v) (leaf w))).elim
    · refine .inl fun z huz ↦ (adj_sector hvw).mpr ?_
      have hcol_uv : σ u = σ v := by
        have h1 := huw.1.1; have h2 := hvw.1.1
        cases c1 : σ u <;> cases c2 : σ v <;> cases c3 : σ w <;> simp_all
      have hzu := (adj_sector huw).mp huz
      exact ⟨hcol_uv ▸ hzu.1, hsub hzu.2⟩
    · refine .inr fun z hvz ↦ (adj_sector huw).mpr ?_
      have hcol_uv : σ u = σ v := by
        have h1 := huw.1.1; have h2 := hvw.1.1
        cases c1 : σ u <;> cases c2 : σ v <;> cases c3 : σ w <;> simp_all
      have hzv := (adj_sector hvw).mp hvz
      exact ⟨hcol_uv.symm ▸ hzv.1, hsub hzv.2⟩

end ForwardProposition

end Papers.arxiv_2502_11791
