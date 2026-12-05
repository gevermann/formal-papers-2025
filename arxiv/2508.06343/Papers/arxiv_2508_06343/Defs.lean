module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Václav Blažej, Michał Dębski, Zbigniew
   Lonc, Marta Piecyk, Paweł Rzążewski, "On Approximate MMS Allocations on Restricted Graph
   Classes", arXiv:2508.06343, https://arxiv.org/abs/2508.06343. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Core Definitions for Connected Approximate MMS Allocations

This module defines the basic objects from Section 2 (`Preliminaries`) and Section 3
(`Block graphs and cactus graphs`) of Blažej, Dębski, Lonc, Piecyk, and Rzążewski,
*On Approximate MMS Allocations on Restricted Graph Classes* (`arXiv:2508.06343`):

- Connected bundles (`IsBundle`), `(G, n)`-packings (`GraphPacking`), and `(G, n)`-partitions
  (`GraphPartition`) on a simple graph `G : SimpleGraph V`.
- Additive bundle utilities (`bundleUtility`), minimum bundle utility (`minBundleUtility`),
  packing maximin share (`pmms`), and maximin share (`mms`).
- Approximate MMS and PMMS allocations (`IsApproxMMSAllocation`, `IsApproxPMMSAllocation`),
  `α`-MMS-bounded agents (`IsMMSBounded`), and bounded agent types (`HasAtMostTypes`).
- Block-cactus graphs (`IsBlockCactus`) and hereditary closure under induced subgraphs.
-/

public section

namespace Papers.arxiv_2508_06343

open Finset

section CoreDefs

variable {V : Type*}

/-- A subset `X : Finset V` is a bundle in `G` if `X` induces a connected subgraph of `G`
(allowing the empty set, matching `Preconnected`). -/
def IsBundle (G : SimpleGraph V) (X : Finset V) : Prop :=
  (G.induce (X : Set V)).Preconnected

/-- A `(G, n)`-packing is a tuple of `n` pairwise disjoint bundles of `G`. -/
@[ext]
structure GraphPacking (G : SimpleGraph V) (n : ℕ) where
  /-- Bundle assigned to each slot `j : Fin n`. -/
  bundle : Fin n → Finset V
  /-- Every bundle induces a preconnected subgraph of `G`. -/
  isBundle : ∀ j : Fin n, IsBundle G (bundle j)
  /-- Distinct slots hold pairwise disjoint bundles. -/
  pairwiseDisjoint : Pairwise fun i j ↦ Disjoint (bundle i) (bundle j)

/-- A `(G, n)`-partition is a `(G, n)`-packing whose bundles cover every vertex of `V`. -/
@[ext]
structure GraphPartition (G : SimpleGraph V) (n : ℕ) extends GraphPacking G n where
  /-- Every vertex belongs to some bundle. -/
  covers : ∀ v : V, ∃ j : Fin n, v ∈ bundle j

/-- Additive utility of a vertex subset `X` under utility function `u : V → ℝ`. -/
def bundleUtility (u : V → ℝ) (X : Finset V) : ℝ :=
  ∑ v ∈ X, u v

/-- Minimum utility of a bundle in a `(G, n)`-packing `P` for `n > 0`. -/
def minBundleUtility {G : SimpleGraph V} {n : ℕ} (hn : 0 < n) (P : GraphPacking G n)
    (u : V → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun j ↦
    bundleUtility u (P.bundle j)

/-- Packing maximin share `pmms^{(n)}(G, u)` over all `(G, n)`-packings of `G`. -/
noncomputable def pmms (G : SimpleGraph V) {n : ℕ} (hn : 0 < n) (u : V → ℝ) : ℝ :=
  sSup (Set.range fun P : GraphPacking G n ↦ minBundleUtility hn P u)

/-- Maximin share `mms^{(n)}(G, u)` over all `(G, n)`-partitions of `G`. -/
noncomputable def mms (G : SimpleGraph V) {n : ℕ} (hn : 0 < n) (u : V → ℝ) : ℝ :=
  sSup (Set.range fun P : GraphPartition G n ↦ minBundleUtility hn P.toGraphPacking u)

/-- An allocation `A : GraphPacking G n` is an `α`-pmms-allocation if every agent `i` receives a
bundle of utility at least `α * pmms G hn (u i)`. -/
def IsApproxPMMSAllocation (G : SimpleGraph V) {n : ℕ} (hn : 0 < n)
    (u : Fin n → V → ℝ) (α : ℝ) (A : GraphPacking G n) : Prop :=
  ∀ i : Fin n, α * pmms G hn (u i) ≤ bundleUtility (u i) (A.bundle i)

/-- An allocation `A : GraphPartition G n` is an `α`-mms-allocation if every agent `i` receives a
bundle of utility at least `α * mms G hn (u i)`. -/
def IsApproxMMSAllocation (G : SimpleGraph V) {n : ℕ} (hn : 0 < n)
    (u : Fin n → V → ℝ) (α : ℝ) (A : GraphPartition G n) : Prop :=
  ∀ i : Fin n, α * mms G hn (u i) ≤ bundleUtility (u i) (A.bundle i)

/-- An agent with utility `u` is `α`-mms-bounded for `(G, n)` if `u v < α * mms^{(n)}(G, u)` for
every good `v : V`. -/
def IsMMSBounded (G : SimpleGraph V) {n : ℕ} (hn : 0 < n)
    (u : V → ℝ) (α : ℝ) : Prop :=
  ∀ v : V, u v < α * mms G hn u

/-- The collection of agents `u : Fin n → V → ℝ` has at most `t` distinct utility types. -/
def HasAtMostTypes {n : ℕ} (u : Fin n → V → ℝ) (t : ℕ) : Prop :=
  (Set.range u).ncard ≤ t

/-- A graph `G` is a block-cactus graph if every block of `G` is either a clique (complete graph)
or isomorphic to a cycle graph `cycleGraph m` (`m ≥ 3`). -/
def IsBlockCactus (G : SimpleGraph V) : Prop :=
  ∀ B : Set V, G.IsBlock B →
    G.IsClique B ∨ ∃ m : ℕ, 3 ≤ m ∧ Nonempty (G.induce B ≃g SimpleGraph.cycleGraph m)

/-- Characterization of `IsApproxPMMSAllocation`. -/
theorem isApproxPMMSAllocation_iff {G : SimpleGraph V} {n : ℕ} {hn : 0 < n}
    {u : Fin n → V → ℝ} {α : ℝ} {A : GraphPacking G n} :
    IsApproxPMMSAllocation G hn u α A ↔
      ∀ i : Fin n, α * pmms G hn (u i) ≤ bundleUtility (u i) (A.bundle i) := by
  rfl

/-- Characterization of `IsApproxMMSAllocation`. -/
theorem isApproxMMSAllocation_iff {G : SimpleGraph V} {n : ℕ} {hn : 0 < n}
    {u : Fin n → V → ℝ} {α : ℝ} {A : GraphPartition G n} :
    IsApproxMMSAllocation G hn u α A ↔
      ∀ i : Fin n, α * mms G hn (u i) ≤ bundleUtility (u i) (A.bundle i) := by
  rfl

/-- Characterization of `IsMMSBounded`. -/
theorem isMMSBounded_iff {G : SimpleGraph V} {n : ℕ} {hn : 0 < n}
    {u : V → ℝ} {α : ℝ} :
    IsMMSBounded G hn u α ↔ ∀ v : V, u v < α * mms G hn u := by
  rfl

/-- Characterization of `HasAtMostTypes`. -/
theorem hasAtMostTypes_iff {n : ℕ} {u : Fin n → V → ℝ} {t : ℕ} :
    HasAtMostTypes u t ↔ (Set.range u).ncard ≤ t := by
  rfl

/-- Characterization of `IsBlockCactus`. -/
theorem isBlockCactus_iff {G : SimpleGraph V} :
    IsBlockCactus G ↔ ∀ B : Set V, G.IsBlock B →
      G.IsClique B ∨ ∃ m : ℕ, 3 ≤ m ∧ Nonempty (G.induce B ≃g SimpleGraph.cycleGraph m) := by
  rfl

/-- Characterization of `bundleUtility` as a finite sum. -/
theorem bundleUtility_eq_sum (u : V → ℝ) (X : Finset V) :
    bundleUtility u X = ∑ v ∈ X, u v := by
  rfl

end CoreDefs

section BundleAPI

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Characterization of `IsBundle` in terms of `Preconnected`. -/
theorem isBundle_iff (X : Finset V) :
    IsBundle G X ↔ (G.induce (X : Set V)).Preconnected :=
  Iff.rfl

/-- The empty finset is always a bundle. -/
@[simp]
theorem isBundle_empty : IsBundle G ∅ := by
  intro ⟨x, hx⟩
  simp at hx

/-- Every singleton finset is a bundle. -/
@[simp]
theorem isBundle_singleton (v : V) : IsBundle G {v} := by
  intro ⟨x, hx⟩ ⟨y, hy⟩
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
  subst hx; subst hy
  exact SimpleGraph.Reachable.refl _

/-- For a nonempty finset `X`, `IsBundle G X` is equivalent to `(G.induce X).Connected`. -/
theorem isBundle_iff_connected {X : Finset V} (hX : X.Nonempty) :
    IsBundle G X ↔ (G.induce (X : Set V)).Connected := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := hX
    exact { preconnected := h, nonempty := ⟨⟨v, hv⟩⟩ }
  · exact fun h ↦ h.preconnected

/-- `Finset.univ` is a bundle iff `G` is preconnected. -/
theorem isBundle_univ_iff [Fintype V] :
    IsBundle G Finset.univ ↔ G.Preconnected := by
  constructor
  · intro h u v
    obtain ⟨w⟩ := h ⟨u, by simp⟩ ⟨v, by simp⟩
    exact ⟨w.map (SimpleGraph.Embedding.induce ((Finset.univ : Finset V) : Set V)).toHom⟩
  · intro h ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨w⟩ := h u v
    exact ⟨w.induce _ fun z _ ↦ by simp⟩

/-- A connected graph has `Finset.univ` as a bundle. -/
theorem isBundle_univ_of_connected [Fintype V] (hG : G.Connected) :
    IsBundle G Finset.univ :=
  isBundle_univ_iff.mpr hG.preconnected

/-- Lifting a walk in `G.induce S` to `G.induce T` when `S ⊆ T`. -/
private def induceInclHom {S T : Set V} (hST : S ⊆ T) : G.induce S →g G.induce T where
  toFun x := ⟨x.1, hST x.2⟩
  map_rel' h := h

/-- Adding a vertex adjacent to some element of a bundle preserves `IsBundle`. -/
theorem IsBundle.insert_of_adj [DecidableEq V] {X : Finset V} {u v : V}
    (hX : IsBundle G X) (hu : u ∈ X) (hadj : G.Adj u v) :
    IsBundle G (insert v X) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩
  have hsub : (X : Set V) ⊆ ((insert v X : Finset V) : Set V) := by
    intro z hz; exact Finset.mem_insert_of_mem hz
  have hreach_u : ∀ x : ((insert v X : Finset V) : Set V),
      (G.induce ((insert v X : Finset V) : Set V)).Reachable x
        ⟨u, Finset.mem_insert_of_mem hu⟩ := by
    rintro ⟨x, hx⟩
    simp only [Finset.mem_coe, Finset.mem_insert] at hx
    rcases hx with rfl | hx'
    · exact SimpleGraph.Adj.reachable hadj.symm
    · obtain ⟨w⟩ := hX ⟨x, hx'⟩ ⟨u, hu⟩
      exact ⟨w.map (induceInclHom hsub)⟩
  exact (hreach_u ⟨a, ha⟩).trans (hreach_u ⟨b, hb⟩).symm

/-- The union of two intersecting bundles is a bundle. -/
theorem IsBundle.union_of_inter_nonempty [DecidableEq V] {X Y : Finset V}
    (hX : IsBundle G X) (hY : IsBundle G Y) (hXY : (X ∩ Y).Nonempty) :
    IsBundle G (X ∪ Y) := by
  obtain ⟨z, hz⟩ := hXY
  have hzX : z ∈ X := (Finset.mem_inter.mp hz).1
  have hzY : z ∈ Y := (Finset.mem_inter.mp hz).2
  have hsubX : (X : Set V) ⊆ ((X ∪ Y : Finset V) : Set V) := by
    intro a ha; exact Finset.mem_union_left Y ha
  have hsubY : (Y : Set V) ⊆ ((X ∪ Y : Finset V) : Set V) := by
    intro a ha; exact Finset.mem_union_right X ha
  have htoz : ∀ a : ((X ∪ Y : Finset V) : Set V),
      (G.induce ((X ∪ Y : Finset V) : Set V)).Reachable a
        ⟨z, Finset.mem_union_left Y hzX⟩ := by
    rintro ⟨a, ha⟩
    simp only [Finset.mem_coe, Finset.mem_union] at ha
    rcases ha with haX | haY
    · obtain ⟨w⟩ := hX ⟨a, haX⟩ ⟨z, hzX⟩
      exact ⟨w.map (induceInclHom hsubX)⟩
    · obtain ⟨w⟩ := hY ⟨a, haY⟩ ⟨z, hzY⟩
      exact ⟨w.map (induceInclHom hsubY)⟩
  intro a b
  exact (htoz a).trans (htoz b).symm

/-- Any subset of a clique is a bundle. -/
theorem isBundle_of_isClique {S : Set V} (hS : G.IsClique S) {X : Finset V}
    (hXS : (X : Set V) ⊆ S) : IsBundle G X := by
  intro ⟨a, ha⟩ ⟨b, hb⟩
  by_cases hab : a = b
  · subst hab; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (hS (hXS ha) (hXS hb) hab)

/-- Mapping a bundle along a graph embedding preserves `IsBundle`. -/
theorem IsBundle.map_embedding {X : Finset V} (hX : IsBundle G X) (f : G ↪g H) :
    IsBundle H (X.map f.toEmbedding) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩
  have ha' : a ∈ X.map f.toEmbedding := ha
  have hb' : b ∈ X.map f.toEmbedding := hb
  rw [Finset.mem_map] at ha' hb'
  obtain ⟨a₀, ha₀, rfl⟩ := ha'
  obtain ⟨b₀, hb₀, rfl⟩ := hb'
  obtain ⟨w⟩ := hX ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩
  let φ : G.induce (X : Set V) →g H.induce ((X.map f.toEmbedding : Finset W) : Set W) :=
    { toFun := fun x ↦ ⟨f x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      map_rel' := fun h ↦ f.map_rel_iff.mpr h }
  exact ⟨w.map φ⟩

/-- A bundle of an induced subgraph lifts to a bundle of the ambient graph. -/
theorem IsBundle.map_subtype {S : Set V} {X : Finset S}
    (hX : IsBundle (G.induce S) X) :
    IsBundle G (X.map ⟨Subtype.val, Subtype.val_injective⟩) :=
  hX.map_embedding (SimpleGraph.Embedding.induce S)

/-- A bundle of `G` contained in `S` restricts to a bundle of `G.induce S`. -/
theorem IsBundle.preimage_subtype {S : Set V} {X : Finset V}
    (hX : IsBundle G X) (hXS : (X : Set V) ⊆ S) :
    IsBundle (G.induce S)
      (X.preimage Subtype.val (Set.injOn_of_injective Subtype.val_injective)) := by
  intro ⟨⟨a, haS⟩, ha⟩ ⟨⟨b, hbS⟩, hb⟩
  have ha' : a ∈ X := Finset.mem_preimage.mp ha
  have hb' : b ∈ X := Finset.mem_preimage.mp hb
  obtain ⟨w⟩ := hX ⟨a, ha'⟩ ⟨b, hb'⟩
  let φ : G.induce (X : Set V) →g
      (G.induce S).induce
        ((X.preimage Subtype.val (Set.injOn_of_injective Subtype.val_injective) :
          Finset S) : Set S) :=
    { toFun := fun x ↦ ⟨⟨x.1, hXS x.2⟩, Finset.mem_preimage.mpr x.2⟩
      map_rel' := fun h ↦ h }
  exact ⟨w.map φ⟩

/-- Graph isomorphism preserves `IsBundle`. -/
theorem IsBundle.map_iso {X : Finset V} (hX : IsBundle G X) (e : G ≃g H) :
    IsBundle H (X.map e.toEquiv.toEmbedding) :=
  hX.map_embedding e.toEmbedding

/-- Every subset of vertices of the complete graph `⊤` is a bundle. -/
@[simp]
theorem isBundle_top (X : Finset V) : IsBundle (⊤ : SimpleGraph V) X :=
  isBundle_of_isClique (S := Set.univ) (fun _ _ _ _ h ↦ h) (Set.subset_univ _)

end BundleAPI

section UtilityAPI

variable {V : Type*}

/-- Utility of the empty bundle is `0`. -/
@[simp]
theorem bundleUtility_empty (u : V → ℝ) : bundleUtility u ∅ = 0 := by
  simp [bundleUtility]

/-- Utility of a singleton bundle `{v}` is `u v`. -/
@[simp]
theorem bundleUtility_singleton (u : V → ℝ) (v : V) : bundleUtility u {v} = u v := by
  simp [bundleUtility]

/-- Nonnegative utility functions assign nonnegative utility to every bundle. -/
theorem bundleUtility_nonneg {u : V → ℝ} (hu : ∀ v, 0 ≤ u v) (X : Finset V) :
    0 ≤ bundleUtility u X :=
  Finset.sum_nonneg fun v _ ↦ hu v

/-- Monotonicity of `bundleUtility` for nonnegative utility functions. -/
@[gcongr]
theorem bundleUtility_mono {u : V → ℝ} (hu : ∀ v, 0 ≤ u v) {X Y : Finset V} (hXY : X ⊆ Y) :
    bundleUtility u X ≤ bundleUtility u Y :=
  Finset.sum_le_sum_of_subset_of_nonneg hXY fun v _ _ ↦ hu v

/-- Additivity of `bundleUtility` over disjoint unions. -/
theorem bundleUtility_union_of_disjoint [DecidableEq V] (u : V → ℝ) {X Y : Finset V}
    (h : Disjoint X Y) :
    bundleUtility u (X ∪ Y) = bundleUtility u X + bundleUtility u Y :=
  Finset.sum_union h

/-- Utility after inserting a fresh vertex. -/
theorem bundleUtility_insert [DecidableEq V] (u : V → ℝ) {X : Finset V} {v : V} (hv : v ∉ X) :
    bundleUtility u (insert v X) = u v + bundleUtility u X :=
  Finset.sum_insert hv

/-- Utility of a set difference when `Y ⊆ X`. -/
theorem bundleUtility_sdiff [DecidableEq V] (u : V → ℝ) {X Y : Finset V} (h : Y ⊆ X) :
    bundleUtility u (X \ Y) = bundleUtility u X - bundleUtility u Y := by
  have h1 := bundleUtility_union_of_disjoint u (Finset.sdiff_disjoint (s := Y) (t := X))
  rw [Finset.sdiff_union_of_subset h] at h1
  linarith

/-- Scaling a utility function scales `bundleUtility` linearly. -/
theorem bundleUtility_const_mul (c : ℝ) (u : V → ℝ) (X : Finset V) :
    bundleUtility (fun v ↦ c * u v) X = c * bundleUtility u X := by
  simp [bundleUtility, Finset.mul_sum]

/-- Mapping a bundle along an injection pulls back the utility function. -/
theorem bundleUtility_map {W : Type*} (u : W → ℝ) (f : V ↪ W) (X : Finset V) :
    bundleUtility u (X.map f) = bundleUtility (fun v ↦ u (f v)) X :=
  Finset.sum_map X f u

/-- Additivity over a finite disjoint union of bundles. -/
theorem bundleUtility_biUnion [DecidableEq V] {ι : Type*} (u : V → ℝ) (s : Finset ι)
    (f : ι → Finset V) (hdisj : Set.PairwiseDisjoint (s : Set ι) f) :
    bundleUtility u (s.biUnion f) = ∑ i ∈ s, bundleUtility u (f i) :=
  Finset.sum_biUnion hdisj

end UtilityAPI

section PackingPartitionAPI

variable {V : Type*} {G : SimpleGraph V}

/-- The empty `(G, n)`-packing assigns `∅` to every slot. -/
@[expose] def GraphPacking.empty (G : SimpleGraph V) (n : ℕ) : GraphPacking G n where
  bundle _ := ∅
  isBundle _ := isBundle_empty
  pairwiseDisjoint _ _ _ := Finset.disjoint_empty_left _

@[simp]
theorem GraphPacking.empty_bundle (G : SimpleGraph V) (n : ℕ) (j : Fin n) :
    (GraphPacking.empty G n).bundle j = ∅ := rfl

instance (G : SimpleGraph V) (n : ℕ) : Inhabited (GraphPacking G n) :=
  ⟨GraphPacking.empty G n⟩

/-- If a vertex belongs to both `P.bundle i` and `P.bundle j`, then `i = j`. -/
theorem GraphPacking.eq_of_mem_bundle {n : ℕ} (P : GraphPacking G n) {i j : Fin n} {v : V}
    (hi : v ∈ P.bundle i) (hj : v ∈ P.bundle j) : i = j := by
  by_contra hij
  exact Finset.disjoint_left.mp (P.pairwiseDisjoint hij) hi hj

/-- Permuting the slots of a `(G, n)`-packing preserves the packing structure. -/
@[expose] def GraphPacking.relabel {n : ℕ} (P : GraphPacking G n) (σ : Equiv.Perm (Fin n)) :
    GraphPacking G n where
  bundle j := P.bundle (σ j)
  isBundle j := P.isBundle (σ j)
  pairwiseDisjoint _ _ hij := P.pairwiseDisjoint (σ.injective.ne hij)

/-- Permuting the slots of a `(G, n)`-partition preserves the partition structure. -/
@[expose] def GraphPartition.relabel {n : ℕ} (P : GraphPartition G n) (σ : Equiv.Perm (Fin n)) :
    GraphPartition G n where
  toGraphPacking := P.toGraphPacking.relabel σ
  covers v := by
    obtain ⟨j, hj⟩ := P.covers v
    exact ⟨σ.symm j, by simpa [GraphPacking.relabel] using hj⟩

/-- A connected graph admits a `(G, n)`-partition for every `n > 0` (putting all vertices in slot
`0` and `∅` in the remaining slots). -/
@[expose] def GraphPartition.trivial [Fintype V] (hG : G.Connected) {n : ℕ} (hn : 0 < n) :
    GraphPartition G n where
  bundle j := if j = ⟨0, hn⟩ then Finset.univ else ∅
  isBundle j := by
    split_ifs
    · exact isBundle_univ_of_connected hG
    · exact isBundle_empty
  pairwiseDisjoint i j hij := by
    by_cases hi : i = ⟨0, hn⟩ <;> by_cases hj : j = ⟨0, hn⟩
    · exact absurd (hi.trans hj.symm) hij
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  covers v := ⟨⟨0, hn⟩, by simp⟩

/-- A connected graph has a nonempty space of `(G, n)`-partitions for every `n > 0`. -/
theorem nonempty_graphPartition_of_connected [Finite V] (hG : G.Connected) {n : ℕ} (hn : 0 < n) :
    Nonempty (GraphPartition G n) := by
  let _ := Fintype.ofFinite V
  exact ⟨GraphPartition.trivial hG hn⟩

/-- The sum of bundle utilities in a `(G, n)`-packing is at most the total utility of `V`. -/
theorem sum_bundleUtility_packing_le [Fintype V] {n : ℕ} (P : GraphPacking G n)
    {u : V → ℝ} (hu : ∀ v, 0 ≤ u v) :
    ∑ j : Fin n, bundleUtility u (P.bundle j) ≤ bundleUtility u Finset.univ := by
  classical
  rw [← bundleUtility_biUnion u Finset.univ P.bundle (fun i _ j _ hij ↦ P.pairwiseDisjoint hij)]
  exact bundleUtility_mono hu (Finset.subset_univ _)

/-- The sum of bundle utilities in a `(G, n)`-partition equals the total utility of `V`. -/
theorem sum_bundleUtility_partition_eq [Fintype V] {n : ℕ} (P : GraphPartition G n)
    (u : V → ℝ) :
    ∑ j : Fin n, bundleUtility u (P.bundle j) = bundleUtility u Finset.univ := by
  classical
  rw [← bundleUtility_biUnion u Finset.univ P.bundle (fun i _ j _ hij ↦ P.pairwiseDisjoint hij)]
  congr 1
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact P.covers v

/-- Every bundle in `P` has utility at least `minBundleUtility hn P u`. -/
theorem minBundleUtility_le {n : ℕ} (hn : 0 < n) (P : GraphPacking G n) (u : V → ℝ) (j : Fin n) :
    minBundleUtility hn P u ≤ bundleUtility u (P.bundle j) :=
  Finset.inf'_le _ (Finset.mem_univ j)

/-- `r ≤ minBundleUtility hn P u` iff `r` bounds every bundle utility in `P`. -/
theorem le_minBundleUtility_iff {n : ℕ} (hn : 0 < n) (P : GraphPacking G n) (u : V → ℝ) (r : ℝ) :
    r ≤ minBundleUtility hn P u ↔ ∀ j : Fin n, r ≤ bundleUtility u (P.bundle j) := by
  simp only [minBundleUtility, Finset.le_inf'_iff, Finset.mem_univ, forall_const]

/-- `minBundleUtility hn P u` is attained at some slot `j : Fin n`. -/
theorem exists_eq_minBundleUtility {n : ℕ} (hn : 0 < n) (P : GraphPacking G n) (u : V → ℝ) :
    ∃ j : Fin n, bundleUtility u (P.bundle j) = minBundleUtility hn P u := by
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      (fun j : Fin n ↦ bundleUtility u (P.bundle j))
  exact ⟨j, hj.symm⟩

/-- `minBundleUtility` is nonnegative for nonnegative utilities. -/
theorem minBundleUtility_nonneg {n : ℕ} (hn : 0 < n) (P : GraphPacking G n)
    {u : V → ℝ} (hu : ∀ v, 0 ≤ u v) : 0 ≤ minBundleUtility hn P u :=
  (le_minBundleUtility_iff hn P u 0).mpr fun j ↦ bundleUtility_nonneg hu (P.bundle j)

/-- Scaling a nonnegative utility function by `c ≥ 0` scales `minBundleUtility` by `c`. -/
theorem minBundleUtility_const_mul {n : ℕ} (hn : 0 < n) (P : GraphPacking G n)
    {c : ℝ} (hc : 0 ≤ c) (u : V → ℝ) :
    minBundleUtility hn P (fun v ↦ c * u v) = c * minBundleUtility hn P u := by
  apply le_antisymm
  · obtain ⟨j, hj⟩ := exists_eq_minBundleUtility hn P u
    calc minBundleUtility hn P (fun v ↦ c * u v)
        ≤ bundleUtility (fun v ↦ c * u v) (P.bundle j) := minBundleUtility_le hn P _ j
      _ = c * bundleUtility u (P.bundle j) := bundleUtility_const_mul c u _
      _ = c * minBundleUtility hn P u := by rw [hj]
  · rw [le_minBundleUtility_iff]
    intro j
    rw [bundleUtility_const_mul]
    exact mul_le_mul_of_nonneg_left (minBundleUtility_le hn P u j) hc

/-- On a finite vertex set, `GraphPacking G n` is finite. -/
theorem finite_graphPacking [Finite V] (G : SimpleGraph V) (n : ℕ) :
    Finite (GraphPacking G n) := by
  let _ := Fintype.ofFinite V
  exact Finite.of_injective (fun P : GraphPacking G n ↦ P.bundle) fun _ _ h ↦ GraphPacking.ext h

/-- On a finite vertex set, `GraphPartition G n` is finite. -/
theorem finite_graphPartition [Finite V] (G : SimpleGraph V) (n : ℕ) :
    Finite (GraphPartition G n) := by
  let _ := Fintype.ofFinite V
  exact Finite.of_injective (fun P : GraphPartition G n ↦ P.bundle) fun _ _ h ↦
    GraphPartition.ext h

/-- Every `(G, n)`-packing bounds `pmms` from below. -/
theorem le_pmms_of_packing [Finite V] {n : ℕ} (hn : 0 < n) (u : V → ℝ) (P : GraphPacking G n) :
    minBundleUtility hn P u ≤ pmms G hn u := by
  have : Finite (GraphPacking G n) := finite_graphPacking G n
  exact le_csSup (Set.finite_range _).bddAbove ⟨P, rfl⟩

/-- `pmms` is attained by some `(G, n)`-packing (an mms-packing). -/
theorem exists_mmsPacking [Finite V] (G : SimpleGraph V) {n : ℕ} (hn : 0 < n) (u : V → ℝ) :
    ∃ P : GraphPacking G n, minBundleUtility hn P u = pmms G hn u := by
  have : Finite (GraphPacking G n) := finite_graphPacking G n
  have hne : (Set.range fun P : GraphPacking G n ↦ minBundleUtility hn P u).Nonempty :=
    ⟨_, GraphPacking.empty G n, rfl⟩
  obtain ⟨P, hP⟩ := hne.csSup_mem (Set.finite_range _)
  exact ⟨P, hP⟩

/-- `pmms` is nonnegative for any utility function (since the empty packing has utility `0`). -/
theorem pmms_nonneg [Finite V] (G : SimpleGraph V) {n : ℕ} (hn : 0 < n) (u : V → ℝ) :
    0 ≤ pmms G hn u := by
  calc (0 : ℝ) = minBundleUtility hn (GraphPacking.empty G n) u := by
        obtain ⟨j, hj⟩ := exists_eq_minBundleUtility hn (GraphPacking.empty G n) u
        rw [← hj, GraphPacking.empty_bundle, bundleUtility_empty]
    _ ≤ pmms G hn u := le_pmms_of_packing hn u (GraphPacking.empty G n)

/-- Every `(G, n)`-partition bounds `mms` from below. -/
theorem le_mms_of_partition [Finite V] {n : ℕ} (hn : 0 < n) (u : V → ℝ)
    (P : GraphPartition G n) :
    minBundleUtility hn P.toGraphPacking u ≤ mms G hn u := by
  have : Finite (GraphPartition G n) := finite_graphPartition G n
  exact le_csSup (Set.finite_range _).bddAbove ⟨P, rfl⟩

/-- Whenever `(G, n)`-partitions exist, `mms` is attained by some `(G, n)`-partition. -/
theorem exists_mmsPartition [Finite V] (G : SimpleGraph V) {n : ℕ} (hn : 0 < n) (u : V → ℝ)
    (hP : Nonempty (GraphPartition G n)) :
    ∃ P : GraphPartition G n, minBundleUtility hn P.toGraphPacking u = mms G hn u := by
  have : Finite (GraphPartition G n) := finite_graphPartition G n
  obtain ⟨P₀⟩ := hP
  have hne :
      (Set.range fun P : GraphPartition G n ↦ minBundleUtility hn P.toGraphPacking u).Nonempty :=
    ⟨_, P₀, rfl⟩
  obtain ⟨P, hP'⟩ := hne.csSup_mem (Set.finite_range _)
  exact ⟨P, hP'⟩

/-- `mms` is nonnegative for nonnegative utility functions whenever a partition exists. -/
theorem mms_nonneg [Finite V] (G : SimpleGraph V) {n : ℕ} (hn : 0 < n)
    {u : V → ℝ} (hu : ∀ v, 0 ≤ u v) (hP : Nonempty (GraphPartition G n)) :
    0 ≤ mms G hn u := by
  obtain ⟨P⟩ := hP
  exact (minBundleUtility_nonneg hn P.toGraphPacking hu).trans (le_mms_of_partition hn u P)

/-- `mms^{(n)}(G, u) ≤ pmms^{(n)}(G, u)` whenever `(G, n)`-partitions exist. -/
theorem mms_le_pmms [Finite V] (G : SimpleGraph V) {n : ℕ} (hn : 0 < n) (u : V → ℝ)
    (hP : Nonempty (GraphPartition G n)) :
    mms G hn u ≤ pmms G hn u := by
  obtain ⟨P, hPeq⟩ := exists_mmsPartition G hn u hP
  rw [← hPeq]
  exact le_pmms_of_packing hn u P.toGraphPacking

/-- Equation (1): `n * pmms^{(n)}(G, u) ≤ u(V)`. -/
theorem mul_pmms_le_totalUtility [Fintype V] (G : SimpleGraph V) {n : ℕ} (hn : 0 < n)
    {u : V → ℝ} (hu : ∀ v, 0 ≤ u v) :
    (n : ℝ) * pmms G hn u ≤ bundleUtility u Finset.univ := by
  obtain ⟨P, hP⟩ := exists_mmsPacking G hn u
  calc (n : ℝ) * pmms G hn u
      = ∑ _j : Fin n, minBundleUtility hn P u := by
          rw [hP, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ j : Fin n, bundleUtility u (P.bundle j) :=
          Finset.sum_le_sum fun j _ ↦ minBundleUtility_le hn P u j
    _ ≤ bundleUtility u Finset.univ := sum_bundleUtility_packing_le P hu

/-- `n * mms^{(n)}(G, u) ≤ u(V)` whenever `(G, n)`-partitions exist. -/
theorem mul_mms_le_totalUtility [Fintype V] (G : SimpleGraph V) {n : ℕ} (hn : 0 < n)
    {u : V → ℝ} (hu : ∀ v, 0 ≤ u v) (hP : Nonempty (GraphPartition G n)) :
    (n : ℝ) * mms G hn u ≤ bundleUtility u Finset.univ :=
  calc (n : ℝ) * mms G hn u
      ≤ (n : ℝ) * pmms G hn u := by gcongr; exact mms_le_pmms G hn u hP
    _ ≤ bundleUtility u Finset.univ := mul_pmms_le_totalUtility G hn hu

/-- Proposition 1(iii) of Lonc (2023): for `0 < m ≤ n`,
`pmms^{(n)}(G, u) ≤ pmms^{(m)}(G, u)`. -/
theorem pmms_le_pmms_of_le [Finite V] (G : SimpleGraph V) {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (u : V → ℝ) :
    pmms G (lt_of_lt_of_le hm hmn) u ≤ pmms G hm u := by
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  obtain ⟨P, hP⟩ := exists_mmsPacking G hn u
  let Q : GraphPacking G m :=
    { bundle := fun j ↦ P.bundle (Fin.castLE hmn j)
      isBundle := fun j ↦ P.isBundle (Fin.castLE hmn j)
      pairwiseDisjoint := fun _ _ hij ↦
        P.pairwiseDisjoint ((Fin.castLE_injective hmn).ne hij) }
  rw [← hP]
  have hle : minBundleUtility hn P u ≤ minBundleUtility hm Q u :=
    (le_minBundleUtility_iff hm Q u _).mpr fun j ↦ minBundleUtility_le hn P u (Fin.castLE hmn j)
  exact hle.trans (le_pmms_of_packing hm u Q)

/-- Scaling a nonnegative utility by `c ≥ 0` scales `pmms` by `c`. -/
theorem pmms_const_mul [Finite V] (G : SimpleGraph V) {n : ℕ} (hn : 0 < n)
    {c : ℝ} (hc : 0 ≤ c) (u : V → ℝ) :
    pmms G hn (fun v ↦ c * u v) = c * pmms G hn u := by
  apply le_antisymm
  · obtain ⟨P, hP⟩ := exists_mmsPacking G hn (fun v ↦ c * u v)
    rw [← hP, minBundleUtility_const_mul hn P hc u]
    exact mul_le_mul_of_nonneg_left (le_pmms_of_packing hn u P) hc
  · obtain ⟨P, hP⟩ := exists_mmsPacking G hn u
    rw [← hP, ← minBundleUtility_const_mul hn P hc u]
    exact le_pmms_of_packing hn _ P

/-- Scaling a nonnegative utility by `c ≥ 0` scales `mms` by `c` when partitions exist. -/
theorem mms_const_mul [Finite V] (G : SimpleGraph V) {n : ℕ} (hn : 0 < n)
    {c : ℝ} (hc : 0 ≤ c) (u : V → ℝ) (hP : Nonempty (GraphPartition G n)) :
    mms G hn (fun v ↦ c * u v) = c * mms G hn u := by
  apply le_antisymm
  · obtain ⟨P, hP'⟩ := exists_mmsPartition G hn (fun v ↦ c * u v) hP
    rw [← hP', minBundleUtility_const_mul hn P.toGraphPacking hc u]
    exact mul_le_mul_of_nonneg_left (le_mms_of_partition hn u P) hc
  · obtain ⟨P, hP'⟩ := exists_mmsPartition G hn u hP
    rw [← hP', ← minBundleUtility_const_mul hn P.toGraphPacking hc u]
    exact le_mms_of_partition hn _ P

/-- Every `α`-mms-bounded agent on a nonempty graph with `α > 0` and nonnegative utility has
strictly positive `mms`. -/
theorem mms_pos_of_isMMSBounded [Nonempty V] {n : ℕ} (hn : 0 < n)
    {u : V → ℝ} (hu : ∀ v, 0 ≤ u v) {α : ℝ} (hα : 0 < α)
    (hb : IsMMSBounded G hn u α) : 0 < mms G hn u := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h1 : 0 < α * mms G hn u := lt_of_le_of_lt (hu v) (hb v)
  nlinarith

/-- Mapping a packing across a graph isomorphism yields a packing of the target graph. -/
@[expose] def GraphPacking.mapIso {W : Type*} {H : SimpleGraph W} {n : ℕ}
    (P : GraphPacking G n) (e : G ≃g H) : GraphPacking H n where
  bundle j := (P.bundle j).map e.toEquiv.toEmbedding
  isBundle j := (P.isBundle j).map_iso e
  pairwiseDisjoint _ _ hij := (Finset.disjoint_map _).mpr (P.pairwiseDisjoint hij)

/-- Mapping a partition across a graph isomorphism yields a partition of the target graph. -/
@[expose] def GraphPartition.mapIso {W : Type*} {H : SimpleGraph W} {n : ℕ}
    (P : GraphPartition G n) (e : G ≃g H) : GraphPartition H n where
  toGraphPacking := P.toGraphPacking.mapIso e
  covers w := by
    obtain ⟨j, hj⟩ := P.covers (e.symm w)
    refine ⟨j, Finset.mem_map.mpr ⟨e.symm w, hj, ?_⟩⟩
    exact e.apply_symm_apply w

/-- Graph isomorphisms preserve `mms`. -/
theorem mms_congr_iso [Finite V] {W : Type*} [Finite W] {H : SimpleGraph W}
    (e : G ≃g H) {n : ℕ} (hn : 0 < n) (u : W → ℝ) (hP : Nonempty (GraphPartition G n)) :
    mms G hn (fun v ↦ u (e v)) = mms H hn u := by
  have hPH : Nonempty (GraphPartition H n) := ⟨hP.some.mapIso e⟩
  apply le_antisymm
  · obtain ⟨P, hP'⟩ := exists_mmsPartition G hn (fun v ↦ u (e v)) hP
    rw [← hP']
    have heq : minBundleUtility hn P.toGraphPacking (fun v ↦ u (e v)) =
        minBundleUtility hn (P.mapIso e).toGraphPacking u := by
      simp only [minBundleUtility, GraphPartition.mapIso, GraphPacking.mapIso, bundleUtility_map]
      rfl
    rw [heq]
    exact le_mms_of_partition hn u (P.mapIso e)
  · obtain ⟨Q, hQ'⟩ := exists_mmsPartition H hn u hPH
    rw [← hQ']
    have heq : minBundleUtility hn Q.toGraphPacking u =
        minBundleUtility hn (Q.mapIso e.symm).toGraphPacking (fun v ↦ u (e v)) := by
      simp only [minBundleUtility, GraphPartition.mapIso, GraphPacking.mapIso, bundleUtility_map]
      congr 1; ext j
      simp [bundleUtility]
    rw [heq]
    exact le_mms_of_partition hn _ (Q.mapIso e.symm)

/-- Restricting utilities to a subset of agents and a subset of goods does not increase the
number of agent types. -/
theorem HasAtMostTypes.comp_and_restrict {W : Type*} {n m t : ℕ}
    {u : Fin n → V → ℝ} (ht : HasAtMostTypes u t) (f : Fin m → Fin n) (g : W → V) :
    HasAtMostTypes (fun i w ↦ u (f i) (g w)) t := by
  have hsub : Set.range (fun i w ↦ u (f i) (g w)) ⊆
      (fun h : V → ℝ ↦ fun w ↦ h (g w)) '' Set.range u := by
    rintro _ ⟨i, rfl⟩
    exact ⟨u (f i), ⟨f i, rfl⟩, rfl⟩
  calc (Set.range fun i w ↦ u (f i) (g w)).ncard
      ≤ ((fun h : V → ℝ ↦ fun w ↦ h (g w)) '' Set.range u).ncard :=
        Set.ncard_le_ncard hsub ((Set.finite_range u).image _)
    _ ≤ (Set.range u).ncard := Set.ncard_image_le (Set.finite_range u)
    _ ≤ t := ht

end PackingPartitionAPI

section GraphClassAPI

variable {V : Type*}

/-- Every proper induced subgraph of a cycle graph `cycleGraph m` (`m ≥ 3`) is acyclic. -/
private lemma isAcyclic_induce_cycleGraph_of_ne_univ {m : ℕ} (hm : 3 ≤ m)
    {S : Set (Fin m)} (hS : S ≠ Set.univ) :
    ((SimpleGraph.cycleGraph m).induce S).IsAcyclic := by
  have : NeZero m := ⟨by omega⟩
  have hmiss : ∃ r : Fin m, r ∉ S := by
    by_contra h
    push Not at h
    exact hS (Set.eq_univ_iff_forall.mpr h)
  obtain ⟨r, hr⟩ := hmiss
  let coord : Fin m → ℕ := fun x ↦ (x - r).val
  have hcoord_adj : ∀ {x y : Fin m}, x ≠ r → y ≠ r → (SimpleGraph.cycleGraph m).Adj x y →
      coord y = coord x + 1 ∨ coord x = coord y + 1 := by
    have hval_add_one : ∀ {z : Fin m}, z + 1 ≠ 0 → (z + 1).val = z.val + 1 := by
      intro z hz
      have h1 : (1 : Fin m).val = 1 := by
        change 1 % m = 1
        exact Nat.mod_eq_of_lt (by omega)
      rw [Fin.val_add, h1]
      by_cases hlt : z.val + 1 < m
      · exact Nat.mod_eq_of_lt hlt
      · exfalso
        have hzm : z.val + 1 = m := by omega
        apply hz
        ext
        rw [Fin.val_add, h1, hzm, Nat.mod_self, Fin.val_zero]
    intro x y hxr hyr hadj
    have hxy := TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj
    rcases hxy with hy | hx
    · left
      have h1 : y - r = (x - r) + 1 := by rw [hy, add_sub_right_comm]
      have hne : (x - r) + 1 ≠ 0 := by
        intro h0
        exact hyr (sub_eq_zero.mp (h1.trans h0))
      simpa only [coord, h1] using hval_add_one hne
    · right
      have h1 : x - r = (y - r) + 1 := by rw [hx, add_sub_right_comm]
      have hne : (y - r) + 1 ≠ 0 := by
        intro h0
        exact hxr (sub_eq_zero.mp (h1.trans h0))
      simpa only [coord, h1] using hval_add_one hne
  have hcoord_inj : Function.Injective coord := by
    intro a b hab
    have : a - r = b - r := Fin.ext hab
    exact sub_left_inj.mp this
  have hunique_smaller : ∀ {u a b : S},
      ((SimpleGraph.cycleGraph m).induce S).Adj u a →
      ((SimpleGraph.cycleGraph m).induce S).Adj u b →
      coord a.1 < coord u.1 → coord b.1 < coord u.1 → a = b := by
    intro u a b hua hub ha hb
    have hu : u.1 ≠ r := fun h ↦ hr (h ▸ u.2)
    have ha' : a.1 ≠ r := fun h ↦ hr (h ▸ a.2)
    have hb' : b.1 ≠ r := fun h ↦ hr (h ▸ b.2)
    have hca : coord u.1 = coord a.1 + 1 :=
      (hcoord_adj hu ha' hua).resolve_left (by omega)
    have hcb : coord u.1 = coord b.1 + 1 :=
      (hcoord_adj hu hb' hub).resolve_left (by omega)
    exact Subtype.ext (hcoord_inj (by omega))
  intro v p hp
  classical
  have hsupp_ne : p.support.toFinset.Nonempty := ⟨v, by simp⟩
  obtain ⟨u, hu_mem, hu_max⟩ :=
    Finset.exists_max_image p.support.toFinset (fun x : S ↦ coord x.1) hsupp_ne
  have hu_supp : u ∈ p.support := List.mem_toFinset.mp hu_mem
  let q := p.rotate u hu_supp
  have hq : q.IsCycle := hp.rotate hu_supp
  have hq_len : 3 ≤ q.length := hq.three_le_length
  cases hq_eq : q with
  | nil => simp [hq_eq] at hq_len
  | cons hadj1 q1 =>
    rename_i a
    cases hrev_eq : q1.reverse with
    | nil =>
      have : q1.length = 0 := by
        have := congrArg SimpleGraph.Walk.length hrev_eq
        simpa using this
      simp [hq_eq, this] at hq_len
    | cons hadj2 q2 =>
      rename_i b
      have hne_ab : a ≠ b := by
        intro hab
        subst hab
        have hlast_edge : s(u, a) ∈ q1.edges := by
          have hmem_rev : s(u, a) ∈ q1.reverse.edges := by
            rw [hrev_eq]
            exact List.mem_cons_self
          simpa [SimpleGraph.Walk.edges_reverse] using hmem_rev
        have hnodup : q.edges.Nodup := hq.edges_nodup
        rw [hq_eq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
        exact hnodup.1 hlast_edge
      have ha_supp : a ∈ p.support := by
        have : a ∈ q.support := by simp [hq_eq]
        exact (SimpleGraph.Walk.mem_support_rotate_iff p u hu_supp).mp this
      have hb_supp : b ∈ p.support := by
        have hb_q1 : b ∈ q1.support := by
          have : b ∈ q1.reverse.support := by
            rw [hrev_eq]
            exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q2)
          simpa [SimpleGraph.Walk.support_reverse] using this
        have : b ∈ q.support := by
          rw [hq_eq]
          exact List.mem_cons_of_mem _ hb_q1
        exact (SimpleGraph.Walk.mem_support_rotate_iff p u hu_supp).mp this
      have ha_le : coord a.1 ≤ coord u.1 := hu_max a (List.mem_toFinset.mpr ha_supp)
      have hb_le : coord b.1 ≤ coord u.1 := hu_max b (List.mem_toFinset.mpr hb_supp)
      have ha_lt : coord a.1 < coord u.1 :=
        lt_of_le_of_ne ha_le (fun h ↦ hadj1.ne.symm (Subtype.ext (hcoord_inj h)))
      have hb_lt : coord b.1 < coord u.1 :=
        lt_of_le_of_ne hb_le (fun h ↦ hadj2.ne.symm (Subtype.ext (hcoord_inj h)))
      exact hne_ab (hunique_smaller hadj1 hadj2 ha_lt hb_lt)

/-- Block-cactus graphs form a hereditary class: every induced subgraph of a block-cactus graph
is again a block-cactus graph. -/
theorem IsBlockCactus.induce {G : SimpleGraph V} (hG : IsBlockCactus G) (S : Set V) :
    IsBlockCactus (G.induce S) := by
  intro C hC
  let C' : Set V := Subtype.val '' C
  let eC : (G.induce S).induce C ≃g G.induce C' :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦
        ⟨⟨y.1, by obtain ⟨⟨w, hwS⟩, _, hweq⟩ := y.2; exact hweq ▸ hwS⟩,
          by
            obtain ⟨⟨w, hwS⟩, hwC, hweq⟩ := y.2
            have heq : (⟨y.1, by obtain ⟨⟨w', hwS'⟩, _, hweq'⟩ := y.2; exact hweq' ▸ hwS'⟩ : S) =
                ⟨w, hwS⟩ := Subtype.ext hweq.symm
            rw [heq]
            exact hwC⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hC'_conn : (G.induce C').Connected := hC.connected.map eC.toHom eC.surjective
  have hC'_nocut : ∀ v : C', ¬ (G.induce C').IsCutVertex v := by
    intro v hv
    have hv' : ((G.induce S).induce C).IsCutVertex (eC.symm v) :=
      (eC.symm.isCutVertex_iff).mpr (by simpa using hv)
    exact hC.not_isCutVertex (eC.symm v) hv'
  obtain ⟨B, hB, hCB⟩ := SimpleGraph.exists_isBlock_superset hC'_conn hC'_nocut
  rcases hG B hB with hBclique | ⟨m, hm, ⟨eB⟩⟩
  · left
    intro a ha b hb hab
    exact hBclique (hCB ⟨a, ha, rfl⟩) (hCB ⟨b, hb, rfl⟩) (fun h ↦ hab (Subtype.ext h))
  · by_cases hEq : C' = B
    · right
      refine ⟨m, hm, ⟨eC.trans ?_⟩⟩
      subst hEq
      exact eB
    · left
      let T : Set (Fin m) := eB '' {x : B | x.1 ∈ C'}
      have hT_ne : T ≠ Set.univ := by
        intro hTun
        apply hEq
        apply Set.Subset.antisymm hCB
        intro v hvB
        have hvT : eB ⟨v, hvB⟩ ∈ T := hTun ▸ Set.mem_univ _
        obtain ⟨⟨w, hwB⟩, hwC', hweq⟩ := hvT
        have hvw : (⟨w, hwB⟩ : B) = ⟨v, hvB⟩ := eB.injective hweq
        have : w = v := congrArg Subtype.val hvw
        exact this ▸ hwC'
      have hT_acyc : ((SimpleGraph.cycleGraph m).induce T).IsAcyclic :=
        isAcyclic_induce_cycleGraph_of_ne_univ hm hT_ne
      let eCT : G.induce C' ≃g (SimpleGraph.cycleGraph m).induce T :=
        { toFun := fun x ↦ ⟨eB ⟨x.1, hCB x.2⟩, ⟨⟨x.1, hCB x.2⟩, x.2, rfl⟩⟩
          invFun := fun y ↦ ⟨(eB.symm y.1).1, by
            obtain ⟨⟨w, hwB⟩, hwC', hweq⟩ := y.2
            have h : eB.symm y.1 = ⟨w, hwB⟩ := by rw [← hweq]; exact eB.symm_apply_apply _
            rw [h]; exact hwC'⟩
          left_inv := fun x ↦ by ext; simp
          right_inv := fun y ↦ by ext; simp
          map_rel_iff' := fun {x y} ↦ by
            change (SimpleGraph.cycleGraph m).Adj (eB ⟨x.1, hCB x.2⟩) (eB ⟨y.1, hCB y.2⟩) ↔
              G.Adj x.1 y.1
            exact eB.map_rel_iff }
      have hC'_acyc : (G.induce C').IsAcyclic := by
        intro _ p hp
        exact hT_acyc (p.map eCT.toHom) (hp.map eCT.injective)
      have hC_acyc : ((G.induce S).induce C).IsAcyclic := by
        intro _ p hp
        exact hC'_acyc (p.map eC.toHom) (hp.map eC.injective)
      intro a ha b hb hab
      classical
      obtain ⟨p⟩ := hC.connected ⟨a, ha⟩ ⟨b, hb⟩
      let q := p.toPath
      by_contra hnotadj
      cases hq_eq : q.1 with
      | nil => exact hab rfl
      | cons hadj1 q1 =>
        rename_i w
        cases hq1_eq : q1 with
        | nil => exact hnotadj hadj1
        | cons hadj2 q2 =>
          rename_i w₂
          have hwa : w ≠ ⟨a, ha⟩ := hadj1.ne.symm
          have hwb : w ≠ ⟨b, hb⟩ := by
            have hnd : q.1.support.Nodup := q.2.support_nodup
            rw [hq_eq, hq1_eq] at hnd
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            intro h
            have hmem : ⟨b, hb⟩ ∈ q2.support := SimpleGraph.Walk.end_mem_support q2
            exact hnd.2.1 (h ▸ hmem)
          have hcut : ((G.induce S).induce C).IsCutVertex w := by
            rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
            refine ⟨⟨a, ha⟩, ⟨b, hb⟩, hwa.symm, hwb.symm, hC.connected _ _, fun r ↦ ?_⟩
            have hsub := hC_acyc.subsingleton_path ⟨a, ha⟩ ⟨b, hb⟩
            have huniq : r.toPath = q := Subsingleton.elim _ _
            have hwq : w ∈ q.1.support := by
              rw [hq_eq]
              exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q1)
            rw [← huniq] at hwq
            exact SimpleGraph.Walk.support_toPath_subset_support r hwq
          exact hC.not_isCutVertex w hcut

/-- For a complete multipartite graph `G`, having at least two parts (i.e. at least two
equivalence classes of non-adjacency) is equivalent to having at least one edge. -/
theorem two_le_natCard_quotient_iff_exists_adj [Finite V] {G : SimpleGraph V}
    (hG : G.IsCompleteMultipartite) :
    2 ≤ Nat.card (Quotient hG.setoid) ↔ ∃ u v : V, G.Adj u v := by
  have : Finite (Quotient hG.setoid) := Quotient.finite _
  let _ := Fintype.ofFinite (Quotient hG.setoid)
  rw [Nat.card_eq_fintype_card]
  constructor
  · intro h2
    have : Nontrivial (Quotient hG.setoid) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨c₁, c₂, hne⟩ := exists_pair_ne (Quotient hG.setoid)
    obtain ⟨u, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨v, rfl⟩ := Quotient.exists_rep c₂
    refine ⟨u, v, ?_⟩
    by_contra hnot
    exact hne (Quotient.sound hnot)
  · rintro ⟨u, v, huv⟩
    have hne : (⟦u⟧ : Quotient hG.setoid) ≠ ⟦v⟧ := by
      intro h
      exact Quotient.exact h huv
    have : Nontrivial (Quotient hG.setoid) := ⟨⟨⟦u⟧, ⟦v⟧, hne⟩⟩
    have := Fintype.one_lt_card (α := Quotient hG.setoid)
    omega

/-- Every complete multipartite graph with at least two parts is connected. -/
theorem connected_of_isCompleteMultipartite [Finite V] {G : SimpleGraph V}
    (hG : G.IsCompleteMultipartite) (hparts : 2 ≤ Nat.card (Quotient hG.setoid)) :
    G.Connected := by
  obtain ⟨u, v, huv⟩ := (two_le_natCard_quotient_iff_exists_adj hG).mp hparts
  refine { preconnected := fun x y ↦ ?_, nonempty := ⟨u⟩ }
  by_cases hxy : G.Adj x y
  · exact hxy.reachable
  · by_cases hxu : G.Adj x u
    · have hyu : G.Adj y u := by
        by_contra hnot
        exact hG.trans _ _ _ hxy hnot hxu
      exact hxu.reachable.trans hyu.reachable.symm
    · have hxv : G.Adj x v := by
        by_contra hnot
        exact hG.trans _ _ _ (fun h ↦ hxu h.symm) hnot huv
      have hyv : G.Adj y v := by
        by_contra hnot
        exact hG.trans _ _ _ hxy hnot hxv
      exact hxv.reachable.trans hyv.reachable.symm

end GraphClassAPI

end Papers.arxiv_2508_06343
