module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Murff and Xerxes D. Arsiwalla,
   "Upper Bounds on the Chromatic Index of Linear Hypergraphs", arXiv:2510.07494 (v1),
   https://arxiv.org/abs/2510.07494v1. Original paper copyright (c) 2025 Thomas Murff and
   Xerxes D. Arsiwalla, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2510_07494.CombinatorialBounds

/-!
# Finite Hypergraph Construction Helpers for Section 5 Examples

This module collects finite `Fin m` hypergraph builders, edge-index equivalences, decidability
bridges for linearity, looplessness, uniformity, proper/minimal colorings, vertex degrees,
two-section degrees, and `cStar` evaluation used across the concrete Section 5 witnesses.

All declarations in this module live in `namespace Papers.arxiv_2510_07494`.
-/

public section

namespace Papers.arxiv_2510_07494

open scoped Finset Hypergraph
open Hypergraph

/-- Finite hypergraph on `Fin m` whose hyperedges are the coercions of
`edges : Fin n → Finset (Fin m)`. -/
@[expose] def mkFinHypergraph {m n : ℕ} (edges : Fin n → Finset (Fin m)) : Hypergraph (Fin m) where
  vertexSet := Set.univ
  edgeSet := Set.range (fun i : Fin n ↦ (edges i : Set (Fin m)))
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional edge set of `mkFinHypergraph`. -/
@[simp] theorem mkFinHypergraph_edgeSet {m n : ℕ} (edges : Fin n → Finset (Fin m)) :
    E(mkFinHypergraph edges) = Set.range (fun i : Fin n ↦ (edges i : Set (Fin m))) := rfl

/-- Definitional vertex set of `mkFinHypergraph`. -/
@[simp] theorem mkFinHypergraph_vertexSet {m n : ℕ} (edges : Fin n → Finset (Fin m)) :
    V(mkFinHypergraph edges) = Set.univ := rfl

/-- Equivalence between `Fin n` and `E(mkFinHypergraph edges)` when `edges` is injective. -/
@[expose] noncomputable def mkFinEdgeEquiv {m n : ℕ} (edges : Fin n → Finset (Fin m))
    (hinj : Function.Injective edges) : Fin n ≃ E(mkFinHypergraph edges) :=
  Equiv.ofBijective (fun i : Fin n ↦ ⟨(edges i : Set (Fin m)), ⟨i, rfl⟩⟩)
    ⟨fun _ _ h ↦ hinj (Finset.coe_injective (congrArg Subtype.val h)),
      fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩

theorem mkFinEdgeEquiv_apply_val {m n : ℕ} {edges : Fin n → Finset (Fin m)}
    {hinj : Function.Injective edges} (i : Fin n) :
    ((mkFinEdgeEquiv edges hinj i : E(mkFinHypergraph edges)) : Set (Fin m)) =
      (edges i : Set (Fin m)) := rfl

/-- Hyperedge count of `mkFinHypergraph edges` under injectivity of `edges`. -/
theorem mkFinHypergraph_size {m n : ℕ} {edges : Fin n → Finset (Fin m)}
    (hinj : Function.Injective edges) : (mkFinHypergraph edges).size = n := by
  rw [size_def, mkFinHypergraph_edgeSet, Set.ncard_range_of_injective
    (show Function.Injective (fun i : Fin n ↦ (edges i : Set (Fin m))) from
      Finset.coe_injective.comp hinj), Nat.card_fin]

/-- Linearity criterion for `mkFinHypergraph`. -/
theorem mkFinHypergraph_isLinear {m n : ℕ} {edges : Fin n → Finset (Fin m)}
    (hlin : ∀ i j : Fin n, i ≠ j → (edges i ∩ edges j).card ≤ 1) :
    (mkFinHypergraph edges).IsLinear := by
  rw [isLinear_def]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  have hij : i ≠ j := fun h ↦ hne (congrArg (fun k ↦ (edges k : Set (Fin m))) h)
  rw [← Finset.coe_inter]
  exact fun x hx y hy ↦
    Finset.card_le_one.mp (hlin i j hij) x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy)

/-- Looplessness criterion for `mkFinHypergraph`. -/
theorem mkFinHypergraph_isLoopless {m n : ℕ} {edges : Fin n → Finset (Fin m)}
    (hcard : ∀ i : Fin n, 2 ≤ (edges i).card) :
    (mkFinHypergraph edges).IsLoopless := by
  rw [isLoopless_def]
  rintro _ ⟨i, rfl⟩
  rw [← Set.one_lt_ncard_iff_nontrivial, Set.ncard_coe_finset]
  exact Nat.lt_of_lt_of_le Nat.one_lt_two (hcard i)

/-- Uniformity criterion for `mkFinHypergraph`. -/
theorem mkFinHypergraph_isUniform {m n k : ℕ} {edges : Fin n → Finset (Fin m)}
    (hcard : ∀ i : Fin n, (edges i).card = k) :
    (mkFinHypergraph edges).IsUniform k := by
  rw [isUniform_def]
  rintro _ ⟨i, rfl⟩
  exact ⟨Set.toFinite _, by rw [Set.ncard_coe_finset, hcard i]⟩

/-- Proper edge-coloring criterion for `mkFinHypergraph`. -/
theorem mkFinHypergraph_isProperEdgeColoring {m n : ℕ} {C : Type*}
    {edges : Fin n → Finset (Fin m)} (hinj : Function.Injective edges) (cIdx : Fin n → C)
    (hprop : ∀ i j : Fin n, i ≠ j → ¬ Disjoint (edges i) (edges j) → cIdx i ≠ cIdx j) :
    (mkFinHypergraph edges).IsProperEdgeColoring (cIdx ∘ (mkFinEdgeEquiv edges hinj).symm) := by
  rw [isProperEdgeColoring_iff]
  intro e₁ e₂ hadj hEq
  obtain ⟨hne, u, hu₁, hu₂⟩ := lineGraph_adj.mp hadj
  obtain ⟨i, rfl⟩ := (mkFinEdgeEquiv edges hinj).surjective e₁
  obtain ⟨j, rfl⟩ := (mkFinEdgeEquiv edges hinj).surjective e₂
  have hij : i ≠ j := fun h ↦ hne (congrArg _ h)
  have hndisj : ¬ Disjoint (edges i) (edges j) :=
    Finset.not_disjoint_iff.mpr ⟨u, Finset.mem_coe.mp hu₁, Finset.mem_coe.mp hu₂⟩
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at hEq
  exact hprop i j hij hndisj hEq

/-- Exact chromatic index and minimality from a proper `r`-coloring and an `r`-clique of
pairwise-intersecting hyperedges. -/
theorem mkFinHypergraph_chromaticIndex_eq_and_isMinimal {m n r : ℕ}
    {edges : Fin n → Finset (Fin m)} (hinj : Function.Injective edges) (cIdx : Fin n → Fin r)
    (hprop : ∀ i j : Fin n, i ≠ j → ¬ Disjoint (edges i) (edges j) → cIdx i ≠ cIdx j)
    (f : Fin r → Fin n) (hf : Function.Injective f)
    (hclique : ∀ a b : Fin r, a ≠ b → ¬ Disjoint (edges (f a)) (edges (f b))) :
    (mkFinHypergraph edges).chromaticIndex = r ∧
      IsMinimalProperEdgeColoring (mkFinHypergraph edges)
        (cIdx ∘ (mkFinEdgeEquiv edges hinj).symm) := by
  have hE : E(mkFinHypergraph edges).Finite :=
    (mkFinHypergraph edges).finite_edgeSet_of_finite_vertexSet (Set.toFinite _)
  have hc_prop := mkFinHypergraph_isProperEdgeColoring hinj cIdx hprop
  have hle : (mkFinHypergraph edges).chromaticIndex ≤ r :=
    (chromaticIndex_le_natCard_range_of_isProperEdgeColoring hE hc_prop).trans <|
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
        (by rw [Nat.card_fin])
  obtain ⟨c₀, hc₀⟩ := exists_isMinimalProperEdgeColoring (H := mkFinHypergraph edges) hE
  let g : Fin r → Fin (mkFinHypergraph edges).chromaticIndex :=
    fun a ↦ c₀ (mkFinEdgeEquiv edges hinj (f a))
  have hginj : Function.Injective g := by
    intro a b hEq
    by_contra hab
    obtain ⟨u, hu₁, hu₂⟩ := Finset.not_disjoint_iff.mp (hclique a b hab)
    have hneE : mkFinEdgeEquiv edges hinj (f a) ≠ mkFinEdgeEquiv edges hinj (f b) :=
      fun h ↦ hab (hf ((mkFinEdgeEquiv edges hinj).injective h))
    have hadj : (mkFinHypergraph edges).lineGraph.Adj
        (mkFinEdgeEquiv edges hinj (f a)) (mkFinEdgeEquiv edges hinj (f b)) :=
      lineGraph_adj.mpr ⟨hneE, u, Finset.mem_coe.mpr hu₁, Finset.mem_coe.mpr hu₂⟩
    exact isProperEdgeColoring_iff.mp hc₀.isProperEdgeColoring hadj hEq
  have hge : r ≤ (mkFinHypergraph edges).chromaticIndex := by
    simpa using Fintype.card_le_of_injective g hginj
  have hχ : (mkFinHypergraph edges).chromaticIndex = r := le_antisymm hle hge
  have hcf_inj : Function.Injective (cIdx ∘ f) := by
    intro a b hEq
    by_contra hab
    exact hprop (f a) (f b) (hf.ne hab) (hclique a b hab) hEq
  have hsurj : Function.Surjective (cIdx ∘ (mkFinEdgeEquiv edges hinj).symm) := by
    intro y
    obtain ⟨a, ha⟩ := Finite.surjective_of_injective hcf_inj y
    exact ⟨mkFinEdgeEquiv edges hinj (f a), by
      rw [Function.comp_apply, Equiv.symm_apply_apply]; exact ha⟩
  exact ⟨hχ, hc_prop, hsurj, by rw [Nat.card_fin, hχ]⟩

/-- Vertex degree in `mkFinHypergraph edges`. -/
theorem mkFinHypergraph_degree_eq {m n : ℕ} {edges : Fin n → Finset (Fin m)}
    (hinj : Function.Injective edges) (v : Fin m) :
    (mkFinHypergraph edges).degree v =
      (Finset.univ.filter (fun i : Fin n ↦ v ∈ edges i)).card := by
  rw [degree_def]
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ v ∈ edges i)
  have himg : (mkFinHypergraph edges).incEdges v =
      (fun i : Fin n ↦ (edges i : Set (Fin m))) '' (S : Set (Fin n)) := by
    ext e
    simp only [mem_incEdges_iff, mkFinHypergraph_edgeSet, S, Finset.coe_filter, Finset.mem_univ,
      true_and, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨i, rfl⟩, hv⟩; exact ⟨i, Finset.mem_coe.mp hv, rfl⟩
    · rintro ⟨i, hv, rfl⟩; exact ⟨⟨i, rfl⟩, Finset.mem_coe.mpr hv⟩
  rw [himg, Set.ncard_image_of_injective _
    (show Function.Injective (fun i : Fin n ↦ (edges i : Set (Fin m))) from
      Finset.coe_injective.comp hinj), Set.ncard_coe_finset]

/-- Two-section vertex degree in a linear `mkFinHypergraph`. -/
theorem mkFinHypergraph_twoSectionDegree_eq {m n : ℕ} {edges : Fin n → Finset (Fin m)}
    (hinj : Function.Injective edges) (hlin : (mkFinHypergraph edges).IsLinear) (v : Fin m) :
    (mkFinHypergraph edges).twoSectionDegree v =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ v ∈ edges i), ((edges i).card - 1) := by
  have hV : V(mkFinHypergraph edges).Finite := Set.toFinite _
  rw [hlin.twoSectionDegree_eq_sum_ncard_sub_one hV v]
  let f : Fin n → Set (Fin m) := fun i ↦ (edges i : Set (Fin m))
  have hfinj : Function.Injective f := Finset.coe_injective.comp hinj
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ v ∈ edges i)
  have hset : ((mkFinHypergraph edges).finite_incEdges hV v).toFinset = S.image f := by
    ext e
    simp only [Set.Finite.mem_toFinset, mem_incEdges_iff, mkFinHypergraph_edgeSet,
      Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨⟨i, rfl⟩, hv⟩; exact ⟨i, Finset.mem_coe.mp hv, rfl⟩
    · rintro ⟨i, hv, rfl⟩; exact ⟨⟨i, rfl⟩, Finset.mem_coe.mpr hv⟩
  rw [hset, Finset.sum_image (fun i _ j _ h ↦ hfinj h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Set.ncard_coe_finset]

/-- Antirank evaluation for `mkFinHypergraph` when nonempty. -/
theorem mkFinHypergraph_minRank_eq {m n : ℕ} [NeZero n] {edges : Fin n → Finset (Fin m)} :
    (mkFinHypergraph edges).minRank =
      (Finset.univ.image (fun i : Fin n ↦ (edges i).card)).min'
        (Finset.univ_nonempty.image _) := by
  let S : Finset ℕ := Finset.univ.image (fun i : Fin n ↦ (edges i).card)
  have hS : (S : Set ℕ) = Set.ncard '' E(mkFinHypergraph edges) := by
    ext k
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, S, Set.mem_range,
      mkFinHypergraph_edgeSet, Set.mem_image, exists_exists_eq_and, Set.ncard_coe_finset]
  rw [minRank_def, ← hS]
  have hne : S.Nonempty := Finset.univ_nonempty.image _
  exact le_antisymm (Nat.sInf_le (Finset.mem_coe.mpr (Finset.min'_mem S hne)))
    (le_csInf (Finset.coe_nonempty.mpr hne) fun k hk ↦
      Finset.min'_le S k (Finset.mem_coe.mp hk))

/-- Membership characterization for `cStar` on `mkFinHypergraph`. -/
theorem mem_cStar_mkFinHypergraph_iff {m n : ℕ} {C : Type*}
    {edges : Fin n → Finset (Fin m)} (hinj : Function.Injective edges) (cIdx : Fin n → C)
    (u : Fin m) (col : C) :
    col ∈ cStar (mkFinHypergraph edges) (cIdx ∘ (mkFinEdgeEquiv edges hinj).symm) u ↔
      ∃ i : Fin n, u ∈ edges i ∧ cIdx i = col := by
  rw [mem_cStar_iff]
  constructor
  · rintro ⟨e, hu, rfl⟩
    obtain ⟨i, rfl⟩ := (mkFinEdgeEquiv edges hinj).surjective e
    exact ⟨i, Finset.mem_coe.mp hu,
      congrArg cIdx ((mkFinEdgeEquiv edges hinj).symm_apply_apply i).symm⟩
  · rintro ⟨i, hu, rfl⟩
    exact ⟨mkFinEdgeEquiv edges hinj i, Finset.mem_coe.mpr hu,
      congrArg cIdx ((mkFinEdgeEquiv edges hinj).symm_apply_apply i)⟩

end Papers.arxiv_2510_07494
