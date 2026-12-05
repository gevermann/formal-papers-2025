module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, Nicholas Spanier,
   "$K_4^-$-free triple systems without large stars in the complement", arXiv:2504.06076 (v1),
   https://arxiv.org/abs/2504.06076v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.TwoGraph
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Hypergraph Definitions, Link Graphs, Intersecting Sets, and Upper Ramsey Bound

Foundational combinatorial and analytic definitions and theorems for Mubayi and Spanier,
*"$K_4^-$-free triple systems without large stars in the complement"* (`arXiv:2504.06076v1`),
proved in Lean with standard axioms:

1. **Carriers and Ramsey numbers**: `tripleEdge`, `k4Minus` (unique up to isomorphism),
   `IsK4MinusTriple`, `IsK4MinusFree`, `star3Graph`, `IsRamsey3Graph`, and `ramsey3Graph`.
2. **Links and neighborhoods**: `pairNeighbors`, `linkEdgesBetween`, `linkBipartiteEdges`,
   subset-averaging, complement-star bridges, and `vertexLinkGraph`.
3. **Intersecting sets**: `sum_card_sub_inter_le_card_biUnion`,
   `intersecting_sets_card_and_sum_le_of_sq`, and `intersecting_sets_card_and_sum_le`.
4. **Shearer / AKS upper bound**: `shearerPhi`, `exists_isIndepSet_subset_card_ge_shearerPhi`,
   `triangleFree_indepNum_ge`, and `ramsey3Graph_k4Minus_star3Graph_upper`.

## Main declarations

- `Papers.arxiv_2504_06076.tripleEdge`, `k4Minus`, `IsK4MinusTriple`, `IsK4MinusFree`,
  `star3Graph`, `IsRamsey3Graph`, `ramsey3Graph`, `pairNeighbors`, `linkEdgesBetween`,
  `linkBipartiteEdges`, `vertexLinkGraph`
- `Papers.arxiv_2504_06076.choose_mul_card_linkEdgesBetween_eq_sum_powersetCard`,
  `not_embeds_star3Graph_two_mul_add_one_edgeCompl`, `intersecting_sets_card_and_sum_le`,
  `triangleFree_indepNum_ge`, `ramsey3Graph_k4Minus_star3Graph_upper`

## Source correspondence

- Abstract & Section 1 (`main.tex` lines 88–126): `k4Minus`, `IsK4MinusFree`, `star3Graph`,
  `IsRamsey3Graph`, `ramsey3Graph`, `vertexLinkGraph`, `linkBipartiteEdges`,
  `triangleFree_indepNum_ge`, `ramsey3Graph_k4Minus_star3Graph_upper`.
- Section 2 & Section 5 (`main.tex` lines 134, 159–202, 489): `tripleEdge`, `IsK4MinusTriple`,
  `pairNeighbors`, `linkEdgesBetween`.
- Section 7.5 (`main.tex` line 1136): `choose_mul_card_linkEdgesBetween_eq_sum_powersetCard`.
- Section 7.7.2, Lemma 13 (`\label{Intersecting Sets Lemma}`, `main.tex` lines 1387–1414):
  `intersecting_sets_card_and_sum_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2504_06076

/-! ### 1. Hypergraph Carriers, $K_4^-$, $3$-Stars, and $3$-Uniform Ramsey Numbers -/

section CarriersAndRamsey

/-- The unordered triple `{x, y, z}` as a finite subset of `V`. -/
def tripleEdge {V : Type*} [DecidableEq V] (x y z : V) : Finset V := {x, y, z}

/-- Definitional unfolding of `tripleEdge`. -/
lemma tripleEdge_def {V : Type*} [DecidableEq V] (x y z : V) : tripleEdge x y z = {x, y, z} := rfl

/-- Membership in `tripleEdge x y z`. -/
@[simp, grind =] lemma mem_tripleEdge_iff {V : Type*} [DecidableEq V] {x y z w : V} :
    w ∈ tripleEdge x y z ↔ w = x ∨ w = y ∨ w = z := by simp [tripleEdge_def]

/-- Swapping the first two vertices leaves `tripleEdge` unchanged. -/
lemma tripleEdge_comm12 {V : Type*} [DecidableEq V] (x y z : V) :
    tripleEdge x y z = tripleEdge y x z := by ext; simp; tauto
/-- Swapping the last two vertices leaves `tripleEdge` unchanged. -/
lemma tripleEdge_comm23 {V : Type*} [DecidableEq V] (x y z : V) :
    tripleEdge x y z = tripleEdge x z y := by ext; simp; tauto
/-- Swapping the first and third vertices leaves `tripleEdge` unchanged. -/
lemma tripleEdge_comm13 {V : Type*} [DecidableEq V] (x y z : V) :
    tripleEdge x y z = tripleEdge z y x := by ext; simp; tauto
/-- Cyclic rotation of vertices leaves `tripleEdge` unchanged. -/
lemma tripleEdge_rotate {V : Type*} [DecidableEq V] (x y z : V) :
    tripleEdge x y z = tripleEdge y z x := by ext; simp; tauto

/-- The cardinality of `tripleEdge x y z` is at most `3`. -/
lemma card_tripleEdge_le_three {V : Type*} [DecidableEq V] (x y z : V) :
    #(tripleEdge x y z) ≤ 3 := (card_insert_le x {y, z}).trans (Nat.succ_le_succ card_le_two)

/-- `tripleEdge x y z` has cardinality `3` if and only if `x, y, z` are pairwise distinct. -/
@[simp, grind =] lemma card_tripleEdge_eq_three_iff {V : Type*} [DecidableEq V] {x y z : V} :
    #(tripleEdge x y z) = 3 ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  rw [tripleEdge_def]; refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨hxy, hxz, hyz⟩ ↦ ?_⟩
  · rintro rfl; have := (insert_idem x {z}) ▸ h; have := card_le_two (a := x) (b := z); omega
  · rintro rfl; have := (show ({x, y, x} : Finset V) = {x, y} by ext; simp; tauto) ▸ h
    have := card_le_two (a := x) (b := y); omega
  · rintro rfl; have := (show ({x, y, y} : Finset V) = {x, y} by ext; simp) ▸ h
    have := card_le_two (a := x) (b := y); omega
  · rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]

/-- The `3`-uniform hypergraph $K_4^-$ on `Fin 4` omitting `{1, 2, 3}`. -/
def k4Minus : TauCeti.UniformHypergraph 3 (Fin 4) where
  edges := (univ.powersetCard 3).erase {1, 2, 3}
  edge_card _ he := by exact (mem_powersetCard.mp (mem_erase.mp he).2).2

/-- Definitional unfolding of `k4Minus`. -/
lemma k4Minus_def : k4Minus = ⟨(univ.powersetCard 3).erase {1, 2, 3},
    fun _ he ↦ (mem_powersetCard.mp (mem_erase.mp he).2).2⟩ := rfl

/-- Explicit enumeration of the three hyperedges of `k4Minus`. -/
lemma edges_k4Minus : k4Minus.edges = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}} := by decide

/-- Membership characterization for `k4Minus.edges`. -/
@[simp, grind =] lemma mem_k4Minus_edges_iff {e : Finset (Fin 4)} :
    e ∈ k4Minus.edges ↔ #e = 3 ∧ e ≠ {1, 2, 3} := by
  simp [k4Minus_def, mem_erase, mem_powersetCard, and_comm]

/-- `k4Minus` has exactly `3` hyperedges. -/
@[simp, grind =] lemma card_edges_k4Minus : #k4Minus.edges = 3 := by decide

private lemma eq_erase_of_sdiff_singleton {V : Type*} [DecidableEq V] {S e : Finset V} {u : V}
    (hsub : e ⊆ S) (hsd : S \ e = {u}) : e = S.erase u := by
  have hu_mem : u ∈ S \ e := hsd ▸ mem_singleton_self u
  ext x; refine ⟨fun hx ↦ mem_erase.mpr ⟨fun hxu ↦ (mem_sdiff.mp hu_mem).2 (hxu ▸ hx), hsub hx⟩,
    fun hx ↦ ?_⟩
  rcases mem_erase.mp hx with ⟨hxu, hxS⟩; by_contra hnot
  exact hxu (mem_singleton.mp (hsd ▸ mem_sdiff.mpr ⟨hxS, hnot⟩))

/-- Up to isomorphism, `k4Minus` is the unique `3`-uniform hypergraph on `4` vertices with `3`
hyperedges. -/
theorem isIso_k4Minus_of_card_eq_four_of_card_edges_eq_three {U : Type*} [Fintype U]
    (G : TauCeti.UniformHypergraph 3 U) (hU : Fintype.card U = 4) (hE : #G.edges = 3) :
    G.IsIso k4Minus := by
  classical
  let ψ : U ≃ Fin 4 := Fintype.equivFinOfCardEq hU
  let G' : TauCeti.UniformHypergraph 3 (Fin 4) := G.mapEquiv ψ
  have hdiff : #(univ.powersetCard 3 \ G'.edges) = 1 := by
    rw [card_sdiff_of_subset G'.edges_subset_powersetCard, card_powersetCard, card_univ,
      Fintype.card_fin, TauCeti.UniformHypergraph.card_edges_mapEquiv, hE]; decide
  obtain ⟨f₀, hf₀⟩ := card_eq_one.mp hdiff
  have hf₀_mem : f₀ ∈ univ.powersetCard 3 \ G'.edges := hf₀ ▸ mem_singleton_self f₀
  have hf₀_card : #f₀ = 3 := (mem_powersetCard.mp (mem_sdiff.mp hf₀_mem).1).2
  obtain ⟨u₀, hu₀⟩ := (card_eq_one (s := univ \ f₀)).mp
    (by rw [card_sdiff_of_subset (subset_univ f₀), card_univ, Fintype.card_fin, hf₀_card])
  have hf₀_eq : f₀ = univ.erase u₀ := eq_erase_of_sdiff_singleton (subset_univ f₀) hu₀
  let σ : Fin 4 ≃ Fin 4 := Equiv.swap u₀ 0
  have hmap_f₀ : f₀.map σ.toEmbedding = {1, 2, 3} := by
    have h123 : (univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    rw [hf₀_eq, ← h123]; ext x
    simp only [mem_map, mem_erase, mem_univ, and_true, Equiv.coe_toEmbedding]
    refine ⟨?_, fun hx0 ↦ ⟨σ.symm x, fun hs ↦ hx0 (by simpa [σ] using congrArg σ hs),
      σ.apply_symm_apply x⟩⟩
    rintro ⟨y, hy, rfl⟩ h0; exact hy (σ.injective (by simp [σ, h0]))
  have hG'_edges : ∀ ⦃e : Finset (Fin 4)⦄, #e = 3 → (e ∈ G'.edges ↔ e ≠ f₀) := fun e he ↦ by
    refine ⟨fun heG hEq ↦ (mem_sdiff.mp (hEq ▸ hf₀_mem)).2 heG, fun hne ↦ ?_⟩
    by_contra hnot
    exact hne (mem_singleton.mp (hf₀ ▸ mem_sdiff.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ e, he⟩, hnot⟩))
  have hiso' : G'.Iso k4Minus :=
    { toEquiv := σ
      mem_edges_iff := by
        intro e he; rw [hG'_edges he, mem_k4Minus_edges_iff]
        refine ⟨fun hne ↦ ⟨by simpa using he, ?_⟩, fun ⟨_, hne⟩ hEq ↦ hne (hEq ▸ hmap_f₀)⟩
        rw [← hmap_f₀]; exact fun hEq ↦ hne ((Finset.map_injective σ.toEmbedding) hEq) }
  exact TauCeti.UniformHypergraph.isIso_iff.mpr ⟨(G.isoMapEquiv ψ).trans hiso'⟩

/-- Three finite subsets `e₁, e₂, e₃` of `V` form a $K_4^-$-triple if each has cardinality `3`,
they are pairwise distinct, and their union has cardinality `4`. -/
def IsK4MinusTriple {V : Type*} [DecidableEq V] (e₁ e₂ e₃ : Finset V) : Prop :=
  #e₁ = 3 ∧ #e₂ = 3 ∧ #e₃ = 3 ∧ e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧ #(e₁ ∪ e₂ ∪ e₃) = 4

/-- Definitional unfolding of `IsK4MinusTriple`. -/
lemma isK4MinusTriple_def {V : Type*} [DecidableEq V] (e₁ e₂ e₃ : Finset V) :
    IsK4MinusTriple e₁ e₂ e₃ =
      (#e₁ = 3 ∧ #e₂ = 3 ∧ #e₃ = 3 ∧ e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧ #(e₁ ∪ e₂ ∪ e₃) = 4) := rfl

/-- Unfolding equivalence for `IsK4MinusTriple`. -/
@[simp, grind =] lemma isK4MinusTriple_iff {V : Type*} [DecidableEq V] {e₁ e₂ e₃ : Finset V} :
    IsK4MinusTriple e₁ e₂ e₃ ↔
      #e₁ = 3 ∧ #e₂ = 3 ∧ #e₃ = 3 ∧ e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧ #(e₁ ∪ e₂ ∪ e₃) = 4 := Iff.rfl

/-- Swapping the first two edges preserves `IsK4MinusTriple`. -/
lemma IsK4MinusTriple.comm12 {V : Type*} [DecidableEq V] {e₁ e₂ e₃ : Finset V}
    (h : IsK4MinusTriple e₁ e₂ e₃) : IsK4MinusTriple e₂ e₁ e₃ := by
  rcases h with ⟨h1, h2, h3, h12, h13, h23, hu⟩
  exact ⟨h2, h1, h3, h12.symm, h23, h13, union_comm e₂ e₁ ▸ hu⟩

/-- Swapping the last two edges preserves `IsK4MinusTriple`. -/
lemma IsK4MinusTriple.comm23 {V : Type*} [DecidableEq V] {e₁ e₂ e₃ : Finset V}
    (h : IsK4MinusTriple e₁ e₂ e₃) : IsK4MinusTriple e₁ e₃ e₂ := by
  rcases h with ⟨h1, h2, h3, h12, h13, h23, hu⟩
  exact ⟨h1, h3, h2, h13, h12, h23.symm, union_right_comm e₁ e₃ e₂ ▸ hu⟩
/-- Swapping the first and third edges preserves `IsK4MinusTriple`. -/
lemma IsK4MinusTriple.comm13 {V : Type*} [DecidableEq V] {e₁ e₂ e₃ : Finset V}
    (h : IsK4MinusTriple e₁ e₂ e₃) : IsK4MinusTriple e₃ e₂ e₁ := h.comm12.comm23.comm12
/-- Cyclic rotation of edges preserves `IsK4MinusTriple`. -/
lemma IsK4MinusTriple.rotate {V : Type*} [DecidableEq V] {e₁ e₂ e₃ : Finset V}
    (h : IsK4MinusTriple e₁ e₂ e₃) : IsK4MinusTriple e₂ e₃ e₁ := h.comm12.comm23

/-- Explicit `4`-vertex parametrization of `IsK4MinusTriple`: `e₁, e₂, e₃` form a $K_4^-$-triple
if and only if there exist four pairwise distinct vertices `a, b, c, d` with `e₁ = {a, b, c}`,
`e₂ = {a, b, d}`, and `e₃ = {a, c, d}`. -/
theorem isK4MinusTriple_iff_exists_vertices {V : Type*} [DecidableEq V] {e₁ e₂ e₃ : Finset V} :
    IsK4MinusTriple e₁ e₂ e₃ ↔
      ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        e₁ = {a, b, c} ∧ e₂ = {a, b, d} ∧ e₃ = {a, c, d} := by
  constructor
  · rintro ⟨h1, h2, h3, h12, h13, h23, hS⟩
    let S := e₁ ∪ e₂ ∪ e₃
    have hsub1 : e₁ ⊆ S := subset_union_left.trans subset_union_left
    have hsub2 : e₂ ⊆ S := subset_union_right.trans subset_union_left
    have hsub3 : e₃ ⊆ S := subset_union_right
    obtain ⟨d, hd⟩ := (card_eq_one (s := S \ e₁)).mp (by rw [card_sdiff_of_subset hsub1, hS, h1])
    obtain ⟨c, hc⟩ := (card_eq_one (s := S \ e₂)).mp (by rw [card_sdiff_of_subset hsub2, hS, h2])
    obtain ⟨b, hb⟩ := (card_eq_one (s := S \ e₃)).mp (by rw [card_sdiff_of_subset hsub3, hS, h3])
    have he1 := eq_erase_of_sdiff_singleton hsub1 hd
    have he2 := eq_erase_of_sdiff_singleton hsub2 hc
    have he3 := eq_erase_of_sdiff_singleton hsub3 hb
    have hcd : c ≠ d := fun h ↦ h12 (by rw [he1, he2, h])
    have hbd : b ≠ d := fun h ↦ h13 (by rw [he1, he3, h])
    have hbc : b ≠ c := fun h ↦ h23 (by rw [he2, he3, h])
    have hbcd_sub : ({b, c, d} : Finset V) ⊆ S := fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl
      exacts [(mem_sdiff.mp (hb ▸ mem_singleton_self x)).1,
        (mem_sdiff.mp (hc ▸ mem_singleton_self x)).1,
        (mem_sdiff.mp (hd ▸ mem_singleton_self x)).1]
    have hbcd_card : #({b, c, d} : Finset V) = 3 :=
      card_tripleEdge_eq_three_iff.mpr ⟨hbc, hbd, hcd⟩
    obtain ⟨a, ha⟩ := (card_eq_one (s := S \ {b, c, d})).mp
      (by rw [card_sdiff_of_subset hbcd_sub, hS, hbcd_card])
    rcases mem_sdiff.mp (ha ▸ mem_singleton_self a) with ⟨haS, ha_not⟩
    simp only [mem_insert, mem_singleton, not_or] at ha_not
    rcases ha_not with ⟨hab, hac, had⟩
    have hS_eq : S = {a, b, c, d} :=
      (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨haS, hbcd_sub⟩)
        (by rw [hS, card_insert_of_notMem (by simp [hab, hac, had]), hbcd_card])).symm
    refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ?_, ?_, ?_⟩
    · rw [he1, hS_eq]; ext; simp; grind
    · rw [he2, hS_eq]; ext; simp; grind
    · rw [he3, hS_eq]; ext; simp; grind
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl, rfl, rfl⟩
    have hu_eq : ({a, b, c} ∪ {a, b, d} ∪ {a, c, d} : Finset V) = {a, b, c, d} := by
      ext; simp only [mem_union, mem_insert, mem_singleton]; tauto
    have hu_card : #({a, b, c, d} : Finset V) = 4 := by
      rw [card_insert_of_notMem (by simp [hab, hac, had])]
      exact congrArg (· + 1) (card_tripleEdge_eq_three_iff.mpr ⟨hbc, hbd, hcd⟩)
    refine ⟨card_tripleEdge_eq_three_iff.mpr ⟨hab, hac, hbc⟩,
      card_tripleEdge_eq_three_iff.mpr ⟨hab, had, hbd⟩,
      card_tripleEdge_eq_three_iff.mpr ⟨hac, had, hcd⟩, ?_, ?_, ?_, hu_eq ▸ hu_card⟩
    · intro hEq; have : c ∈ ({a, b, d} : Finset V) := hEq ▸ (by simp); grind
    · intro hEq; have : b ∈ ({a, c, d} : Finset V) := hEq ▸ (by simp); grind
    · intro hEq; have : b ∈ ({a, c, d} : Finset V) := hEq ▸ (by simp); grind

/-- Unordered set version of `isK4MinusTriple_iff_exists_vertices`. -/
theorem isK4MinusTriple_iff_pairSet {V : Type*} [DecidableEq V] {e₁ e₂ e₃ : Finset V} :
    IsK4MinusTriple e₁ e₂ e₃ ↔
      ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        ({e₁, e₂, e₃} : Finset (Finset V)) = {{a, b, c}, {a, b, d}, {a, c, d}} := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl, rfl, rfl⟩ :=
      isK4MinusTriple_iff_exists_vertices.mp h
    exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hset⟩
    rcases isK4MinusTriple_iff_exists_vertices.mpr
        ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl, rfl, rfl⟩ with
      ⟨hc1, hc2, hc3, hne12, hne13, hne23, hcu⟩
    have hcard_lhs : #(tripleEdge e₁ e₂ e₃) = 3 := by
      rw [tripleEdge_def, hset]; exact card_tripleEdge_eq_three_iff.mpr ⟨hne12, hne13, hne23⟩
    rcases card_tripleEdge_eq_three_iff.mp hcard_lhs with ⟨he12, he13, he23⟩
    have hmem : ∀ e ∈ ({e₁, e₂, e₃} : Finset (Finset V)), #e = 3 := by
      rw [hset]; intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> assumption
    have hbi : ∀ x y z : Finset V, ({x, y, z} : Finset (Finset V)).biUnion id = x ∪ y ∪ z :=
      fun x y z ↦ by rw [biUnion_insert, biUnion_insert, singleton_biUnion, id_eq, id_eq, id_eq,
        union_assoc]
    have hunion : e₁ ∪ e₂ ∪ e₃ = {a, b, c} ∪ {a, b, d} ∪ {a, c, d} := by
      rw [← hbi e₁ e₂ e₃, hset, hbi]
    exact ⟨hmem e₁ (by simp), hmem e₂ (by simp), hmem e₃ (by simp),
      he12, he13, he23, hunion ▸ hcu⟩

/-- A `3`-uniform hypergraph `H` on `V` is $K_4^-$-free if no injective vertex map `Fin 4 ↪ V`
sends all three edges of `k4Minus` into `H.edges`. -/
def IsK4MinusFree {V : Type*} (H : TauCeti.UniformHypergraph 3 V) : Prop :=
  ¬ ∃ f : Fin 4 ↪ V, ∀ e ∈ k4Minus.edges, e.map f ∈ H.edges

/-- Definitional unfolding of `IsK4MinusFree`. -/
lemma isK4MinusFree_def {V : Type*} (H : TauCeti.UniformHypergraph 3 V) :
    IsK4MinusFree H = ¬ ∃ f : Fin 4 ↪ V, ∀ e ∈ k4Minus.edges, e.map f ∈ H.edges := rfl

/-- Unfolding equivalence for `IsK4MinusFree`. -/
lemma isK4MinusFree_iff {V : Type*} {H : TauCeti.UniformHypergraph 3 V} :
    IsK4MinusFree H ↔ ¬ ∃ f : Fin 4 ↪ V, ∀ e ∈ k4Minus.edges, e.map f ∈ H.edges := Iff.rfl

/-- Under `[DecidableEq V]`, `IsK4MinusFree H` is equivalent to `¬ k4Minus.Embeds H`. -/
@[simp, grind =] theorem isK4MinusFree_iff_embeds {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} : IsK4MinusFree H ↔ ¬ k4Minus.Embeds H := by
  rw [isK4MinusFree_iff, TauCeti.UniformHypergraph.embeds_iff]
  refine not_congr ⟨fun ⟨f, hf⟩ ↦ ⟨f, TauCeti.UniformHypergraph.isEmbed_iff.mpr
      ⟨f.injective, TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦
        map_eq_image f e ▸ hf e he⟩⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  exact ⟨⟨f, hinj⟩, fun e he ↦ (map_eq_image ⟨f, hinj⟩ e).symm ▸ hhom.image_mem he⟩

/-- A `3`-uniform hypergraph `H` is $K_4^-$-free if and only if no three hyperedges of `H` form
an `IsK4MinusTriple`. -/
theorem isK4MinusFree_iff_no_triple {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} :
    IsK4MinusFree H ↔
      ¬ ∃ e₁ ∈ H.edges, ∃ e₂ ∈ H.edges, ∃ e₃ ∈ H.edges, IsK4MinusTriple e₁ e₂ e₃ := by
  rw [isK4MinusFree_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    have hne : ∀ {i j : Fin 4}, i ≠ j → f i ≠ f j := fun hij h ↦ hij (f.injective h)
    exact ⟨_, hf {0, 1, 2} (by decide), _, hf {0, 1, 3} (by decide), _, hf {0, 2, 3} (by decide),
      isK4MinusTriple_iff_exists_vertices.mpr ⟨f 0, f 1, f 2, f 3, hne (by decide),
        hne (by decide), hne (by decide), hne (by decide), hne (by decide), hne (by decide),
        by ext; simp, by ext; simp, by ext; simp⟩⟩
  · rintro ⟨e₁, he₁, e₂, he₂, e₃, he₃, htr⟩
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl, rfl, rfl⟩ :=
      isK4MinusTriple_iff_exists_vertices.mp htr
    let g : Fin 4 → V := ![a, b, c, d]
    have hginj : Function.Injective g := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢ <;> grind
    refine ⟨⟨g, hginj⟩, fun e he ↦ ?_⟩
    rw [edges_k4Minus] at he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact (show ({0, 1, 2} : Finset (Fin 4)).map ⟨g, hginj⟩ = {a, b, c} by ext; simp [g]) ▸ he₁
    · exact (show ({0, 1, 3} : Finset (Fin 4)).map ⟨g, hginj⟩ = {a, b, d} by ext; simp [g]) ▸ he₂
    · exact (show ({0, 2, 3} : Finset (Fin 4)).map ⟨g, hginj⟩ = {a, c, d} by ext; simp [g]) ▸ he₃

/-- Monotonicity of $K_4^-$-freeness under taking subhypergraphs (`H₁.edges ⊆ H₂.edges`). -/
theorem IsK4MinusFree.mono {V : Type*} {H₁ H₂ : TauCeti.UniformHypergraph 3 V}
    (hH₂ : IsK4MinusFree H₂) (hsub : H₁.edges ⊆ H₂.edges) : IsK4MinusFree H₁ :=
  fun ⟨f, hf⟩ ↦ hH₂ ⟨f, fun e he ↦ hsub (hf e he)⟩

/-- The `n`-vertex `3`-star $S_n$ on `Fin n`, whose hyperedges are all `3`-element subsets of
`Fin n` containing the center vertex `0`. -/
def star3Graph (n : ℕ) : TauCeti.UniformHypergraph 3 (Fin n) where
  edges := (univ.powersetCard 3).filter (fun e ↦ ∃ h : 0 < n, (⟨0, h⟩ : Fin n) ∈ e)
  edge_card _ he := by exact (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `star3Graph`. -/
lemma star3Graph_def (n : ℕ) : star3Graph n =
    ⟨(univ.powersetCard 3).filter (fun e ↦ ∃ h : 0 < n, (⟨0, h⟩ : Fin n) ∈ e),
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := rfl

/-- Membership characterization for `(star3Graph n).edges`. -/
@[simp, grind =] lemma mem_star3Graph_edges_iff {n : ℕ} {e : Finset (Fin n)} :
    e ∈ (star3Graph n).edges ↔ #e = 3 ∧ ∃ h : 0 < n, (⟨0, h⟩ : Fin n) ∈ e := by
  simp [star3Graph_def, mem_powersetCard]

/-- The `n`-vertex `3`-star $S_n$ has `(n - 1).choose 2` hyperedges for every `n : ℕ`. -/
@[simp, grind =] theorem card_edges_star3Graph (n : ℕ) :
    #(star3Graph n).edges = (n - 1).choose 2 := by
  cases n with
  | zero => simp [star3Graph_def]
  | succ m =>
    have hbij : #(star3Graph (m + 1)).edges =
        #((univ.erase (0 : Fin (m + 1))).powersetCard 2) := by
      refine card_bij (fun e _ ↦ e.erase 0) ?_ ?_ ?_
      · intro e he; rcases mem_star3Graph_edges_iff.mp he with ⟨he3, _, h0⟩
        have h0' : (0 : Fin (m + 1)) ∈ e := h0
        exact mem_powersetCard.mpr ⟨erase_subset_erase 0 (subset_univ e),
          by rw [card_erase_of_mem h0', he3]⟩
      · intro e₁ he₁ e₂ he₂ hEq
        rcases mem_star3Graph_edges_iff.mp he₁ with ⟨_, _, h0₁⟩
        rcases mem_star3Graph_edges_iff.mp he₂ with ⟨_, _, h0₂⟩
        have h0₁' : (0 : Fin (m + 1)) ∈ e₁ := h0₁
        have h0₂' : (0 : Fin (m + 1)) ∈ e₂ := h0₂
        rw [← insert_erase h0₁', ← insert_erase h0₂', hEq]
      · intro f hf; rcases mem_powersetCard.mp hf with ⟨hf_sub, hf2⟩
        have h0_not : (0 : Fin (m + 1)) ∉ f := fun h0 ↦ (mem_erase.mp (hf_sub h0)).1 rfl
        exact ⟨insert 0 f, mem_star3Graph_edges_iff.mpr
          ⟨by rw [card_insert_of_notMem h0_not, hf2], Nat.succ_pos m, mem_insert_self 0 f⟩,
          erase_insert h0_not⟩
    rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- Characterization of embeddings of `star3Graph n` into a `3`-uniform hypergraph `K`. -/
theorem star3Graph_embeds_iff {V : Type*} [DecidableEq V] {n : ℕ}
    {K : TauCeti.UniformHypergraph 3 V} :
    (star3Graph n).Embeds K ↔
      ∃ S : Finset V, #S = n ∧
        (n = 0 ∨ ∃ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → {x, y, z} ∈ K.edges) := by
  cases n with
  | zero =>
    exact ⟨fun _ ↦ ⟨∅, card_empty, Or.inl rfl⟩, fun _ ↦
      TauCeti.UniformHypergraph.IsEmbed.embeds (f := Fin.elim0)
        (TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨Function.injective_of_subsingleton _,
          TauCeti.UniformHypergraph.isHom_iff.mpr fun _ he ↦ by simp at he⟩)⟩
  | succ m =>
    simp only [Nat.succ_ne_zero, false_or]; constructor
    · intro hemb
      rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
      rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hf with ⟨hinj, hhom⟩
      refine ⟨univ.image f, by rw [card_image_of_injective univ hinj, card_univ, Fintype.card_fin],
        f 0, mem_image_of_mem f (mem_univ 0), fun y hy z hz hxy hxz hyz ↦ ?_⟩
      rcases mem_image.mp hy with ⟨i, _, rfl⟩; rcases mem_image.mp hz with ⟨j, _, rfl⟩
      have he : ({0, i, j} : Finset (Fin (m + 1))) ∈ (star3Graph (m + 1)).edges :=
        mem_star3Graph_edges_iff.mpr ⟨card_tripleEdge_eq_three_iff.mpr
          ⟨fun h ↦ hxy (congrArg f h), fun h ↦ hxz (congrArg f h), fun h ↦ hyz (congrArg f h)⟩,
          Nat.succ_pos m, by simp⟩
      simpa using hhom.image_mem he
    · rintro ⟨S, hScard, x, hxS, hstar⟩
      let g : Fin m ≃ (S.erase x) := (Fintype.equivFinOfCardEq
        (by rw [Fintype.card_coe, card_erase_of_mem hxS, hScard]; omega)).symm
      let f : Fin (m + 1) → V := Fin.cases x (fun i ↦ (g i).1)
      have hfinj : Function.Injective f := fun i j hij ↦ by
        cases i using Fin.cases <;> cases j using Fin.cases
        exacts [rfl, absurd (by simpa [f] using hij.symm) (mem_erase.mp (g _).2).1,
          absurd (by simpa [f] using hij) (mem_erase.mp (g _).2).1,
          congrArg Fin.succ (g.injective (Subtype.ext (by simpa [f] using hij)))]
      refine (TauCeti.UniformHypergraph.isEmbed_iff.mpr
        ⟨hfinj, TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩).embeds
      rcases mem_star3Graph_edges_iff.mp he with ⟨he3, _, h0e⟩
      have h0e' : (0 : Fin (m + 1)) ∈ e := h0e
      obtain ⟨a, b, hab, hab_eq⟩ := (card_eq_two (s := e.erase 0)).mp
        (by rw [card_erase_of_mem h0e', he3])
      have ha0 : a ≠ 0 := (mem_erase.mp (hab_eq ▸ mem_insert_self a {b})).1
      have hb0 : b ≠ 0 := (mem_erase.mp (hab_eq ▸ mem_insert_of_mem (mem_singleton_self b))).1
      have hfS : ∀ u : Fin (m + 1), f u ∈ S := fun u ↦
        Fin.cases hxS (fun u' ↦ erase_subset x S (g u').2) u
      rw [← insert_erase h0e', hab_eq]
      simpa [f] using hstar (f a) (hfS a) (f b) (hfS b)
        (fun h ↦ ha0.symm (hfinj h)) (fun h ↦ hb0.symm (hfinj h)) (fun h ↦ hab (hfinj h))

/-- Specialization of `star3Graph_embeds_iff` for positive vertex counts `1 ≤ n`. -/
theorem star3Graph_embeds_iff_of_pos {V : Type*} [DecidableEq V] {n : ℕ} (hn : 1 ≤ n)
    {K : TauCeti.UniformHypergraph 3 V} :
    (star3Graph n).Embeds K ↔ ∃ S : Finset V, #S = n ∧
      ∃ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → {x, y, z} ∈ K.edges := by
  rw [star3Graph_embeds_iff]; simp [Nat.ne_of_gt hn]

/-- Downward monotonicity of `star3Graph` embeddings (`m ≤ n`). -/
theorem embeds_star3Graph_of_le {V : Type*} [DecidableEq V] {m n : ℕ} (hmn : m ≤ n)
    {K : TauCeti.UniformHypergraph 3 V} (h : (star3Graph n).Embeds K) :
    (star3Graph m).Embeds K := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
  · rw [star3Graph_embeds_iff]; exact ⟨∅, card_empty, Or.inl rfl⟩
  · obtain ⟨S, hScard, x, hxS, hstar⟩ := (star3Graph_embeds_iff_of_pos (by omega)).mp h
    obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (s := S.erase x) (n := m - 1)
      (by rw [card_erase_of_mem hxS, hScard]; omega)
    have hxT : x ∉ T := fun hx ↦ (mem_erase.mp (hTsub hx)).1 rfl
    rw [star3Graph_embeds_iff_of_pos hm_pos]
    refine ⟨insert x T, by rw [card_insert_of_notMem hxT, hTcard]; omega,
      x, mem_insert_self x T, fun y hy z hz hxy hxz hyz ↦ ?_⟩
    have hTS : insert x T ⊆ S := insert_subset_iff.mpr ⟨hxS, hTsub.trans (erase_subset x S)⟩
    exact hstar y (hTS hy) z (hTS hz) hxy hxz hyz

/-- Two-graph `3`-uniform Ramsey predicate on `Fin N`. -/
def IsRamsey3Graph {U W : Type*} (G : TauCeti.UniformHypergraph 3 U)
    (H : TauCeti.UniformHypergraph 3 W) (N : ℕ) : Prop :=
  ∀ K : TauCeti.UniformHypergraph 3 (Fin N), G.Embeds K ∨ H.Embeds K.edgeCompl

/-- Definitional unfolding of `IsRamsey3Graph`. -/
lemma isRamsey3Graph_def {U W : Type*} (G : TauCeti.UniformHypergraph 3 U)
    (H : TauCeti.UniformHypergraph 3 W) (N : ℕ) :
    IsRamsey3Graph G H N =
      ∀ K : TauCeti.UniformHypergraph 3 (Fin N), G.Embeds K ∨ H.Embeds K.edgeCompl := rfl

/-- Unfolding equivalence for `IsRamsey3Graph`. -/
@[simp, grind =] lemma isRamsey3Graph_iff {U W : Type*} {G : TauCeti.UniformHypergraph 3 U}
    {H : TauCeti.UniformHypergraph 3 W} {N : ℕ} :
    IsRamsey3Graph G H N ↔
      ∀ K : TauCeti.UniformHypergraph 3 (Fin N), G.Embeds K ∨ H.Embeds K.edgeCompl := Iff.rfl

/-- Equivalence between `IsRamsey3Graph G H N` and `Fin 2` `3`-edge colorings of `Fin N`. -/
theorem isRamsey3Graph_iff_coloring {U W : Type*} {G : TauCeti.UniformHypergraph 3 U}
    {H : TauCeti.UniformHypergraph 3 W} {N : ℕ} :
    IsRamsey3Graph G H N ↔ ∀ c : {e : Finset (Fin N) // #e = 3} → Fin 2,
      (∃ f : U → Fin N, Function.Injective f ∧
        ∀ e ∈ G.edges, ∃ h : #(e.image f) = 3, c ⟨e.image f, h⟩ = 0) ∨
      (∃ g : W → Fin N, Function.Injective g ∧
        ∀ e ∈ H.edges, ∃ h : #(e.image g) = 3, c ⟨e.image g, h⟩ = 1) := by
  rw [isRamsey3Graph_iff]; constructor
  · intro hR c
    let K : TauCeti.UniformHypergraph 3 (Fin N) :=
      { edges := (univ.powersetCard 3).filter (fun e ↦ ∃ he : #e = 3, c ⟨e, he⟩ = 0)
        edge_card := by intro e he; exact (mem_powersetCard.mp (mem_filter.mp he).1).2 }
    rcases hR K with hembG | hembH
    · rcases TauCeti.UniformHypergraph.embeds_iff.mp hembG with ⟨f, hf⟩
      rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hf with ⟨hinj, hhom⟩
      refine Or.inl ⟨f, hinj, fun e he ↦ ?_⟩
      rcases mem_filter.mp (hhom.image_mem he) with ⟨_, hcard, hc0⟩; exact ⟨hcard, hc0⟩
    · rcases TauCeti.UniformHypergraph.embeds_iff.mp hembH with ⟨g, hg⟩
      rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hg with ⟨hinj, hhom⟩
      refine Or.inr ⟨g, hinj, fun e he ↦ ?_⟩
      rcases TauCeti.UniformHypergraph.mem_edgeCompl_edges_iff.mp (hhom.image_mem he) with
        ⟨hcard, hnot⟩
      have hne0 : c ⟨e.image g, hcard⟩ ≠ 0 := fun hc0 ↦
        hnot (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcard⟩, hcard, hc0⟩)
      exact ⟨hcard, by omega⟩
  · intro hc K
    let c : {e : Finset (Fin N) // #e = 3} → Fin 2 := fun e ↦ if e.1 ∈ K.edges then 0 else 1
    rcases hc c with ⟨f, hinj, hf⟩ | ⟨g, hinj, hg⟩
    · refine Or.inl (TauCeti.UniformHypergraph.isEmbed_iff.mpr
        ⟨hinj, TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩).embeds
      obtain ⟨_, hc0⟩ := hf e he; by_contra hnot; simp [c, hnot] at hc0
    · refine Or.inr (TauCeti.UniformHypergraph.isEmbed_iff.mpr
        ⟨hinj, TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩).embeds
      obtain ⟨hcard, hc1⟩ := hg e he
      exact TauCeti.UniformHypergraph.mem_edgeCompl_edges_iff.mpr
        ⟨hcard, fun hmem ↦ by simp [c, hmem] at hc1⟩

/-- Upward monotonicity of `IsRamsey3Graph` in `N`. -/
theorem IsRamsey3Graph.mono {U W : Type*} {G : TauCeti.UniformHypergraph 3 U}
    {H : TauCeti.UniformHypergraph 3 W} {M N : ℕ}
    (hM : IsRamsey3Graph G H M) (hMN : M ≤ N) : IsRamsey3Graph G H N := by
  intro K
  let ι : Fin M ↪ Fin N := Fin.castLEEmb hMN
  let K₀ : TauCeti.UniformHypergraph 3 (Fin M) :=
    { edges := (univ.powersetCard 3).filter (fun e ↦ e.image ι ∈ K.edges)
      edge_card := by intro e he; exact (mem_powersetCard.mp (mem_filter.mp he).1).2 }
  have hι_hom : K₀.IsEmbed K ι := TauCeti.UniformHypergraph.isEmbed_iff.mpr
    ⟨ι.injective, TauCeti.UniformHypergraph.isHom_iff.mpr fun _ he ↦ (mem_filter.mp he).2⟩
  have hι_compl : K₀.edgeCompl.IsEmbed K.edgeCompl ι := by
    refine TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨ι.injective,
      TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩
    rcases TauCeti.UniformHypergraph.mem_edgeCompl_edges_iff.mp he with ⟨he3, he_not⟩
    exact TauCeti.UniformHypergraph.mem_edgeCompl_edges_iff.mpr
      ⟨by rwa [card_image_of_injective e ι.injective], fun himg_mem ↦
        he_not (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ e, he3⟩, himg_mem⟩)⟩
  rcases hM K₀ with hembG | hembH
  · rcases TauCeti.UniformHypergraph.embeds_iff.mp hembG with ⟨f, hf⟩
    exact Or.inl (hι_hom.comp hf).embeds
  · rcases TauCeti.UniformHypergraph.embeds_iff.mp hembH with ⟨g, hg⟩
    exact Or.inr (hι_compl.comp hg).embeds

/-- The two-graph `3`-uniform Ramsey number $r(G, H)$. -/
noncomputable def ramsey3Graph {U W : Type*} (G : TauCeti.UniformHypergraph 3 U)
    (H : TauCeti.UniformHypergraph 3 W) : ℕ := sInf {N : ℕ | IsRamsey3Graph G H N}

/-- Definitional unfolding of `ramsey3Graph`. -/
lemma ramsey3Graph_def {U W : Type*} (G : TauCeti.UniformHypergraph 3 U)
    (H : TauCeti.UniformHypergraph 3 W) :
    ramsey3Graph G H = sInf {N : ℕ | IsRamsey3Graph G H N} := rfl

private lemma embeds_of_subset_mono {X Y : Type*} [Fintype X] [DecidableEq Y]
    (F : TauCeti.UniformHypergraph 3 X) (K : TauCeti.UniformHypergraph 3 Y) {S : Finset Y}
    (hcard : Fintype.card X = #S) (hmono : ∀ e : Finset Y, #e = 3 → e ⊆ S → e ∈ K.edges) :
    F.Embeds K := by
  let φ : X ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hcard])
  let f : X → Y := fun x ↦ (φ x).1
  have hfinj : Function.Injective f := Subtype.val_injective.comp φ.injective
  refine (TauCeti.UniformHypergraph.isEmbed_iff.mpr
    ⟨hfinj, TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ hmono (e.image f)
      (by rw [card_image_of_injective e hfinj, F.edge_card e he]) (fun y hy ↦ ?_)⟩).embeds
  rcases mem_image.mp hy with ⟨x, _, rfl⟩; exact (φ x).2

/-- Finiteness of two-graph `3`-uniform Ramsey numbers on finite vertex types `U` and `W`, by
reduction to `Finset.exists_isHypergraphRamsey₂`. -/
theorem exists_isRamsey3Graph {U W : Type*} [Finite U] [Finite W]
    (G : TauCeti.UniformHypergraph 3 U) (H : TauCeti.UniformHypergraph 3 W) :
    ∃ N : ℕ, IsRamsey3Graph G H N := by
  cases nonempty_fintype U; cases nonempty_fintype W
  obtain ⟨N, hN⟩ := Finset.exists_isHypergraphRamsey₂ 3 (Fintype.card U) (Fintype.card W)
  refine ⟨N, fun K ↦ ?_⟩
  let c : {e : Finset (Fin N) // #e = 3} → Fin 2 := fun e ↦ if e.1 ∈ K.edges then 0 else 1
  rcases Finset.isHypergraphRamsey₂_iff.mp hN c with ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, hTmono⟩
  · refine Or.inl (embeds_of_subset_mono G K hScard.symm fun e he3 heS ↦ ?_)
    have hc0 := (Finset.isUniformMono_iff.mp hSmono) e he3 heS
    by_contra hnot; simp [c, hnot] at hc0
  · refine Or.inr (embeds_of_subset_mono H K.edgeCompl hTcard.symm fun e he3 heT ↦ ?_)
    have hc1 := (Finset.isUniformMono_iff.mp hTmono) e he3 heT
    refine TauCeti.UniformHypergraph.mem_edgeCompl_edges_iff.mpr ⟨he3, fun hmem ↦ ?_⟩
    simp [c, hmem] at hc1

/-- Attainment of `ramsey3Graph G H` on finite vertex types. -/
theorem isRamsey3Graph_ramsey3Graph {U W : Type*} [Finite U] [Finite W]
    (G : TauCeti.UniformHypergraph 3 U) (H : TauCeti.UniformHypergraph 3 W) :
    IsRamsey3Graph G H (ramsey3Graph G H) :=
  Nat.sInf_mem (s := {N : ℕ | IsRamsey3Graph G H N}) (exists_isRamsey3Graph G H)

/-- Threshold characterization: `ramsey3Graph G H ≤ N ↔ IsRamsey3Graph G H N`. -/
@[simp, grind =] theorem ramsey3Graph_le_iff {U W : Type*} [Finite U] [Finite W]
    {G : TauCeti.UniformHypergraph 3 U} {H : TauCeti.UniformHypergraph 3 W} {N : ℕ} :
    ramsey3Graph G H ≤ N ↔ IsRamsey3Graph G H N :=
  ⟨fun hle ↦ (isRamsey3Graph_ramsey3Graph G H).mono hle, fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization of `ramsey3Graph G H`. -/
theorem lt_ramsey3Graph_iff {U W : Type*} [Finite U] [Finite W]
    {G : TauCeti.UniformHypergraph 3 U} {H : TauCeti.UniformHypergraph 3 W} {N : ℕ} :
    N < ramsey3Graph G H ↔
      ∃ K : TauCeti.UniformHypergraph 3 (Fin N), ¬ G.Embeds K ∧ ¬ H.Embeds K.edgeCompl := by
  rw [← not_le, ramsey3Graph_le_iff, isRamsey3Graph_iff]; push Not; rfl

/-- Specialization of `lt_ramsey3Graph_iff` to `G = k4Minus` in terms of `IsK4MinusFree`. -/
theorem lt_ramsey3Graph_k4Minus_iff {W : Type*} [Finite W]
    {H : TauCeti.UniformHypergraph 3 W} {N : ℕ} :
    N < ramsey3Graph k4Minus H ↔
      ∃ K : TauCeti.UniformHypergraph 3 (Fin N), IsK4MinusFree K ∧ ¬ H.Embeds K.edgeCompl := by
  rw [lt_ramsey3Graph_iff]; exact exists_congr fun _ ↦ by rw [isK4MinusFree_iff_embeds]

end CarriersAndRamsey

/-! ### 2. Pair Neighborhoods, Bipartite Link Counts, and Vertex Link Graphs -/

section LinksAndNeighborhoods

/-- The pair neighborhood $N_F(uv)$ of vertices `u, v : V` in a finite family `F` of vertex
subsets: the vertices `w` such that `u, v, w` are pairwise distinct and `{u, v, w} ∈ F`. -/
def pairNeighbors {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (u v : V) : Finset V :=
  (F.biUnion id).filter (fun w ↦ u ≠ v ∧ w ≠ u ∧ w ≠ v ∧ {u, v, w} ∈ F)

/-- Definitional unfolding of `pairNeighbors`. -/
lemma pairNeighbors_def {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (u v : V) :
    pairNeighbors F u v =
      (F.biUnion id).filter (fun w ↦ u ≠ v ∧ w ≠ u ∧ w ≠ v ∧ {u, v, w} ∈ F) := rfl

/-- Membership characterization for `pairNeighbors F u v`. -/
@[simp, grind =] lemma mem_pairNeighbors_iff {V : Type*} [DecidableEq V]
    {F : Finset (Finset V)} {u v w : V} :
    w ∈ pairNeighbors F u v ↔ u ≠ v ∧ w ≠ u ∧ w ≠ v ∧ {u, v, w} ∈ F := by
  rw [pairNeighbors_def, mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_biUnion.mpr ⟨{u, v, w}, h.2.2.2, by simp⟩, h⟩⟩

/-- When every hyperedge in `F` has cardinality `3`, `w ∈ pairNeighbors F u v ↔ {u, v, w} ∈ F`. -/
lemma mem_pairNeighbors_iff_of_sized {V : Type*} [DecidableEq V] {F : Finset (Finset V)}
    (hF : ∀ e ∈ F, #e = 3) {u v w : V} : w ∈ pairNeighbors F u v ↔ {u, v, w} ∈ F := by
  rw [mem_pairNeighbors_iff]
  refine ⟨fun h ↦ h.2.2.2, fun hmem ↦ ?_⟩
  rcases card_tripleEdge_eq_three_iff.mp (hF {u, v, w} hmem) with ⟨huv, huw, hvw⟩
  exact ⟨huv, huw.symm, hvw.symm, hmem⟩

/-- Symmetry of `pairNeighbors` in the vertex pair `(u, v)`. -/
lemma pairNeighbors_comm {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (u v : V) :
    pairNeighbors F u v = pairNeighbors F v u := by
  ext w; simp only [mem_pairNeighbors_iff]
  rw [show ({u, v, w} : Finset V) = {v, u, w} from tripleEdge_comm12 u v w]; grind

/-- On a repeated vertex `u`, `pairNeighbors F u u` is empty. -/
@[simp] lemma pairNeighbors_self {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (u : V) :
    pairNeighbors F u u = ∅ := by ext; simp

/-- Monotonicity of `pairNeighbors` with respect to the edge family `F`. -/
lemma pairNeighbors_mono {V : Type*} [DecidableEq V] {F₁ F₂ : Finset (Finset V)}
    (h : F₁ ⊆ F₂) (u v : V) : pairNeighbors F₁ u v ⊆ pairNeighbors F₂ u v := fun _ hw ↦ by
  rcases mem_pairNeighbors_iff.mp hw with ⟨h1, h2, h3, h4⟩
  exact mem_pairNeighbors_iff.mpr ⟨h1, h2, h3, h h4⟩

/-- For `u ≠ v` in a `3`-graph `H`, `#(pairNeighbors H.edges u v) = H.codegree {u, v}`. -/
lemma card_pairNeighbors_edges_eq_codegree {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) {u v : V} (huv : u ≠ v) :
    #(pairNeighbors H.edges u v) = H.codegree {u, v} := by
  rw [TauCeti.UniformHypergraph.codegree_def]
  refine card_bij (fun w _ ↦ ({u, v, w} : Finset V)) ?_ ?_ ?_
  · intro w hw
    exact mem_filter.mpr ⟨(mem_pairNeighbors_iff.mp hw).2.2.2, fun z hz ↦ by simp at hz ⊢; tauto⟩
  · intro w₁ hw₁ w₂ _ hEq
    rcases mem_pairNeighbors_iff.mp hw₁ with ⟨_, hw₁u, hw₁v, _⟩
    simpa [hw₁u, hw₁v] using (hEq ▸ (by simp) : w₁ ∈ ({u, v, w₂} : Finset V))
  · intro e he
    rcases mem_filter.mp he with ⟨heH, huv_sub⟩
    have he3 : #e = 3 := H.edge_card e heH
    obtain ⟨w, hw⟩ := (card_eq_one (s := e \ {u, v})).mp
      (by rw [card_sdiff_of_subset huv_sub, he3, card_pair huv])
    rcases mem_sdiff.mp (hw ▸ mem_singleton_self w) with ⟨hwe, hw_not⟩
    have hwu : w ≠ u := fun h ↦ hw_not (by simp [h])
    have hwv : w ≠ v := fun h ↦ hw_not (by simp [h])
    have he_eq : ({u, v, w} : Finset V) = e := by
      refine eq_of_subset_of_card_le (fun z hz ↦ ?_)
        (by rw [he3, ← tripleEdge_def, card_tripleEdge_eq_three_iff.mpr ⟨huv, hwu.symm, hwv.symm⟩])
      simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl
      exacts [huv_sub (by simp), huv_sub (by simp), hwe]
    exact ⟨w, mem_pairNeighbors_iff.mpr ⟨huv, hwu, hwv, he_eq.symm ▸ heH⟩, he_eq⟩

/-- The set $F(A, B, x)$ of `3`-edges `{x, a, b} ∈ F` with `a ∈ A` and `b ∈ B`. -/
def linkEdgesBetween {V : Type*} [DecidableEq V] (F : Finset (Finset V))
    (A B : Finset V) (x : V) : Finset (Finset V) :=
  F.filter (fun e ↦ #e = 3 ∧ ∃ a ∈ A, ∃ b ∈ B, e = {x, a, b})

/-- Definitional unfolding of `linkEdgesBetween`. -/
lemma linkEdgesBetween_def {V : Type*} [DecidableEq V] (F : Finset (Finset V))
    (A B : Finset V) (x : V) :
    linkEdgesBetween F A B x = F.filter (fun e ↦ #e = 3 ∧ ∃ a ∈ A, ∃ b ∈ B, e = {x, a, b}) := rfl

/-- Membership characterization for `linkEdgesBetween F A B x`. -/
@[simp, grind =] lemma mem_linkEdgesBetween_iff {V : Type*} [DecidableEq V]
    {F : Finset (Finset V)} {A B : Finset V} {x : V} {e : Finset V} :
    e ∈ linkEdgesBetween F A B x ↔ e ∈ F ∧ #e = 3 ∧ ∃ a ∈ A, ∃ b ∈ B, e = {x, a, b} :=
  mem_filter

/-- Membership characterization for `linkEdgesBetween` when every member of `F` has size `3`. -/
lemma mem_linkEdgesBetween_iff_of_sized {V : Type*} [DecidableEq V] {F : Finset (Finset V)}
    (hF : ∀ e ∈ F, #e = 3) {A B : Finset V} {x : V} {e : Finset V} :
    e ∈ linkEdgesBetween F A B x ↔ e ∈ F ∧ ∃ a ∈ A, ∃ b ∈ B, e = {x, a, b} :=
  ⟨fun h ↦ ⟨(mem_linkEdgesBetween_iff.mp h).1, (mem_linkEdgesBetween_iff.mp h).2.2⟩,
    fun ⟨h1, h3⟩ ↦ mem_linkEdgesBetween_iff.mpr ⟨h1, hF e h1, h3⟩⟩

/-- Symmetry of `linkEdgesBetween F A B x` in `(A, B)`. -/
lemma linkEdgesBetween_comm {V : Type*} [DecidableEq V] (F : Finset (Finset V))
    (A B : Finset V) (x : V) : linkEdgesBetween F A B x = linkEdgesBetween F B A x := by
  ext e; simp only [mem_linkEdgesBetween_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, h.trans (tripleEdge_comm23 x a b)⟩,
     fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, h.trans (tripleEdge_comm23 x b a)⟩⟩

/-- `linkEdgesBetween` commutes with intersecting the edge family on the right. -/
@[simp] lemma linkEdgesBetween_inter_left {V : Type*} [DecidableEq V] (F G : Finset (Finset V))
    (A B : Finset V) (x : V) : linkEdgesBetween (F ∩ G) A B x = linkEdgesBetween F A B x ∩ G := by
  ext; simp [mem_linkEdgesBetween_iff]; tauto

/-- `linkEdgesBetween` commutes with set difference on the edge family. -/
@[simp] lemma linkEdgesBetween_sdiff_left {V : Type*} [DecidableEq V] (F G : Finset (Finset V))
    (A B : Finset V) (x : V) : linkEdgesBetween (F \ G) A B x = linkEdgesBetween F A B x \ G := by
  ext; simp [mem_linkEdgesBetween_iff]; tauto

/-- Unconditional upper bound `#(linkEdgesBetween F A B x) ≤ #A * #B`. -/
theorem card_linkEdgesBetween_le_mul {V : Type*} [DecidableEq V] (F : Finset (Finset V))
    (A B : Finset V) (x : V) : #(linkEdgesBetween F A B x) ≤ #A * #B := by
  refine (card_le_card (s := linkEdgesBetween F A B x)
    (t := (A ×ˢ B).image fun p ↦ ({x, p.1, p.2} : Finset V)) fun e he ↦ ?_).trans
    (card_image_le.trans_eq (card_product A B))
  rcases mem_linkEdgesBetween_iff.mp he with ⟨_, _, a, ha, b, hb, rfl⟩
  exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩

/-- Product-filter formula for `#(linkEdgesBetween F A B x)` when `Disjoint A B` and `x ∉ A ∪ B`. -/
theorem card_linkEdgesBetween_eq_card_filter_product {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) {A B : Finset V} {x : V} (hAB : Disjoint A B) (hx : x ∉ A ∪ B) :
    #(linkEdgesBetween F A B x) =
      #((A ×ˢ B).filter (fun p ↦ ({x, p.1, p.2} : Finset V) ∈ F)) := by
  have hxA : x ∉ A := fun h ↦ hx (mem_union_left B h)
  have hxB : x ∉ B := fun h ↦ hx (mem_union_right A h)
  symm; refine card_bij (fun p _ ↦ ({x, p.1, p.2} : Finset V)) ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    rcases mem_filter.mp hp with ⟨hab, hmem⟩; rcases mem_product.mp hab with ⟨ha, hb⟩
    exact mem_linkEdgesBetween_iff.mpr ⟨hmem, card_tripleEdge_eq_three_iff.mpr
      ⟨fun h ↦ hxA (h ▸ ha), fun h ↦ hxB (h ▸ hb), fun h ↦ disjoint_left.mp hAB ha (h ▸ hb)⟩,
      a, ha, b, hb, rfl⟩
  · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hEq
    rcases mem_product.mp (mem_filter.mp hp₁).1 with ⟨ha₁, hb₁⟩
    rcases mem_product.mp (mem_filter.mp hp₂).1 with ⟨ha₂, hb₂⟩
    have ha₁_mem : a₁ ∈ ({x, a₂, b₂} : Finset V) := hEq ▸ (by simp)
    have hb₁_mem : b₁ ∈ ({x, a₂, b₂} : Finset V) := hEq ▸ (by simp)
    simp only [mem_insert, mem_singleton] at ha₁_mem hb₁_mem
    refine Prod.ext ?_ ?_
    · rcases ha₁_mem with rfl | rfl | rfl
      exacts [absurd ha₁ hxA, rfl, absurd hb₂ (disjoint_left.mp hAB ha₁)]
    · rcases hb₁_mem with rfl | rfl | rfl
      exacts [absurd hb₁ hxB, absurd hb₁ (disjoint_left.mp hAB ha₂), rfl]
  · intro e he; rcases mem_linkEdgesBetween_iff.mp he with ⟨heF, _, a, ha, b, hb, rfl⟩
    exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, heF⟩, rfl⟩

/-- Subset-averaging identity for `linkEdgesBetween`: when `Disjoint A B`, `x ∉ A ∪ B`, and
`1 ≤ k`, `(#A - 1).choose (k - 1) * #(linkEdgesBetween F A B x)` equals
`∑ A' ∈ A.powersetCard k, #(linkEdgesBetween F A' B x)`. -/
theorem choose_mul_card_linkEdgesBetween_eq_sum_powersetCard {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) {A B : Finset V} {x : V}
    (hAB : Disjoint A B) (hx : x ∉ A ∪ B) {k : ℕ} (hk1 : 1 ≤ k) :
    (#A - 1).choose (k - 1) * #(linkEdgesBetween F A B x) =
      ∑ A' ∈ A.powersetCard k, #(linkEdgesBetween F A' B x) := by
  let P := (A ×ˢ B).filter (fun p ↦ ({x, p.1, p.2} : Finset V) ∈ F)
  have hcardA : #(linkEdgesBetween F A B x) = #P :=
    card_linkEdgesBetween_eq_card_filter_product F hAB hx
  have hterm : ∀ A' ∈ A.powersetCard k,
      #(linkEdgesBetween F A' B x) = ∑ p ∈ P, if p.1 ∈ A' then 1 else 0 := fun A' hA' ↦ by
    have hA'sub : A' ⊆ A := (mem_powersetCard.mp hA').1
    have hx' : x ∉ A' ∪ B := fun h ↦ hx (Finset.union_subset_union_left hA'sub h)
    rw [card_linkEdgesBetween_eq_card_filter_product F (Disjoint.mono_left hA'sub hAB) hx',
      ← sum_filter, ← card_eq_sum_ones]
    congr 1; ext ⟨a, b⟩; simp only [P, mem_filter, mem_product]
    exact ⟨fun ⟨⟨ha', hb⟩, hF⟩ ↦ ⟨⟨⟨hA'sub ha', hb⟩, hF⟩, ha'⟩,
      fun ⟨⟨⟨_, hb⟩, hF⟩, ha'⟩ ↦ ⟨⟨ha', hb⟩, hF⟩⟩
  rw [sum_congr rfl hterm, sum_comm]
  have hcount : ∀ p ∈ P,
      (∑ A' ∈ A.powersetCard k, if p.1 ∈ A' then 1 else 0) = (#A - 1).choose (k - 1) := by
    rintro ⟨a, b⟩ hp
    have ha : a ∈ A := (mem_product.mp (mem_filter.mp hp).1).1
    rw [← sum_filter, ← card_eq_sum_ones]
    have hbij : #{A' ∈ A.powersetCard k | a ∈ A'} = #((A.erase a).powersetCard (k - 1)) := by
      refine card_bij (fun A' _ ↦ A'.erase a) ?_ ?_ ?_
      · intro A' hA'; rcases mem_filter.mp hA' with ⟨hA'k, haA'⟩
        rcases mem_powersetCard.mp hA'k with ⟨hA'sub, hcard⟩
        exact mem_powersetCard.mpr
          ⟨erase_subset_erase a hA'sub, by rw [card_erase_of_mem haA', hcard]⟩
      · intro A₁ hA₁ A₂ hA₂ hEq
        rw [← insert_erase (mem_filter.mp hA₁).2, ← insert_erase (mem_filter.mp hA₂).2, hEq]
      · intro W hW; rcases mem_powersetCard.mp hW with ⟨hWsub, hWcard⟩
        have haW : a ∉ W := fun h ↦ (mem_erase.mp (hWsub h)).1 rfl
        exact ⟨insert a W, mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨insert_subset_iff.mpr ⟨ha, hWsub.trans (erase_subset a A)⟩,
            by rw [card_insert_of_notMem haW, hWcard]; omega⟩,
          mem_insert_self a W⟩, erase_insert haW⟩
    rw [hbij, card_powersetCard, card_erase_of_mem ha]
  rw [sum_congr rfl hcount, sum_const, smul_eq_mul, mul_comm, hcardA]

/-- The bipartite vertex-link edge count $e_{H, x}(A, B)$ in a `3`-uniform hypergraph `H`. -/
def linkBipartiteEdges {V : Type*} [DecidableEq V] (H : TauCeti.UniformHypergraph 3 V)
    (A B : Finset V) (x : V) : ℕ := #(linkEdgesBetween H.edges A B x)

/-- Definitional unfolding of `linkBipartiteEdges`. -/
lemma linkBipartiteEdges_def {V : Type*} [DecidableEq V] (H : TauCeti.UniformHypergraph 3 V)
    (A B : Finset V) (x : V) : linkBipartiteEdges H A B x = #(linkEdgesBetween H.edges A B x) := rfl

/-- Symmetry of `linkBipartiteEdges H A B x` in `(A, B)`. -/
lemma linkBipartiteEdges_comm {V : Type*} [DecidableEq V] (H : TauCeti.UniformHypergraph 3 V)
    (A B : Finset V) (x : V) : linkBipartiteEdges H A B x = linkBipartiteEdges H B A x := by
  rw [linkBipartiteEdges_def, linkBipartiteEdges_def, linkEdgesBetween_comm]

/-- Upper bound `linkBipartiteEdges H A B x ≤ #A * #B`. -/
lemma linkBipartiteEdges_le_mul {V : Type*} [DecidableEq V] (H : TauCeti.UniformHypergraph 3 V)
    (A B : Finset V) (x : V) : linkBipartiteEdges H A B x ≤ #A * #B :=
  card_linkEdgesBetween_le_mul H.edges A B x

/-- Product-filter formula for `linkBipartiteEdges H A B x` when `Disjoint A B` and `x ∉ A ∪ B`. -/
lemma linkBipartiteEdges_eq_card_filter_product {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) {A B : Finset V} {x : V}
    (hAB : Disjoint A B) (hx : x ∉ A ∪ B) :
    linkBipartiteEdges H A B x =
      #((A ×ˢ B).filter (fun p ↦ ({x, p.1, p.2} : Finset V) ∈ H.edges)) :=
  card_linkEdgesBetween_eq_card_filter_product H.edges hAB hx

/-- Bridge from positive bipartite link counts (`1 ≤ n`) to complement `(2n + 1)`-star-freeness. -/
theorem not_embeds_star3Graph_two_mul_add_one_edgeCompl {V : Type*} [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {n : ℕ} (hn : 1 ≤ n)
    (hpos : ∀ A B : Finset V, ∀ x : V,
      #A = n → #B = n → Disjoint A B → x ∉ A ∪ B → 0 < linkBipartiteEdges H A B x) :
    ¬ (star3Graph (2 * n + 1)).Embeds H.edgeCompl := by
  intro hemb
  obtain ⟨S, hScard, x, hxS, hstar⟩ := (star3Graph_embeds_iff_of_pos (by omega)).mp hemb
  let T := S.erase x
  have hTcard : #T = 2 * n := by rw [card_erase_of_mem hxS, hScard]; omega
  obtain ⟨A, hAT, hAcard⟩ := exists_subset_card_eq (s := T) (n := n) (by omega)
  let B := T \ A
  have hBcard : #B = n := by rw [card_sdiff_of_subset hAT, hTcard, hAcard]; omega
  have hxAB : x ∉ A ∪ B := by rw [union_sdiff_of_subset hAT]; exact notMem_erase x S
  obtain ⟨e, he⟩ := card_pos.mp (hpos A B x hAcard hBcard disjoint_sdiff_self_right hxAB)
  rcases mem_linkEdgesBetween_iff.mp he with ⟨heH, he3, a, ha, b, hb, rfl⟩
  rcases card_tripleEdge_eq_three_iff.mp he3 with ⟨hxa, hxb, hab⟩
  have hmem_compl := hstar a (erase_subset x S (hAT ha)) b (erase_subset x S (sdiff_subset hb))
    hxa hxb hab
  exact (TauCeti.UniformHypergraph.mem_edgeCompl_edges_iff.mp hmem_compl).2 heH

/-- Monotonicity extension of `not_embeds_star3Graph_two_mul_add_one_edgeCompl` to `m ≥ 2n + 1`. -/
theorem not_embeds_star3Graph_edgeCompl_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {n m : ℕ} (hn : 1 ≤ n) (hm : 2 * n + 1 ≤ m)
    (hpos : ∀ A B : Finset V, ∀ x : V,
      #A = n → #B = n → Disjoint A B → x ∉ A ∪ B → 0 < linkBipartiteEdges H A B x) :
    ¬ (star3Graph m).Embeds H.edgeCompl :=
  fun hemb ↦ not_embeds_star3Graph_two_mul_add_one_edgeCompl hn hpos
    (embeds_star3Graph_of_le hm hemb)

/-- The link graph of a vertex `v` in a `3`-uniform hypergraph `H` on `{u : V // u ≠ v}`. -/
def vertexLinkGraph {V : Type*} [DecidableEq V] (H : TauCeti.UniformHypergraph 3 V) (v : V) :
    SimpleGraph {u : V // u ≠ v} where
  Adj u w := u.1 ≠ w.1 ∧ ({v, u.1, w.1} : Finset V) ∈ H.edges
  symm := by refine ⟨fun u w h ↦ ⟨h.1.symm, ?_⟩⟩; convert h.2 using 1; exact tripleEdge_comm23 _ _ _
  loopless := by exact ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `vertexLinkGraph H v`. -/
instance instDecidableRelVertexLinkGraphAdj {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) (v : V) :
    DecidableRel (vertexLinkGraph H v).Adj := fun u w ↦ by
  change Decidable (u.1 ≠ w.1 ∧ ({v, u.1, w.1} : Finset V) ∈ H.edges); exact instDecidableAnd

/-- Adjacency characterization for `vertexLinkGraph H v`. -/
@[simp, grind =] lemma vertexLinkGraph_adj {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {v : V} {u w : {u : V // u ≠ v}} :
    (vertexLinkGraph H v).Adj u w ↔ u.1 ≠ w.1 ∧ ({v, u.1, w.1} : Finset V) ∈ H.edges := Iff.rfl

/-- `H` is $K_4^-$-free iff `vertexLinkGraph H v` is triangle-free (`CliqueFree 3`) for all `v`. -/
theorem isK4MinusFree_iff_forall_cliqueFree_vertexLinkGraph {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} :
    IsK4MinusFree H ↔ ∀ v : V, (vertexLinkGraph H v).CliqueFree 3 := by
  rw [isK4MinusFree_iff_no_triple]
  constructor
  · intro hno v t ht
    rcases (vertexLinkGraph H v).is3Clique_iff.mp ht with ⟨u₁, u₂, u₃, ha12, ha13, ha23, rfl⟩
    rcases vertexLinkGraph_adj.mp ha12 with ⟨hne12, he12⟩
    rcases vertexLinkGraph_adj.mp ha13 with ⟨hne13, he13⟩
    rcases vertexLinkGraph_adj.mp ha23 with ⟨hne23, he23⟩
    exact hno ⟨_, he12, _, he13, _, he23, isK4MinusTriple_iff_exists_vertices.mpr
      ⟨v, u₁.1, u₂.1, u₃.1, u₁.2.symm, u₂.2.symm, u₃.2.symm,
        hne12, hne13, hne23, rfl, rfl, rfl⟩⟩
  · intro hcf ⟨e₁, he₁, e₂, he₂, e₃, he₃, htr⟩
    obtain ⟨v, a, b, c, hva, hvb, hvc, hab, hac, hbc, rfl, rfl, rfl⟩ :=
      isK4MinusTriple_iff_exists_vertices.mp htr
    exact hcf v {⟨a, hva.symm⟩, ⟨b, hvb.symm⟩, ⟨c, hvc.symm⟩}
      ((vertexLinkGraph H v).is3Clique_triple_iff.mpr
        ⟨vertexLinkGraph_adj.mpr ⟨hab, he₁⟩,
         vertexLinkGraph_adj.mpr ⟨hac, he₂⟩,
         vertexLinkGraph_adj.mpr ⟨hbc, he₃⟩⟩)

/-- Every `k`-independent set in `vertexLinkGraph H v` embeds `star3Graph (k + 1)` in
`H.edgeCompl`. -/
theorem IsNIndepSet.embeds_star3Graph_edgeCompl {V : Type*} [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {v : V} {k : ℕ} {s : Finset {u : V // u ≠ v}}
    (hs : (vertexLinkGraph H v).IsNIndepSet k s) :
    (star3Graph (k + 1)).Embeds H.edgeCompl := by
  let sV : Finset V := s.map (Function.Embedding.subtype _)
  have hv_not : v ∉ sV := fun hv ↦ by rcases mem_map.mp hv with ⟨u, _, huv⟩; exact u.2 huv
  rw [star3Graph_embeds_iff_of_pos (Nat.succ_pos k)]
  refine ⟨insert v sV, by rw [card_insert_of_notMem hv_not, card_map, hs.card_eq],
    v, mem_insert_self v sV, fun y hy z hz hvy hvz hyz ↦ ?_⟩
  rcases mem_map.mp (mem_of_mem_insert_of_ne hy hvy.symm) with ⟨u₁, hu₁, rfl⟩
  rcases mem_map.mp (mem_of_mem_insert_of_ne hz hvz.symm) with ⟨u₂, hu₂, rfl⟩
  have hnot_adj : ¬ (vertexLinkGraph H v).Adj u₁ u₂ :=
    hs.isIndepSet hu₁ hu₂ (fun h ↦ hyz (congrArg Subtype.val h))
  exact TauCeti.UniformHypergraph.mem_edgeCompl_edges_iff.mpr
    ⟨card_tripleEdge_eq_three_iff.mpr ⟨hvy, hvz, hyz⟩,
      fun hmem ↦ hnot_adj (vertexLinkGraph_adj.mpr ⟨hyz, hmem⟩)⟩

/-- Equivalence between `star3Graph m` embedding into `H.edgeCompl` (`1 ≤ m`) and existence of a
vertex `v : V` whose link graph `vertexLinkGraph H v` has an independent set of size `m - 1`. -/
theorem embeds_star3Graph_edgeCompl_iff_exists_isNIndepSet_vertexLinkGraph
    {V : Type*} [Fintype V] [DecidableEq V] {H : TauCeti.UniformHypergraph 3 V}
    {m : ℕ} (hm : 1 ≤ m) :
    (star3Graph m).Embeds H.edgeCompl ↔
      ∃ (v : V) (s : Finset {u : V // u ≠ v}),
        (vertexLinkGraph H v).IsNIndepSet (m - 1) s := by
  constructor
  · intro hemb
    obtain ⟨S, hScard, v, hvS, hstar⟩ := (star3Graph_embeds_iff_of_pos hm).mp hemb
    let emb : {x // x ∈ S.erase v} ↪ {u : V // u ≠ v} :=
      ⟨fun x ↦ ⟨x.1, (mem_erase.mp x.2).1⟩, fun a b h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    refine ⟨v, (S.erase v).attach.map emb, fun u₁ hu₁ u₂ hu₂ _ hadj ↦ ?_,
      by rw [card_map, card_attach, card_erase_of_mem hvS, hScard]⟩
    rcases mem_map.mp (mem_coe.mp hu₁) with ⟨⟨x₁, hx₁⟩, _, rfl⟩
    rcases mem_map.mp (mem_coe.mp hu₂) with ⟨⟨x₂, hx₂⟩, _, rfl⟩
    rcases vertexLinkGraph_adj.mp hadj with ⟨hx_ne, hmemH⟩
    have hcompl := hstar x₁ (erase_subset v S hx₁) x₂ (erase_subset v S hx₂)
      (mem_erase.mp hx₁).1.symm (mem_erase.mp hx₂).1.symm hx_ne
    exact (TauCeti.UniformHypergraph.mem_edgeCompl_edges_iff.mp hcompl).2 hmemH
  · rintro ⟨v, s, hs⟩
    have h := IsNIndepSet.embeds_star3Graph_edgeCompl hs
    rwa [Nat.sub_add_cancel hm] at h

end LinksAndNeighborhoods

/-! ### 3. Intersecting Sets Lemma -/

section IntersectingSets

/-- Bonferroni inclusion-exclusion lower bound on the cardinality of a finite union:
`∑ i ∈ F, (#(U_fam i) - ∑ j ∈ F.erase i, #(U_fam i ∩ U_fam j)) ≤ #(F.biUnion U_fam)`. -/
theorem sum_card_sub_inter_le_card_biUnion {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (F : Finset ι) (U_fam : ι → Finset α) :
    (∑ i ∈ F, ((#(U_fam i) : ℝ) - ∑ j ∈ F.erase i, (#(U_fam i ∩ U_fam j) : ℝ))) ≤
      (#(F.biUnion U_fam) : ℝ) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha, erase_insert ha]
    have hcard_union : (#(U_fam a ∪ s.biUnion U_fam) : ℝ) =
        (#(U_fam a) : ℝ) + (#(s.biUnion U_fam) : ℝ) - (#(U_fam a ∩ s.biUnion U_fam) : ℝ) := by
      have hR : ((#(U_fam a ∪ s.biUnion U_fam) + #(U_fam a ∩ s.biUnion U_fam) : ℕ) : ℝ) =
          ((#(U_fam a) + #(s.biUnion U_fam) : ℕ) : ℝ) :=
        congrArg Nat.cast (card_union_add_card_inter (U_fam a) (s.biUnion U_fam))
      push_cast at hR; linarith
    have hinter_le : (#(U_fam a ∩ s.biUnion U_fam) : ℝ) ≤
        ∑ j ∈ s, (#(U_fam a ∩ U_fam j) : ℝ) := by
      rw [inter_biUnion]; exact_mod_cast card_biUnion_le
    have hsum_s : (∑ i ∈ s, ((#(U_fam i) : ℝ) -
          ∑ j ∈ (insert a s).erase i, (#(U_fam i ∩ U_fam j) : ℝ))) ≤
        ∑ i ∈ s, ((#(U_fam i) : ℝ) - ∑ j ∈ s.erase i, (#(U_fam i ∩ U_fam j) : ℝ)) := by
      refine sum_le_sum fun i hi ↦ ?_
      rw [erase_insert_of_ne (fun h : a = i ↦ ha (h.symm ▸ hi)),
        sum_insert (fun h ↦ ha (erase_subset i s h))]
      linarith [Nat.cast_nonneg (α := ℝ) #(U_fam i ∩ U_fam a)]
    linarith

/-- Quadratic-form version of the intersecting sets lemma (`4 * #U * y ≤ z ^ 2`). -/
theorem intersecting_sets_card_and_sum_le_of_sq {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (U : Finset α) (U_fam : ι → Finset α) {z y : ℝ}
    (hsub : ∀ i ∈ I, U_fam i ⊆ U) (hz : 0 < z) (hzy : 4 * (#U : ℝ) * y ≤ z ^ 2)
    (hcard : ∀ i ∈ I, z ≤ (#(U_fam i) : ℝ))
    (hinter : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (#(U_fam i ∩ U_fam j) : ℝ) ≤ y) :
    (#I : ℝ) ≤ 2 * (#U : ℝ) / z ∧ (∑ i ∈ I, (#(U_fam i) : ℝ)) ≤ 2 * (#U : ℝ) := by
  classical
  by_cases hI1 : #I ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hI1 with h0 | h1
    · rw [card_eq_zero.mp h0]; simp only [card_empty, CharP.cast_eq_zero, sum_empty]
      exact ⟨by positivity, by positivity⟩
    · obtain ⟨i₀, rfl⟩ := card_eq_one.mp h1
      have hi₀_le : (#(U_fam i₀) : ℝ) ≤ (#U : ℝ) :=
        Nat.cast_le.mpr (card_le_card (hsub i₀ (mem_singleton_self i₀)))
      have hzU : z ≤ (#U : ℝ) := (hcard i₀ (mem_singleton_self i₀)).trans hi₀_le
      simp only [card_singleton, Nat.cast_one, sum_singleton]
      exact ⟨(le_div_iff₀ hz).mpr (by linarith), by linarith⟩
  · push Not at hI1
    obtain ⟨i₁, hi₁, i₂, hi₂, hi_ne⟩ := one_lt_card.mp hI1
    have hy_nonneg : 0 ≤ y :=
      (Nat.cast_nonneg #(U_fam i₁ ∩ U_fam i₂)).trans (hinter i₁ hi₁ i₂ hi₂ hi_ne)
    have h2Uy : (2 * (#U : ℝ) / z) * y ≤ z / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hz two_pos]; nlinarith
    have hhalf_le : ∀ F ⊆ I, (∀ i ∈ F, (#(F.erase i) : ℝ) ≤ 2 * (#U : ℝ) / z) →
        (∑ i ∈ F, (#(U_fam i) : ℝ)) * (1 / 2) ≤ (#U : ℝ) := fun F hFI hFerase ↦ by
      have hFu : (#(F.biUnion U_fam) : ℝ) ≤ (#U : ℝ) :=
        Nat.cast_le.mpr (card_le_card (biUnion_subset.mpr fun i hi ↦ hsub i (hFI hi)))
      have hterm : ∀ i ∈ F, (#(U_fam i) : ℝ) * (1 / 2) ≤
          (#(U_fam i) : ℝ) - ∑ j ∈ F.erase i, (#(U_fam i ∩ U_fam j) : ℝ) := fun i hiF ↦ by
        have hse : (∑ j ∈ F.erase i, (#(U_fam i ∩ U_fam j) : ℝ)) ≤ z / 2 :=
          (sum_le_sum fun j hj ↦ hinter i (hFI hiF) j (hFI (erase_subset i F hj))
            (mem_erase.mp hj).1.symm).trans
            ((by rw [sum_const, nsmul_eq_mul] : (∑ _j ∈ F.erase i, y) = _).trans_le
              ((mul_le_mul_of_nonneg_right (hFerase i hiF) hy_nonneg).trans h2Uy))
        linarith [hcard i (hFI hiF)]
      rw [sum_mul]
      exact (sum_le_sum hterm).trans ((sum_card_sub_inter_le_card_biUnion F U_fam).trans hFu)
    have hI_bound : (#I : ℝ) ≤ 2 * (#U : ℝ) / z := by
      by_contra! hgt
      have h0_rhs : 0 ≤ 2 * (#U : ℝ) / z := by positivity
      let k : ℕ := ⌊2 * (#U : ℝ) / z⌋₊
      obtain ⟨J, hJI, hJcard⟩ := exists_subset_card_eq (s := I) (n := k + 1)
        ((Nat.floor_lt h0_rhs).mpr hgt)
      have hJ_ub := hhalf_le J hJI fun i hiJ ↦ by
        rw [card_erase_of_mem hiJ, hJcard]; simpa using Nat.floor_le h0_rhs
      have hJ_lb : ((k + 1 : ℕ) : ℝ) * (z / 2) ≤ (∑ i ∈ J, (#(U_fam i) : ℝ)) * (1 / 2) := by
        rw [sum_mul]
        refine (by rw [sum_const, hJcard, nsmul_eq_mul] : _ = ∑ _i ∈ J, (z / 2)).trans_le
          (sum_le_sum fun i hiJ ↦ ?_)
        linarith [hcard i (hJI hiJ)]
      have hlt_succ : 2 * (#U : ℝ) / z < ((k + 1 : ℕ) : ℝ) := by
        simpa [k] using Nat.lt_floor_add_one (2 * (#U : ℝ) / z)
      have hmul := mul_lt_mul_of_pos_right hlt_succ (half_pos hz)
      have heq : (2 * (#U : ℝ) / z) * (z / 2) = (#U : ℝ) := by field_simp
      linarith
    refine ⟨hI_bound, ?_⟩
    have := hhalf_le I Subset.rfl fun i _ ↦ (Nat.cast_le.mpr card_erase_le).trans hI_bound
    linarith

/-- Intersecting sets cardinality and volume lemma: if `(U_fam i)_{i ∈ I}` is a family of subsets
of `U` satisfying `0 < z`, `Real.sqrt (4 * #U * y) ≤ z`, `z ≤ #(U_fam i)` for all `i ∈ I`, and
`#(U_fam i ∩ U_fam j) ≤ y` for distinct `i, j ∈ I`, then `#I ≤ 2 * #U / z` and
`∑ i ∈ I, #(U_fam i) ≤ 2 * #U`. -/
theorem intersecting_sets_card_and_sum_le {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (U : Finset α) (U_fam : ι → Finset α) {z y : ℝ}
    (hsub : ∀ i ∈ I, U_fam i ⊆ U) (hz : 0 < z) (hzy : Real.sqrt (4 * (#U : ℝ) * y) ≤ z)
    (hcard : ∀ i ∈ I, z ≤ (#(U_fam i) : ℝ))
    (hinter : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (#(U_fam i ∩ U_fam j) : ℝ) ≤ y) :
    (#I : ℝ) ≤ 2 * (#U : ℝ) / z ∧ (∑ i ∈ I, (#(U_fam i) : ℝ)) ≤ 2 * (#U : ℝ) := by
  by_cases hy : 0 ≤ y
  · exact intersecting_sets_card_and_sum_le_of_sq I U U_fam hsub hz
      ((Real.sqrt_le_left hz.le).mp hzy) hcard hinter
  · push Not at hy
    exact intersecting_sets_card_and_sum_le_of_sq I U U_fam hsub hz
      ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hy.le).trans (sq_nonneg z)) hcard hinter

end IntersectingSets

/-! ### 4. Shearer / Ajtai–Komlós–Szemerédi Triangle-Free Independence and Upper Ramsey Bound -/

section ShearerUpperBound

/-- Convex auxiliary function `(log (d + e^3) - 1) / ((e^3 + 3) * (d + e^3))` used in the
deterministic Shearer-type induction on triangle-free graphs. -/
noncomputable def shearerPhi (d : ℝ) : ℝ :=
  (Real.log (d + Real.exp 3) - 1) / ((Real.exp 3 + 3) * (d + Real.exp 3))

/-- Definitional unfolding of `shearerPhi`. -/
lemma shearerPhi_def (d : ℝ) :
    shearerPhi d = (Real.log (d + Real.exp 3) - 1) / ((Real.exp 3 + 3) * (d + Real.exp 3)) := rfl

private noncomputable abbrev shearerPhiDeriv (d : ℝ) : ℝ :=
  (2 - Real.log (d + Real.exp 3)) / ((Real.exp 3 + 3) * (d + Real.exp 3) ^ 2)

private noncomputable abbrev shearerPhiDeriv2 (d : ℝ) : ℝ :=
  (2 * Real.log (d + Real.exp 3) - 5) / ((Real.exp 3 + 3) * (d + Real.exp 3) ^ 3)

private lemma three_le_log_add_exp_three {d : ℝ} (hd : 0 ≤ d) :
    3 ≤ Real.log (d + Real.exp 3) :=
  (Real.log_exp 3).symm.trans_le (Real.log_le_log (Real.exp_pos 3) (by linarith))

/-- Positivity of `shearerPhi` on `[0, ∞)`. -/
theorem shearerPhi_pos {d : ℝ} (hd : 0 ≤ d) : 0 < shearerPhi d := by
  rw [shearerPhi_def]; have := three_le_log_add_exp_three hd; have := Real.exp_pos 3
  exact div_pos (by linarith) (by positivity)

private lemma hasDerivAt_shearerPhi {d : ℝ} (hd : -Real.exp 3 < d) :
    HasDerivAt shearerPhi (shearerPhiDeriv d) d := by
  unfold shearerPhi
  have hu : 0 < d + Real.exp 3 := by linarith
  have hK : 0 < Real.exp 3 + 3 := by positivity
  have h1 : HasDerivAt (fun x ↦ x + Real.exp 3) 1 d := (hasDerivAt_id d).add_const (Real.exp 3)
  convert ((h1.log hu.ne').sub_const 1).div (h1.const_mul (Real.exp 3 + 3)) (by positivity) using 1
  field_simp [hu.ne', hK.ne']; ring

private lemma hasDerivAt_shearerPhiDeriv {d : ℝ} (hd : -Real.exp 3 < d) :
    HasDerivAt shearerPhiDeriv (shearerPhiDeriv2 d) d := by
  have hu : 0 < d + Real.exp 3 := by linarith
  have hK : 0 < Real.exp 3 + 3 := by positivity
  have h1 : HasDerivAt (fun x ↦ x + Real.exp 3) 1 d := (hasDerivAt_id d).add_const (Real.exp 3)
  have hden : HasDerivAt (fun x ↦ (Real.exp 3 + 3) * (x + Real.exp 3) ^ 2)
      ((Real.exp 3 + 3) * (2 * (d + Real.exp 3) ^ 1 * 1)) d :=
    (h1.pow 2).const_mul (Real.exp 3 + 3)
  convert ((h1.log hu.ne').const_sub 2).div hden (by positivity) using 1
  field_simp [hu.ne', hK.ne']; ring

private lemma shearerPhiDeriv_neg {d : ℝ} (hd : 0 ≤ d) : shearerPhiDeriv d < 0 := by
  have := three_le_log_add_exp_three hd; have := Real.exp_pos 3
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

private lemma shearerPhiDeriv2_pos {d : ℝ} (hd : 0 ≤ d) : 0 < shearerPhiDeriv2 d := by
  have := three_le_log_add_exp_three hd; have := Real.exp_pos 3
  exact div_pos (by linarith) (by positivity)

private lemma mvt_shearerPhi {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, shearerPhi b - shearerPhi a = shearerPhiDeriv c * (b - a) := by
  have hexp : 0 < Real.exp 3 := Real.exp_pos 3
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope shearerPhi shearerPhiDeriv hab
    (fun x hx ↦ (hasDerivAt_shearerPhi (by have := hx.1; linarith)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hasDerivAt_shearerPhi (by have := hx.1; linarith))
  exact ⟨c, hc, ((eq_div_iff (sub_pos.mpr hab).ne').mp hc_eq).symm⟩

private lemma monotoneOn_shearerPhiDeriv : MonotoneOn shearerPhiDeriv (Set.Ici 0) := by
  intro a ha b _ hab; have ha0 : 0 ≤ a := ha
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hexp : 0 < Real.exp 3 := Real.exp_pos 3
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope shearerPhiDeriv shearerPhiDeriv2 hlt
      (fun x hx ↦
        (hasDerivAt_shearerPhiDeriv (by have := hx.1; linarith)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hasDerivAt_shearerPhiDeriv (by have := hx.1; linarith))
    have hc_pos : 0 < shearerPhiDeriv2 c := shearerPhiDeriv2_pos (ha0.trans hc.1.le)
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hc_eq; nlinarith [sub_pos.mpr hlt]

/-- `shearerPhi` is antitone on `[0, ∞)`. -/
theorem antitoneOn_shearerPhi : AntitoneOn shearerPhi (Set.Ici 0) := by
  intro a ha b _ hab; have ha0 : 0 ≤ a := ha
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, hc_eq⟩ := mvt_shearerPhi ha0 hlt
    nlinarith [shearerPhiDeriv_neg (ha0.trans hc.1.le), sub_pos.mpr hlt]

private lemma shearerPhi_supporting_line {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) :
    shearerPhi d + shearerPhiDeriv d * (t - d) ≤ shearerPhi t := by
  rcases lt_trichotomy d t with hlt | rfl | hgt
  · obtain ⟨c, hc, hc_eq⟩ := mvt_shearerPhi hd hlt
    nlinarith [monotoneOn_shearerPhiDeriv hd (hd.trans hc.1.le) hc.1.le, sub_pos.mpr hlt]
  · simp
  · obtain ⟨c, hc, hc_eq⟩ := mvt_shearerPhi ht hgt
    nlinarith [monotoneOn_shearerPhiDeriv (ht.trans hc.1.le) hd hc.2.le, sub_pos.mpr hgt]

private lemma shearerPhi_diff_ineq {d : ℝ} (hd : 0 ≤ d) :
    (1 + d) * shearerPhi d + (d ^ 2 - d) * shearerPhiDeriv d ≤ 1 := by
  rw [shearerPhi_def]
  set K := Real.exp 3
  have hK : 0 < K := Real.exp_pos 3
  have hu : 0 < d + K := by linarith
  have hlog_ge : 0 ≤ Real.log (d + K) := by linarith [three_le_log_add_exp_three hd]
  have hlog_le : Real.log (d + K) ≤ d + K := by linarith [Real.log_le_sub_one_of_pos hu]
  have hcomb : (1 + d) * ((Real.log (d + K) - 1) / ((K + 3) * (d + K))) +
      (d ^ 2 - d) * ((2 - Real.log (d + K)) / ((K + 3) * (d + K) ^ 2)) =
      (((K + 2) * d + K) * Real.log (d + K) + d ^ 2 - (K + 3) * d - K) /
        ((K + 3) * (d + K) ^ 2) := by field_simp [hu.ne', (by positivity : K + 3 ≠ 0)]; ring
  rw [hcomb, div_le_one (by positivity)]
  have h1 : ((K + 2) * d + K) * Real.log (d + K) ≤ (K + 2) * (d + K) ^ 2 :=
    (mul_le_mul_of_nonneg_right (by nlinarith : (K + 2) * d + K ≤ (K + 2) * (d + K)) hlog_ge).trans
      ((mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq (by ring))
  nlinarith

/-- Deterministic Shearer subset induction for triangle-free graphs: for every triangle-free
graph `G` and finite vertex subset `S : Finset W` with average induced degree `d_S`, `S` contains
an independent set `I ⊆ S` of `G` of size at least `#S * shearerPhi d_S`. -/
theorem exists_isIndepSet_subset_card_ge_shearerPhi {W : Type*}
    (G : SimpleGraph W) [DecidableRel G.Adj] (hG : G.CliqueFree 3) (S : Finset W) :
    ∃ I : Finset W, I ⊆ S ∧ G.IsIndepSet (I : Set W) ∧
      (#S : ℝ) * shearerPhi
        ((#((S ×ˢ S).filter (fun p ↦ G.Adj p.1 p.2)) : ℝ) / (#S : ℝ)) ≤ (#I : ℝ) := by
  classical
  suffices hmain : ∀ M : ℕ, ∀ T : Finset W, #T = M →
      ∃ I : Finset W, I ⊆ T ∧ G.IsIndepSet (I : Set W) ∧
        (#T : ℝ) * shearerPhi
          ((#((T ×ˢ T).filter (fun p ↦ G.Adj p.1 p.2)) : ℝ) / (#T : ℝ)) ≤ (#I : ℝ) from
    hmain #S S rfl
  intro M; induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro T hTM
    by_cases hT_empty : T = ∅
    · subst hT_empty; exact ⟨∅, Subset.rfl, by simp [SimpleGraph.IsIndepSet], by simp⟩
    · have hT_nonempty : T.Nonempty := nonempty_iff_ne_empty.mpr hT_empty
      have hM_pos : 0 < (#T : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hT_nonempty)
      let adjPairs : Finset W → Finset (W × W) := fun U ↦ (U ×ˢ U).filter (fun p ↦ G.Adj p.1 p.2)
      let N_T : W → Finset W := fun v ↦ T.filter (G.Adj v)
      let W_T : W → Finset W := fun v ↦ T.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)
      have hpart : ∀ v ∈ T, 1 + #(N_T v) + #(W_T v) = #T := fun v hv ↦ by
        have hdisj1 : Disjoint ({v} : Finset W) (N_T v) :=
          disjoint_singleton_left.mpr fun h ↦ G.loopless.irrefl v (mem_filter.mp h).2
        have hdisj2 : Disjoint ({v} ∪ N_T v) (W_T v) := disjoint_left.mpr fun u hu hw ↦ by
          rcases mem_filter.mp hw with ⟨_, huv, hnadj⟩
          rcases mem_union.mp hu with hv_eq | hN
          exacts [huv (mem_singleton.mp hv_eq), hnadj (mem_filter.mp hN).2]
        have hunion : ({v} ∪ N_T v) ∪ W_T v = T := by
          ext u; simp only [N_T, W_T, mem_union, mem_singleton, mem_filter]
          refine ⟨fun h ↦ by rcases h with (rfl | ⟨huT, _⟩) | ⟨huT, _⟩; exacts [hv, huT, huT],
            fun huT ↦ if huv : u = v then Or.inl (Or.inl huv) else
              if hadj : G.Adj v u then Or.inl (Or.inr ⟨huT, hadj⟩) else Or.inr ⟨huT, huv, hadj⟩⟩
        have hc := congrArg Finset.card hunion
        rwa [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1, card_singleton] at hc
      have hstep : ∀ v : {x // x ∈ T}, ∃ J : Finset W, J ⊆ T ∧ G.IsIndepSet (J : Set W) ∧
          1 + (#(W_T v.1) : ℝ) * shearerPhi
            ((#(adjPairs (W_T v.1)) : ℝ) / (#(W_T v.1) : ℝ)) ≤ (#J : ℝ) := fun ⟨v, hv⟩ ↦ by
        obtain ⟨I_v, hIv_sub, hIv_ind, hIv_ge⟩ :=
          ih #(W_T v) (by have := hpart v hv; omega) (W_T v) rfl
        have hv_not : v ∉ I_v := fun hmem ↦ (mem_filter.mp (hIv_sub hmem)).2.1 rfl
        refine ⟨insert v I_v, insert_subset_iff.mpr ⟨hv, hIv_sub.trans (filter_subset _ T)⟩,
          fun x hx y hy hxy ↦ ?_, by rw [card_insert_of_notMem hv_not]; push_cast; linarith⟩
        simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx hy
        rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
        exacts [absurd rfl hxy, (mem_filter.mp (hIv_sub hyI)).2.2,
          fun hadj ↦ (mem_filter.mp (hIv_sub hxI)).2.2 (G.adj_symm hadj), hIv_ind hxI hyI hxy]
      choose J hJ_sub hJ_ind hJ_ge using hstep
      obtain ⟨v_max, _, hv_max⟩ := exists_max_image T.attach (fun v ↦ #(J v))
        (attach_nonempty_iff.mpr hT_nonempty)
      let α : ℝ := (#(J v_max) : ℝ)
      let d : ℝ := (#(adjPairs T) : ℝ) / (#T : ℝ)
      have hd_nonneg : 0 ≤ d := by positivity
      let term : W → ℝ := fun v ↦ 1 + (#(W_T v) : ℝ) * (shearerPhi d - d * shearerPhiDeriv d) +
        shearerPhiDeriv d * (#(adjPairs (W_T v)) : ℝ)
      have hper_v : ∀ v ∈ T, term v ≤ α := fun v hv ↦ by
        have hJ_le : (#(J ⟨v, hv⟩) : ℝ) ≤ α := Nat.cast_le.mpr (hv_max ⟨v, hv⟩ (mem_attach T _))
        have hJv := hJ_ge ⟨v, hv⟩
        by_cases hW0 : #(W_T v) = 0
        · have hadj0 : #(adjPairs (W_T v)) = 0 := by simp [adjPairs, card_eq_zero.mp hW0]
          have h0 : 0 ≤ (#(W_T v) : ℝ) *
              shearerPhi ((#(adjPairs (W_T v)) : ℝ) / (#(W_T v) : ℝ)) := by rw [hW0]; simp
          dsimp only [term]; rw [hW0, hadj0]
          simp only [CharP.cast_eq_zero, zero_mul, mul_zero, add_zero]; linarith
        · have hW_pos : 0 < (#(W_T v) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hW0)
          let t_v : ℝ := (#(adjPairs (W_T v)) : ℝ) / (#(W_T v) : ℝ)
          have hmul := mul_le_mul_of_nonneg_left
            (shearerPhi_supporting_line hd_nonneg (by positivity : 0 ≤ t_v)) hW_pos.le
          have hlin : (#(W_T v) : ℝ) * (shearerPhi d + shearerPhiDeriv d * (t_v - d)) =
              term v - 1 := by dsimp only [t_v, term]; field_simp [hW_pos.ne']; ring
          linarith
      have hsum_deg : (∑ u ∈ T, (#(N_T u) : ℝ)) = (#T : ℝ) * d := by
        have hnat : #(adjPairs T) = ∑ u ∈ T, #(N_T u) := by
          simp only [adjPairs, N_T, card_eq_sum_ones, sum_filter, sum_product]
        have hR : ((#(adjPairs T) : ℕ) : ℝ) = ∑ u ∈ T, (#(N_T u) : ℝ) := by exact_mod_cast hnat
        dsimp only [d]; rw [← hR]; field_simp [hM_pos.ne']
      have hsum_W : (∑ v ∈ T, (#(W_T v) : ℝ)) = (#T : ℝ) * ((#T : ℝ) - 1 - d) := by
        have hv_eq : ∀ v ∈ T, (#(W_T v) : ℝ) = (#T : ℝ) - 1 - (#(N_T v) : ℝ) := fun v hv ↦ by
          have hR : ((1 + #(N_T v) + #(W_T v) : ℕ) : ℝ) = (#T : ℝ) :=
            congrArg Nat.cast (hpart v hv)
          push_cast at hR; linarith
        rw [sum_congr rfl hv_eq, sum_sub_distrib, sum_const, nsmul_eq_mul, hsum_deg]; ring
      have hsum_E : (∑ v ∈ T, (#(adjPairs (W_T v)) : ℝ)) =
          (#T : ℝ) ^ 2 * d - 2 * ∑ u ∈ T, (#(N_T u) : ℝ) ^ 2 := by
        have hW_adj : ∀ v ∈ T, #(adjPairs (W_T v)) =
            ∑ p ∈ adjPairs T, if p.1 ∈ W_T v ∧ p.2 ∈ W_T v then 1 else 0 := fun _ _ ↦ by
          rw [← sum_filter, ← card_eq_sum_ones]; congr 1; ext ⟨x, y⟩
          simp only [adjPairs, W_T, mem_filter, mem_product]; tauto
        have hswap_nat : (∑ v ∈ T, #(adjPairs (W_T v))) =
            ∑ p ∈ adjPairs T, #{v ∈ T | p.1 ∈ W_T v ∧ p.2 ∈ W_T v} := by
          rw [sum_congr rfl hW_adj, sum_comm]
          exact sum_congr rfl fun _ _ ↦ by rw [← sum_filter, ← card_eq_sum_ones]
        have hp_count : ∀ p ∈ adjPairs T, (#{v ∈ T | p.1 ∈ W_T v ∧ p.2 ∈ W_T v} : ℝ) =
            (#T : ℝ) - (#(N_T p.1) : ℝ) - (#(N_T p.2) : ℝ) := by
          rintro ⟨x, y⟩ hp
          rcases mem_filter.mp hp with ⟨hxy_T, hadj_xy⟩
          rcases mem_product.mp hxy_T with ⟨hxT, hyT⟩
          have hset_eq : {v ∈ T | x ∈ W_T v ∧ y ∈ W_T v} = T \ (N_T x ∪ N_T y) := by
            ext v; simp only [W_T, N_T, mem_filter, mem_sdiff, mem_union]
            refine ⟨fun ⟨hvT, ⟨_, _, hnvx⟩, ⟨_, _, hnvy⟩⟩ ↦ ⟨hvT, fun h ↦ h.elim
              (fun hx ↦ hnvx (G.adj_symm hx.2)) (fun hy ↦ hnvy (G.adj_symm hy.2))⟩, ?_⟩
            rintro ⟨hvT, hnot⟩; push Not at hnot; rcases hnot with ⟨hnx, hny⟩
            exact ⟨hvT, ⟨hxT, by rintro rfl; exact hny hvT (G.adj_symm hadj_xy),
              fun h ↦ hnx hvT (G.adj_symm h)⟩, ⟨hyT, by rintro rfl; exact hnx hvT hadj_xy,
              fun h ↦ hny hvT (G.adj_symm h)⟩⟩
          have hdisj_xy : Disjoint (N_T x) (N_T y) := disjoint_left.mpr fun z hzx hzy ↦
            hG {x, y, z} (G.is3Clique_triple_iff.mpr
              ⟨hadj_xy, (mem_filter.mp hzx).2, (mem_filter.mp hzy).2⟩)
          have hsub_xy : N_T x ∪ N_T y ⊆ T := union_subset (filter_subset _ T) (filter_subset _ T)
          rw [hset_eq, card_sdiff_of_subset hsub_xy, card_union_of_disjoint hdisj_xy,
            Nat.cast_sub (card_union_of_disjoint hdisj_xy ▸ card_le_card hsub_xy)]
          push_cast; ring
        have hswap_R : (∑ v ∈ T, (#(adjPairs (W_T v)) : ℝ)) =
            ∑ p ∈ adjPairs T, ((#T : ℝ) - (#(N_T p.1) : ℝ) - (#(N_T p.2) : ℝ)) := by
          have h1 : (∑ v ∈ T, (#(adjPairs (W_T v)) : ℝ)) =
              ∑ p ∈ adjPairs T, (#{v ∈ T | p.1 ∈ W_T v ∧ p.2 ∈ W_T v} : ℝ) := by
            exact_mod_cast hswap_nat
          rw [h1, sum_congr rfl hp_count]
        have hsum_p1 : (∑ p ∈ adjPairs T, (#(N_T p.1) : ℝ)) = ∑ x ∈ T, (#(N_T x) : ℝ) ^ 2 := by
          simp only [adjPairs, sum_filter, sum_product]
          exact sum_congr rfl fun _ _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul, sq]
        have hsum_p2 : (∑ p ∈ adjPairs T, (#(N_T p.2) : ℝ)) = ∑ y ∈ T, (#(N_T y) : ℝ) ^ 2 := by
          simp only [adjPairs, sum_filter]; rw [sum_product_right]
          refine sum_congr rfl fun y _ ↦ ?_
          have hsymm : T.filter (fun x ↦ G.Adj x y) = N_T y := by ext; simp [N_T, G.adj_comm]
          dsimp only; rw [← sum_filter, hsymm, sum_const, nsmul_eq_mul, sq]
        have hcard_adj : (#(adjPairs T) : ℝ) = (#T : ℝ) * d := by
          dsimp only [d]; field_simp [hM_pos.ne']
        rw [hswap_R, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
          hcard_adj, hsum_p1, hsum_p2]; ring
      have hcs : (#T : ℝ) * d ^ 2 ≤ ∑ u ∈ T, (#(N_T u) : ℝ) ^ 2 := by
        have hsq_nonneg : 0 ≤ ∑ u ∈ T, ((#(N_T u) : ℝ) - d) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
        have hexp_sum : (∑ u ∈ T, ((#(N_T u) : ℝ) - d) ^ 2) =
            (∑ u ∈ T, (#(N_T u) : ℝ) ^ 2) - (#T : ℝ) * d ^ 2 := by
          have hlin_u : ∀ u ∈ T, ((#(N_T u) : ℝ) - d) ^ 2 =
              (#(N_T u) : ℝ) ^ 2 - (2 * d * (#(N_T u) : ℝ) - d ^ 2) := fun _ _ ↦ by ring
          rw [sum_congr rfl hlin_u, sum_sub_distrib, sum_sub_distrib,
            ← mul_sum, hsum_deg, sum_const, nsmul_eq_mul]; ring
        linarith
      have hderiv_E : shearerPhiDeriv d * ((#T : ℝ) ^ 2 * d - 2 * (#T : ℝ) * d ^ 2) ≤
          shearerPhiDeriv d * (∑ v ∈ T, (#(adjPairs (W_T v)) : ℝ)) :=
        mul_le_mul_of_nonpos_left (by linarith) (shearerPhiDeriv_neg hd_nonneg).le
      have hsum_all : (∑ v ∈ T, term v) ≤ (#T : ℝ) * α :=
        (sum_le_sum hper_v).trans_eq (by rw [sum_const, nsmul_eq_mul])
      have hlhs_eval : (∑ v ∈ T, term v) =
          (#T : ℝ) + ((#T : ℝ) * ((#T : ℝ) - 1 - d)) * (shearerPhi d - d * shearerPhiDeriv d) +
            shearerPhiDeriv d * (∑ v ∈ T, (#(adjPairs (W_T v)) : ℝ)) := by
        dsimp only [term]
        rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
          ← sum_mul, hsum_W, ← mul_sum]
      have hdiff := shearerPhi_diff_ineq hd_nonneg
      have hfactor : (#T : ℝ) +
          ((#T : ℝ) * ((#T : ℝ) - 1 - d)) * (shearerPhi d - d * shearerPhiDeriv d) +
          shearerPhiDeriv d * ((#T : ℝ) ^ 2 * d - 2 * (#T : ℝ) * d ^ 2) =
          (#T : ℝ) * ((#T : ℝ) * shearerPhi d +
            (1 - ((1 + d) * shearerPhi d + (d ^ 2 - d) * shearerPhiDeriv d))) := by ring
      have hrem := mul_nonneg hM_pos.le
        (by linarith : 0 ≤ 1 - ((1 + d) * shearerPhi d + (d ^ 2 - d) * shearerPhiDeriv d))
      exact ⟨J v_max, hJ_sub v_max, hJ_ind v_max, le_of_mul_le_mul_left (by nlinarith) hM_pos⟩

private lemma card_mul_log_le_const_mul_indepNum_sq {W : Type*} [Fintype W]
    (G : SimpleGraph W) (hG : G.CliqueFree 3) :
    (Fintype.card W : ℝ) * Real.log (Fintype.card W : ℝ) ≤
      (Real.exp 8 * ((Real.exp 3 + 3) * (1 + Real.exp 3)) ^ 3) * (G.indepNum : ℝ) ^ 2 := by
  classical
  set K := Real.exp 3; set B₁ := (K + 3) * (1 + K)
  have hK : 0 < K := Real.exp_pos 3
  have hB₁ : 0 < B₁ := by positivity
  have hK_gt1 : 1 < K := Real.one_lt_exp_iff.mpr (by norm_num)
  have hB₁_gt8 : 8 < B₁ := by dsimp only [B₁]; nlinarith
  let M := Fintype.card W
  by_cases hM2 : M < 2
  · rcases (by omega : M = 0 ∨ M = 1) with h0 | h1
    · change (M : ℝ) * Real.log (M : ℝ) ≤ _; rw [h0]
      simp only [CharP.cast_eq_zero, Real.log_zero, mul_zero]; positivity
    · change (M : ℝ) * Real.log (M : ℝ) ≤ _; rw [h1]
      simp only [Nat.cast_one, Real.log_one, mul_zero]; positivity
  · push Not at hM2
    have hM_pos : 0 < (M : ℝ) := by positivity
    obtain ⟨I, _, hI_ind, hI_ge⟩ := exists_isIndepSet_subset_card_ge_shearerPhi G hG univ
    rw [card_univ] at hI_ge
    let α := G.indepNum
    have hI_le_α : (#I : ℝ) ≤ (α : ℝ) := Nat.cast_le.mpr hI_ind.card_le_indepNum
    have hα_ge1 : 1 ≤ (α : ℝ) := by
      obtain ⟨v₀⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      have hsing : G.IsIndepSet (({v₀} : Finset W) : Set W) := by simp [SimpleGraph.IsIndepSet]
      exact_mod_cast (by simpa using hsing.card_le_indepNum : 1 ≤ α)
    let A_univ := ((univ : Finset W) ×ˢ univ).filter (fun p ↦ G.Adj p.1 p.2)
    let d : ℝ := (#A_univ : ℝ) / (M : ℝ)
    have hd_le_α : d ≤ (α : ℝ) := by
      have hdeg_le : ∀ v : W, #(univ.filter (G.Adj v)) ≤ α := fun v ↦ by
        have hind : G.IsIndepSet ((univ.filter (G.Adj v) : Finset W) : Set W) := by
          convert G.isIndepSet_neighborSet_of_triangleFree hG v
          ext; simp [SimpleGraph.mem_neighborSet]
        exact hind.card_le_indepNum
      have hsum : #A_univ ≤ M * α := by
        have h1 : #A_univ = ∑ v : W, #(univ.filter (G.Adj v)) := by
          simp only [A_univ, card_eq_sum_ones, sum_filter, sum_product]
        rw [h1]; exact (sum_le_sum fun v _ ↦ hdeg_le v).trans_eq
          (by rw [sum_const, card_univ, smul_eq_mul])
      dsimp only [d]; rw [div_le_iff₀ hM_pos]
      have hR : (#A_univ : ℝ) ≤ ((M * α : ℕ) : ℝ) := Nat.cast_le.mpr hsum
      push_cast at hR; linarith
    have hM_phi_α : (M : ℝ) * shearerPhi (α : ℝ) ≤ (α : ℝ) :=
      (mul_le_mul_of_nonneg_left (antitoneOn_shearerPhi (by positivity : 0 ≤ d)
        (by positivity : 0 ≤ (α : ℝ)) hd_le_α) hM_pos.le).trans (hI_ge.trans hI_le_α)
    have hmain_ineq : (M : ℝ) * (Real.log ((α : ℝ) + K) - 1) ≤ B₁ * (α : ℝ) ^ 2 := by
      have h1 : (M : ℝ) * (Real.log ((α : ℝ) + K) - 1) ≤ (K + 3) * ((α : ℝ) + K) * (α : ℝ) := by
        rw [shearerPhi_def, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hM_phi_α; linarith
      have h2 : (K + 3) * ((α : ℝ) + K) * (α : ℝ) ≤ B₁ * (α : ℝ) ^ 2 := by
        calc (K + 3) * ((α : ℝ) + K) * (α : ℝ)
            ≤ (K + 3) * ((1 + K) * (α : ℝ)) * (α : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)) (by positivity)
          _ = B₁ * (α : ℝ) ^ 2 := by dsimp only [B₁]; ring
      exact h1.trans h2
    have hcoarse : 2 * (M : ℝ) ≤ B₁ * (α : ℝ) ^ 2 := by
      have := three_le_log_add_exp_three (by positivity : 0 ≤ (α : ℝ)); nlinarith
    set T_thresh := Real.exp 8 * B₁ ^ 2
    by_cases hMT : (M : ℝ) ≤ T_thresh
    · have hlogM : Real.log (M : ℝ) ≤ T_thresh :=
        (by linarith [Real.log_le_sub_one_of_pos hM_pos] : Real.log (M : ℝ) ≤ (M : ℝ)).trans hMT
      have := mul_le_mul_of_nonneg_left hcoarse (by positivity : 0 ≤ Real.exp 8 * B₁ ^ 2)
      exact (by nlinarith : (M : ℝ) * Real.log (M : ℝ) ≤ T_thresh * (M : ℝ)).trans
        (by dsimp only [T_thresh]; nlinarith)
    · push Not at hMT
      have hα4 : Real.exp 8 * (M : ℝ) ≤ ((α : ℝ) + K) ^ 4 := by
        have hsq : 4 * (M : ℝ) ^ 2 ≤ B₁ ^ 2 * (α : ℝ) ^ 4 := by
          have := mul_self_le_mul_self (by positivity) hcoarse; nlinarith
        have hM_mul : B₁ ^ 2 * (Real.exp 8 * (M : ℝ)) ≤ 4 * (M : ℝ) ^ 2 := by
          dsimp only [T_thresh] at hMT; nlinarith [Real.exp_pos 8]
        exact (le_of_mul_le_mul_left (hM_mul.trans hsq) (by positivity : 0 < B₁ ^ 2)).trans
          (pow_le_pow_left₀ (by positivity) (by linarith) 4)
      have hlog_lb : (1 / 4 : ℝ) * Real.log (M : ℝ) ≤ Real.log ((α : ℝ) + K) - 1 := by
        have hlog4 := Real.log_le_log (by positivity) hα4
        rw [Real.log_mul (Real.exp_pos 8).ne' hM_pos.ne', Real.log_exp, Real.log_pow] at hlog4
        push_cast at hlog4; linarith
      have h4B : (M : ℝ) * Real.log (M : ℝ) ≤ (4 * B₁) * (α : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hlog_lb hM_pos.le; nlinarith
      have hexp8_gt1 : 1 < Real.exp 8 := Real.one_lt_exp_iff.mpr (by norm_num)
      have hB3_ge : 4 * B₁ ≤ Real.exp 8 * B₁ ^ 3 := by
        have h4_le_B2 : 4 ≤ B₁ ^ 2 := by nlinarith
        have h4B_le_B3 : 4 * B₁ ≤ 1 * B₁ ^ 3 := by
          calc 4 * B₁ ≤ B₁ ^ 2 * B₁ := mul_le_mul_of_nonneg_right h4_le_B2 hB₁.le
            _ = 1 * B₁ ^ 3 := by ring
        exact h4B_le_B3.trans (mul_le_mul_of_nonneg_right hexp8_gt1.le (by positivity))
      exact h4B.trans (mul_le_mul_of_nonneg_right hB3_ge (sq_nonneg _))

/-- Ajtai–Komlós–Szemerédi / Shearer lower bound on the independence number of a triangle-free
graph: there exists `c₀ > 0` such that `c₀ * √(|W| * log |W|) ≤ G.indepNum`. -/
theorem triangleFree_indepNum_ge :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {W : Type*} [Fintype W] (G : SimpleGraph W), G.CliqueFree 3 →
      c₀ * Real.sqrt ((Fintype.card W : ℝ) * Real.log (Fintype.card W : ℝ)) ≤
        (G.indepNum : ℝ) := by
  let C₁ : ℝ := Real.exp 8 * ((Real.exp 3 + 3) * (1 + Real.exp 3)) ^ 3
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨1 / Real.sqrt C₁, by positivity, fun {W} _ G hG ↦ ?_⟩
  rw [one_div, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hC₁)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hC₁.le]
  exact card_mul_log_le_const_mul_indepNum_sq G hG

/-- Upper bound $r(K_4^-, S_n) = O(n^2 / \log n)$ for the two-graph `3`-uniform Ramsey number of
`k4Minus` against the `n`-vertex `3`-star `star3Graph n`. -/
theorem ramsey3Graph_k4Minus_star3Graph_upper :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ n : ℕ, 2 ≤ n →
      (ramsey3Graph k4Minus (star3Graph n) : ℝ) ≤ C₀ * (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
  let C₁ : ℝ := Real.exp 8 * ((Real.exp 3 + 3) * (1 + Real.exp 3)) ^ 3
  have hC₁_gt1 : 1 < C₁ := by
    have hK : 1 < Real.exp 3 := Real.one_lt_exp_iff.mpr (by norm_num)
    have hE8 : 1 < Real.exp 8 := Real.one_lt_exp_iff.mpr (by norm_num)
    have hB3 : 1 < ((Real.exp 3 + 3) * (1 + Real.exp 3)) ^ 3 :=
      one_lt_pow₀ (by nlinarith) (by norm_num)
    dsimp only [C₁]; nlinarith
  refine ⟨2 * C₁, by linarith, fun n hn ↦ ?_⟩
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlog_lt_n : Real.log (n : ℝ) < (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ))]
  have hn_le_quot : (n : ℝ) ≤ (n : ℝ) ^ 2 / Real.log (n : ℝ) :=
    (le_div_iff₀ hlog_pos).mpr (by nlinarith)
  let N := ramsey3Graph k4Minus (star3Graph n)
  by_cases hN4 : N < 4
  · have hN_le3 : (N : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp hN4
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact hN_le3.trans ((by nlinarith : (3 : ℝ) ≤ 2 * C₁ * (n : ℝ)).trans
      (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hn_le_quot (by linarith)))
  · push Not at hN4
    obtain ⟨K, hK_free, hK_no_star⟩ := lt_ramsey3Graph_k4Minus_iff.mp
      (show N - 1 < ramsey3Graph k4Minus (star3Graph n) by change N - 1 < N; omega)
    let v₀ : Fin (N - 1) := ⟨0, by omega⟩
    let L := vertexLinkGraph K v₀
    have hL_cf : L.CliqueFree 3 :=
      (isK4MinusFree_iff_forall_cliqueFree_vertexLinkGraph.mp hK_free) v₀
    let M := Fintype.card {u : Fin (N - 1) // u ≠ v₀}
    have hM_eq : M = N - 2 := by
      dsimp only [M]; rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
    have hN_le_2M : (N : ℝ) ≤ 2 * (M : ℝ) := by
      have hM_R : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 2 ≤ M by omega)
      have hN_R : (N : ℝ) = (M : ℝ) + 2 := by exact_mod_cast (show N = M + 2 by omega)
      linarith
    obtain ⟨s_ind, hs_ind⟩ := L.exists_isNIndepSet_indepNum
    have hα_lt_n : L.indepNum < n := by
      by_contra! hge
      exact hK_no_star (embeds_star3Graph_of_le (by omega)
        (IsNIndepSet.embeds_star3Graph_edgeCompl hs_ind))
    have hM_logM : (M : ℝ) * Real.log (M : ℝ) ≤ C₁ * (n : ℝ) ^ 2 :=
      (card_mul_log_le_const_mul_indepNum_sq L hL_cf).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hα_lt_n.le) 2) (by linarith))
    by_cases hMn : M ≤ n
    · have hM_le_n : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hMn
      exact hN_le_2M.trans ((by nlinarith : 2 * (M : ℝ) ≤ 2 * C₁ * (n : ℝ)).trans
        (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hn_le_quot (by linarith)))
    · push Not at hMn
      have hlog_le : Real.log (n : ℝ) ≤ Real.log (M : ℝ) :=
        Real.log_le_log (by positivity) (Nat.cast_le.mpr hMn.le)
      have hM_bound : (M : ℝ) ≤ C₁ * (n : ℝ) ^ 2 / Real.log (n : ℝ) :=
        (le_div_iff₀ hlog_pos).mpr
          ((mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans hM_logM)
      calc (N : ℝ) ≤ 2 * (M : ℝ) := hN_le_2M
        _ ≤ 2 * (C₁ * (n : ℝ) ^ 2 / Real.log (n : ℝ)) := by linarith
        _ = 2 * C₁ * (n : ℝ) ^ 2 / Real.log (n : ℝ) := by ring

end ShearerUpperBound

end Papers.arxiv_2504_06076
