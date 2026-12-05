module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Katz, Xiaopan Lian, Alexandru
   Malekshahian, Andrey Shapiro, "A linear upper bound for zero-sum Ramsey numbers of bounded
   degree graphs", arXiv:2512.17790 (v2), https://arxiv.org/abs/2512.17790. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blueprints, Blueprint Pairs, and Multiplicity Constants (Section 4)

Formalization of the foundational definitions and basic structural lemmas of Section 4
(`\label{sec.blueprints}`) of Katz, Lian, Malekshahian, and Shapiro, "A linear upper bound for
zero-sum Ramsey numbers of bounded degree graphs" (`arXiv:2512.17790`), including blueprints and
blueprint pairs (`\label{blueprints}`), the multiplicity constants `alpha` and `beta`
(`\label{equ:alphabeta}`), the edge degree-gcd coloring `edgeDegreeGcd`, and the non-blueprint
partition subcollection `nonBlueprintParts`. All results are proved under standard Lean axioms.

## Source correspondence

- `\label{blueprints}`: `Blueprint`, `BlueprintPair`, `BlueprintPair.iota`, `BlueprintPair.zeta`,
  `BlueprintPair.zeta₁Only`, `BlueprintPair.zeta₂Only`, `BlueprintPair.commonFixed`,
  `BlueprintPair.vertices`, `BlueprintPair.NonOverlapping`, and basic cardinality and disjointness
  lemmas.
- `\label{equ:alphabeta}`: `alpha`, `beta`.
- `\cref{equ:P}`: `nonBlueprintParts`.
-/

public section

namespace Papers.arxiv_2512_17790

open SimpleGraph Finset

/-! ### 1. Blueprints and Blueprint Pairs -/

/-- A blueprint of `G` is a closed neighborhood subgraph `N[v]` equipped with its designated
free vertex `v` (`\label{blueprints}`). -/
@[ext]
structure Blueprint {V : Type*} (G : SimpleGraph V) where
  /-- The designated free vertex `ι(Υ)` of the blueprint. -/
  freeVertex : V

instance instDecidableEqBlueprint {V : Type*} (G : SimpleGraph V) [DecidableEq V] :
    DecidableEq (Blueprint G) :=
  fun a b ↦ decidable_of_iff (a.freeVertex = b.freeVertex) Blueprint.ext_iff.symm

namespace Blueprint

section
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- The degree (type) of a blueprint's free vertex. -/
def degree (bp : Blueprint G) : ℕ := G.degree bp.freeVertex

theorem degree_def (bp : Blueprint G) : bp.degree = G.degree bp.freeVertex := by rfl

/-- The fixed vertices `ζ(Υ) = N(ι(Υ))` of a blueprint. -/
def fixedVertices (bp : Blueprint G) : Finset V := G.neighborFinset bp.freeVertex

theorem fixedVertices_def (bp : Blueprint G) :
    bp.fixedVertices = G.neighborFinset bp.freeVertex := by rfl

@[simp]
theorem mem_fixedVertices (bp : Blueprint G) (v : V) :
    v ∈ bp.fixedVertices ↔ G.Adj bp.freeVertex v := by
  rw [fixedVertices_def, G.mem_neighborFinset]

theorem freeVertex_notMem_fixedVertices (bp : Blueprint G) :
    bp.freeVertex ∉ bp.fixedVertices := by
  rw [fixedVertices_def]; exact G.notMem_neighborFinset_self bp.freeVertex

@[simp]
theorem card_fixedVertices (bp : Blueprint G) : #bp.fixedVertices = bp.degree := by
  rw [fixedVertices_def, degree_def]; exact G.card_neighborFinset_eq_degree _

/-- Predicate asserting that `bp` is a blueprint of type `d`. -/
def IsOfType (bp : Blueprint G) (d : ℕ) : Prop := G.degree bp.freeVertex = d

@[simp]
theorem isOfType_iff (bp : Blueprint G) (d : ℕ) :
    bp.IsOfType d ↔ G.degree bp.freeVertex = d := by rfl

end

section
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- All vertices `V(Υ) = {ι(Υ)} ∪ ζ(Υ)` of a blueprint. -/
def vertices (bp : Blueprint G) : Finset V := insert bp.freeVertex bp.fixedVertices

theorem vertices_def (bp : Blueprint G) :
    bp.vertices = insert bp.freeVertex bp.fixedVertices := by rfl

@[simp]
theorem mem_vertices (bp : Blueprint G) (v : V) :
    v ∈ bp.vertices ↔ v = bp.freeVertex ∨ G.Adj bp.freeVertex v := by
  simp [vertices_def, fixedVertices_def]

theorem freeVertex_mem_vertices (bp : Blueprint G) : bp.freeVertex ∈ bp.vertices := by
  rw [vertices_def]; exact Finset.mem_insert_self _ _

@[simp]
theorem card_vertices (bp : Blueprint G) : #bp.vertices = bp.degree + 1 := by
  rw [vertices_def, Finset.card_insert_of_notMem bp.freeVertex_notMem_fixedVertices,
    card_fixedVertices]

end

end Blueprint

/-- A blueprint pair `(Υ₁, Υ₂)` whose free vertices are adjacent in `G`
(`\label{blueprints}`). -/
@[ext]
structure BlueprintPair {V : Type*} (G : SimpleGraph V) where
  /-- The first blueprint `Υ₁` of the pair. -/
  fst : Blueprint G
  /-- The second blueprint `Υ₂` of the pair. -/
  snd : Blueprint G
  /-- Adjacency between the free vertices `ι(Υ₁)` and `ι(Υ₂)` in `G`. -/
  adj : G.Adj fst.freeVertex snd.freeVertex

instance instDecidableEqBlueprintPair {V : Type*} (G : SimpleGraph V) [DecidableEq V] :
    DecidableEq (BlueprintPair G) :=
  fun a b ↦ decidable_of_iff (a.fst = b.fst ∧ a.snd = b.snd) BlueprintPair.ext_iff.symm

namespace BlueprintPair

theorem freeVertex_ne {V : Type*} {G : SimpleGraph V} (p : BlueprintPair G) :
    p.fst.freeVertex ≠ p.snd.freeVertex :=
  G.ne_of_adj p.adj

section
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]

/-- The two free vertices `ι(Υ₁, Υ₂) = {ι(Υ₁), ι(Υ₂)}` of a blueprint pair. -/
def iota (p : BlueprintPair G) : Finset V := {p.fst.freeVertex, p.snd.freeVertex}

theorem iota_def (p : BlueprintPair G) : p.iota = {p.fst.freeVertex, p.snd.freeVertex} := by rfl

@[simp]
theorem mem_iota (p : BlueprintPair G) (v : V) :
    v ∈ p.iota ↔ v = p.fst.freeVertex ∨ v = p.snd.freeVertex := by
  simp [iota_def]

@[simp]
theorem card_iota (p : BlueprintPair G) : #p.iota = 2 := by
  rw [iota_def, Finset.card_pair p.freeVertex_ne]

end

section
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- Degree `d₁` of the first free vertex in a blueprint pair. -/
def type₁ (p : BlueprintPair G) : ℕ := G.degree p.fst.freeVertex

theorem type₁_def (p : BlueprintPair G) : p.type₁ = G.degree p.fst.freeVertex := by rfl

/-- Degree `d₂` of the second free vertex in a blueprint pair. -/
def type₂ (p : BlueprintPair G) : ℕ := G.degree p.snd.freeVertex

theorem type₂_def (p : BlueprintPair G) : p.type₂ = G.degree p.snd.freeVertex := by rfl

theorem one_le_type₁ (p : BlueprintPair G) : 1 ≤ p.type₁ := by
  rw [type₁_def]; exact p.adj.degree_pos_left

theorem one_le_type₂ (p : BlueprintPair G) : 1 ≤ p.type₂ := by
  rw [type₂_def]; exact p.adj.degree_pos_right

theorem fst_freeVertex_mem_snd_fixedVertices (p : BlueprintPair G) :
    p.fst.freeVertex ∈ p.snd.fixedVertices := by simp [p.adj.symm]

theorem snd_freeVertex_mem_fst_fixedVertices (p : BlueprintPair G) :
    p.snd.freeVertex ∈ p.fst.fixedVertices := by simp [p.adj]

end

section
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Number `m = |N(ι(Υ₁)) ∩ N(ι(Υ₂))|` of common fixed neighbors. -/
def commonCard (p : BlueprintPair G) : ℕ :=
  #(G.neighborFinset p.fst.freeVertex ∩ G.neighborFinset p.snd.freeVertex)

theorem commonCard_def (p : BlueprintPair G) :
    p.commonCard =
      #(G.neighborFinset p.fst.freeVertex ∩ G.neighborFinset p.snd.freeVertex) := by
  rfl

/-- Predicate asserting that `p` is a blueprint pair of type `(d₁, d₂, m)`. -/
def IsOfType (p : BlueprintPair G) (d₁ d₂ m : ℕ) : Prop :=
  p.type₁ = d₁ ∧ p.type₂ = d₂ ∧ p.commonCard = m

@[simp]
theorem isOfType_iff (p : BlueprintPair G) (d₁ d₂ m : ℕ) :
    p.IsOfType d₁ d₂ m ↔ p.type₁ = d₁ ∧ p.type₂ = d₂ ∧ p.commonCard = m := by rfl

/-- Fixed vertices `ζ(Υ₁, Υ₂) = (ζ(Υ₁) ∪ ζ(Υ₂)) \ ι(Υ₁, Υ₂)` of a blueprint pair. -/
def zeta (p : BlueprintPair G) : Finset V :=
  (p.fst.fixedVertices ∪ p.snd.fixedVertices) \ p.iota

theorem zeta_def (p : BlueprintPair G) :
    p.zeta = (p.fst.fixedVertices ∪ p.snd.fixedVertices) \ p.iota := by rfl

@[simp]
theorem mem_zeta (p : BlueprintPair G) (v : V) :
    v ∈ p.zeta ↔ (G.Adj p.fst.freeVertex v ∨ G.Adj p.snd.freeVertex v) ∧
      v ≠ p.fst.freeVertex ∧ v ≠ p.snd.freeVertex := by
  simp [zeta_def, iota_def, Blueprint.fixedVertices_def]

/-- Fixed vertices adjacent only to `p.fst.freeVertex`. -/
def zeta₁Only (p : BlueprintPair G) : Finset V := p.fst.fixedVertices \ p.snd.vertices

theorem zeta₁Only_def (p : BlueprintPair G) :
    p.zeta₁Only = p.fst.fixedVertices \ p.snd.vertices := by rfl

@[simp]
theorem mem_zeta₁Only (p : BlueprintPair G) (v : V) :
    v ∈ p.zeta₁Only ↔
      G.Adj p.fst.freeVertex v ∧ v ≠ p.snd.freeVertex ∧ ¬ G.Adj p.snd.freeVertex v := by
  simp [zeta₁Only_def, Blueprint.fixedVertices_def, Blueprint.vertices_def, not_or]

/-- Fixed vertices adjacent only to `p.snd.freeVertex`. -/
def zeta₂Only (p : BlueprintPair G) : Finset V := p.snd.fixedVertices \ p.fst.vertices

theorem zeta₂Only_def (p : BlueprintPair G) :
    p.zeta₂Only = p.snd.fixedVertices \ p.fst.vertices := by rfl

@[simp]
theorem mem_zeta₂Only (p : BlueprintPair G) (v : V) :
    v ∈ p.zeta₂Only ↔
      G.Adj p.snd.freeVertex v ∧ v ≠ p.fst.freeVertex ∧ ¬ G.Adj p.fst.freeVertex v := by
  simp [zeta₂Only_def, Blueprint.fixedVertices_def, Blueprint.vertices_def, not_or]

/-- Common fixed vertices `N(ι(Υ₁)) ∩ N(ι(Υ₂))` of a blueprint pair. -/
def commonFixed (p : BlueprintPair G) : Finset V :=
  p.fst.fixedVertices ∩ p.snd.fixedVertices

theorem commonFixed_def (p : BlueprintPair G) :
    p.commonFixed = p.fst.fixedVertices ∩ p.snd.fixedVertices := by rfl

@[simp]
theorem mem_commonFixed (p : BlueprintPair G) (v : V) :
    v ∈ p.commonFixed ↔ G.Adj p.fst.freeVertex v ∧ G.Adj p.snd.freeVertex v := by
  simp [commonFixed_def, Blueprint.fixedVertices_def]

@[simp]
theorem card_commonFixed (p : BlueprintPair G) : #p.commonFixed = p.commonCard := by rfl

/-- All vertices `V(Υ₁, Υ₂) = V(Υ₁) ∪ V(Υ₂)` of a blueprint pair. -/
def vertices (p : BlueprintPair G) : Finset V := p.fst.vertices ∪ p.snd.vertices

theorem vertices_def (p : BlueprintPair G) :
    p.vertices = p.fst.vertices ∪ p.snd.vertices := by rfl

@[simp]
theorem mem_vertices (p : BlueprintPair G) (v : V) :
    v ∈ p.vertices ↔ v = p.fst.freeVertex ∨ G.Adj p.fst.freeVertex v ∨
      v = p.snd.freeVertex ∨ G.Adj p.snd.freeVertex v := by
  simp only [vertices_def, Blueprint.mem_vertices, mem_union]; tauto

theorem vertices_eq_fixedVertices_union (p : BlueprintPair G) :
    p.vertices = p.fst.fixedVertices ∪ p.snd.fixedVertices := by
  ext v; simp only [mem_vertices, mem_union, Blueprint.mem_fixedVertices]
  exact
    ⟨by rintro (rfl | h | rfl | h); exacts [Or.inr p.adj.symm, Or.inl h, Or.inl p.adj, Or.inr h],
      by rintro (h | h); exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h))]⟩

theorem vertices_eq_iota_union_zeta (p : BlueprintPair G) : p.vertices = p.iota ∪ p.zeta := by
  ext v; simp only [mem_vertices, mem_union, mem_iota, mem_zeta]
  refine ⟨?_, by tauto⟩
  rintro (rfl | h | rfl | h)
  · exact Or.inl (Or.inl rfl)
  · by_cases hv : v = p.snd.freeVertex
    · exact Or.inl (Or.inr hv)
    · exact Or.inr ⟨Or.inl h, (G.ne_of_adj h).symm, hv⟩
  · exact Or.inl (Or.inr rfl)
  · by_cases hv : v = p.fst.freeVertex
    · exact Or.inl (Or.inl hv)
    · exact Or.inr ⟨Or.inr h, hv, (G.ne_of_adj h).symm⟩

theorem disjoint_iota_zeta (p : BlueprintPair G) : Disjoint p.iota p.zeta := by
  rw [zeta_def]; exact disjoint_sdiff_self_right

theorem iota_subset_vertices (p : BlueprintPair G) : p.iota ⊆ p.vertices := by
  rw [vertices_eq_iota_union_zeta]; exact Finset.subset_union_left

theorem zeta_subset_vertices (p : BlueprintPair G) : p.zeta ⊆ p.vertices := by
  rw [vertices_eq_iota_union_zeta]; exact Finset.subset_union_right

theorem zeta_eq_union (p : BlueprintPair G) :
    p.zeta = p.zeta₁Only ∪ p.commonFixed ∪ p.zeta₂Only := by
  ext v; simp only [mem_zeta, mem_union, mem_zeta₁Only, mem_commonFixed, mem_zeta₂Only]
  constructor
  · rintro ⟨h₁ | h₂, hne₁, hne₂⟩
    · by_cases h₂' : G.Adj p.snd.freeVertex v
      · exact Or.inl (Or.inr ⟨h₁, h₂'⟩)
      · exact Or.inl (Or.inl ⟨h₁, hne₂, h₂'⟩)
    · by_cases h₁' : G.Adj p.fst.freeVertex v
      · exact Or.inl (Or.inr ⟨h₁', h₂⟩)
      · exact Or.inr ⟨h₂, hne₁, h₁'⟩
  · rintro ((⟨h₁, hne₂, _⟩ | ⟨h₁, h₂⟩) | ⟨h₂, hne₁, _⟩)
    · exact ⟨Or.inl h₁, (G.ne_of_adj h₁).symm, hne₂⟩
    · exact ⟨Or.inl h₁, (G.ne_of_adj h₁).symm, (G.ne_of_adj h₂).symm⟩
    · exact ⟨Or.inr h₂, hne₁, (G.ne_of_adj h₂).symm⟩

theorem disjoint_zeta₁Only_commonFixed (p : BlueprintPair G) :
    Disjoint p.zeta₁Only p.commonFixed := by
  rw [Finset.disjoint_left]; intro v h₁ h₂; simp_all

theorem disjoint_zeta₂Only_commonFixed (p : BlueprintPair G) :
    Disjoint p.zeta₂Only p.commonFixed := by
  rw [Finset.disjoint_left]; intro v h₁ h₂; simp_all

theorem disjoint_zeta₁Only_zeta₂Only (p : BlueprintPair G) :
    Disjoint p.zeta₁Only p.zeta₂Only := by
  rw [Finset.disjoint_left]; intro v h₁ h₂; simp_all

theorem zeta_sdiff_snd_fixedVertices (p : BlueprintPair G) :
    p.zeta \ p.snd.fixedVertices = p.zeta₁Only := by
  ext v; simp only [mem_sdiff, mem_zeta, Blueprint.mem_fixedVertices, mem_zeta₁Only]
  exact ⟨by rintro ⟨⟨h₁ | h₂, _, hne₂⟩, hnot₂⟩; exacts [⟨h₁, hne₂, hnot₂⟩, absurd h₂ hnot₂],
    fun ⟨h₁, hne₂, hnot₂⟩ ↦ ⟨⟨Or.inl h₁, (G.ne_of_adj h₁).symm, hne₂⟩, hnot₂⟩⟩

theorem zeta_sdiff_fst_fixedVertices (p : BlueprintPair G) :
    p.zeta \ p.fst.fixedVertices = p.zeta₂Only := by
  ext v; simp only [mem_sdiff, mem_zeta, Blueprint.mem_fixedVertices, mem_zeta₂Only]
  exact ⟨by rintro ⟨⟨h₁ | h₂, hne₁, _⟩, hnot₁⟩; exacts [absurd h₁ hnot₁, ⟨h₂, hne₁, hnot₁⟩],
    fun ⟨h₂, hne₁, hnot₁⟩ ↦ ⟨⟨Or.inr h₂, hne₁, (G.ne_of_adj h₂).symm⟩, hnot₁⟩⟩

theorem commonFixed_subset_zeta (p : BlueprintPair G) : p.commonFixed ⊆ p.zeta := by
  rw [zeta_eq_union]; exact Finset.subset_union_right.trans Finset.subset_union_left

theorem commonCard_add_one_le_type₁ (p : BlueprintPair G) : p.commonCard + 1 ≤ p.type₁ := by
  rw [← card_commonFixed, type₁_def, ← Blueprint.degree_def, ← Blueprint.card_fixedVertices]
  have hsub : insert p.snd.freeVertex p.commonFixed ⊆ p.fst.fixedVertices :=
    Finset.insert_subset_iff.mpr
      ⟨p.snd_freeVertex_mem_fst_fixedVertices,
        commonFixed_def p ▸ Finset.inter_subset_left⟩
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem (by simp)] at hcard

theorem commonCard_add_one_le_type₂ (p : BlueprintPair G) : p.commonCard + 1 ≤ p.type₂ := by
  rw [← card_commonFixed, type₂_def, ← Blueprint.degree_def, ← Blueprint.card_fixedVertices]
  have hsub : insert p.fst.freeVertex p.commonFixed ⊆ p.snd.fixedVertices :=
    Finset.insert_subset_iff.mpr
      ⟨p.fst_freeVertex_mem_snd_fixedVertices,
        commonFixed_def p ▸ Finset.inter_subset_right⟩
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem (by simp)] at hcard

theorem commonCard_add_one_le_min (p : BlueprintPair G) :
    p.commonCard + 1 ≤ min p.type₁ p.type₂ :=
  le_min p.commonCard_add_one_le_type₁ p.commonCard_add_one_le_type₂

theorem card_zeta₁Only (p : BlueprintPair G) :
    #p.zeta₁Only = p.type₁ - p.commonCard - 1 := by
  rw [zeta₁Only_def, Finset.card_sdiff]
  have hinter : p.snd.vertices ∩ p.fst.fixedVertices =
      insert p.snd.freeVertex p.commonFixed := by
    ext v; simp only [mem_inter, Blueprint.mem_vertices, Blueprint.mem_fixedVertices, mem_insert,
      mem_commonFixed]
    exact ⟨by rintro ⟨rfl | h₂, h₁⟩; exacts [Or.inl rfl, Or.inr ⟨h₁, h₂⟩],
      by rintro (rfl | ⟨h₁, h₂⟩); exacts [⟨Or.inl rfl, p.adj⟩, ⟨Or.inr h₂, h₁⟩]⟩
  rw [hinter, Finset.card_insert_of_notMem (by simp), card_commonFixed,
    Blueprint.card_fixedVertices, Blueprint.degree_def, type₁_def]
  omega

theorem card_zeta₂Only (p : BlueprintPair G) :
    #p.zeta₂Only = p.type₂ - p.commonCard - 1 := by
  rw [zeta₂Only_def, Finset.card_sdiff]
  have hinter : p.fst.vertices ∩ p.snd.fixedVertices =
      insert p.fst.freeVertex p.commonFixed := by
    ext v; simp only [mem_inter, Blueprint.mem_vertices, Blueprint.mem_fixedVertices, mem_insert,
      mem_commonFixed]
    exact ⟨by rintro ⟨rfl | h₁, h₂⟩; exacts [Or.inl rfl, Or.inr ⟨h₁, h₂⟩],
      by rintro (rfl | ⟨h₁, h₂⟩); exacts [⟨Or.inl rfl, p.adj.symm⟩, ⟨Or.inr h₁, h₂⟩]⟩
  rw [hinter, Finset.card_insert_of_notMem (by simp), card_commonFixed,
    Blueprint.card_fixedVertices, Blueprint.degree_def, type₂_def]
  omega

theorem card_zeta (p : BlueprintPair G) :
    #p.zeta = p.type₁ + p.type₂ - p.commonCard - 2 := by
  have hd12 : Disjoint (p.zeta₁Only ∪ p.commonFixed) p.zeta₂Only :=
    Finset.disjoint_union_left.mpr
      ⟨p.disjoint_zeta₁Only_zeta₂Only, p.disjoint_zeta₂Only_commonFixed.symm⟩
  rw [zeta_eq_union, Finset.card_union_of_disjoint hd12,
    Finset.card_union_of_disjoint p.disjoint_zeta₁Only_commonFixed,
    card_zeta₁Only, card_commonFixed, card_zeta₂Only]
  have h1 := p.commonCard_add_one_le_type₁; have h2 := p.commonCard_add_one_le_type₂; omega

theorem card_vertices_le (p : BlueprintPair G) : #p.vertices ≤ p.type₁ + p.type₂ := by
  rw [vertices_eq_fixedVertices_union]
  refine (Finset.card_union_le _ _).trans_eq ?_
  rw [Blueprint.card_fixedVertices, Blueprint.card_fixedVertices,
    Blueprint.degree_def, Blueprint.degree_def, type₁_def, type₂_def]

theorem card_vertices_le_of_maxDegree (p : BlueprintPair G) {Δ : ℕ} (hdeg : G.maxDegree ≤ Δ) :
    #p.vertices ≤ 2 * Δ := by
  have h1 : p.type₁ ≤ Δ := (G.degree_le_maxDegree p.fst.freeVertex).trans hdeg
  have h2 : p.type₂ ≤ Δ := (G.degree_le_maxDegree p.snd.freeVertex).trans hdeg
  have hv := p.card_vertices_le; omega

theorem card_zeta_le_of_maxDegree (p : BlueprintPair G) {Δ : ℕ} (hdeg : G.maxDegree ≤ Δ) :
    #p.zeta ≤ 2 * Δ - 2 := by
  have h1 : p.type₁ ≤ Δ := (G.degree_le_maxDegree p.fst.freeVertex).trans hdeg
  have h2 : p.type₂ ≤ Δ := (G.degree_le_maxDegree p.snd.freeVertex).trans hdeg
  have hz := p.card_zeta; omega

/-- Two blueprint pairs are non-overlapping if their vertex sets are disjoint
(`\label{blueprints}`). -/
def NonOverlapping (p q : BlueprintPair G) : Prop := Disjoint p.vertices q.vertices

@[simp]
theorem nonOverlapping_iff (p q : BlueprintPair G) :
    p.NonOverlapping q ↔ Disjoint p.vertices q.vertices := by rfl

theorem nonOverlapping_symm {p q : BlueprintPair G} (h : p.NonOverlapping q) :
    q.NonOverlapping p := by
  rw [nonOverlapping_iff] at h ⊢; exact h.symm

theorem NonOverlapping.disjoint_iota {p q : BlueprintPair G} (h : p.NonOverlapping q) :
    Disjoint p.iota q.iota := by
  rw [nonOverlapping_iff] at h; exact h.mono p.iota_subset_vertices q.iota_subset_vertices

theorem NonOverlapping.disjoint_zeta {p q : BlueprintPair G} (h : p.NonOverlapping q) :
    Disjoint p.zeta q.zeta := by
  rw [nonOverlapping_iff] at h; exact h.mono p.zeta_subset_vertices q.zeta_subset_vertices

theorem NonOverlapping.ne {p q : BlueprintPair G} (h : p.NonOverlapping q) : p ≠ q := by
  intro heq; subst heq; rw [nonOverlapping_iff] at h
  have hmem : p.fst.freeVertex ∈ p.vertices := p.iota_subset_vertices (by simp)
  exact Finset.disjoint_left.mp h hmem hmem

end

end BlueprintPair

/-! ### 2. Multiplicity Constants and Partition Definitions -/

/-- Phase-1 group-size threshold constant `α = 10 Δ^6` (`\cref{equ:alphabeta}`). -/
def alpha (Δ : ℕ) : ℕ := 10 * Δ ^ 6

@[simp] theorem alpha_def (Δ : ℕ) : alpha Δ = 10 * Δ ^ 6 := by rfl

theorem alpha_pos {Δ : ℕ} (hΔ : 1 ≤ Δ) : 0 < alpha Δ := by rw [alpha_def]; positivity

/-- Phase-1 gadget multiplicity constant `β = 20 Δ^6` (`\cref{equ:alphabeta}`). -/
def beta (Δ : ℕ) : ℕ := 20 * Δ ^ 6

@[simp] theorem beta_def (Δ : ℕ) : beta Δ = 20 * Δ ^ 6 := by rfl

theorem beta_pos {Δ : ℕ} (hΔ : 1 ≤ Δ) : 0 < beta Δ := by rw [beta_def]; positivity

theorem beta_eq_two_mul_alpha (Δ : ℕ) : beta Δ = 2 * alpha Δ := by rw [beta_def, alpha_def]; ring

/-- Edge color `gcd (G.degree x) (G.degree y)` on `Sym2 V` (`\label{sec.blueprints}`). -/
def edgeDegreeGcd {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun x y ↦ Nat.gcd (G.degree x) (G.degree y), fun _ _ ↦ Nat.gcd_comm _ _⟩ e

@[simp]
theorem edgeDegreeGcd_mk {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x y : V) :
    edgeDegreeGcd G s(x, y) = Nat.gcd (G.degree x) (G.degree y) := by rfl

/-- The subcollection `P` of parts in `P0` containing no vertex of any blueprint pair in `K`
(`\cref{equ:P}`). -/
def nonBlueprintParts {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (K : Finset (BlueprintPair G)) (P0 : Finpartition (Finset.univ : Finset V)) :
    Finset (Finset V) :=
  P0.parts.filter fun π ↦ Disjoint π (K.biUnion BlueprintPair.vertices)

theorem nonBlueprintParts_def {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (K : Finset (BlueprintPair G)) (P0 : Finpartition (Finset.univ : Finset V)) :
    nonBlueprintParts K P0 =
      P0.parts.filter fun π ↦ Disjoint π (K.biUnion BlueprintPair.vertices) := by rfl

theorem mem_nonBlueprintParts {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (K : Finset (BlueprintPair G)) (P0 : Finpartition (Finset.univ : Finset V)) (π : Finset V) :
    π ∈ nonBlueprintParts K P0 ↔
      π ∈ P0.parts ∧ ∀ p ∈ K, ∀ v ∈ p.vertices, v ∉ π := by
  rw [nonBlueprintParts_def, Finset.mem_filter]
  refine and_congr_right fun _ ↦ ?_
  simp only [Finset.disjoint_left, Finset.mem_biUnion]
  exact ⟨fun h p hp v hv hvπ ↦ h hvπ ⟨p, hp, hv⟩, fun h v hvπ ⟨p, hp, hv⟩ ↦ h p hp v hv hvπ⟩

end Papers.arxiv_2512_17790
