module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziana Calamoneri, Federico Corò, Giacomo
   Paesani, "The Minimum Eternal Vertex Cover Problem on a Subclass of Series-Parallel Graphs",
   arXiv:2504.04897, https://arxiv.org/abs/2504.04897. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linarith

/-!
# Eternal Vertex Cover Foundations

This module formalizes the eternal vertex cover game, eternal vertex cover classes, the eternal
vertex cover number `eternalVertexCoverNum`, and the general graph-theoretic lemmas used in
T. Calamoneri, F. Corò, and G. Paesani, *"The Minimum Eternal Vertex Cover Problem on a Subclass of
Series-Parallel Graphs"* (`arXiv:2504.04897`).

## Main definitions

* `Papers.arxiv_2504_04897.Defends`: a valid parallel guard shift `φ : U → V` protecting an
  attacked edge `v w` and transitioning from `U` to `U'`.
* `Papers.arxiv_2504_04897.IsEternalVertexCoverClass`: a nonempty family of vertex covers of
  common cardinality closed under defending all edge attacks.
* `Papers.arxiv_2504_04897.eternalVertexCoverNum`: the minimum size `evc(G)` of an eternal
  vertex cover class of `G`.
* `Papers.arxiv_2504_04897.IsMinEternalVertexCoverClass`: an eternal vertex cover class attaining
  `eternalVertexCoverNum G`.
* `Papers.arxiv_2504_04897.IsElementaryBipartite`: a connected bipartite graph in which every
  edge belongs to a perfect matching.

## Main results

* `Papers.arxiv_2504_04897.vertexCoverNum_le_eternalVertexCoverNum`: `vc(G) ≤ evc(G)`.
* `Papers.arxiv_2504_04897.eternalVertexCoverNum_le_two_mul_vertexCoverNum`:
  `evc(G) ≤ 2 * vc(G)` for every finite graph `G` (Klostermeyer–Mynhardt 2009), proved via Hall's
  marriage theorem.
* `Papers.arxiv_2504_04897.elementary_evc_eq_vc_eq_half_card`: for a finite
  elementary bipartite graph `G = (A ∪ B, E)`, `evc(G) = vc(G) = |V(G)| / 2` and `{A, B}` is a
  minimum eternal vertex cover class.
* `Papers.arxiv_2504_04897.vertexCoverNum_add_one_le_eternalVertexCoverNum_of_fixed_edge`:
  lower bound `vc(G) + 1 ≤ evc(G)` whenever some edge has an endpoint excluded from every minimum
  vertex cover.
-/

public section

namespace Papers.arxiv_2504_04897

open SimpleGraph Set

section Defenses

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A configuration `U` defends an attack on edge `v w` by shifting to `U'` if `G.Adj v w` and
there exists an injective map `φ : U → V` with range `U'` such that every guard either stays put
or moves along an edge of `G`, and some guard crosses the attacked edge between `v` and `w`. -/
abbrev Defends (G : SimpleGraph V) (U U' : Set V) (v w : V) : Prop :=
  G.Adj v w ∧ ∃ φ : U → V,
    Function.Injective φ ∧
    Set.range φ = U' ∧
    (∀ u : U, φ u = u.1 ∨ G.Adj u.1 (φ u)) ∧
    ∃ u : U, (u.1 = v ∧ φ u = w) ∨ (u.1 = w ∧ φ u = v)

/-- Defense is symmetric in the two endpoints of the attacked edge. -/
theorem Defends.symm {U U' : Set V} {v w : V} (h : Defends G U U' v w) :
    Defends G U U' w v := by
  obtain ⟨hadj, φ, hinj, hrange, hmove, u, hu⟩ := h
  exact ⟨hadj.symm, φ, hinj, hrange, hmove, u, hu.symm⟩

/-- An edge with guards on both endpoints (a double-guarded edge) is trivially defended by swapping
the two guards and keeping all other guards stationary, shifting `U` to `U`. -/
theorem defends_of_mem_both {U : Set V} {v w : V} (hadj : G.Adj v w) (hv : v ∈ U) (hw : w ∈ U) :
    Defends G U U v w := by
  classical
  let φ : U → V := fun u ↦ if u.1 = v then w else if u.1 = w then v else u.1
  refine ⟨hadj, φ, ?_, ?_, ?_, ⟨v, hv⟩, Or.inl ⟨rfl, by simp [φ]⟩⟩
  · intro a b hab
    have hne : v ≠ w := hadj.ne
    dsimp [φ] at hab
    by_cases ha1 : a.1 = v <;> by_cases hb1 : b.1 = v
    · exact Subtype.ext (ha1.trans hb1.symm)
    · by_cases hb2 : b.1 = w
      · simp only [ha1, hb1, ↓reduceIte] at hab
        simp only [hb2, ↓reduceIte] at hab
        exact (hne hab.symm).elim
      · simp only [ha1, hb1, ↓reduceIte] at hab
        simp only [hb2, ↓reduceIte] at hab
        exact (hb2 hab.symm).elim
    · by_cases ha2 : a.1 = w
      · simp only [ha1, hb1, ↓reduceIte] at hab
        simp only [ha2, ↓reduceIte] at hab
        exact (hne hab).elim
      · simp only [ha1, hb1, ↓reduceIte] at hab
        simp only [ha2, ↓reduceIte] at hab
    · by_cases ha2 : a.1 = w <;> by_cases hb2 : b.1 = w
      · exact Subtype.ext (ha2.trans hb2.symm)
      · simp only [ha1, hb1, ↓reduceIte] at hab
        simp only [ha2, hb2, ↓reduceIte] at hab
        exact (hb1 hab.symm).elim
      · simp only [ha1, hb1, ↓reduceIte] at hab
        simp only [ha2, hb2, ↓reduceIte] at hab
        exact (ha1 hab).elim
      · simp only [ha1, hb1, ↓reduceIte] at hab
        simp only [ha2, hb2, ↓reduceIte] at hab
        exact Subtype.ext hab
  · ext x
    simp only [Set.mem_range, Subtype.exists]
    constructor
    · rintro ⟨a, ha, rfl⟩
      dsimp [φ]
      split_ifs <;> assumption
    · intro hx
      by_cases hxv : x = v
      · subst hxv
        exact ⟨w, hw, by simp [φ, hadj.ne.symm]⟩
      · by_cases hxw : x = w
        · subst hxw
          exact ⟨v, hv, by simp [φ]⟩
        · exact ⟨x, hx, by simp [φ, hxv, hxw]⟩
  · intro u
    dsimp [φ]
    split_ifs with h1 h2
    · exact Or.inr (h1 ▸ hadj)
    · exact Or.inr (h2 ▸ hadj.symm)
    · exact Or.inl rfl

/-- Graph isomorphisms preserve and transport defense moves. -/
theorem Defends.map_iso {U U' : Set V} {v w : V} (e : G ≃g H) (h : Defends G U U' v w) :
    Defends H (e '' U) (e '' U') (e v) (e w) := by
  obtain ⟨hadj, φ, hinj, hrange, hmove, u, hu⟩ := h
  let ψ : ↑(e '' U) → W := fun x ↦ e (φ ⟨e.symm x.1, by
    obtain ⟨a, ha, hax⟩ := x.2
    simpa [← hax] using ha⟩)
  refine ⟨e.map_adj_iff.mpr hadj, ψ, ?_, ?_, ?_, ⟨e u.1, ⟨u.1, u.2, rfl⟩⟩, ?_⟩
  · intro x y hxy
    have h1 := hinj (e.injective hxy)
    have h2 : e.symm x.1 = e.symm y.1 := congrArg Subtype.val h1
    exact Subtype.ext (e.symm.injective h2)
  · ext y
    simp only [Set.mem_range, Set.mem_image, Subtype.exists]
    constructor
    · rintro ⟨x, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨φ ⟨a, ha⟩, ?_, ?_⟩
      · rw [← hrange]; exact ⟨⟨a, ha⟩, rfl⟩
      · simp [ψ]
    · rintro ⟨b, hb, rfl⟩
      rw [← hrange] at hb
      obtain ⟨⟨a, ha⟩, rfl⟩ := hb
      exact ⟨e a, ⟨a, ha, rfl⟩, by simp [ψ]⟩
  · rintro ⟨x, a, ha, rfl⟩
    have hstep : φ ⟨a, ha⟩ = a ∨ G.Adj a (φ ⟨a, ha⟩) := hmove ⟨a, ha⟩
    have hψ : ψ ⟨e a, a, ha, rfl⟩ = e (φ ⟨a, ha⟩) := by simp [ψ]
    rw [hψ]
    rcases hstep with heq | hga
    · exact Or.inl (congrArg e heq)
    · exact Or.inr (e.map_adj_iff.mpr hga)
  · have hψ : ψ ⟨e u.1, u.1, u.2, rfl⟩ = e (φ u) := by simp [ψ]
    rw [hψ]
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg e h1, congrArg e h2⟩
    · exact Or.inr ⟨congrArg e h1, congrArg e h2⟩

/-- Extending a defense move on a subset `U₁` contained in a region `R` by keeping all guards in
a disjoint set `U₂` stationary. -/
theorem Defends.union_fixed {U₁ U₁' U₂ : Set V} {v w : V}
    (hdef : Defends G U₁ U₁' v w) (hdisj₁ : Disjoint U₁ U₂) (hdisj₂ : Disjoint U₁' U₂) :
    Defends G (U₁ ∪ U₂) (U₁' ∪ U₂) v w := by
  classical
  obtain ⟨hadj, φ, hinj, hrange, hmove, u, hu⟩ := hdef
  let ψ : ↑(U₁ ∪ U₂) → V := fun x ↦ if hx : x.1 ∈ U₁ then φ ⟨x.1, hx⟩ else x.1
  refine ⟨hadj, ψ, ?_, ?_, ?_, ⟨u.1, Or.inl u.2⟩, ?_⟩
  · intro a b hab
    dsimp [ψ] at hab
    by_cases ha : a.1 ∈ U₁ <;> by_cases hb : b.1 ∈ U₁
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact Subtype.ext (Subtype.mk.inj (hinj hab))
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hmem1 : φ ⟨a.1, ha⟩ ∈ U₁' := hrange ▸ ⟨⟨a.1, ha⟩, rfl⟩
      have hmem2 : b.1 ∈ U₂ := b.2.resolve_left hb
      exact (Set.disjoint_left.mp hdisj₂ hmem1 (hab ▸ hmem2)).elim
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hmem1 : φ ⟨b.1, hb⟩ ∈ U₁' := hrange ▸ ⟨⟨b.1, hb⟩, rfl⟩
      have hmem2 : a.1 ∈ U₂ := a.2.resolve_left ha
      exact (Set.disjoint_left.mp hdisj₂ hmem1 (hab.symm ▸ hmem2)).elim
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact Subtype.ext hab
  · ext y
    simp only [Set.mem_range, Set.mem_union, Subtype.exists]
    constructor
    · rintro ⟨x, hx, rfl⟩
      dsimp [ψ]
      split_ifs with hx1
      · exact Or.inl (hrange ▸ ⟨⟨x, hx1⟩, rfl⟩)
      · exact Or.inr (hx.resolve_left hx1)
    · rintro (hy1 | hy2)
      · rw [← hrange] at hy1
        obtain ⟨⟨x, hx⟩, rfl⟩ := hy1
        exact ⟨x, Or.inl hx, by simp [ψ, hx]⟩
      · have hy1 : y ∉ U₁ := Set.disjoint_right.mp hdisj₁ hy2
        exact ⟨y, Or.inr hy2, by simp [ψ, hy1]⟩
  · intro x
    dsimp [ψ]
    split_ifs with hx1
    · exact hmove ⟨x.1, hx1⟩
    · exact Or.inl rfl
  · simp [ψ, u.2, hu]

end Defenses

section EternalClass

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A family `𝒰` of subsets of `V` is an *eternal vertex cover class* of `G` of size `k` if it is
nonempty, every `U ∈ 𝒰` is a vertex cover of `G` of cardinality `k`, and for every `U ∈ 𝒰` and
every edge `v w` of `G` there exists `U' ∈ 𝒰` defending the attack on `v w` from `U`. -/
abbrev IsEternalVertexCoverClass (G : SimpleGraph V) (𝒰 : Set (Set V)) (k : ℕ∞) : Prop :=
  𝒰.Nonempty ∧
  (∀ U ∈ 𝒰, G.IsVertexCover U ∧ U.encard = k) ∧
  (∀ U ∈ 𝒰, ∀ v w, G.Adj v w → ∃ U' ∈ 𝒰, Defends G U U' v w)

/-- The *eternal vertex cover number* `evc(G)` of a simple graph `G`: the infimum of sizes of
eternal vertex cover classes of `G`. -/
noncomputable def eternalVertexCoverNum (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ∞) (_ : ∃ 𝒰 : Set (Set V), IsEternalVertexCoverClass G 𝒰 k), k

/-- `𝒰` is a *minimum eternal vertex cover class* of `G` if it is an eternal vertex cover class of
cardinality `eternalVertexCoverNum G`. -/
abbrev IsMinEternalVertexCoverClass (G : SimpleGraph V) (𝒰 : Set (Set V)) : Prop :=
  IsEternalVertexCoverClass G 𝒰 (eternalVertexCoverNum G)

/-- Characterization of `IsMinEternalVertexCoverClass`. -/
theorem isMinEternalVertexCoverClass_iff {𝒰 : Set (Set V)} :
    IsMinEternalVertexCoverClass G 𝒰 ↔ IsEternalVertexCoverClass G 𝒰 (eternalVertexCoverNum G) :=
  Iff.rfl

/-- Any eternal vertex cover class of size `k` gives an upper bound `evc(G) ≤ k`. -/
theorem IsEternalVertexCoverClass.eternalVertexCoverNum_le {𝒰 : Set (Set V)} {k : ℕ∞}
    (h : IsEternalVertexCoverClass G 𝒰 k) : eternalVertexCoverNum G ≤ k :=
  iInf₂_le k ⟨𝒰, h⟩

/-- Characterization of lower bounds on `eternalVertexCoverNum G`. -/
theorem le_eternalVertexCoverNum_iff {m : ℕ∞} :
    m ≤ eternalVertexCoverNum G ↔
      ∀ k : ℕ∞, ∀ 𝒰 : Set (Set V), IsEternalVertexCoverClass G 𝒰 k → m ≤ k := by
  simp [eternalVertexCoverNum]

/-- The singleton family `{Set.univ}` is always an eternal vertex cover class of size
`ENat.card V`. -/
theorem isEternalVertexCoverClass_singleton_univ (G : SimpleGraph V) :
    IsEternalVertexCoverClass G {Set.univ} (ENat.card V) := by
  refine ⟨⟨Set.univ, rfl⟩, ?_, ?_⟩
  · rintro U rfl
    exact ⟨isVertexCover_univ, Set.encard_univ V⟩
  · rintro U rfl v w hadj
    exact ⟨Set.univ, rfl, defends_of_mem_both hadj (Set.mem_univ v) (Set.mem_univ w)⟩

/-- For every graph `G`, `evc(G) ≤ |V(G)|`. -/
theorem eternalVertexCoverNum_le_card (G : SimpleGraph V) :
    eternalVertexCoverNum G ≤ ENat.card V :=
  (isEternalVertexCoverClass_singleton_univ G).eternalVertexCoverNum_le

/-- On a finite vertex type, `eternalVertexCoverNum G` is finite (`≠ ⊤`). -/
theorem eternalVertexCoverNum_ne_top_of_finite [Finite V] (G : SimpleGraph V) :
    eternalVertexCoverNum G ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (eternalVertexCoverNum_le_card G)
  rw [ENat.card_eq_coe_natCard]
  exact ENat.natCast_ne_top _

/-- Every graph `G` admits an eternal vertex cover class attaining `eternalVertexCoverNum G`. -/
theorem eternalVertexCoverNum_exists (G : SimpleGraph V) :
    ∃ 𝒰 : Set (Set V), IsMinEternalVertexCoverClass G 𝒰 := by
  have hne : Nonempty {k : ℕ∞ // ∃ 𝒰 : Set (Set V), IsEternalVertexCoverClass G 𝒰 k} :=
    ⟨⟨ENat.card V, {Set.univ}, isEternalVertexCoverClass_singleton_univ G⟩⟩
  obtain ⟨s, hs⟩ := @ENat.exists_eq_iInf _ hne Subtype.val
  obtain ⟨𝒰, h𝒰⟩ := s.2
  have heq : s.1 = eternalVertexCoverNum G := by
    rw [hs, eternalVertexCoverNum]
    simp only [iInf_subtype]
  refine ⟨𝒰, ?_⟩
  rw [IsMinEternalVertexCoverClass, ← heq]
  exact h𝒰

/-- For every graph `G`, `vc(G) ≤ evc(G)`. -/
theorem vertexCoverNum_le_eternalVertexCoverNum (G : SimpleGraph V) :
    G.vertexCoverNum ≤ eternalVertexCoverNum G := by
  rw [le_eternalVertexCoverNum_iff]
  rintro k 𝒰 ⟨⟨U, hU⟩, hvc, -⟩
  obtain ⟨hUvc, hUcard⟩ := hvc U hU
  exact hUcard ▸ hUvc.vertexCoverNum_le

/-- Transport of an eternal vertex cover class along a graph isomorphism. -/
theorem IsEternalVertexCoverClass.map_iso {𝒰 : Set (Set V)} {k : ℕ∞} (e : G ≃g H)
    (h : IsEternalVertexCoverClass G 𝒰 k) :
    IsEternalVertexCoverClass H ((fun U ↦ e '' U) '' 𝒰) k := by
  obtain ⟨⟨U₀, hU₀⟩, hvc, hdef⟩ := h
  refine ⟨⟨e '' U₀, U₀, hU₀, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨U, hU, rfl⟩
    obtain ⟨hUvc, hUcard⟩ := hvc U hU
    exact ⟨(isVertexCover_image_iso e).mpr hUvc,
      by rw [e.injective.encard_image, hUcard]⟩
  · rintro _ ⟨U, hU, rfl⟩ v w hadj
    have hadj' : G.Adj (e.symm v) (e.symm w) := e.symm.map_adj_iff.mpr hadj
    obtain ⟨U', hU', hd⟩ := hdef U hU (e.symm v) (e.symm w) hadj'
    refine ⟨e '' U', ⟨U', hU', rfl⟩, ?_⟩
    simpa [e.apply_symm_apply] using hd.map_iso e

/-- Graph isomorphism invariance of `eternalVertexCoverNum`. -/
theorem eternalVertexCoverNum_congr (e : G ≃g H) :
    eternalVertexCoverNum G = eternalVertexCoverNum H := by
  refine le_antisymm ?_ ?_
  · obtain ⟨𝒰, h𝒰⟩ := eternalVertexCoverNum_exists H
    exact (h𝒰.map_iso e.symm).eternalVertexCoverNum_le
  · obtain ⟨𝒰, h𝒰⟩ := eternalVertexCoverNum_exists G
    exact (h𝒰.map_iso e).eternalVertexCoverNum_le

/-- If `G` has an edge `v w` such that no minimum vertex cover contains `w`, then
`vc(G) + 1 ≤ evc(G)`. -/
theorem vertexCoverNum_add_one_le_eternalVertexCoverNum_of_fixed_edge
    {v w : V} (hadj : G.Adj v w)
    (hno : ∀ U : Set V, G.IsVertexCover U → U.encard = G.vertexCoverNum → w ∉ U) :
    G.vertexCoverNum + 1 ≤ eternalVertexCoverNum G := by
  have hle := vertexCoverNum_le_eternalVertexCoverNum G
  have hne : eternalVertexCoverNum G ≠ G.vertexCoverNum := by
    intro heq
    obtain ⟨𝒰, ⟨U, hU⟩, hvc, hdef⟩ := eternalVertexCoverNum_exists G
    rw [heq] at hvc
    obtain ⟨U', hU', _, φ, _, hrange, _, u, hu⟩ := hdef U hU v w hadj
    obtain ⟨hUvc, hUcard⟩ := hvc U hU
    obtain ⟨hU'vc, hU'card⟩ := hvc U' hU'
    have hw_not_U : w ∉ U := hno U hUvc hUcard
    have hw_not_U' : w ∉ U' := hno U' hU'vc hU'card
    rcases hu with ⟨_, hφ⟩ | ⟨huw, _⟩
    · exact hw_not_U' (hrange ▸ ⟨u, hφ⟩)
    · exact hw_not_U (huw ▸ u.2)
  exact Order.add_one_le_of_lt (lt_of_le_of_ne hle hne.symm)

end EternalClass

section KlostermeyerMynhardt

variable {V : Type*}

/-- **Klostermeyer–Mynhardt upper bound** (2009): for every finite graph `G`,
`evc(G) ≤ 2 * vc(G)`. Proved by choosing a minimum vertex cover `C`, taking a subset `A ⊆ C`
maximizing `|A| - |N(A) \ C|`, saturating `C \ A` into `(V \ C) \ N(A)` via Hall's marriage
theorem, and moving each attacked guard in `C \ A` along its matching edge. -/
theorem eternalVertexCoverNum_le_two_mul_vertexCoverNum [Finite V] (G : SimpleGraph V) :
    eternalVertexCoverNum G ≤ 2 * G.vertexCoverNum := by
  classical
  cases nonempty_fintype V
  obtain ⟨Cset, hCcard, hCvc⟩ := G.vertexCoverNum_exists
  let C : Finset V := Cset.toFinset
  have hCcoe : (C : Set V) = Cset := Set.coe_toFinset Cset
  have hCvc' : G.IsVertexCover (C : Set V) := hCcoe ▸ hCvc
  have hCenc : (C.card : ℕ∞) = G.vertexCoverNum := by
    rw [← Set.encard_coe_eq_coe_finsetCard, hCcoe, hCcard]
  let outside : Finset V := Finset.univ \ C
  let nbr : Finset V → Finset V :=
    fun S ↦ outside.filter (fun y ↦ ∃ x ∈ S, G.Adj x y)
  -- Maximize `|S| + |outside \ nbr S|` over subsets `S ⊆ C`.
  let score : Finset V → ℕ := fun S ↦ S.card + (outside \ nbr S).card
  have hne_pow : C.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset C⟩
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image C.powerset score hne_pow
  have hAC : A ⊆ C := Finset.mem_powerset.mp hA_mem
  let B : Finset V := nbr A
  have hB_sub : B ⊆ outside := Finset.filter_subset _ _
  have hB_le_A : B.card ≤ A.card := by
    have h0 := hA_max ∅ (Finset.empty_mem_powerset C)
    have hnbr0 : nbr ∅ = ∅ := by ext y; simp [nbr]
    have hBcard : (outside \ B).card + B.card = outside.card :=
      Finset.card_sdiff_add_card_eq_card hB_sub
    dsimp [score] at h0
    rw [hnbr0, Finset.sdiff_empty] at h0
    change 0 + outside.card ≤ A.card + (outside \ B).card at h0
    omega
  let C' : Finset V := C \ A
  let R : Finset V := outside \ B
  -- Hall's marriage condition from `C'` into `R`.
  have hHall : ∀ X : Finset C',
      X.card ≤ (X.biUnion fun c ↦ R.filter (fun y ↦ G.Adj c.1 y)).card := by
    intro X
    let Xv : Finset V := X.image Subtype.val
    have hXv_sub : Xv ⊆ C' := by
      intro x hx
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
      exact c.2
    have hXv_disj : Disjoint A Xv :=
      Finset.disjoint_of_subset_right hXv_sub disjoint_sdiff_self_right
    have hAX_mem : A ∪ Xv ∈ C.powerset :=
      Finset.mem_powerset.mpr (Finset.union_subset hAC (hXv_sub.trans Finset.sdiff_subset))
    have hmax := hA_max (A ∪ Xv) hAX_mem
    have hcard_AX : (A ∪ Xv).card = A.card + Xv.card := Finset.card_union_of_disjoint hXv_disj
    have hXv_card : Xv.card = X.card := Finset.card_image_of_injective X Subtype.val_injective
    let N_X : Finset V := X.biUnion fun c ↦ R.filter (fun y ↦ G.Adj c.1 y)
    have hnbr_eq : nbr (A ∪ Xv) = B ∪ N_X := by
      ext y
      simp only [nbr, B, N_X, R, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_biUnion, Xv, Finset.mem_image]
      constructor
      · rintro ⟨hy_out, x, hxA | ⟨c, hcX, rfl⟩, hadj⟩
        · exact Or.inl ⟨hy_out, x, hxA, hadj⟩
        · by_cases hyB : ∃ a ∈ A, G.Adj a y
          · exact Or.inl ⟨hy_out, hyB⟩
          · exact Or.inr ⟨c, hcX, ⟨hy_out, fun h ↦ hyB h.2⟩, hadj⟩
      · rintro (⟨hy_out, x, hxA, hadj⟩ | ⟨c, hcX, ⟨hy_out, _⟩, hadj⟩)
        · exact ⟨hy_out, x, Or.inl hxA, hadj⟩
        · exact ⟨hy_out, c.1, Or.inr ⟨c, hcX, rfl⟩, hadj⟩
    have hB_disj_NX : Disjoint B N_X := by
      rw [Finset.disjoint_left]
      intro y hyB hyNX
      obtain ⟨_, _, hyR⟩ := Finset.mem_biUnion.mp hyNX
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyR).1).2 hyB
    have hBNX_sub : B ∪ N_X ⊆ outside := by
      refine Finset.union_subset hB_sub ?_
      intro y hy
      obtain ⟨_, _, hyR⟩ := Finset.mem_biUnion.mp hy
      exact Finset.sdiff_subset (Finset.mem_filter.mp hyR).1
    have h1 : (outside \ (B ∪ N_X)).card + (B ∪ N_X).card = outside.card :=
      Finset.card_sdiff_add_card_eq_card hBNX_sub
    have h2 : (outside \ B).card + B.card = outside.card :=
      Finset.card_sdiff_add_card_eq_card hB_sub
    have h3 : (B ∪ N_X).card = B.card + N_X.card := Finset.card_union_of_disjoint hB_disj_NX
    dsimp [score] at hmax
    rw [hcard_AX, hXv_card, hnbr_eq] at hmax
    change A.card + X.card + (outside \ (B ∪ N_X)).card ≤ A.card + (outside \ B).card at hmax
    change X.card ≤ N_X.card
    omega
  obtain ⟨f₀, hf₀_inj, hf₀_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun c : C' ↦ R.filter (fun y ↦ G.Adj c.1 y))).mp hHall
  -- Define the eternal vertex cover class of all configurations `C ∪ B ∪ f(C')`.
  let ValidMatch : (C' → V) → Prop :=
    fun f ↦ Function.Injective f ∧ ∀ c : C', f c ∈ R ∧ G.Adj c.1 (f c)
  let mkCfg : (C' → V) → Set V :=
    fun f ↦ (C : Set V) ∪ (B : Set V) ∪ Set.range f
  let 𝒰 : Set (Set V) := {U | ∃ f, ValidMatch f ∧ U = mkCfg f}
  have hf₀_valid : ValidMatch f₀ :=
    ⟨hf₀_inj, fun c ↦ Finset.mem_filter.mp (hf₀_mem c)⟩
  let k : ℕ := C.card + B.card + C'.card
  have hk_le : k ≤ 2 * C.card := by
    have hAC_card : C'.card + A.card = C.card := Finset.card_sdiff_add_card_eq_card hAC
    omega
  have h𝒰_class : IsEternalVertexCoverClass G 𝒰 (k : ℕ∞) := by
    refine ⟨⟨mkCfg f₀, f₀, hf₀_valid, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      refine ⟨hCvc'.subset (Set.subset_union_left.trans Set.subset_union_left), ?_⟩
      have hdisj_CB : Disjoint (C : Set V) (B : Set V) := by
        rw [Set.disjoint_left]
        intro x hxC hxB
        exact (Finset.mem_sdiff.mp (hB_sub hxB)).2 hxC
      have hdisj_CBR : Disjoint ((C : Set V) ∪ (B : Set V)) (Set.range f) := by
        rw [Set.disjoint_left]
        rintro x (hxC | hxB) ⟨c, rfl⟩
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hf.2 c).1).1).2 hxC
        · exact (Finset.mem_sdiff.mp (hf.2 c).1).2 hxB
      rw [Set.encard_union_eq hdisj_CBR, Set.encard_union_eq hdisj_CB,
        Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard,
        hf.1.encard_range, ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card,
        Fintype.card_coe]
      norm_cast
    · rintro _ ⟨f, hf, rfl⟩ v w hadj
      by_cases hv : v ∈ mkCfg f <;> by_cases hw : w ∈ mkCfg f
      · exact ⟨mkCfg f, ⟨f, hf, rfl⟩, defends_of_mem_both hadj hv hw⟩
      · -- `v ∈ mkCfg f` and `w ∉ mkCfg f`, so `v ∈ C'` and `w ∈ R \ range f`.
        have hwC : w ∉ C := fun h ↦ hw (Or.inl (Or.inl h))
        have hwB : w ∉ B := fun h ↦ hw (Or.inl (Or.inr h))
        have hwR : w ∈ R :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwC⟩, hwB⟩
        have hvC : v ∈ C := (hCvc' hadj).resolve_right hwC
        have hvA : v ∉ A := fun hvA ↦ hwB (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwC⟩, v, hvA, hadj⟩)
        have hvC' : v ∈ C' := Finset.mem_sdiff.mpr ⟨hvC, hvA⟩
        let cv : C' := ⟨v, hvC'⟩
        let f' : C' → V := Function.update f cv w
        have hf'_valid : ValidMatch f' := by
          refine ⟨?_, fun c ↦ ?_⟩
          · intro a b hab
            dsimp [f'] at hab
            by_cases ha : a = cv <;> by_cases hb : b = cv
            · exact ha.trans hb.symm
            · subst ha
              rw [Function.update_self, Function.update_of_ne hb] at hab
              exact (hw (Or.inr ⟨b, hab.symm⟩)).elim
            · subst hb
              rw [Function.update_of_ne ha, Function.update_self] at hab
              exact (hw (Or.inr ⟨a, hab⟩)).elim
            · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
              exact hf.1 hab
          · by_cases hc : c = cv
            · subst hc; simpa [f'] using ⟨hwR, hadj⟩
            · simpa [f', hc] using hf.2 c
        refine ⟨mkCfg f', ⟨f', hf'_valid, rfl⟩, ?_⟩
        -- Defense: `v ↦ w`, `f cv ↦ v`, all other vertices stay fixed.
        let φ : ↑(mkCfg f) → V := fun x ↦
          if x.1 = v then w else if x.1 = f cv then v else x.1
        have hfv_ne_v : f cv ≠ v := ((hf.2 cv).2).ne.symm
        have hfv_mem : f cv ∈ mkCfg f := Or.inr ⟨cv, rfl⟩
        refine ⟨hadj, φ, ?_, ?_, ?_, ⟨v, hv⟩, Or.inl ⟨rfl, by simp [φ]⟩⟩
        · intro a b hab
          dsimp [φ] at hab
          by_cases ha1 : a.1 = v <;> by_cases hb1 : b.1 = v
          · exact Subtype.ext (ha1.trans hb1.symm)
          · by_cases hb2 : b.1 = f cv
            · simp only [ha1, hb1, ↓reduceIte] at hab
              simp only [hb2, ↓reduceIte] at hab
              exact (hw (hab ▸ hv)).elim
            · simp only [ha1, hb1, ↓reduceIte] at hab
              simp only [hb2, ↓reduceIte] at hab
              exact (hw (hab ▸ b.2)).elim
          · by_cases ha2 : a.1 = f cv
            · simp only [ha1, hb1, ↓reduceIte] at hab
              simp only [ha2, ↓reduceIte] at hab
              exact (hw (hab.symm ▸ hv)).elim
            · simp only [ha1, hb1, ↓reduceIte] at hab
              simp only [ha2, ↓reduceIte] at hab
              exact (hw (hab.symm ▸ a.2)).elim
          · by_cases ha2 : a.1 = f cv <;> by_cases hb2 : b.1 = f cv
            · exact Subtype.ext (ha2.trans hb2.symm)
            · simp only [ha1, hb1, ↓reduceIte] at hab
              simp only [ha2, hb2, ↓reduceIte] at hab
              exact (hb1 hab.symm).elim
            · simp only [ha1, hb1, ↓reduceIte] at hab
              simp only [ha2, hb2, ↓reduceIte] at hab
              exact (ha1 hab).elim
            · simp only [ha1, hb1, ↓reduceIte] at hab
              simp only [ha2, hb2, ↓reduceIte] at hab
              exact Subtype.ext hab
        · ext y
          simp only [Set.mem_range, Subtype.exists]
          constructor
          · rintro ⟨x, hx, rfl⟩
            dsimp [φ]
            split_ifs with h1 h2
            · exact Or.inr ⟨cv, by simp [f']⟩
            · exact Or.inl (Or.inl hvC)
            · rcases hx with (hxC | hxB) | ⟨c, rfl⟩
              · exact Or.inl (Or.inl hxC)
              · exact Or.inl (Or.inr hxB)
              · have hcne : c ≠ cv := fun hc ↦ h2 (congrArg f hc)
                exact Or.inr ⟨c, by simp [f', hcne]⟩
          · rintro ((hyC | hyB) | ⟨c, rfl⟩)
            · by_cases hyv : y = v
              · subst hyv
                exact ⟨f cv, hfv_mem, by simp [φ, hfv_ne_v]⟩
              · have hyne : y ≠ f cv := fun h ↦
                  (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hf.2 cv).1).1).2 (h ▸ hyC)
                exact ⟨y, Or.inl (Or.inl hyC), by simp [φ, hyv, hyne]⟩
            · have hyv : y ≠ v := fun h ↦
                (Finset.mem_sdiff.mp (hB_sub hyB)).2 (h ▸ hvC)
              have hyne : y ≠ f cv := fun h ↦
                (Finset.mem_sdiff.mp (hf.2 cv).1).2 (h ▸ hyB)
              exact ⟨y, Or.inl (Or.inr hyB), by simp [φ, hyv, hyne]⟩
            · by_cases hc : c = cv
              · subst hc
                exact ⟨v, hv, by simp [φ, f']⟩
              · have hfc_ne_v : f c ≠ v := fun h ↦
                  (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hf.2 c).1).1).2 (h ▸ hvC)
                have hfc_ne_fv : f c ≠ f cv := fun h ↦ hc (hf.1 h)
                exact ⟨f c, Or.inr ⟨c, rfl⟩, by simp [φ, f', hc, hfc_ne_v, hfc_ne_fv]⟩
        · intro x
          dsimp [φ]
          split_ifs with h1 h2
          · exact Or.inr (h1 ▸ hadj)
          · exact Or.inr (h2 ▸ ((hf.2 cv).2).symm)
          · exact Or.inl rfl
      · -- Symmetric case: `w ∈ mkCfg f` and `v ∉ mkCfg f`.
        have hvC : v ∉ C := fun h ↦ hv (Or.inl (Or.inl h))
        have hvB : v ∉ B := fun h ↦ hv (Or.inl (Or.inr h))
        have hvR : v ∈ R :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvC⟩, hvB⟩
        have hwC : w ∈ C := (hCvc' hadj).resolve_left hvC
        have hwA : w ∉ A := fun hwA ↦ hvB (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvC⟩, w, hwA, hadj.symm⟩)
        have hwC' : w ∈ C' := Finset.mem_sdiff.mpr ⟨hwC, hwA⟩
        let cw : C' := ⟨w, hwC'⟩
        let f' : C' → V := Function.update f cw v
        have hf'_valid : ValidMatch f' := by
          refine ⟨?_, fun c ↦ ?_⟩
          · intro a b hab
            dsimp [f'] at hab
            by_cases ha : a = cw <;> by_cases hb : b = cw
            · exact ha.trans hb.symm
            · subst ha
              rw [Function.update_self, Function.update_of_ne hb] at hab
              exact (hv (Or.inr ⟨b, hab.symm⟩)).elim
            · subst hb
              rw [Function.update_of_ne ha, Function.update_self] at hab
              exact (hv (Or.inr ⟨a, hab⟩)).elim
            · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
              exact hf.1 hab
          · by_cases hc : c = cw
            · subst hc; simpa [f'] using ⟨hvR, hadj.symm⟩
            · simpa [f', hc] using hf.2 c
        refine ⟨mkCfg f', ⟨f', hf'_valid, rfl⟩, ?_⟩
        let φ : ↑(mkCfg f) → V := fun x ↦
          if x.1 = w then v else if x.1 = f cw then w else x.1
        have hfw_ne_w : f cw ≠ w := ((hf.2 cw).2).ne.symm
        have hfw_mem : f cw ∈ mkCfg f := Or.inr ⟨cw, rfl⟩
        refine ⟨hadj, φ, ?_, ?_, ?_, ⟨w, hw⟩, Or.inr ⟨rfl, by simp [φ]⟩⟩
        · intro a b hab
          dsimp [φ] at hab
          by_cases ha1 : a.1 = w <;> by_cases hb1 : b.1 = w
          · exact Subtype.ext (ha1.trans hb1.symm)
          · by_cases hb2 : b.1 = f cw
            · simp only [ha1, hb1, ↓reduceIte] at hab
              simp only [hb2, ↓reduceIte] at hab
              exact (hv (hab ▸ hw)).elim
            · simp only [ha1, hb1, ↓reduceIte] at hab
              simp only [hb2, ↓reduceIte] at hab
              exact (hv (hab ▸ b.2)).elim
          · by_cases ha2 : a.1 = f cw
            · simp only [ha1, hb1, ↓reduceIte] at hab
              simp only [ha2, ↓reduceIte] at hab
              exact (hv (hab.symm ▸ hw)).elim
            · simp only [ha1, hb1, ↓reduceIte] at hab
              simp only [ha2, ↓reduceIte] at hab
              exact (hv (hab.symm ▸ a.2)).elim
          · by_cases ha2 : a.1 = f cw <;> by_cases hb2 : b.1 = f cw
            · exact Subtype.ext (ha2.trans hb2.symm)
            · simp only [ha1, hb1, ↓reduceIte] at hab
              simp only [ha2, hb2, ↓reduceIte] at hab
              exact (hb1 hab.symm).elim
            · simp only [ha1, hb1, ↓reduceIte] at hab
              simp only [ha2, hb2, ↓reduceIte] at hab
              exact (ha1 hab).elim
            · simp only [ha1, hb1, ↓reduceIte] at hab
              simp only [ha2, hb2, ↓reduceIte] at hab
              exact Subtype.ext hab
        · ext y
          simp only [Set.mem_range, Subtype.exists]
          constructor
          · rintro ⟨x, hx, rfl⟩
            dsimp [φ]
            split_ifs with h1 h2
            · exact Or.inr ⟨cw, by simp [f']⟩
            · exact Or.inl (Or.inl hwC)
            · rcases hx with (hxC | hxB) | ⟨c, rfl⟩
              · exact Or.inl (Or.inl hxC)
              · exact Or.inl (Or.inr hxB)
              · have hcne : c ≠ cw := fun hc ↦ h2 (congrArg f hc)
                exact Or.inr ⟨c, by simp [f', hcne]⟩
          · rintro ((hyC | hyB) | ⟨c, rfl⟩)
            · by_cases hyw : y = w
              · subst hyw
                exact ⟨f cw, hfw_mem, by simp [φ, hfw_ne_w]⟩
              · have hyne : y ≠ f cw := fun h ↦
                  (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hf.2 cw).1).1).2 (h ▸ hyC)
                exact ⟨y, Or.inl (Or.inl hyC), by simp [φ, hyw, hyne]⟩
            · have hyw : y ≠ w := fun h ↦
                (Finset.mem_sdiff.mp (hB_sub hyB)).2 (h ▸ hwC)
              have hyne : y ≠ f cw := fun h ↦
                (Finset.mem_sdiff.mp (hf.2 cw).1).2 (h ▸ hyB)
              exact ⟨y, Or.inl (Or.inr hyB), by simp [φ, hyw, hyne]⟩
            · by_cases hc : c = cw
              · subst hc
                exact ⟨w, hw, by simp [φ, f']⟩
              · have hfc_ne_w : f c ≠ w := fun h ↦
                  (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hf.2 c).1).1).2 (h ▸ hwC)
                have hfc_ne_fw : f c ≠ f cw := fun h ↦ hc (hf.1 h)
                exact ⟨f c, Or.inr ⟨c, rfl⟩, by simp [φ, f', hc, hfc_ne_w, hfc_ne_fw]⟩
        · intro x
          dsimp [φ]
          split_ifs with h1 h2
          · exact Or.inr (h1 ▸ hadj.symm)
          · exact Or.inr (h2 ▸ ((hf.2 cw).2).symm)
          · exact Or.inl rfl
      · exact ((hCvc' hadj).elim (fun h ↦ hv (Or.inl (Or.inl h)))
          (fun h ↦ hw (Or.inl (Or.inl h)))).elim
  calc
    eternalVertexCoverNum G ≤ (k : ℕ∞) := h𝒰_class.eternalVertexCoverNum_le
    _ ≤ ((2 * C.card : ℕ) : ℕ∞) := by exact_mod_cast hk_le
    _ = 2 * (C.card : ℕ∞) := by push_cast; rfl
    _ = 2 * G.vertexCoverNum := by rw [hCenc]

end KlostermeyerMynhardt

section ElementaryBipartite

variable {V : Type*}

/-- A bipartite graph `G` with nonempty bipartition `V = A ∪ B` is *elementary* if it is connected
and every edge of `G` belongs to some perfect matching of `G`. -/
abbrev IsElementaryBipartite (G : SimpleGraph V) (A B : Set V) : Prop :=
  G.IsBipartiteWith A B ∧
  A ∪ B = Set.univ ∧
  A.Nonempty ∧
  B.Nonempty ∧
  G.Connected ∧
  ∀ ⦃v w : V⦄, G.Adj v w → ∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.Adj v w

/-- A perfect matching in a bipartite graph `G = (A ∪ B, E)` induces a bijection `A ≃ B` along
matching edges. -/
private noncomputable def perfectMatchingBipartiteEquiv {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    A ≃ B := by
  have hm := Subgraph.isPerfectMatching_iff.mp hM
  refine
    { toFun := fun a ↦
        ⟨(hm a.1).choose, hbip.mem_of_mem_adj a.2 (M.adj_sub (hm a.1).choose_spec.1)⟩
      invFun := fun b ↦
        ⟨(hm b.1).choose, hbip.mem_of_mem_adj' b.2 (M.adj_sub (hm b.1).choose_spec.1).symm⟩
      left_inv := fun a ↦ Subtype.ext <|
        ((hm (hm a.1).choose).choose_spec.2 a.1 (hm a.1).choose_spec.1.symm).symm
      right_inv := fun b ↦ Subtype.ext <|
        ((hm (hm b.1).choose).choose_spec.2 b.1 (hm b.1).choose_spec.1.symm).symm }

/-- **Lemma `lem:mini`** (Misra–Nandi 2023): if `G = (A ∪ B, E)` is a finite elementary bipartite
graph, then `evc(G) = vc(G) = |V(G)| / 2` (with `|V(G)|` even) and `{A, B}` is a minimum eternal
vertex cover class of `G`. -/
theorem elementary_evc_eq_vc_eq_half_card [Finite V] {G : SimpleGraph V} {A B : Set V}
    (helem : IsElementaryBipartite G A B) :
    eternalVertexCoverNum G = G.vertexCoverNum ∧
    G.vertexCoverNum = ((Nat.card V / 2 : ℕ) : ℕ∞) ∧
    2 * (Nat.card V / 2) = Nat.card V ∧
    IsMinEternalVertexCoverClass G {A, B} := by
  classical
  obtain ⟨hbip, huniv, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, hconn, hmatch⟩ := helem
  -- Since `G` is connected and `a₀ ≠ b₀`, there is an edge, hence a perfect matching `M₀`.
  have hab_ne : a₀ ≠ b₀ := hbip.disjoint.ne_of_mem ha₀ hb₀
  obtain ⟨p⟩ := hconn.preconnected a₀ b₀
  have hex_edge : ∃ x y, G.Adj x y := by
    cases p with
    | nil => exact (hab_ne rfl).elim
    | @cons _ w _ hadj _ => exact ⟨a₀, w, hadj⟩
  obtain ⟨x₀, y₀, hxy₀⟩ := hex_edge
  obtain ⟨M₀, hM₀, _⟩ := hmatch hxy₀
  let e₀ : A ≃ B := perfectMatchingBipartiteEquiv hbip hM₀
  have hA_eq_B : A.encard = B.encard := by
    rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq, ENat.card_congr e₀]
  have hAB_card : A.encard + B.encard = ENat.card V := by
    rw [← Set.encard_union_eq hbip.disjoint, huniv, Set.encard_univ]
  have hA_fin : A.Finite := Set.toFinite A
  have hA_nat : 2 * A.ncard = Nat.card V := by
    have h1 : (A.ncard : ℕ∞) + (A.ncard : ℕ∞) = (Nat.card V : ℕ∞) := by
      rw [hA_fin.cast_ncard_eq]
      calc
        A.encard + A.encard = A.encard + B.encard := by rw [hA_eq_B]
        _ = ENat.card V := hAB_card
        _ = (Nat.card V : ℕ∞) := ENat.card_eq_coe_natCard V
    have h2 : ((A.ncard + A.ncard : ℕ) : ℕ∞) = (Nat.card V : ℕ∞) := by
      push_cast; exact h1
    have h3 : A.ncard + A.ncard = Nat.card V := Nat.cast_injective h2
    omega
  have hhalf_eq : A.ncard = Nat.card V / 2 := by omega
  have heven : 2 * (Nat.card V / 2) = Nat.card V := by omega
  have hA_enc : A.encard = ((Nat.card V / 2 : ℕ) : ℕ∞) := by
    rw [← hA_fin.cast_ncard_eq, hhalf_eq]
  have hB_enc : B.encard = ((Nat.card V / 2 : ℕ) : ℕ∞) := by
    rw [← hA_eq_B, hA_enc]
  -- Lower bound `|V|/2 ≤ vc(G)`: any vertex cover picks at least one endpoint of every `M₀`-edge.
  have hvc_ge : ((Nat.card V / 2 : ℕ) : ℕ∞) ≤ G.vertexCoverNum := by
    obtain ⟨S, hScard, hSvc⟩ := G.vertexCoverNum_exists
    rw [← hScard, ← hA_enc]
    have hm₀ := Subgraph.isPerfectMatching_iff.mp hM₀
    let g : A → S := fun a ↦
      if ha : a.1 ∈ S then ⟨a.1, ha⟩
      else ⟨(e₀ a).1, (hSvc (M₀.adj_sub (hm₀ a.1).choose_spec.1)).resolve_left ha⟩
    have hg_inj : Function.Injective g := by
      intro a₁ a₂ hg
      dsimp [g] at hg
      by_cases h1 : a₁.1 ∈ S <;> by_cases h2 : a₂.1 ∈ S
      · simp only [h1, h2, ↓reduceDIte] at hg
        exact Subtype.ext (Subtype.mk.inj hg)
      · simp only [h1, h2, ↓reduceDIte] at hg
        exact (Set.disjoint_left.mp hbip.disjoint a₁.2
          (Subtype.mk.inj hg ▸ (e₀ a₂).2)).elim
      · simp only [h1, h2, ↓reduceDIte] at hg
        exact (Set.disjoint_left.mp hbip.disjoint a₂.2
          ((Subtype.mk.inj hg).symm ▸ (e₀ a₁).2)).elim
      · simp only [h1, h2, ↓reduceDIte] at hg
        exact e₀.injective (Subtype.ext (Subtype.mk.inj hg))
    rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
    exact ENat.card_le_card_of_injective hg_inj
  -- Both `A` and `B` are vertex covers.
  have hA_vc : G.IsVertexCover A := fun v w hadj ↦ by
    rcases hbip.mem_of_adj hadj with ⟨hv, _⟩ | ⟨_, hw⟩
    · exact Or.inl hv
    · exact Or.inr hw
  have hB_vc : G.IsVertexCover B := fun v w hadj ↦ by
    rcases hbip.mem_of_adj hadj with ⟨_, hw⟩ | ⟨hv, _⟩
    · exact Or.inr hw
    · exact Or.inl hv
  have hvc_eq : G.vertexCoverNum = ((Nat.card V / 2 : ℕ) : ℕ∞) :=
    le_antisymm (hA_enc ▸ hA_vc.vertexCoverNum_le) hvc_ge
  -- `{A, B}` is an eternal vertex cover class of size `|V| / 2`.
  have hclass : IsEternalVertexCoverClass G {A, B} ((Nat.card V / 2 : ℕ) : ℕ∞) := by
    refine ⟨⟨A, Or.inl rfl⟩, ?_, ?_⟩
    · intro U hU
      rcases hU with rfl | rfl
      · exact ⟨hA_vc, hA_enc⟩
      · exact ⟨hB_vc, hB_enc⟩
    · intro U hU v w hadj
      rcases hU with hUA | hUB
      · rw [hUA]
        obtain ⟨M, hM, hMvw⟩ := hmatch hadj
        let eM : A ≃ B := perfectMatchingBipartiteEquiv hbip hM
        have hm := Subgraph.isPerfectMatching_iff.mp hM
        refine ⟨B, Or.inr rfl, hadj, fun a ↦ (eM a).1,
          Subtype.val_injective.comp eM.injective, ?_, ?_, ?_⟩
        · ext x
          simp only [Set.mem_range]
          exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ (eM a).2, fun hx ↦ ⟨eM.symm ⟨x, hx⟩, by simp⟩⟩
        · intro a
          exact Or.inr (M.adj_sub (hm a.1).choose_spec.1)
        · rcases hbip.mem_of_adj hadj with ⟨hvA, _⟩ | ⟨_, hwA⟩
          · refine ⟨⟨v, hvA⟩, Or.inl ⟨rfl, ?_⟩⟩
            exact ((hm v).choose_spec.2 w hMvw).symm
          · refine ⟨⟨w, hwA⟩, Or.inr ⟨rfl, ?_⟩⟩
            exact ((hm w).choose_spec.2 v hMvw.symm).symm
      · rw [hUB]
        obtain ⟨M, hM, hMvw⟩ := hmatch hadj
        let eM : A ≃ B := perfectMatchingBipartiteEquiv hbip hM
        have hm := Subgraph.isPerfectMatching_iff.mp hM
        refine ⟨A, Or.inl rfl, hadj, fun b ↦ (eM.symm b).1,
          Subtype.val_injective.comp eM.symm.injective, ?_, ?_, ?_⟩
        · ext x
          simp only [Set.mem_range]
          exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ (eM.symm b).2, fun hx ↦ ⟨eM ⟨x, hx⟩, by simp⟩⟩
        · intro b
          exact Or.inr (M.adj_sub (hm b.1).choose_spec.1)
        · rcases hbip.mem_of_adj hadj with ⟨_, hwB⟩ | ⟨hvB, _⟩
          · refine ⟨⟨w, hwB⟩, Or.inr ⟨rfl, ?_⟩⟩
            exact ((hm w).choose_spec.2 v hMvw.symm).symm
          · refine ⟨⟨v, hvB⟩, Or.inl ⟨rfl, ?_⟩⟩
            exact ((hm v).choose_spec.2 w hMvw).symm
  have hevc_eq : eternalVertexCoverNum G = G.vertexCoverNum :=
    le_antisymm (hvc_eq.symm ▸ hclass.eternalVertexCoverNum_le)
      (vertexCoverNum_le_eternalVertexCoverNum G)
  refine ⟨hevc_eq, hvc_eq, heven, ?_⟩
  rw [IsMinEternalVertexCoverClass, hevc_eq, hvc_eq]
  exact hclass

end ElementaryBipartite

end Papers.arxiv_2504_04897
