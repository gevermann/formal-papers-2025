module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Mukherjee, Pritam Chandra Pramanik,
   "Combinatorial degree version of a generalized $\mathbb{Z}_p$-Tucker's lemma with a
   combinatorial proof", arXiv:2511.10319v1, https://arxiv.org/abs/2511.10319v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10319.Prelims
public import Mathlib.Algebra.Group.Action.Sum
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic

/-!
# Simplicial Joins of Pseudomanifolds and Group Actions

Formalizes pseudomanifold preservation and simplicial group action preservation under simplicial
join `K.join L` for Section 4 of arXiv:2511.10319:

- Preservation of weak pseudomanifolds (`IsWeakPseudomanifold.join`), closed weak pseudomanifolds
  (`IsClosedWeakPseudomanifold.join`), and strong pseudomanifolds (`IsPseudomanifold.join`) under
  simplicial join `K.join L` (including the `d₁ = 0` and `d₂ = 0` boundary/ridge cases).
- Preservation of simplicial group actions (`IsSimplicialAction.join`) and trivial simplex
  stabilizers (`HasTrivialSimplexStabilizers.join`) under diagonal `G`-actions on `α ⊕ β`.

## Source correspondence

- `Hopf-trace_JV_.tex`: `join` (L201–205), `G`-simplicial join
  (L389–390), pseudomanifold join claim inside proof of `p4.12` (L986).
-/

public section

open Finset TauCeti PreAbstractSimplicialComplex

namespace Papers.arxiv_2511_10319

/-! ### 1. Pseudomanifold Joins -/

section PseudomanifoldJoin

private lemma card_toLeft_add_card_toRight_eq {α β : Type*} (ω : Finset (α ⊕ β)) :
    ω.toLeft.card + ω.toRight.card = ω.card :=
  Finset.card_toLeft_add_card_toRight

private lemma encard_pair_le_two {γ : Type*} (a b : γ) : ({a, b} : Set γ).encard ≤ 2 :=
  (Set.encard_insert_le {b} a).trans (by simp [one_add_one_eq_two])

private lemma reflTransGen_map {X Y : Type*} {r : X → X → Prop} {s : Y → Y → Prop}
    (f : X → Y) (hf : ∀ ⦃a b⦄, r a b → s (f a) (f b)) {a b : X}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen s (f a) (f b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d _ hcd ih => exact Relation.ReflTransGen.tail ih (hf hcd)

private lemma isPure_join {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {d₁ d₂ : ℕ}
    (hKp : K.toPreAbstractSimplicialComplex.IsPure d₁)
    (hLp : L.toPreAbstractSimplicialComplex.IsPure d₂)
    (hneK : Nonempty (K.RealizationCell d₁)) (hneL : Nonempty (L.RealizationCell d₂)) :
    (K.join L).toPreAbstractSimplicialComplex.IsPure (d₁ + d₂ + 1) := by
  rw [PreAbstractSimplicialComplex.isPure_iff]
  intro ω hω
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_join_iff] at hω
  obtain ⟨_, hl, hr⟩ := hω
  obtain ⟨σ, hσK, hlσ, hσc⟩ : ∃ σ ∈ K, ω.toLeft ⊆ σ ∧ σ.card = d₁ + 1 := by
    rcases hl with hl0 | hlK
    · obtain ⟨⟨⟨σ, hσK⟩, hσc⟩⟩ := hneK
      exact ⟨σ, hσK, hl0 ▸ Finset.empty_subset σ, hσc⟩
    · exact hKp.exists_coface hlK
  obtain ⟨τ, hτL, hrτ, hτc⟩ : ∃ τ ∈ L, ω.toRight ⊆ τ ∧ τ.card = d₂ + 1 := by
    rcases hr with hr0 | hrL
    · obtain ⟨⟨⟨τ, hτL⟩, hτc⟩⟩ := hneL
      exact ⟨τ, hτL, hr0 ▸ Finset.empty_subset τ, hτc⟩
    · exact hLp.exists_coface hrL
  refine ⟨σ.disjSum τ, AbstractSimplicialComplex.disjSum_mem_join hσK hτL, ?_, ?_⟩
  · rw [Finset.subset_disjSum]; exact ⟨hlσ, hrτ⟩
  · rw [Finset.card_disjSum, hσc, hτc]; omega

private lemma ridge_join_cases {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {d₁ d₂ : ℕ}
    (hKp : K.toPreAbstractSimplicialComplex.IsPure d₁)
    (hLp : L.toPreAbstractSimplicialComplex.IsPure d₂)
    {ρ : Finset (α ⊕ β)}
    (hρ : (K.join L).toPreAbstractSimplicialComplex.IsRidge (d₁ + d₂ + 1) ρ) :
    (ρ.toLeft.card = d₁ ∧ ρ.toRight.card = d₂ + 1) ∨
      (ρ.toLeft.card = d₁ + 1 ∧ ρ.toRight.card = d₂) := by
  rw [PreAbstractSimplicialComplex.isRidge_iff] at hρ
  obtain ⟨hρmem, hρc⟩ := hρ
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_join_iff] at hρmem
  obtain ⟨_, hl, hr⟩ := hρmem
  have hlc : ρ.toLeft.card ≤ d₁ + 1 := by
    rcases hl with hl0 | hlK; · simp [hl0]
    · exact hKp.card_le hlK
  have hrc : ρ.toRight.card ≤ d₂ + 1 := by
    rcases hr with hr0 | hrL; · simp [hr0]
    · exact hLp.card_le hrL
  have hsum := card_toLeft_add_card_toRight_eq ρ
  omega

private lemma encard_incidentFacets_join_left {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {d₁ d₂ : ℕ}
    (hKw : K.IsWeakPseudomanifold d₁) (hLw : L.IsWeakPseudomanifold d₂)
    (h0K : d₁ = 0 → ∃ u v : α, u ≠ v ∧ K.faces = {{u}, {v}})
    {ρ : Finset (α ⊕ β)}
    (hρ : (K.join L).toPreAbstractSimplicialComplex.IsRidge (d₁ + d₂ + 1) ρ)
    (hlc : ρ.toLeft.card = d₁) (hrc : ρ.toRight.card = d₂ + 1) :
    ((K.join L).toPreAbstractSimplicialComplex.incidentFacets (d₁ + d₂ + 1) ρ).encard ≤ 2 := by
  classical
  rw [AbstractSimplicialComplex.isWeakPseudomanifold_iff,
    PreAbstractSimplicialComplex.isWeakPseudomanifold_iff] at hKw hLw
  rw [PreAbstractSimplicialComplex.isRidge_iff] at hρ
  obtain ⟨_, hl, hr⟩ := AbstractSimplicialComplex.mem_join_iff.mp hρ.1
  have hrL : ρ.toRight ∈ L := hr.resolve_left fun hr0 ↦ by simp [hr0] at hrc
  have hsub_eq : ∀ {ω : Finset (α ⊕ β)},
      ω ∈ (K.join L).toPreAbstractSimplicialComplex.incidentFacets (d₁ + d₂ + 1) ρ →
      ω.toRight = ρ.toRight ∧ ω.toLeft ∈ K ∧ ω.toLeft.card = d₁ + 1 := by
    intro ω hω
    rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff] at hω
    obtain ⟨hωmem, hρω, hωc⟩ := hω
    obtain ⟨_, hωl, hωr⟩ := AbstractSimplicialComplex.mem_join_iff.mp hωmem
    have hωlc : ω.toLeft.card ≤ d₁ + 1 := by
      rcases hωl with hl0 | hlK'; · simp [hl0]
      · exact hKw.1.card_le hlK'
    have hωrc : ω.toRight.card ≤ d₂ + 1 := by
      rcases hωr with hr0 | hrL'; · simp [hr0]
      · exact hLw.1.card_le hrL'
    have hsum := card_toLeft_add_card_toRight_eq ω
    have hreq : ω.toRight = ρ.toRight :=
      (Finset.eq_of_subset_of_card_le (Finset.toRight_subset_toRight hρω) (by omega)).symm
    have hωl_ne : ω.toLeft ≠ ∅ := fun hl0 ↦ by
      rw [hl0, Finset.card_empty, hreq, hrc] at hsum; omega
    exact ⟨hreq, hωl.resolve_left hωl_ne, by omega⟩
  rcases Nat.eq_zero_or_pos d₁ with rfl | hd₁
  · obtain ⟨u, v, _, hKfaces⟩ := h0K rfl
    have hsub : (K.join L).toPreAbstractSimplicialComplex.incidentFacets (0 + d₂ + 1) ρ ⊆
        {({u} : Finset α).disjSum ρ.toRight, ({v} : Finset α).disjSum ρ.toRight} := by
      intro ω hω
      obtain ⟨hreq, hωlK, _⟩ := hsub_eq hω
      have hωlf : ω.toLeft ∈ K.faces := hωlK
      rw [hKfaces, Set.mem_insert_iff, Set.mem_singleton_iff] at hωlf
      rw [Set.mem_insert_iff, Set.mem_singleton_iff, ← Finset.toLeft_disjSum_toRight (u := ω),
        hreq]
      rcases hωlf with h1 | h2
      · exact Or.inl (by rw [h1])
      · exact Or.inr (by rw [h2])
    exact (Set.encard_mono hsub).trans (encard_pair_le_two _ _)
  · have hlK : ρ.toLeft ∈ K := hl.resolve_left fun hl0 ↦ by simp [hl0] at hlc; omega
    have hridgeK : K.toPreAbstractSimplicialComplex.IsRidge d₁ ρ.toLeft :=
      (PreAbstractSimplicialComplex.isRidge_iff).mpr ⟨hlK, hlc⟩
    let emb : Finset α ↪ Finset (α ⊕ β) :=
      ⟨fun σ ↦ σ.disjSum ρ.toRight, fun _ _ h ↦ (Finset.disjSum_inj.mp h).1⟩
    have hsub : (K.join L).toPreAbstractSimplicialComplex.incidentFacets (d₁ + d₂ + 1) ρ ⊆
        emb '' (K.toPreAbstractSimplicialComplex.incidentFacets d₁ ρ.toLeft) := by
      intro ω hω
      obtain ⟨hreq, hωlK, hωlc⟩ := hsub_eq hω
      have hρω' : ρ ⊆ ω := (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hω).2.1
      refine ⟨ω.toLeft, (PreAbstractSimplicialComplex.mem_incidentFacets_iff).mpr
        ⟨hωlK, Finset.toLeft_subset_toLeft hρω', hωlc⟩, ?_⟩
      change ω.toLeft.disjSum ρ.toRight = ω
      rw [← hreq, Finset.toLeft_disjSum_toRight]
    exact (Set.encard_mono hsub).trans ((emb.injective.encard_image _).le.trans (hKw.2 hridgeK))

private lemma encard_incidentFacets_join_right {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {d₁ d₂ : ℕ}
    (hKw : K.IsWeakPseudomanifold d₁) (hLw : L.IsWeakPseudomanifold d₂)
    (h0L : d₂ = 0 → ∃ u v : β, u ≠ v ∧ L.faces = {{u}, {v}})
    {ρ : Finset (α ⊕ β)}
    (hρ : (K.join L).toPreAbstractSimplicialComplex.IsRidge (d₁ + d₂ + 1) ρ)
    (hlc : ρ.toLeft.card = d₁ + 1) (hrc : ρ.toRight.card = d₂) :
    ((K.join L).toPreAbstractSimplicialComplex.incidentFacets (d₁ + d₂ + 1) ρ).encard ≤ 2 := by
  classical
  rw [AbstractSimplicialComplex.isWeakPseudomanifold_iff,
    PreAbstractSimplicialComplex.isWeakPseudomanifold_iff] at hKw hLw
  rw [PreAbstractSimplicialComplex.isRidge_iff] at hρ
  obtain ⟨_, hl, hr⟩ := AbstractSimplicialComplex.mem_join_iff.mp hρ.1
  have hlK : ρ.toLeft ∈ K := hl.resolve_left fun hl0 ↦ by simp [hl0] at hlc
  have hsub_eq : ∀ {ω : Finset (α ⊕ β)},
      ω ∈ (K.join L).toPreAbstractSimplicialComplex.incidentFacets (d₁ + d₂ + 1) ρ →
      ω.toLeft = ρ.toLeft ∧ ω.toRight ∈ L ∧ ω.toRight.card = d₂ + 1 := by
    intro ω hω
    rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff] at hω
    obtain ⟨hωmem, hρω, hωc⟩ := hω
    obtain ⟨_, hωl, hωr⟩ := AbstractSimplicialComplex.mem_join_iff.mp hωmem
    have hωlc : ω.toLeft.card ≤ d₁ + 1 := by
      rcases hωl with hl0 | hlK'; · simp [hl0]
      · exact hKw.1.card_le hlK'
    have hωrc : ω.toRight.card ≤ d₂ + 1 := by
      rcases hωr with hr0 | hrL'; · simp [hr0]
      · exact hLw.1.card_le hrL'
    have hsum := card_toLeft_add_card_toRight_eq ω
    have hleq : ω.toLeft = ρ.toLeft :=
      (Finset.eq_of_subset_of_card_le (Finset.toLeft_subset_toLeft hρω) (by omega)).symm
    have hωr_ne : ω.toRight ≠ ∅ := fun hr0 ↦ by
      rw [hr0, Finset.card_empty, hleq, hlc] at hsum; omega
    exact ⟨hleq, hωr.resolve_left hωr_ne, by omega⟩
  rcases Nat.eq_zero_or_pos d₂ with rfl | hd₂
  · obtain ⟨u, v, _, hLfaces⟩ := h0L rfl
    have hsub : (K.join L).toPreAbstractSimplicialComplex.incidentFacets (d₁ + 0 + 1) ρ ⊆
        {ρ.toLeft.disjSum ({u} : Finset β), ρ.toLeft.disjSum ({v} : Finset β)} := by
      intro ω hω
      obtain ⟨hleq, hωrL, _⟩ := hsub_eq hω
      have hωrf : ω.toRight ∈ L.faces := hωrL
      rw [hLfaces, Set.mem_insert_iff, Set.mem_singleton_iff] at hωrf
      rw [Set.mem_insert_iff, Set.mem_singleton_iff, ← Finset.toLeft_disjSum_toRight (u := ω),
        hleq]
      rcases hωrf with h1 | h2
      · exact Or.inl (by rw [h1])
      · exact Or.inr (by rw [h2])
    exact (Set.encard_mono hsub).trans (encard_pair_le_two _ _)
  · have hrL : ρ.toRight ∈ L := hr.resolve_left fun hr0 ↦ by simp [hr0] at hrc; omega
    have hridgeL : L.toPreAbstractSimplicialComplex.IsRidge d₂ ρ.toRight :=
      (PreAbstractSimplicialComplex.isRidge_iff).mpr ⟨hrL, hrc⟩
    let emb : Finset β ↪ Finset (α ⊕ β) :=
      ⟨fun τ ↦ ρ.toLeft.disjSum τ, fun _ _ h ↦ (Finset.disjSum_inj.mp h).2⟩
    have hsub : (K.join L).toPreAbstractSimplicialComplex.incidentFacets (d₁ + d₂ + 1) ρ ⊆
        emb '' (L.toPreAbstractSimplicialComplex.incidentFacets d₂ ρ.toRight) := by
      intro ω hω
      obtain ⟨hleq, hωrL, hωrc⟩ := hsub_eq hω
      have hρω' : ρ ⊆ ω := (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hω).2.1
      refine ⟨ω.toRight, (PreAbstractSimplicialComplex.mem_incidentFacets_iff).mpr
        ⟨hωrL, Finset.toRight_subset_toRight hρω', hωrc⟩, ?_⟩
      change ρ.toLeft.disjSum ω.toRight = ω
      rw [← hleq, Finset.toLeft_disjSum_toRight]
    exact (Set.encard_mono hsub).trans ((emb.injective.encard_image _).le.trans (hLw.2 hridgeL))

/-- The simplicial join of a weak `d₁`-pseudomanifold `K` and a weak `d₂`-pseudomanifold `L`
(with nonempty top cells and two-point `0`-dimensional factors) is a weak `(d₁ + d₂ + 1)`-
pseudomanifold. -/
theorem IsWeakPseudomanifold.join {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {d₁ d₂ : ℕ}
    (hK : K.IsWeakPseudomanifold d₁) (hL : L.IsWeakPseudomanifold d₂)
    (hneK : Nonempty (K.RealizationCell d₁)) (hneL : Nonempty (L.RealizationCell d₂))
    (h0K : d₁ = 0 → ∃ u v : α, u ≠ v ∧ K.faces = {{u}, {v}})
    (h0L : d₂ = 0 → ∃ u v : β, u ≠ v ∧ L.faces = {{u}, {v}}) :
    (K.join L).IsWeakPseudomanifold (d₁ + d₂ + 1) := by
  have hKp := (AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp hK).isPure
  have hLp := (AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp hL).isPure
  rw [AbstractSimplicialComplex.isWeakPseudomanifold_iff,
    PreAbstractSimplicialComplex.isWeakPseudomanifold_iff]
  refine ⟨isPure_join hKp hLp hneK hneL, fun ρ hρ ↦ ?_⟩
  rcases ridge_join_cases hKp hLp hρ with ⟨hlc, hrc⟩ | ⟨hlc, hrc⟩
  · exact encard_incidentFacets_join_left hK hL h0K hρ hlc hrc
  · exact encard_incidentFacets_join_right hK hL h0L hρ hlc hrc

private lemma not_isBoundaryRidge_join_left {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {d₁ d₂ : ℕ}
    (hKc : K.IsClosedWeakPseudomanifold d₁) (hLw : L.IsWeakPseudomanifold d₂)
    (h0K : d₁ = 0 → ∃ u v : α, u ≠ v ∧ K.faces = {{u}, {v}})
    {ρ : Finset (α ⊕ β)}
    (hρ : (K.join L).toPreAbstractSimplicialComplex.IsRidge (d₁ + d₂ + 1) ρ)
    (hlc : ρ.toLeft.card = d₁) (hrc : ρ.toRight.card = d₂ + 1) :
    ¬ (K.join L).toPreAbstractSimplicialComplex.IsBoundaryRidge (d₁ + d₂ + 1) ρ := by
  rw [AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff] at hKc
  rw [PreAbstractSimplicialComplex.isBoundaryRidge_iff]
  rintro ⟨_, hbdry⟩
  rw [PreAbstractSimplicialComplex.isRidge_iff] at hρ
  obtain ⟨_, hl, hr⟩ := AbstractSimplicialComplex.mem_join_iff.mp hρ.1
  have hrL : ρ.toRight ∈ L := hr.resolve_left fun hr0 ↦ by simp [hr0] at hrc
  have h2 : ((K.join L).toPreAbstractSimplicialComplex.incidentFacets (d₁ + d₂ + 1) ρ).encard =
      2 := by
    rcases Nat.eq_zero_or_pos d₁ with rfl | hd₁
    · obtain ⟨u, v, huv, hKfaces⟩ := h0K rfl
      have huK : ({u} : Finset α) ∈ K := by
        change ({u} : Finset α) ∈ K.faces; rw [hKfaces]; exact Set.mem_insert _ _
      have hvK : ({v} : Finset α) ∈ K := by
        change ({v} : Finset α) ∈ K.faces
        rw [hKfaces]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      have hρl0 : ρ.toLeft = ∅ := Finset.card_eq_zero.mp hlc
      have hρ_eq : ρ = (∅ : Finset α).disjSum ρ.toRight := by
        rw [← hρl0, Finset.toLeft_disjSum_toRight]
      have hsub :
          {({u} : Finset α).disjSum ρ.toRight, ({v} : Finset α).disjSum ρ.toRight} ⊆
            (K.join L).toPreAbstractSimplicialComplex.incidentFacets (0 + d₂ + 1) ρ := by
        intro ω hω
        rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff]
        rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
        rcases hω with rfl | rfl
        · refine ⟨AbstractSimplicialComplex.disjSum_mem_join huK hrL, ?_, ?_⟩
          · conv_lhs => rw [hρ_eq]
            exact Finset.disjSum_mono (Finset.empty_subset _) Finset.Subset.rfl
          · rw [Finset.card_disjSum, Finset.card_singleton, hrc]; omega
        · refine ⟨AbstractSimplicialComplex.disjSum_mem_join hvK hrL, ?_, ?_⟩
          · conv_lhs => rw [hρ_eq]
            exact Finset.disjSum_mono (Finset.empty_subset _) Finset.Subset.rfl
          · rw [Finset.card_disjSum, Finset.card_singleton, hrc]; omega
      have hne : ({u} : Finset α).disjSum ρ.toRight ≠ ({v} : Finset α).disjSum ρ.toRight :=
        fun h ↦ huv (Finset.singleton_inj.mp (Finset.disjSum_inj.mp h).1)
      have hle2 := encard_incidentFacets_join_left hKc.1 hLw h0K
        ((PreAbstractSimplicialComplex.isRidge_iff).mpr hρ) hlc hrc
      have hge2 : (2 : ℕ∞) ≤
          ((K.join L).toPreAbstractSimplicialComplex.incidentFacets (0 + d₂ + 1) ρ).encard := by
        rw [← Set.encard_pair hne]; exact Set.encard_mono hsub
      exact le_antisymm hle2 hge2
    · have hlK : ρ.toLeft ∈ K := hl.resolve_left fun hl0 ↦ by simp [hl0] at hlc; omega
      have hridgeK : K.toPreAbstractSimplicialComplex.IsRidge d₁ ρ.toLeft :=
        (PreAbstractSimplicialComplex.isRidge_iff).mpr ⟨hlK, hlc⟩
      have hnotbdryK : ¬ K.toPreAbstractSimplicialComplex.IsBoundaryRidge d₁ ρ.toLeft := by
        intro hb
        have hbot := hKc.2
        rw [AbstractSimplicialComplex.pseudomanifoldBoundary_def,
          PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff] at hbot
        exact hbot ρ.toLeft hb
      have hintK : K.toPreAbstractSimplicialComplex.IsInteriorRidge d₁ ρ.toLeft :=
        ((AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp
          hKc.1).isInteriorRidge_iff_not_isBoundaryRidge).mpr ⟨hridgeK, hnotbdryK⟩
      rw [PreAbstractSimplicialComplex.isInteriorRidge_iff] at hintK
      let emb : Finset α ↪ Finset (α ⊕ β) :=
        ⟨fun σ ↦ σ.disjSum ρ.toRight, fun _ _ h ↦ (Finset.disjSum_inj.mp h).1⟩
      have himg_sub : emb '' (K.toPreAbstractSimplicialComplex.incidentFacets d₁ ρ.toLeft) ⊆
          (K.join L).toPreAbstractSimplicialComplex.incidentFacets (d₁ + d₂ + 1) ρ := by
        rintro _ ⟨σ, hσ, rfl⟩
        rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff] at hσ ⊢
        obtain ⟨hσK, hρlσ, hσc⟩ := hσ
        refine ⟨AbstractSimplicialComplex.disjSum_mem_join hσK hrL, ?_, ?_⟩
        · conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := ρ)]
          exact Finset.disjSum_mono hρlσ Finset.Subset.rfl
        · change (σ.disjSum ρ.toRight).card = d₁ + d₂ + 1 + 1
          rw [Finset.card_disjSum, hσc, hrc]; omega
      have hle2 := encard_incidentFacets_join_left hKc.1 hLw h0K
        ((PreAbstractSimplicialComplex.isRidge_iff).mpr hρ) hlc hrc
      have hge2 : (2 : ℕ∞) ≤
          ((K.join L).toPreAbstractSimplicialComplex.incidentFacets (d₁ + d₂ + 1) ρ).encard := by
        rw [← hintK.2, ← emb.injective.encard_image]
        exact Set.encard_mono himg_sub
      exact le_antisymm hle2 hge2
  exact absurd (hbdry.symm.trans h2) (by decide)

private lemma not_isBoundaryRidge_join_right {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {d₁ d₂ : ℕ}
    (hKw : K.IsWeakPseudomanifold d₁) (hLc : L.IsClosedWeakPseudomanifold d₂)
    (h0L : d₂ = 0 → ∃ u v : β, u ≠ v ∧ L.faces = {{u}, {v}})
    {ρ : Finset (α ⊕ β)}
    (hρ : (K.join L).toPreAbstractSimplicialComplex.IsRidge (d₁ + d₂ + 1) ρ)
    (hlc : ρ.toLeft.card = d₁ + 1) (hrc : ρ.toRight.card = d₂) :
    ¬ (K.join L).toPreAbstractSimplicialComplex.IsBoundaryRidge (d₁ + d₂ + 1) ρ := by
  rw [AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff] at hLc
  rw [PreAbstractSimplicialComplex.isBoundaryRidge_iff]
  rintro ⟨_, hbdry⟩
  rw [PreAbstractSimplicialComplex.isRidge_iff] at hρ
  obtain ⟨_, hl, hr⟩ := AbstractSimplicialComplex.mem_join_iff.mp hρ.1
  have hlK : ρ.toLeft ∈ K := hl.resolve_left fun hl0 ↦ by simp [hl0] at hlc
  have h2 : ((K.join L).toPreAbstractSimplicialComplex.incidentFacets (d₁ + d₂ + 1) ρ).encard =
      2 := by
    rcases Nat.eq_zero_or_pos d₂ with rfl | hd₂
    · obtain ⟨u, v, huv, hLfaces⟩ := h0L rfl
      have huL : ({u} : Finset β) ∈ L := by
        change ({u} : Finset β) ∈ L.faces; rw [hLfaces]; exact Set.mem_insert _ _
      have hvL : ({v} : Finset β) ∈ L := by
        change ({v} : Finset β) ∈ L.faces
        rw [hLfaces]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      have hρr0 : ρ.toRight = ∅ := Finset.card_eq_zero.mp hrc
      have hρ_eq : ρ = ρ.toLeft.disjSum (∅ : Finset β) := by
        rw [← hρr0, Finset.toLeft_disjSum_toRight]
      have hsub :
          {ρ.toLeft.disjSum ({u} : Finset β), ρ.toLeft.disjSum ({v} : Finset β)} ⊆
            (K.join L).toPreAbstractSimplicialComplex.incidentFacets (d₁ + 0 + 1) ρ := by
        intro ω hω
        rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff]
        rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
        rcases hω with rfl | rfl
        · refine ⟨AbstractSimplicialComplex.disjSum_mem_join hlK huL, ?_, ?_⟩
          · conv_lhs => rw [hρ_eq]
            exact Finset.disjSum_mono Finset.Subset.rfl (Finset.empty_subset _)
          · rw [Finset.card_disjSum, Finset.card_singleton, hlc]
        · refine ⟨AbstractSimplicialComplex.disjSum_mem_join hlK hvL, ?_, ?_⟩
          · conv_lhs => rw [hρ_eq]
            exact Finset.disjSum_mono Finset.Subset.rfl (Finset.empty_subset _)
          · rw [Finset.card_disjSum, Finset.card_singleton, hlc]
      have hne : ρ.toLeft.disjSum ({u} : Finset β) ≠ ρ.toLeft.disjSum ({v} : Finset β) :=
        fun h ↦ huv (Finset.singleton_inj.mp (Finset.disjSum_inj.mp h).2)
      have hle2 := encard_incidentFacets_join_right hKw hLc.1 h0L
        ((PreAbstractSimplicialComplex.isRidge_iff).mpr hρ) hlc hrc
      have hge2 : (2 : ℕ∞) ≤
          ((K.join L).toPreAbstractSimplicialComplex.incidentFacets (d₁ + 0 + 1) ρ).encard := by
        rw [← Set.encard_pair hne]; exact Set.encard_mono hsub
      exact le_antisymm hle2 hge2
    · have hrL : ρ.toRight ∈ L := hr.resolve_left fun hr0 ↦ by simp [hr0] at hrc; omega
      have hridgeL : L.toPreAbstractSimplicialComplex.IsRidge d₂ ρ.toRight :=
        (PreAbstractSimplicialComplex.isRidge_iff).mpr ⟨hrL, hrc⟩
      have hnotbdryL : ¬ L.toPreAbstractSimplicialComplex.IsBoundaryRidge d₂ ρ.toRight := by
        intro hb
        have hbot := hLc.2
        rw [AbstractSimplicialComplex.pseudomanifoldBoundary_def,
          PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff] at hbot
        exact hbot ρ.toRight hb
      have hintL : L.toPreAbstractSimplicialComplex.IsInteriorRidge d₂ ρ.toRight :=
        ((AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp
          hLc.1).isInteriorRidge_iff_not_isBoundaryRidge).mpr ⟨hridgeL, hnotbdryL⟩
      rw [PreAbstractSimplicialComplex.isInteriorRidge_iff] at hintL
      let emb : Finset β ↪ Finset (α ⊕ β) :=
        ⟨fun τ ↦ ρ.toLeft.disjSum τ, fun _ _ h ↦ (Finset.disjSum_inj.mp h).2⟩
      have himg_sub : emb '' (L.toPreAbstractSimplicialComplex.incidentFacets d₂ ρ.toRight) ⊆
          (K.join L).toPreAbstractSimplicialComplex.incidentFacets (d₁ + d₂ + 1) ρ := by
        rintro _ ⟨τ, hτ, rfl⟩
        rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff] at hτ ⊢
        obtain ⟨hτL, hρrτ, hτc⟩ := hτ
        refine ⟨AbstractSimplicialComplex.disjSum_mem_join hlK hτL, ?_, ?_⟩
        · conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := ρ)]
          exact Finset.disjSum_mono Finset.Subset.rfl hρrτ
        · change (ρ.toLeft.disjSum τ).card = d₁ + d₂ + 1 + 1
          rw [Finset.card_disjSum, hlc, hτc]; omega
      have hle2 := encard_incidentFacets_join_right hKw hLc.1 h0L
        ((PreAbstractSimplicialComplex.isRidge_iff).mpr hρ) hlc hrc
      have hge2 : (2 : ℕ∞) ≤
          ((K.join L).toPreAbstractSimplicialComplex.incidentFacets (d₁ + d₂ + 1) ρ).encard := by
        rw [← hintL.2, ← emb.injective.encard_image]
        exact Set.encard_mono himg_sub
      exact le_antisymm hle2 hge2
  exact absurd (hbdry.symm.trans h2) (by decide)

/-- The simplicial join of two closed weak pseudomanifolds (with nonempty top cells and two-point
`0`-dimensional factors) is a closed weak `(d₁ + d₂ + 1)`-pseudomanifold. -/
theorem IsClosedWeakPseudomanifold.join {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {d₁ d₂ : ℕ}
    (hK : K.IsClosedWeakPseudomanifold d₁) (hL : L.IsClosedWeakPseudomanifold d₂)
    (hneK : Nonempty (K.RealizationCell d₁)) (hneL : Nonempty (L.RealizationCell d₂))
    (h0K : d₁ = 0 → ∃ u v : α, u ≠ v ∧ K.faces = {{u}, {v}})
    (h0L : d₂ = 0 → ∃ u v : β, u ≠ v ∧ L.faces = {{u}, {v}}) :
    (K.join L).IsClosedWeakPseudomanifold (d₁ + d₂ + 1) := by
  have hKc := AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp hK
  have hLc := AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp hL
  have hKp := (AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp hKc.1).isPure
  have hLp := (AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp hLc.1).isPure
  rw [AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff]
  refine ⟨IsWeakPseudomanifold.join hKc.1 hLc.1 hneK hneL h0K h0L, ?_⟩
  rw [AbstractSimplicialComplex.pseudomanifoldBoundary_def,
    PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff]
  intro ρ hbdry
  have hridge : (K.join L).toPreAbstractSimplicialComplex.IsRidge (d₁ + d₂ + 1) ρ :=
    (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hbdry).1
  rcases ridge_join_cases hKp hLp hridge with ⟨hlc, hrc⟩ | ⟨hlc, hrc⟩
  · exact not_isBoundaryRidge_join_left hK hLc.1 h0K hridge hlc hrc hbdry
  · exact not_isBoundaryRidge_join_right hKc.1 hL h0L hridge hlc hrc hbdry

/-- The simplicial join of two strong pseudomanifolds (with nonempty top cells and two-point
`0`-dimensional factors) is a strong `(d₁ + d₂ + 1)`-pseudomanifold. -/
theorem IsPseudomanifold.join {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {d₁ d₂ : ℕ}
    (hK : K.IsPseudomanifold d₁) (hL : L.IsPseudomanifold d₂)
    (hneK : Nonempty (K.RealizationCell d₁)) (hneL : Nonempty (L.RealizationCell d₂))
    (h0K : d₁ = 0 → ∃ u v : α, u ≠ v ∧ K.faces = {{u}, {v}})
    (h0L : d₂ = 0 → ∃ u v : β, u ≠ v ∧ L.faces = {{u}, {v}}) :
    (K.join L).IsPseudomanifold (d₁ + d₂ + 1) := by
  classical
  have hK' := AbstractSimplicialComplex.isPseudomanifold_iff.mp hK
  have hL' := AbstractSimplicialComplex.isPseudomanifold_iff.mp hL
  rw [PreAbstractSimplicialComplex.isPseudomanifold_iff] at hK' hL'
  have hKw := AbstractSimplicialComplex.IsPseudomanifold.isWeakPseudomanifold hK
  have hLw := AbstractSimplicialComplex.IsPseudomanifold.isWeakPseudomanifold hL
  have hKp := (AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp hKw).isPure
  have hLp := (AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp hLw).isPure
  have hjoinW := AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp
    (IsWeakPseudomanifold.join hKw hLw hneK hneL h0K h0L)
  rw [AbstractSimplicialComplex.isPseudomanifold_iff,
    PreAbstractSimplicialComplex.isPseudomanifold_iff]
  refine ⟨hjoinW, fun ω₁ ω₂ ↦ ?_⟩
  have split_facet : ∀ ω : {s : Finset (α ⊕ β) //
      s ∈ (K.join L).toPreAbstractSimplicialComplex ∧ s.card = d₁ + d₂ + 1 + 1},
      ω.1.toLeft ∈ K ∧ ω.1.toLeft.card = d₁ + 1 ∧
        ω.1.toRight ∈ L ∧ ω.1.toRight.card = d₂ + 1 := by
    intro ω
    obtain ⟨hωmem, hωc⟩ := ω.2
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_join_iff] at hωmem
    obtain ⟨_, hl, hr⟩ := hωmem
    have hlc : ω.1.toLeft.card ≤ d₁ + 1 := by
      rcases hl with hl0 | hlK; · simp [hl0]
      · exact hKp.card_le hlK
    have hrc : ω.1.toRight.card ≤ d₂ + 1 := by
      rcases hr with hr0 | hrL; · simp [hr0]
      · exact hLp.card_le hrL
    have hsum := card_toLeft_add_card_toRight_eq ω.1
    have hlnz : ω.1.toLeft ≠ ∅ := fun hl0 ↦ by rw [hl0, Finset.card_empty] at hsum; omega
    have hrnz : ω.1.toRight ≠ ∅ := fun hr0 ↦ by rw [hr0, Finset.card_empty] at hsum; omega
    exact ⟨hl.resolve_left hlnz, by omega, hr.resolve_left hrnz, by omega⟩
  obtain ⟨h1lK, h1lc, h1rL, h1rc⟩ := split_facet ω₁
  obtain ⟨h2lK, h2lc, h2rL, h2rc⟩ := split_facet ω₂
  let mkJoin (σ : {s : Finset α // s ∈ K.toPreAbstractSimplicialComplex ∧ s.card = d₁ + 1})
      (τ : {t : Finset β // t ∈ L.toPreAbstractSimplicialComplex ∧ t.card = d₂ + 1}) :
      {s : Finset (α ⊕ β) //
        s ∈ (K.join L).toPreAbstractSimplicialComplex ∧ s.card = d₁ + d₂ + 1 + 1} :=
    ⟨σ.1.disjSum τ.1,
      AbstractSimplicialComplex.disjSum_mem_join σ.2.1 τ.2.1,
      by rw [Finset.card_disjSum, σ.2.2, τ.2.2]; omega⟩
  let σ₁ : {s : Finset α // s ∈ K.toPreAbstractSimplicialComplex ∧ s.card = d₁ + 1} :=
    ⟨ω₁.1.toLeft, h1lK, h1lc⟩
  let σ₂ : {s : Finset α // s ∈ K.toPreAbstractSimplicialComplex ∧ s.card = d₁ + 1} :=
    ⟨ω₂.1.toLeft, h2lK, h2lc⟩
  let τ₁ : {t : Finset β // t ∈ L.toPreAbstractSimplicialComplex ∧ t.card = d₂ + 1} :=
    ⟨ω₁.1.toRight, h1rL, h1rc⟩
  let τ₂ : {t : Finset β // t ∈ L.toPreAbstractSimplicialComplex ∧ t.card = d₂ + 1} :=
    ⟨ω₂.1.toRight, h2rL, h2rc⟩
  have hleft_walk : Relation.ReflTransGen
      (fun a b ↦ PreAbstractSimplicialComplex.RidgeAdjacent (d₁ + d₂ + 1) a.1 b.1)
      (mkJoin σ₁ τ₁) (mkJoin σ₂ τ₁) := by
    refine reflTransGen_map (fun σ ↦ mkJoin σ τ₁) (fun b c hadj ↦ ?_) (hK'.2 σ₁ σ₂)
    rw [PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter] at hadj ⊢
    refine ⟨fun heq ↦ hadj.1 (Finset.disjSum_inj.mp heq).1, ?_⟩
    have hinter : (b.1.disjSum τ₁.1) ∩ (c.1.disjSum τ₁.1) = (b.1 ∩ c.1).disjSum τ₁.1 := by
      ext (x | y) <;> simp
    rw [hinter, Finset.card_disjSum, hadj.2, τ₁.2.2]; omega
  have hright_walk : Relation.ReflTransGen
      (fun a b ↦ PreAbstractSimplicialComplex.RidgeAdjacent (d₁ + d₂ + 1) a.1 b.1)
      (mkJoin σ₂ τ₁) (mkJoin σ₂ τ₂) := by
    refine reflTransGen_map (fun τ ↦ mkJoin σ₂ τ) (fun b c hadj ↦ ?_) (hL'.2 τ₁ τ₂)
    rw [PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter] at hadj ⊢
    refine ⟨fun heq ↦ hadj.1 (Finset.disjSum_inj.mp heq).2, ?_⟩
    have hinter : (σ₂.1.disjSum b.1) ∩ (σ₂.1.disjSum c.1) = σ₂.1.disjSum (b.1 ∩ c.1) := by
      ext (x | y) <;> simp
    rw [hinter, Finset.card_disjSum, σ₂.2.2, hadj.2]; omega
  have hω₁_eq : ω₁ = mkJoin σ₁ τ₁ := Subtype.ext Finset.toLeft_disjSum_toRight.symm
  have hω₂_eq : ω₂ = mkJoin σ₂ τ₂ := Subtype.ext Finset.toLeft_disjSum_toRight.symm
  rw [hω₁_eq, hω₂_eq]
  exact hleft_walk.trans hright_walk

end PseudomanifoldJoin

/-! ### 2. Simplicial Group Actions on Joins -/

section ActionJoin

private lemma toLeft_map_smul {α β G : Type*} [Group G] [MulAction G α] [MulAction G β]
    (g : G) (ω : Finset (α ⊕ β)) :
    (ω.map ⟨(g • ·), MulAction.injective g⟩).toLeft =
      ω.toLeft.map ⟨(g • ·), MulAction.injective g⟩ := by
  ext a
  simp only [Finset.mem_toLeft, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨x, hx, hgx⟩
    cases x with
    | inl a' => rw [Sum.smul_inl, Sum.inl.injEq] at hgx; exact ⟨a', hx, hgx⟩
    | inr b' => rw [Sum.smul_inr] at hgx; cases hgx
  · rintro ⟨a', ha', rfl⟩
    exact ⟨Sum.inl a', ha', rfl⟩

private lemma toRight_map_smul {α β G : Type*} [Group G] [MulAction G α] [MulAction G β]
    (g : G) (ω : Finset (α ⊕ β)) :
    (ω.map ⟨(g • ·), MulAction.injective g⟩).toRight =
      ω.toRight.map ⟨(g • ·), MulAction.injective g⟩ := by
  ext b
  simp only [Finset.mem_toRight, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨x, hx, hgx⟩
    cases x with
    | inl a' => rw [Sum.smul_inl] at hgx; cases hgx
    | inr b' => rw [Sum.smul_inr, Sum.inr.injEq] at hgx; exact ⟨b', hx, hgx⟩
  · rintro ⟨b', hb', rfl⟩
    exact ⟨Sum.inr b', hb', rfl⟩

/-- The diagonal `G`-action on `α ⊕ β` preserves faces of `K.join L` whenever `G` acts
simplicially on `K` and `L`. -/
theorem IsSimplicialAction.join {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (G : Type*) [Group G] [MulAction G α] [MulAction G β]
    [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction L G] :
    (K.join L).IsSimplicialAction G := by
  rw [AbstractSimplicialComplex.isSimplicialAction_iff]
  intro g ω hω
  rw [AbstractSimplicialComplex.mem_join_iff] at hω ⊢
  obtain ⟨hne, hl, hr⟩ := hω
  refine ⟨hne.map, ?_, ?_⟩
  · rw [toLeft_map_smul]
    rcases hl with hl0 | hlK
    · exact Or.inl (by simp [hl0])
    · exact Or.inr (AbstractSimplicialComplex.IsSimplicialAction.smul_mem g hlK)
  · rw [toRight_map_smul]
    rcases hr with hr0 | hrL
    · exact Or.inl (by simp [hr0])
    · exact Or.inr (AbstractSimplicialComplex.IsSimplicialAction.smul_mem g hrL)

/-- If `G` acts with trivial simplex stabilizers on both `K` and `L`, then the diagonal `G`-action
on `K.join L` also has trivial simplex stabilizers. -/
theorem HasTrivialSimplexStabilizers.join {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    {G : Type*} [Group G] [MulAction G α] [MulAction G β]
    (hK : HasTrivialSimplexStabilizers K G) (hL : HasTrivialSimplexStabilizers L G) :
    HasTrivialSimplexStabilizers (K.join L) G := by
  rw [hasTrivialSimplexStabilizers_def] at hK hL ⊢
  intro g ω hω hfix
  rw [AbstractSimplicialComplex.mem_join_iff] at hω
  obtain ⟨hne, hl, hr⟩ := hω
  by_cases hl0 : ω.toLeft = ∅
  · have hr0 : ω.toRight ≠ ∅ := fun hr0 ↦
      hne.ne_empty (by rw [← Finset.toLeft_disjSum_toRight (u := ω), hl0, hr0]; simp)
    have hrL : ω.toRight ∈ L := hr.resolve_left hr0
    have hrfix : ω.toRight.map ⟨(g • ·), MulAction.injective g⟩ = ω.toRight := by
      rw [← toRight_map_smul, hfix]
    exact hL g hrL hrfix
  · have hlK : ω.toLeft ∈ K := hl.resolve_left hl0
    have hlfix : ω.toLeft.map ⟨(g • ·), MulAction.injective g⟩ = ω.toLeft := by
      rw [← toLeft_map_smul, hfix]
    exact hK g hlK hlfix

end ActionJoin

end Papers.arxiv_2511_10319
