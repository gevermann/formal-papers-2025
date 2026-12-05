module

/- Source paper attribution (adapted work):
   Adapted from: Manisha Garg and Igor Mineyev,
   "On zero-divisors and units in group rings of torsion-free CAT(0) groups",
   arXiv:2501.07646 (v2, 2025-09-08), https://arxiv.org/abs/2501.07646v2.
   Copyright (c) 2025 Manisha Garg and Igor Mineyev, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0, Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original authors is implied.
-/

public import Papers.arxiv_2501_07646.LeftAlignment
public import Papers.arxiv_2501_07646.MiddleLinkBound

/-!
# Graph, Girth, Color-Invariant, and Permutation Helpers for Small Subpartitions

Reusable graph-theoretic, girth-bound, color-invariant, isomorphism-invariant, and finite
permutation lemmas supporting the classification of valid product substructures of cardinality at
most `3` in Section 4.1 of Manisha Garg and Igor Mineyev, *"On zero-divisors and units in group
rings of torsion-free CAT(0) groups"*, `arXiv:2501.07646v2` under standard Lean axioms.

## Main declarations

- **Girth and acyclicity criteria**: `egirth_le_three_of_triangle`, `egirth_eq_top_of_layer`,
  `egirth_eq_top_of_parent`, `egirth_eq_top_of_digraph_parent`,
  `halfGirth_middleLink_eq_top_of_parent`, `egirth_middleLink_eq_top_of_matching`,
  `six_le_egirth_of_no_bipartite_four_cycle`,
  `eight_le_egirth_of_no_bipartite_four_or_six_cycle`, `egirth_eq_top_of_one_edge`,
  `egirth_eq_top_of_two_edges`.
- **Isomorphism and validity invariants**:
  `ProductSubstructure.SubpartitionIso.undirHorizGraphA_edgeSet_ncard_eq`,
  `ProductSubstructure.SubpartitionIso.undirHorizGraphB_edgeSet_ncard_eq`,
  `ProductSubstructure.SubpartitionIso.halfGirth_middleLink_eq`,
  `ProductSubstructure.SubpartitionIso.ugirth_horizAB_eq`,
  `not_isValid_of_halfGirth_le_two`, `not_isValid_of_triangleA_and_halfGirth_le`,
  `not_isValid_of_triangleB_and_halfGirth_le`.
- **Color, orientation, and permutation helpers**: `isOrientationOf_of_pairs`,
  `colorMap_invariant`, `exists_perm_of_two`, `exists_perm_of_three`, `mapEquiv_twoCells`,
  `mapEquiv_threeCells`, `edgeSet_ncard_eq_one_of_pair`, `edgeSet_ncard_eq_two_of_two_pairs`.
-/

public section

open scoped ENNReal Sym2

namespace Papers.arxiv_2501_07646

open SimpleGraph

section GraphAndIsomorphismHelpers

/-- A triangle in a simple graph bounds its extended girth above by `3`. -/
lemma egirth_le_three_of_triangle {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
    G.egirth ≤ 3 := by
  let w : G.Walk x x := .cons hxy (.cons hyz (.cons hzx .nil))
  have hw : w.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simp [w, Walk.isPath_def, hxy.ne.symm, hyz.ne, hzx.ne], by simp [w]⟩
  exact hw.egirth_le_length

/-- A simple graph admitting a layer function in which every vertex has at most one neighbor of
greater or equal layer is acyclic (`G.egirth = ⊤`). -/
lemma egirth_eq_top_of_layer {V : Type*} {G : SimpleGraph V} (layer : V → ℕ)
    (huniq : ∀ v u₁ u₂ : V,
      G.Adj v u₁ → G.Adj v u₂ → layer v ≤ layer u₁ → layer v ≤ layer u₂ → u₁ = u₂) :
    G.egirth = ⊤ := by
  classical
  rw [SimpleGraph.egirth_eq_top]
  intro x w hw
  have hne : w.support.toFinset.Nonempty := ⟨x, List.mem_toFinset.mpr w.start_mem_support⟩
  obtain ⟨v, hv_mem, hv_min⟩ := Finset.exists_min_image w.support.toFinset layer hne
  have hv : v ∈ w.support := List.mem_toFinset.mp hv_mem
  let w' := w.rotate v hv
  have hw' : w'.IsCycle := hw.rotate hv
  have hlen3 : 3 ≤ w'.length := hw'.three_le_length
  have hmem_rot (z : V) (hz : z ∈ w'.support) : layer v ≤ layer z :=
    hv_min z (List.mem_toFinset.mpr ((w.mem_support_rotate_iff v hv).mp hz))
  have hadj1 : G.Adj v (w'.getVert 1) := by
    simpa [w'.getVert_zero] using w'.adj_getVert_succ (i := 0) (by omega)
  have hadj2 : G.Adj v (w'.getVert (w'.length - 1)) := by
    have h := (w'.adj_getVert_succ (i := w'.length - 1) (by omega)).symm
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ w'.length), w'.getVert_length] using h
  have heq : w'.getVert 1 = w'.getVert (w'.length - 1) :=
    huniq v _ _ hadj1 hadj2 (hmem_rot _ (w'.getVert_mem_support 1))
      (hmem_rot _ (w'.getVert_mem_support (w'.length - 1)))
  have hinj := hw'.getVert_injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ heq
  omega

/-- In a bipartite graph on `L ⊕ R`, a walk has even length iff its endpoints lie on the same
side. -/
lemma bipartite_even_length {L R : Type*} {G : SimpleGraph (L ⊕ R)}
    (hbip : ∀ ⦃u v : L ⊕ R⦄, G.Adj u v → u.isLeft ≠ v.isLeft) :
    ∀ {x y : L ⊕ R} (w : G.Walk x y), Even w.length ↔ x.isLeft = y.isLeft
  | _, _, .nil => by simp
  | x, y, @Walk.cons _ _ _ z _ hxz rest => by
    have ih := bipartite_even_length hbip rest
    have hne := hbip hxz
    simp only [Walk.length_cons, Nat.even_add_one, ih]
    cases hx : x.isLeft <;> cases hz : z.isLeft <;> cases hy : y.isLeft <;> simp_all

/-- Any cycle in a bipartite graph on `L ⊕ R` can be rotated to start at a left vertex. -/
lemma isCycle_rotate_inl_of_bipartite {L R : Type*} {G : SimpleGraph (L ⊕ R)}
    (hbip : ∀ ⦃u v : L ⊕ R⦄, G.Adj u v → u.isLeft ≠ v.isLeft)
    {x : L ⊕ R} (w : G.Walk x x) (hw : w.IsCycle) :
    ∃ (u₀ : L) (w' : G.Walk (Sum.inl u₀) (Sum.inl u₀)),
      w'.IsCycle ∧ w'.length = w.length := by
  classical
  rcases x with u₀ | r₀
  · exact ⟨u₀, w, hw, rfl⟩
  · have hlen := hw.three_le_length
    have hadj : G.Adj (Sum.inr r₀) (w.getVert 1) := by
      simpa [w.getVert_zero] using w.adj_getVert_succ (i := 0) (by omega)
    rcases hv : w.getVert 1 with u₀ | r₁
    · have hmem : Sum.inl u₀ ∈ w.support := hv ▸ w.getVert_mem_support 1
      exact ⟨u₀, w.rotate (Sum.inl u₀) hmem, hw.rotate hmem, Walk.length_rotate w _ hmem⟩
    · have hne := hbip hadj
      simp [hv] at hne

/-- A bipartite graph on `L ⊕ R` with no `4`-cycle has extended girth at least `6`. -/
lemma six_le_egirth_of_no_bipartite_four_cycle {L R : Type*} {G : SimpleGraph (L ⊕ R)}
    (hbip : ∀ ⦃u v : L ⊕ R⦄, G.Adj u v → u.isLeft ≠ v.isLeft)
    (h4 : ∀ (u₁ u₂ : L) (m₁ m₂ : R), u₁ ≠ u₂ → m₁ ≠ m₂ →
      G.Adj (Sum.inl u₁) (Sum.inr m₁) → G.Adj (Sum.inl u₂) (Sum.inr m₁) →
      G.Adj (Sum.inl u₁) (Sum.inr m₂) → G.Adj (Sum.inl u₂) (Sum.inr m₂) → False) :
    (6 : ℕ∞) ≤ G.egirth := by
  refine le_egirth.mpr fun x w hw ↦ ?_
  have hlen3 := hw.three_le_length
  have heven := (bipartite_even_length hbip w).mpr rfl
  rcases Nat.lt_trichotomy w.length 4 with hlt4 | h4eq | hgt4
  · obtain ⟨k, hk⟩ := heven; omega
  · exfalso
    obtain ⟨u₁, w', hw', hlen'⟩ := isCycle_rotate_inl_of_bipartite hbip w hw
    rw [h4eq] at hlen'
    rcases w' with _ | @⟨_, x₁, _, h01, _ | @⟨_, x₂, _, h12, _ |
        @⟨_, x₃, _, h23, _ | @⟨_, x₄, _, h34, w₅⟩⟩⟩⟩ <;> simp at hlen'
    rcases w₅ with _ | _
    · rcases x₁ with u' | m₁
      · have := hbip h01; simp at this
      · rcases x₂ with u₂ | m'
        · rcases x₃ with u'' | m₂
          · have := hbip h23; simp at this
          · have hnd := hw'.support_nodup
            simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
              List.mem_cons, not_or, List.not_mem_nil, or_false] at hnd
            exact h4 u₁ u₂ m₁ m₂
              (fun h ↦ hnd.2.1.2 (by simp [h])) (fun h ↦ hnd.1.2.1 (by simp [h]))
              h01 h12.symm h34.symm h23
        · have := hbip h12; simp at this
    · simp at hlen'
  · obtain ⟨k, hk⟩ := heven
    exact_mod_cast (by omega : 6 ≤ w.length)

/-- A bipartite graph on `L ⊕ R` with extended girth at least `6` and no `6`-cycle has extended
girth at least `8`. -/
lemma eight_le_egirth_of_no_bipartite_four_or_six_cycle {L R : Type*}
    {G : SimpleGraph (L ⊕ R)}
    (hbip : ∀ ⦃u v : L ⊕ R⦄, G.Adj u v → u.isLeft ≠ v.isLeft)
    (h6g : (6 : ℕ∞) ≤ G.egirth)
    (h6 : ∀ (u₁ u₂ u₃ : L) (m₁ m₂ m₃ : R),
      u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ → m₁ ≠ m₂ → m₁ ≠ m₃ → m₂ ≠ m₃ →
      G.Adj (Sum.inl u₁) (Sum.inr m₁) → G.Adj (Sum.inl u₂) (Sum.inr m₁) →
      G.Adj (Sum.inl u₂) (Sum.inr m₂) → G.Adj (Sum.inl u₃) (Sum.inr m₂) →
      G.Adj (Sum.inl u₃) (Sum.inr m₃) → G.Adj (Sum.inl u₁) (Sum.inr m₃) → False) :
    (8 : ℕ∞) ≤ G.egirth := by
  refine le_egirth.mpr fun x w hw ↦ ?_
  have h6le : 6 ≤ w.length := Nat.cast_le.mp (h6g.trans hw.egirth_le_length)
  have heven := (bipartite_even_length hbip w).mpr rfl
  rcases eq_or_lt_of_le h6le with h6eq | hgt6
  · exfalso
    obtain ⟨u₁, w', hw', hlen'⟩ := isCycle_rotate_inl_of_bipartite hbip w hw
    rw [← h6eq] at hlen'
    rcases w' with _ | @⟨_, x₁, _, h01, _ | @⟨_, x₂, _, h12, _ |
        @⟨_, x₃, _, h23, _ | @⟨_, x₄, _, h34, _ | @⟨_, x₅, _, h45, _ |
          @⟨_, _, _, h56, w₇⟩⟩⟩⟩⟩⟩ <;> simp at hlen'
    rcases w₇ with _ | _
    · rcases x₁ with u' | m₁
      · have := hbip h01; simp at this
      · rcases x₂ with u₂ | m'
        · rcases x₃ with u'' | m₂
          · have := hbip h23; simp at this
          · rcases x₄ with u₃ | m''
            · rcases x₅ with u''' | m₃
              · have := hbip h45; simp at this
              · have hnd := hw'.support_nodup
                simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
                  List.mem_cons, not_or, List.not_mem_nil, or_false] at hnd
                exact h6 u₁ u₂ u₃ m₁ m₂ m₃
                  (fun h ↦ hnd.2.1.2.2.2 (by simp [h]))
                  (fun h ↦ hnd.2.2.2.1.2 (by simp [h]))
                  (fun h ↦ hnd.2.1.2.1 (by simp [h]))
                  (fun h ↦ hnd.1.2.1 (by simp [h]))
                  (fun h ↦ hnd.1.2.2.2.1 (by simp [h]))
                  (fun h ↦ hnd.2.2.1.2.1 (by simp [h]))
                  h01 h12.symm h23 h34.symm h45 h56.symm
            · have := hbip h34; simp at this
        · have := hbip h12; simp at this
    · simp at hlen'
  · obtain ⟨k, hk⟩ := heven
    exact_mod_cast (by omega : 8 ≤ w.length)

/-- Graph isomorphisms preserve the cardinality of the edge set. -/
lemma edgeSet_ncard_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  have him : (Sym2.map e) '' G.edgeSet = H.edgeSet := by
    ext z
    induction z using Sym2.ind with | h w₁ w₂ =>
    simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨x, hx, hzx⟩
      induction x using Sym2.ind with | h v₁ v₂ =>
      change s(e v₁, e v₂) = s(w₁, w₂) at hzx
      rw [Sym2.eq_iff] at hzx
      rcases hzx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact e.map_rel_iff.mpr hx
      · exact e.map_rel_iff.mpr hx.symm
    · intro hw
      refine ⟨s(e.symm w₁, e.symm w₂), e.symm.map_rel_iff.mpr hw, ?_⟩
      simp
  rw [← him, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

/-- Subpartition isomorphisms preserve the edge count of the undirected `A`-graph. -/
lemma ProductSubstructure.SubpartitionIso.undirHorizGraphA_edgeSet_ncard_eq
    {A B : Type*} [Fintype A] [Fintype B] {P P' : ProductSubstructure A B}
    (h : P.SubpartitionIso P') :
    P.undirHorizGraphA.edgeSet.ncard = P'.undirHorizGraphA.edgeSet.ncard := by
  rw [ProductSubstructure.subpartitionIso_iff] at h
  rcases h with ⟨σ, τ, rfl⟩
  exact edgeSet_ncard_eq_of_iso (P.undirHorizGraphAIso σ τ)

/-- Subpartition isomorphisms preserve the edge count of the undirected `B`-graph. -/
lemma ProductSubstructure.SubpartitionIso.undirHorizGraphB_edgeSet_ncard_eq
    {A B : Type*} [Fintype A] [Fintype B] {P P' : ProductSubstructure A B}
    (h : P.SubpartitionIso P') :
    P.undirHorizGraphB.edgeSet.ncard = P'.undirHorizGraphB.edgeSet.ncard := by
  rw [ProductSubstructure.subpartitionIso_iff] at h
  rcases h with ⟨σ, τ, rfl⟩
  exact edgeSet_ncard_eq_of_iso (P.undirHorizGraphBIso σ τ)

/-- Subpartition isomorphisms preserve `halfGirth` of the middle link. -/
lemma ProductSubstructure.SubpartitionIso.halfGirth_middleLink_eq
    {A B : Type*} [Fintype A] [Fintype B] {P P' : ProductSubstructure A B}
    (h : P.SubpartitionIso P') (O : P.Orientation) (O' : P'.Orientation) :
    halfGirth O.middleLink = halfGirth O'.middleLink := by
  obtain ⟨e⟩ := ((O.taikoIso_iff_subpartitionIso O').mpr h).nonempty_middleLink_iso
  exact halfGirth_eq_of_iso e

/-- Subpartition isomorphisms preserve `ugirth` of the horizontal digraph. -/
lemma ProductSubstructure.SubpartitionIso.ugirth_horizAB_eq
    {A B : Type*} [Fintype A] [Fintype B] {P P' : ProductSubstructure A B}
    (h : P.SubpartitionIso P') (O : P.Orientation) (O' : P'.Orientation) :
    ugirth O.horizAB = ugirth O'.horizAB := by
  rw [ProductSubstructure.subpartitionIso_iff] at h
  rcases h with ⟨σ, τ, rfl⟩
  rw [O.ugirth_horizAB, O'.ugirth_horizAB,
    (P.undirHorizGraphAIso σ τ).egirth_eq, (P.undirHorizGraphBIso σ τ).egirth_eq]

/-- Middle-link adjacencies induced by a `2`-cell oriented along a `B`-arc. -/
lemma ProductSubstructure.Orientation.middleAdj_of_mem_twoCell_of_horizB_adj
    {A B : Type*} [Fintype A] [Fintype B] {P : ProductSubstructure A B}
    (O : P.Orientation) {C : Finset (A × B)} (hC : C ∈ P.cells) (hc : C.card = 2)
    {a a' : A} {b b' : B} (h₁ : (a, b) ∈ C) (h₂ : (a', b') ∈ C) (hne : (a, b) ≠ (a', b'))
    (hb : O.horizB.Adj b b') :
    O.MiddleAdj (Sum.inl a)
        (P.colorMap (Sum.inr ⟨s(b, b'), O.isOrientationB.adj_of_adj hb⟩), .outDir) ∧
      O.MiddleAdj (Sum.inr b)
        (P.colorMap (Sum.inr ⟨s(b, b'), O.isOrientationB.adj_of_adj hb⟩), .outDir) ∧
      O.MiddleAdj (Sum.inl a')
        (P.colorMap (Sum.inr ⟨s(b, b'), O.isOrientationB.adj_of_adj hb⟩), .inDir) ∧
      O.MiddleAdj (Sum.inr b')
        (P.colorMap (Sum.inr ⟨s(b, b'), O.isOrientationB.adj_of_adj hb⟩), .inDir) := by
  have ha : O.horizA.Adj a a' :=
    (O.horizA_adj_iff_horizB_adj_of_mem_twoCell hC hc h₁ h₂ hne).mpr hb
  have hcol := P.colorMap_inl_eq_inr_of_mem_cell hC hc h₁ h₂ hne
  have hm := O.middleAdj_of_mem_twoCell_of_horizA_adj hC hc h₁ h₂ hne ha
  rwa [hcol] at hm

/-- Congruence of `colorMap` on `A`-edges with equal unordered pairs. -/
lemma colorMap_inl_eq_of_sym2 {A B : Type*} [Fintype A] [Fintype B]
    (P : ProductSubstructure A B) {a₁ a₂ a₃ a₄ : A}
    (h₁ : P.undirHorizGraphA.Adj a₁ a₂) (h₂ : P.undirHorizGraphA.Adj a₃ a₄)
    (he : s(a₁, a₂) = s(a₃, a₄)) :
    P.colorMap (Sum.inl ⟨s(a₁, a₂), h₁⟩) = P.colorMap (Sum.inl ⟨s(a₃, a₄), h₂⟩) :=
  congrArg (P.colorMap ∘ Sum.inl) (Subtype.ext he)

/-- Congruence of `colorMap` on `B`-edges with equal unordered pairs. -/
lemma colorMap_inr_eq_of_sym2 {A B : Type*} [Fintype A] [Fintype B]
    (P : ProductSubstructure A B) {b₁ b₂ b₃ b₄ : B}
    (h₁ : P.undirHorizGraphB.Adj b₁ b₂) (h₂ : P.undirHorizGraphB.Adj b₃ b₄)
    (he : s(b₁, b₂) = s(b₃, b₄)) :
    P.colorMap (Sum.inr ⟨s(b₁, b₂), h₁⟩) = P.colorMap (Sum.inr ⟨s(b₃, b₄), h₂⟩) :=
  congrArg (P.colorMap ∘ Sum.inr) (Subtype.ext he)

/-- An acyclic simple graph has infinite `halfGirth`. -/
lemma halfGirth_eq_top_of_egirth_eq_top {V : Type*} {G : SimpleGraph V}
    (h : G.egirth = ⊤) : halfGirth G = ⊤ := by
  rw [halfGirth_def, h, ENat.toENNReal_top, ENNReal.top_div_of_ne_top (by simp)]

/-- A simple graph whose edges all climb strictly to a unique parent vertex is acyclic. -/
lemma egirth_eq_top_of_parent {V : Type*} {G : SimpleGraph V}
    (layer : V → ℕ) (parent : V → V)
    (h : ∀ ⦃x u : V⦄, G.Adj x u →
      (layer x < layer u ∧ u = parent x) ∨ (layer u < layer x ∧ x = parent u)) :
    G.egirth = ⊤ :=
  egirth_eq_top_of_layer layer fun _ _ _ h1 h2 l1 l2 ↦ by
    rcases h h1 with ⟨_, rfl⟩ | ⟨hl, _⟩
    · rcases h h2 with ⟨_, rfl⟩ | ⟨hl', _⟩
      exacts [rfl, by omega]
    · omega

/-- A simple graph whose orientation respects a strict parent-layer structure is acyclic. -/
lemma egirth_eq_top_of_digraph_parent {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf G) (layer : V → ℕ) (parent : V → V)
    (h : ∀ x u : V, D.Adj x u ∨ D.Adj u x →
      (layer x < layer u ∧ u = parent x) ∨ (layer u < layer x ∧ x = parent u)) :
    G.egirth = ⊤ :=
  egirth_eq_top_of_parent layer parent fun x u hadj ↦ h x u (hD.adj_or_adj_of_adj hadj)

/-- Parent-layer criterion for acyclicity (`halfGirth = ⊤`) of an oriented middle link. -/
lemma halfGirth_middleLink_eq_top_of_parent {A B : Type*} [Fintype A] [Fintype B]
    {P : ProductSubstructure A B} (O : P.Orientation)
    (layer : (A ⊕ B) ⊕ P.MiddleVert → ℕ)
    (parent : (A ⊕ B) ⊕ P.MiddleVert → (A ⊕ B) ⊕ P.MiddleVert)
    (hedge : ∀ (v : A ⊕ B) (m : P.MiddleVert), O.MiddleAdj v m →
      (layer (.inl v) < layer (.inr m) ∧ .inr m = parent (.inl v)) ∨
        (layer (.inr m) < layer (.inl v) ∧ .inl v = parent (.inr m))) :
    halfGirth O.middleLink = ⊤ := by
  refine halfGirth_eq_top_of_egirth_eq_top (egirth_eq_top_of_parent layer parent fun x u hadj ↦ ?_)
  rcases x with v | m₀ <;> rcases u with v₁ | m₁
  · exact (O.middleLink_adj_inl_inl v v₁ hadj).elim
  · exact hedge v m₁ ((O.middleLink_adj_inl_inr v m₁).mp hadj)
  · rcases hedge v₁ m₀ ((O.middleLink_adj_inr_inl m₀ v₁).mp hadj) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [.inr ⟨h1, h2⟩, .inl ⟨h1, h2⟩]
  · exact (O.middleLink_adj_inr_inr m₀ m₁ hadj).elim

/-- A product substructure whose orientations all satisfy `halfGirth O.middleLink ≤ 2` is
invalid. -/
lemma not_isValid_of_halfGirth_le_two {A B : Type*} [Fintype A] [Fintype B]
    {P : ProductSubstructure A B}
    (hle : ∀ O : P.Orientation, halfGirth O.middleLink ≤ 2) :
    ¬ P.IsValid := by
  rintro ⟨O, _, _, htg⟩
  have h2 := hle O
  rcases htg with ⟨_, h3⟩ | ⟨_, h4⟩ | ⟨_, h6⟩
  · exact absurd (Nat.cast_le.mp (h3.trans h2 : ((3 : ℕ) : ℝ≥0∞) ≤ (2 : ℕ))) (by decide)
  · exact absurd (Nat.cast_le.mp (h4.trans h2 : ((4 : ℕ) : ℝ≥0∞) ≤ (2 : ℕ))) (by decide)
  · exact absurd (Nat.cast_le.mp (h6.trans h2 : ((6 : ℕ) : ℝ≥0∞) ≤ (2 : ℕ))) (by decide)

/-- A product substructure with `ugirth O.horizAB ≤ 3` and `halfGirth O.middleLink ≤ 4` for every
orientation is invalid. -/
lemma not_isValid_of_ugirth_le_three_and_halfGirth_le_four {A B : Type*}
    [Fintype A] [Fintype B] {P : ProductSubstructure A B}
    (hu : ∀ O : P.Orientation, ugirth O.horizAB ≤ 3)
    (hm : ∀ O : P.Orientation, halfGirth O.middleLink ≤ 4) :
    ¬ P.IsValid := by
  rintro ⟨O, _, _, htg⟩
  have hu3 := hu O
  have hm4 := hm O
  rcases htg with ⟨h6, _⟩ | ⟨h4, _⟩ | ⟨_, h6'⟩
  · exact absurd (Nat.cast_le.mp (h6.trans hu3 : ((6 : ℕ) : ℕ∞) ≤ (3 : ℕ))) (by decide)
  · exact absurd (Nat.cast_le.mp (h4.trans hu3 : ((4 : ℕ) : ℕ∞) ≤ (3 : ℕ))) (by decide)
  · exact absurd (Nat.cast_le.mp (h6'.trans hm4 : ((6 : ℕ) : ℝ≥0∞) ≤ (4 : ℕ))) (by decide)

/-- A triangle in `undirHorizGraphA` combined with `halfGirth O.middleLink ≤ 4` refutes
validity. -/
lemma not_isValid_of_triangleA_and_halfGirth_le {A B : Type*} [Fintype A] [Fintype B]
    {P : ProductSubstructure A B} {x y z : A}
    (hxy : P.undirHorizGraphA.Adj x y) (hyz : P.undirHorizGraphA.Adj y z)
    (hzx : P.undirHorizGraphA.Adj z x)
    (hm : ∀ O : P.Orientation, halfGirth O.middleLink ≤ 4) :
    ¬ P.IsValid :=
  not_isValid_of_ugirth_le_three_and_halfGirth_le_four (fun O ↦ by
    rw [O.ugirth_horizAB]
    exact (min_le_left _ _).trans (egirth_le_three_of_triangle hxy hyz hzx)) hm

/-- A triangle in `undirHorizGraphB` combined with `halfGirth O.middleLink ≤ 4` refutes
validity. -/
lemma not_isValid_of_triangleB_and_halfGirth_le {A B : Type*} [Fintype A] [Fintype B]
    {P : ProductSubstructure A B} {x y z : B}
    (hxy : P.undirHorizGraphB.Adj x y) (hyz : P.undirHorizGraphB.Adj y z)
    (hzx : P.undirHorizGraphB.Adj z x)
    (hm : ∀ O : P.Orientation, halfGirth O.middleLink ≤ 4) :
    ¬ P.IsValid :=
  not_isValid_of_ugirth_le_three_and_halfGirth_le_four (fun O ↦ by
    rw [O.ugirth_horizAB]
    exact (min_le_right _ _).trans (egirth_le_three_of_triangle hxy hyz hzx)) hm

end GraphAndIsomorphismHelpers

section SmallGraphAndPermHelpers

/-- Any simple graph with at most `2` edges is acyclic. -/
lemma egirth_eq_top_of_edgeSet_card_le_two {V : Type*} {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hsub : G.edgeSet ⊆ (S : Set (Sym2 V))) (hcard : S.card ≤ 2) :
    G.egirth = ⊤ := by
  classical
  rw [SimpleGraph.egirth_eq_top]
  intro x w hw
  have hsub' : w.edges.toFinset ⊆ S := fun e he ↦
    hsub (w.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hlen : 3 ≤ w.edges.length := by simpa [w.length_edges] using hw.three_le_length
  have hc := Finset.card_le_card hsub'
  rw [List.toFinset_card_of_nodup hw.edges_nodup] at hc
  omega

/-- A simple graph with a single edge `{u, v}` is acyclic. -/
lemma egirth_eq_top_of_one_edge {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : ∀ x y : V, G.Adj x y ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) : G.egirth = ⊤ := by
  classical
  exact egirth_eq_top_of_edgeSet_card_le_two (S := {s(u, v)}) (fun e he ↦ by
    induction e using Sym2.ind with | h x y =>
    simp only [SimpleGraph.mem_edgeSet, hadj] at he
    simp [he]) (by simp)

/-- A simple graph with at most two edges `{u₁, v₁}` and `{u₂, v₂}` is acyclic. -/
lemma egirth_eq_top_of_two_edges {V : Type*} {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    (hadj : ∀ x y : V, G.Adj x y ↔
      (x = u₁ ∧ y = v₁) ∨ (x = v₁ ∧ y = u₁) ∨ (x = u₂ ∧ y = v₂) ∨ (x = v₂ ∧ y = u₂)) :
    G.egirth = ⊤ := by
  classical
  exact egirth_eq_top_of_edgeSet_card_le_two (S := ({s(u₁, v₁), s(u₂, v₂)} : Finset (Sym2 V)))
    (fun e he ↦ by
      induction e using Sym2.ind with | h x y =>
      simp only [SimpleGraph.mem_edgeSet, hadj] at he
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Sym2.eq_iff]
      tauto) Finset.card_le_two

/-- Any two nodup lists of equal length in `α` are related by a permutation of `α`. -/
lemma exists_perm_map_list {α : Type*} :
    ∀ (l₁ l₂ : List α), l₁.Nodup → l₂.Nodup → l₁.length = l₂.length →
      ∃ σ : Equiv.Perm α, l₁.map σ = l₂
  | [], [], _, _, _ => ⟨Equiv.refl α, rfl⟩
  | x :: xs, y :: ys, h1, h2, hlen => by
    classical
    simp only [List.nodup_cons, List.length_cons, Nat.succ.injEq] at h1 h2 hlen
    obtain ⟨σ₀, hσ₀⟩ := exists_perm_map_list xs ys h1.2 h2.2 hlen
    let z := σ₀ x
    have hzy : ∀ a ∈ ys, z ≠ a := fun a ha hza ↦ by
      rw [← hσ₀, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact h1.1 (σ₀.injective hza ▸ hb)
    refine ⟨σ₀.trans (Equiv.swap z y), ?_⟩
    simp only [List.map_cons, Equiv.trans_apply, Equiv.swap_apply_left, z, List.cons.injEq,
      true_and]
    conv_rhs => rw [← hσ₀]
    refine List.map_congr_left fun a ha ↦ ?_
    have ha_ys : σ₀ a ∈ ys := hσ₀ ▸ List.mem_map_of_mem ha
    exact Equiv.swap_apply_of_ne_of_ne (hzy _ ha_ys).symm (fun heq ↦ h2.1 (heq ▸ ha_ys))

/-- Two distinct pairs in `α` can be mapped to each other by a permutation of `α`. -/
lemma exists_perm_of_two {α : Type*} {x₀ x₁ y₀ y₁ : α}
    (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁) : ∃ σ : Equiv.Perm α, σ x₀ = y₀ ∧ σ x₁ = y₁ := by
  obtain ⟨σ, hσ⟩ := exists_perm_map_list [x₀, x₁] [y₀, y₁]
    (by simp [hx]) (by simp [hy]) rfl
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hσ
  exact ⟨σ, hσ⟩

/-- Two triples of pairwise distinct elements in `α` are related by a permutation of `α`. -/
lemma exists_perm_of_three {α : Type*} {x₀ x₁ x₂ y₀ y₁ y₂ : α}
    (hx01 : x₀ ≠ x₁) (hx02 : x₀ ≠ x₂) (hx12 : x₁ ≠ x₂)
    (hy01 : y₀ ≠ y₁) (hy02 : y₀ ≠ y₂) (hy12 : y₁ ≠ y₂) :
    ∃ σ : Equiv.Perm α, σ x₀ = y₀ ∧ σ x₁ = y₁ ∧ σ x₂ = y₂ := by
  obtain ⟨σ, hσ⟩ := exists_perm_map_list [x₀, x₁, x₂] [y₀, y₁, y₂]
    (by simp [hx01, hx02, hx12]) (by simp [hy01, hy02, hy12]) rfl
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hσ
  exact ⟨σ, hσ.1, hσ.2.1, hσ.2.2⟩

/-- Pointwise characterization of a digraph being an orientation of a simple graph. -/
lemma isOrientationOf_of_pairs {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    (hanti : ∀ x y : V, ¬ (D.Adj x y ∧ D.Adj y x))
    (hsup : ∀ x y : V, D.Adj x y ∨ D.Adj y x ↔ G.Adj x y) :
    D.IsOrientationOf G := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  exact ⟨by ext x y; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj,
      iff_false]; exact hanti x y,
    by ext x y; simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
       exact hsup x y⟩

/-- Any pair of functions `(fA, fB)` on horizontal edges agreeing on every `2`-cell factors
through `P.colorMap`. -/
lemma colorMap_invariant {A B α : Type*} [Fintype A] [Fintype B]
    {P : ProductSubstructure A B} (fA : Sym2 A → α) (fB : Sym2 B → α)
    (hcompat : ∀ ⦃C⦄, C ∈ P.cells → C.card = 2 → ∀ ⦃a a' : A⦄ ⦃b b' : B⦄,
      (a, b) ∈ C → (a', b') ∈ C → (a, b) ≠ (a', b') → fA s(a, a') = fB s(b, b'))
    {e₁ e₂ : P.HorizEdge} (heq : P.colorMap e₁ = P.colorMap e₂) :
    Sum.elim (fun e ↦ fA e.1) (fun e ↦ fB e.1) e₁ =
      Sum.elim (fun e ↦ fA e.1) (fun e ↦ fB e.1) e₂ := by
  have heqv := Quotient.exact heq
  clear heq
  induction heqv with
  | rel _ _ hstep =>
    rw [ProductSubstructure.cellLinked_def] at hstep
    rcases hstep with ⟨a, a', b, b', C, hC, hc, h1, h2, hne, rfl, rfl⟩ |
        ⟨a, a', b, b', C, hC, hc, h1, h2, hne, rfl, rfl⟩
    exacts [hcompat hC hc h1 h2 hne, (hcompat hC hc h1 h2 hne).symm]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- If both undirected horizontal graphs have maximum degree at most `1`, then every orientation
has acyclic middle link. -/
lemma egirth_middleLink_eq_top_of_matching {A B : Type*} [Fintype A] [Fintype B]
    {P : ProductSubstructure A B} (O : P.Orientation)
    (hA : ∀ a a₁ a₂ : A, P.undirHorizGraphA.Adj a a₁ → P.undirHorizGraphA.Adj a a₂ → a₁ = a₂)
    (hB : ∀ b b₁ b₂ : B, P.undirHorizGraphB.Adj b b₁ → P.undirHorizGraphB.Adj b b₂ → b₁ = b₂) :
    O.middleLink.egirth = ⊤ := by
  refine egirth_eq_top_of_layer (fun x ↦ match x with | Sum.inl _ => 0 | Sum.inr _ => 1)
    fun x u₁ u₂ hu₁ hu₂ h1 h2 ↦ ?_
  rcases x with v | m₀ <;> rcases u₁ with v₁ | m₁ <;> rcases u₂ with v₂ | m₂
  · exact (O.middleLink_adj_inl_inl v v₁ hu₁).elim
  · exact (O.middleLink_adj_inl_inl v v₁ hu₁).elim
  · exact (O.middleLink_adj_inl_inl v v₂ hu₂).elim
  · rw [O.middleLink_adj_inl_inr] at hu₁ hu₂
    rcases v with a | b <;> rcases m₁ with ⟨c₁, _ | _⟩ <;> rcases m₂ with ⟨c₂, _ | _⟩
    · rw [O.middleAdj_inl_inDir] at hu₁ hu₂
      obtain ⟨a₁, ha₁, _, rfl⟩ := hu₁; obtain ⟨a₂, ha₂, _, rfl⟩ := hu₂
      obtain rfl := hA a a₁ a₂ ha₁.symm ha₂.symm; rfl
    · rw [O.middleAdj_inl_inDir] at hu₁; rw [O.middleAdj_inl_outDir] at hu₂
      obtain ⟨a₁, ha₁, ho₁, _⟩ := hu₁; obtain ⟨a₂, ha₂, ho₂, _⟩ := hu₂
      obtain rfl := hA a a₁ a₂ ha₁.symm ha₂
      exact (O.isOrientationA.isOriented.not_adj_symm ho₂ ho₁).elim
    · rw [O.middleAdj_inl_outDir] at hu₁; rw [O.middleAdj_inl_inDir] at hu₂
      obtain ⟨a₁, ha₁, ho₁, _⟩ := hu₁; obtain ⟨a₂, ha₂, ho₂, _⟩ := hu₂
      obtain rfl := hA a a₁ a₂ ha₁ ha₂.symm
      exact (O.isOrientationA.isOriented.not_adj_symm ho₁ ho₂).elim
    · rw [O.middleAdj_inl_outDir] at hu₁ hu₂
      obtain ⟨a₁, ha₁, _, rfl⟩ := hu₁; obtain ⟨a₂, ha₂, _, rfl⟩ := hu₂
      obtain rfl := hA a a₁ a₂ ha₁ ha₂; rfl
    · rw [O.middleAdj_inr_inDir] at hu₁ hu₂
      obtain ⟨b₁, hb₁, _, rfl⟩ := hu₁; obtain ⟨b₂, hb₂, _, rfl⟩ := hu₂
      obtain rfl := hB b b₁ b₂ hb₁.symm hb₂.symm; rfl
    · rw [O.middleAdj_inr_inDir] at hu₁; rw [O.middleAdj_inr_outDir] at hu₂
      obtain ⟨b₁, hb₁, ho₁, _⟩ := hu₁; obtain ⟨b₂, hb₂, ho₂, _⟩ := hu₂
      obtain rfl := hB b b₁ b₂ hb₁.symm hb₂
      exact (O.isOrientationB.isOriented.not_adj_symm ho₂ ho₁).elim
    · rw [O.middleAdj_inr_outDir] at hu₁; rw [O.middleAdj_inr_inDir] at hu₂
      obtain ⟨b₁, hb₁, ho₁, _⟩ := hu₁; obtain ⟨b₂, hb₂, ho₂, _⟩ := hu₂
      obtain rfl := hB b b₁ b₂ hb₁ hb₂.symm
      exact (O.isOrientationB.isOriented.not_adj_symm ho₁ ho₂).elim
    · rw [O.middleAdj_inr_outDir] at hu₁ hu₂
      obtain ⟨b₁, hb₁, _, rfl⟩ := hu₁; obtain ⟨b₂, hb₂, _, rfl⟩ := hu₂
      obtain rfl := hB b b₁ b₂ hb₁ hb₂; rfl
  · simp at h1
  · exact (O.middleLink_adj_inr_inr m₀ m₂ hu₂).elim
  · exact (O.middleLink_adj_inr_inr m₀ m₁ hu₁).elim
  · exact (O.middleLink_adj_inr_inr m₀ m₁ hu₁).elim

/-- Action of `(σ.prodCongr τ).finsetCongr` on a `2`-element finset. -/
lemma finsetCongr_pair_eq {A B : Type*} [DecidableEq A] [DecidableEq B]
    (σ : Equiv.Perm A) (τ : Equiv.Perm B) {p q p' q' : A × B}
    (hp : (σ p.1, τ p.2) = p') (hq : (σ q.1, τ q.2) = q') :
    (σ.prodCongr τ).finsetCongr ({p, q} : Finset (A × B)) = {p', q'} := by
  ext x
  simp only [Equiv.finsetCongr_apply, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro ⟨y, rfl | rfl, rfl⟩; exacts [.inl hp, .inr hq],
    by rintro (rfl | rfl); exacts [⟨p, .inl rfl, hp⟩, ⟨q, .inr rfl, hq⟩]⟩

/-- Cells of `P.mapEquiv σ τ` when `P` consists of two `2`-cells. -/
lemma cells_mapEquiv_twoCells {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] {P : ProductSubstructure A B} (σ : Equiv.Perm A) (τ : Equiv.Perm B)
    {p₁ q₁ p₂ q₂ : A × B} (hP : P.cells = {{p₁, q₁}, {p₂, q₂}}) :
    (P.mapEquiv σ τ).cells =
      {{(σ p₁.1, τ p₁.2), (σ q₁.1, τ q₁.2)}, {(σ p₂.1, τ p₂.2), (σ q₂.1, τ q₂.2)}} := by
  rw [ProductSubstructure.cells_mapEquiv, hP]
  ext C
  simp only [Equiv.finsetCongr_apply, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro ⟨D, rfl | rfl, hD⟩
            · exact .inl (hD.symm.trans (finsetCongr_pair_eq σ τ rfl rfl))
            · exact .inr (hD.symm.trans (finsetCongr_pair_eq σ τ rfl rfl)),
    by rintro (rfl | rfl)
       · exact ⟨{p₁, q₁}, .inl rfl, finsetCongr_pair_eq σ τ rfl rfl⟩
       · exact ⟨{p₂, q₂}, .inr rfl, finsetCongr_pair_eq σ τ rfl rfl⟩⟩

/-- Cells of `P.mapEquiv σ τ` when `P` consists of three `2`-cells. -/
lemma cells_mapEquiv_threeCells {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] {P : ProductSubstructure A B} (σ : Equiv.Perm A) (τ : Equiv.Perm B)
    {p₁ q₁ p₂ q₂ p₃ q₃ : A × B} (hP : P.cells = {{p₁, q₁}, {p₂, q₂}, {p₃, q₃}}) :
    (P.mapEquiv σ τ).cells =
      {{(σ p₁.1, τ p₁.2), (σ q₁.1, τ q₁.2)}, {(σ p₂.1, τ p₂.2), (σ q₂.1, τ q₂.2)},
        {(σ p₃.1, τ p₃.2), (σ q₃.1, τ q₃.2)}} := by
  rw [ProductSubstructure.cells_mapEquiv, hP]
  ext C
  simp only [Equiv.finsetCongr_apply, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro ⟨D, rfl | rfl | rfl, hD⟩
            · exact .inl (hD.symm.trans (finsetCongr_pair_eq σ τ rfl rfl))
            · exact .inr (.inl (hD.symm.trans (finsetCongr_pair_eq σ τ rfl rfl)))
            · exact .inr (.inr (hD.symm.trans (finsetCongr_pair_eq σ τ rfl rfl))),
    by rintro (rfl | rfl | rfl)
       · exact ⟨{p₁, q₁}, .inl rfl, finsetCongr_pair_eq σ τ rfl rfl⟩
       · exact ⟨{p₂, q₂}, .inr (.inl rfl), finsetCongr_pair_eq σ τ rfl rfl⟩
       · exact ⟨{p₃, q₃}, .inr (.inr rfl), finsetCongr_pair_eq σ τ rfl rfl⟩⟩

/-- Equality `P.mapEquiv σ τ = P'` for two-cell product substructures. -/
lemma mapEquiv_twoCells {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] {P P' : ProductSubstructure A B} (σ : Equiv.Perm A) (τ : Equiv.Perm B)
    {p₁ q₁ p₂ q₂ p₁' q₁' p₂' q₂' : A × B}
    (hP : P.cells = {{p₁, q₁}, {p₂, q₂}}) (hP' : P'.cells = {{p₁', q₁'}, {p₂', q₂'}})
    (hp₁ : (σ p₁.1, τ p₁.2) = p₁') (hq₁ : (σ q₁.1, τ q₁.2) = q₁')
    (hp₂ : (σ p₂.1, τ p₂.2) = p₂') (hq₂ : (σ q₂.1, τ q₂.2) = q₂') :
    P.mapEquiv σ τ = P' := by
  refine ProductSubstructure.ext ?_
  rw [cells_mapEquiv_twoCells σ τ hP, hP', hp₁, hq₁, hp₂, hq₂]

/-- Equality `P.mapEquiv σ τ = P'` for three-cell product substructures. -/
lemma mapEquiv_threeCells {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] {P P' : ProductSubstructure A B} (σ : Equiv.Perm A) (τ : Equiv.Perm B)
    {p₁ q₁ p₂ q₂ p₃ q₃ p₁' q₁' p₂' q₂' p₃' q₃' : A × B}
    (hP : P.cells = {{p₁, q₁}, {p₂, q₂}, {p₃, q₃}})
    (hP' : P'.cells = {{p₁', q₁'}, {p₂', q₂'}, {p₃', q₃'}})
    (hp₁ : (σ p₁.1, τ p₁.2) = p₁') (hq₁ : (σ q₁.1, τ q₁.2) = q₁')
    (hp₂ : (σ p₂.1, τ p₂.2) = p₂') (hq₂ : (σ q₂.1, τ q₂.2) = q₂')
    (hp₃ : (σ p₃.1, τ p₃.2) = p₃') (hq₃ : (σ q₃.1, τ q₃.2) = q₃') :
    P.mapEquiv σ τ = P' := by
  refine ProductSubstructure.ext ?_
  rw [cells_mapEquiv_threeCells σ τ hP, hP', hp₁, hq₁, hp₂, hq₂, hp₃, hq₃]

/-- Distinctness of `0` and `1` in `Fin d` for `2 ≤ d`. -/
lemma fin_zero_ne_one {d : ℕ} (hd : 2 ≤ d) :
    (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by
  intro h; have := congrArg Fin.val h; dsimp at this; omega

/-- Distinctness of `0` and `2` in `Fin d` for `3 ≤ d`. -/
lemma fin_zero_ne_two {d : ℕ} (hd : 3 ≤ d) :
    (⟨0, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by
  intro h; have := congrArg Fin.val h; dsimp at this; omega

/-- Distinctness of `1` and `2` in `Fin d` for `3 ≤ d`. -/
lemma fin_one_ne_two {d : ℕ} (hd : 3 ≤ d) :
    (⟨1, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by
  intro h; have := congrArg Fin.val h; dsimp at this; omega

/-- A simple graph with a single edge `{u, v}` has edge-set cardinality `1`. -/
lemma edgeSet_ncard_eq_one_of_pair {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : ∀ x y, G.Adj x y ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) : G.edgeSet.ncard = 1 := by
  classical
  have hs : G.edgeSet = (({s(u, v)} : Finset (Sym2 V)) : Set (Sym2 V)) := by
    ext e; induction e using Sym2.ind with | h x y => simp [SimpleGraph.mem_edgeSet, hadj]
  rw [hs, Set.ncard_coe_finset, Finset.card_singleton]

/-- A simple graph with two distinct edges `{u₁, v₁}` and `{u₂, v₂}` has edge-set cardinality
`2`. -/
lemma edgeSet_ncard_eq_two_of_two_pairs {V : Type*} {G : SimpleGraph V}
    {u₁ v₁ u₂ v₂ : V} (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (hadj : ∀ x y, G.Adj x y ↔
      (x = u₁ ∧ y = v₁) ∨ (x = v₁ ∧ y = u₁) ∨ (x = u₂ ∧ y = v₂) ∨ (x = v₂ ∧ y = u₂)) :
    G.edgeSet.ncard = 2 := by
  classical
  have hs : G.edgeSet = (({s(u₁, v₁), s(u₂, v₂)} : Finset (Sym2 V)) : Set (Sym2 V)) := by
    ext e; induction e using Sym2.ind with | h x y =>
    simp only [SimpleGraph.mem_edgeSet, hadj, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
    tauto
  rw [hs, Set.ncard_coe_finset, Finset.card_pair hne]

/-- Distinctness of the unordered pairs `{0, 1}` and `{0, 2}` in `Sym2 (Fin d)` for `3 ≤ d`. -/
lemma sym2_pair_zero_one_ne_zero_two {d : ℕ} (hd : 3 ≤ d) :
    s((⟨0, by omega⟩ : Fin d), ⟨1, by omega⟩) ≠ s(⟨0, by omega⟩, ⟨2, by omega⟩) := by
  intro h; rw [Sym2.eq_iff] at h
  rcases h with ⟨_, h⟩ | ⟨h, _⟩
  exacts [fin_one_ne_two hd h, fin_zero_ne_two hd h]

/-- Distinctness of the unordered pairs `{0, 1}` and `{1, 2}` in `Sym2 (Fin d)` for `3 ≤ d`. -/
lemma sym2_pair_zero_one_ne_one_two {d : ℕ} (hd : 3 ≤ d) :
    s((⟨0, by omega⟩ : Fin d), ⟨1, by omega⟩) ≠ s(⟨1, by omega⟩, ⟨2, by omega⟩) := by
  intro h; rw [Sym2.eq_iff] at h
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  exacts [fin_zero_ne_one (by omega) h, fin_zero_ne_two hd h]

end SmallGraphAndPermHelpers

end Papers.arxiv_2501_07646
