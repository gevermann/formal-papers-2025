/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tài Huy Hà, Takayuki Hibi, "Vertex
   connectivity of chordal graphs", arXiv:2502.07320, https://arxiv.org/abs/2502.07320, DOI:
   https://doi.org/10.1016/j.disc.2025.114777. Original paper copyright (c) 2025-2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic.FinCases

/-!
# Core Definitions and Graph Constructions for Vertex Connectivity of Chordal Graphs

This module introduces the paper-specific graph predicates, vertex-cover invariants, and explicit
graph families studied in Hà–Hibi, "Vertex connectivity of chordal graphs" (`arXiv:2502.07320`):

1. **Universal vertices & chordal$^*$ graphs**: `HasNoUniversalVertex` (via Mathlib's
   `SimpleGraph.IsUniversal`), `IsChordalStar`, isomorphism invariance, and equivalence of
   `HasNoUniversalVertex G` with absence of isolated vertices (`SimpleGraph.IsIsolated`) in `Gᶜ`
   (together with `2 ≤ Fintype.card V` and `G ≠ ⊤` when `Nonempty V`).
2. **Maximum minimal vertex-cover size**: `tauMax` on finite graphs via
   `SimpleGraph.IsMinimalVertexCover`, with nonemptiness/boundedness guards and isomorphism
   invariance.
3. **Gapfree graphs & co-chordality (`[HV, Cor 6.9]`)**: `IsGapfree` and the theorem that every
   chordal gapfree graph has chordal complement (`IsGapfree.isChordal_compl`).
4. **Explicit graph families & Figure 1 witness**: `extEvenGraph` (`G_n`), `extOddGraph` (`H_n`),
   `figOneLeft`, and `gammaGraph` (`Γ_j`).

## Main declarations

* `Papers.arxiv_2502_07320.HasNoUniversalVertex`,
  `Papers.arxiv_2502_07320.IsChordalStar`, `Papers.arxiv_2502_07320.tauMax`
* `Papers.arxiv_2502_07320.IsGapfree`, `Papers.arxiv_2502_07320.IsGapfree.isChordal_compl`
* `Papers.arxiv_2502_07320.extEvenGraph`, `Papers.arxiv_2502_07320.extOddGraph`,
  `Papers.arxiv_2502_07320.figOneLeft`, `Papers.arxiv_2502_07320.gammaGraph`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.07320`):
* Introduction (`main.tex:255-274`): universal-free and chordal$^*$ graphs, `tauMax`,
  `extEvenGraph` (`G_n`), `extOddGraph` (`H_n`).
* Section 1 (`main.tex:301`): `IsGapfree`, `IsGapfree.isChordal_compl`, and `gammaGraph` (`Γ_j`).
* Section 2 (`main.tex:335-380`): `figOneLeft` (left graph of Figure 1).
-/

public section

namespace Papers.arxiv_2502_07320

/-! ### 1. Universal vertices and chordal* graphs -/

section ChordalStar

variable {V W : Type*}

/-- A simple graph `G` has **no universal vertex** (`HasNoUniversalVertex G`) if no vertex is
adjacent to all other vertices of `G`. -/
def HasNoUniversalVertex (G : SimpleGraph V) : Prop :=
  ∀ v : V, ¬ G.IsUniversal v

/-- Definitional expansion of `HasNoUniversalVertex`. -/
lemma hasNoUniversalVertex_def (G : SimpleGraph V) :
    HasNoUniversalVertex G = (∀ v : V, ¬ G.IsUniversal v) := by rfl

/-- Logical characterization of `HasNoUniversalVertex`. -/
@[simp, grind =]
lemma hasNoUniversalVertex_iff {G : SimpleGraph V} :
    HasNoUniversalVertex G ↔ ∀ v : V, ¬ G.IsUniversal v := by rfl

/-- `HasNoUniversalVertex G` holds iff `Gᶜ` has no isolated vertices. -/
lemma hasNoUniversalVertex_iff_compl_no_isolated {G : SimpleGraph V} :
    HasNoUniversalVertex G ↔ ∀ v : V, ¬ Gᶜ.IsIsolated v := by
  simp only [HasNoUniversalVertex, SimpleGraph.isIsolated_compl_iff_isUniversal]

/-- Graph isomorphisms preserve `HasNoUniversalVertex`. -/
lemma iso_hasNoUniversalVertex_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    HasNoUniversalVertex G ↔ HasNoUniversalVertex H := by
  constructor
  · intro h w hw
    refine h (e.symm w) fun u hne ↦ ?_
    have hne' : w ≠ e u := fun heq ↦ hne (by rw [heq, e.symm_apply_apply])
    simpa [e.symm_apply_apply] using e.symm.map_adj_iff.mpr (hw hne')
  · intro h v hv
    refine h (e v) fun u hne ↦ ?_
    have hne' : v ≠ e.symm u := fun heq ↦ hne (by rw [heq, e.apply_symm_apply])
    simpa [e.apply_symm_apply] using e.map_adj_iff.mpr (hv hne')

/-- Any nonempty graph with no universal vertex has at least `2` vertices. -/
theorem two_le_card_of_hasNoUniversalVertex [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (h : HasNoUniversalVertex G) : 2 ≤ Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w, hw⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr
    (hasNoUniversalVertex_iff_compl_no_isolated.mp h v)
  exact Fintype.one_lt_card_iff.mpr ⟨v, w, hw.ne⟩

/-- Any nonempty graph with no universal vertex differs from `⊤`. -/
theorem ne_top_of_hasNoUniversalVertex [Nonempty V] {G : SimpleGraph V}
    (h : HasNoUniversalVertex G) : G ≠ ⊤ := by
  obtain ⟨v⟩ := ‹Nonempty V›
  intro htop
  exact hasNoUniversalVertex_iff.mp h v (htop ▸ SimpleGraph.IsUniversal.top)

/-- A graph `G` is **chordal$^*$** (`IsChordalStar G`) if it is chordal and has no universal
vertex. -/
def IsChordalStar (G : SimpleGraph V) : Prop :=
  G.IsChordal ∧ HasNoUniversalVertex G

/-- Definitional expansion of `IsChordalStar`. -/
lemma isChordalStar_def (G : SimpleGraph V) :
    IsChordalStar G = (G.IsChordal ∧ HasNoUniversalVertex G) := by rfl

/-- Logical characterization of `IsChordalStar`. -/
@[simp, grind =]
lemma isChordalStar_iff {G : SimpleGraph V} :
    IsChordalStar G ↔ G.IsChordal ∧ HasNoUniversalVertex G := by rfl

/-- Graph isomorphisms preserve `IsChordalStar`. -/
lemma iso_isChordalStar_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsChordalStar G ↔ IsChordalStar H :=
  and_congr (SimpleGraph.Iso.isChordal_iff e) (iso_hasNoUniversalVertex_iff e)

end ChordalStar

/-! ### 2. Maximum minimal vertex cover size `tauMax` -/

section TauMax

variable {V W : Type*}

/-- Every finite graph admits at least one minimal vertex cover (obtained by minimizing from
`Finset.univ`). -/
theorem exists_isMinimalVertexCover [Finite V] (G : SimpleGraph V) :
    ∃ C : Finset V, G.IsMinimalVertexCover (C : Set V) := by
  classical
  have := Fintype.ofFinite V
  let S : Finset (Finset V) := Finset.univ.filter fun C ↦ G.IsVertexCover (C : Set V)
  have hS : S.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ ↦
    Or.inl (Finset.mem_coe.mpr (Finset.mem_univ _))⟩⟩
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image S Finset.card hS
  have hCvc : G.IsVertexCover (C : Set V) := (Finset.mem_filter.mp hC).2
  refine ⟨C, SimpleGraph.isMinimalVertexCover_iff.mpr ⟨hCvc, fun D hD hDC ↦ ?_⟩⟩
  have hDfin : D.Finite := C.finite_toSet.subset hDC
  have hDmem : hDfin.toFinset ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa [Set.Finite.coe_toFinset] using hD⟩
  have hcard := hmin hDfin.toFinset hDmem
  have hsub : hDfin.toFinset ⊆ C := by
    rw [← Finset.coe_subset, Set.Finite.coe_toFinset]; exact hDC
  have heq : hDfin.toFinset = C := Finset.eq_of_subset_of_card_le hsub hcard
  rw [← Set.Finite.coe_toFinset hDfin, heq]

/-- The **maximum cardinality of a minimal vertex cover** $\tau_{\max}(G)$ of a finite simple
graph `G`. -/
noncomputable def tauMax (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ C : Finset V, G.IsMinimalVertexCover (C : Set V) ∧ C.card = k}

/-- Definitional formula for `tauMax`. -/
lemma tauMax_def (G : SimpleGraph V) :
    tauMax G = sSup {k : ℕ | ∃ C : Finset V, G.IsMinimalVertexCover (C : Set V) ∧ C.card = k} := by
  rfl

private lemma bddAbove_minimalVertexCover_card (G : SimpleGraph V) [Finite V] :
    BddAbove {k : ℕ | ∃ C : Finset V, G.IsMinimalVertexCover (C : Set V) ∧ C.card = k} := by
  have := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ ⟨C, _, hC⟩ ↦ hC ▸ Finset.card_le_univ C⟩

/-- Every minimal vertex cover of `G` has cardinality at most `tauMax G`. -/
theorem card_le_tauMax [Finite V] {G : SimpleGraph V} {C : Finset V}
    (hC : G.IsMinimalVertexCover (C : Set V)) : C.card ≤ tauMax G :=
  le_csSup (bddAbove_minimalVertexCover_card G) ⟨C, hC, rfl⟩

/-- `tauMax G` is attained by an explicit minimal vertex cover `C : Finset V`. -/
theorem exists_isMinimalVertexCover_card_eq_tauMax [Finite V] (G : SimpleGraph V) :
    ∃ C : Finset V, G.IsMinimalVertexCover (C : Set V) ∧ C.card = tauMax G := by
  obtain ⟨C₀, hC₀⟩ := exists_isMinimalVertexCover G
  exact Nat.sSup_mem (s := {k : ℕ | ∃ C : Finset V, G.IsMinimalVertexCover (C : Set V) ∧
    C.card = k}) ⟨C₀.card, C₀, hC₀, rfl⟩ (bddAbove_minimalVertexCover_card G)

/-- `tauMax G ≤ Fintype.card V`. -/
theorem tauMax_le_card [Fintype V] (G : SimpleGraph V) : tauMax G ≤ Fintype.card V := by
  obtain ⟨C, _, hC⟩ := exists_isMinimalVertexCover_card_eq_tauMax G
  exact hC ▸ Finset.card_le_univ C

/-- `tauMax G ≤ m` iff every minimal vertex cover of `G` has cardinality at most `m`. -/
lemma tauMax_le_iff [Finite V] {G : SimpleGraph V} {m : ℕ} :
    tauMax G ≤ m ↔ ∀ C : Finset V, G.IsMinimalVertexCover (C : Set V) → C.card ≤ m := by
  refine ⟨fun h C hC ↦ (card_le_tauMax hC).trans h, fun h ↦ ?_⟩
  obtain ⟨C, hC, hcard⟩ := exists_isMinimalVertexCover_card_eq_tauMax G
  exact hcard ▸ h C hC

private lemma iso_isMinimalVertexCover_map {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {C : Finset V} (hC : G.IsMinimalVertexCover (C : Set V)) :
    H.IsMinimalVertexCover ((C.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
  rw [SimpleGraph.isMinimalVertexCover_iff] at hC ⊢
  refine ⟨fun u v huv ↦ ?_, fun D hD hDC ↦ ?_⟩
  · rcases hC.1 (e.symm.map_adj_iff.mpr (by simpa using huv)) with hu | hv
    · have hu' : u ∈ C.map e.toEquiv.toEmbedding :=
        Finset.mem_map.mpr ⟨e.symm u, Finset.mem_coe.mp hu, by simp⟩
      exact Or.inl (Finset.mem_coe.mpr hu')
    · have hv' : v ∈ C.map e.toEquiv.toEmbedding :=
        Finset.mem_map.mpr ⟨e.symm v, Finset.mem_coe.mp hv, by simp⟩
      exact Or.inr (Finset.mem_coe.mpr hv')
  · have hDpre : G.IsVertexCover (e.symm '' D) := by
      intro u v huv
      rcases hD (e.map_adj_iff.mpr huv) with hu | hv
      · exact Or.inl ⟨e u, hu, e.symm_apply_apply u⟩
      · exact Or.inr ⟨e v, hv, e.symm_apply_apply v⟩
    have hsub : e.symm '' D ⊆ (C : Set V) := by
      rintro _ ⟨w, hwD, rfl⟩
      have hwC : w ∈ C.map e.toEquiv.toEmbedding := Finset.mem_coe.mp (hDC hwD)
      obtain ⟨u, huC, rfl⟩ := Finset.mem_map.mp hwC
      simpa using Finset.mem_coe.mpr huC
    have hCsub := hC.2 hDpre hsub
    intro w hw
    obtain ⟨u, huC, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw)
    obtain ⟨w', hw'D, hw'⟩ := hCsub (Finset.mem_coe.mpr huC)
    have heqw : e u = w' := by rw [← hw', e.apply_symm_apply]
    simpa [heqw] using hw'D

/-- Graph isomorphisms preserve `tauMax`. -/
theorem iso_tauMax_eq [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : tauMax G = tauMax H := by
  have : Finite W := Finite.of_equiv V e.toEquiv
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hCcard⟩ := exists_isMinimalVertexCover_card_eq_tauMax G
    rw [← hCcard, ← Finset.card_map e.toEquiv.toEmbedding]
    exact card_le_tauMax (iso_isMinimalVertexCover_map e hC)
  · obtain ⟨D, hD, hDcard⟩ := exists_isMinimalVertexCover_card_eq_tauMax H
    rw [← hDcard, ← Finset.card_map e.symm.toEquiv.toEmbedding]
    exact card_le_tauMax (iso_isMinimalVertexCover_map e.symm hD)

/-- `C` is a minimal vertex cover of `G` iff `C` is a vertex cover and every `v ∈ C` has at least
one neighbor outside `C`. -/
theorem isMinimalVertexCover_iff_exists_adj_notMem {G : SimpleGraph V} {C : Set V} :
    G.IsMinimalVertexCover C ↔
      G.IsVertexCover C ∧ ∀ v ∈ C, ∃ u ∉ C, G.Adj v u := by
  rw [SimpleGraph.isMinimalVertexCover_iff]
  refine ⟨fun ⟨hvc, hmin⟩ ↦ ⟨hvc, fun v hvC ↦ ?_⟩,
    fun ⟨hvc, hex⟩ ↦ ⟨hvc, fun D hD hDC v hvC ↦ ?_⟩⟩
  · by_contra hnot; push Not at hnot
    have hvc' : G.IsVertexCover (C \ {v}) := by
      intro a b hab
      rcases hvc hab with ha | hb
      · by_cases hav : a = v
        · subst hav
          have hbC : b ∈ C := by
            by_contra hbnot
            exact hnot b hbnot hab
          exact Or.inr ⟨hbC, hab.ne'⟩
        · exact Or.inl ⟨ha, hav⟩
      · by_cases hbv : b = v
        · subst hbv
          have haC : a ∈ C := by
            by_contra hanot
            exact hnot a hanot hab.symm
          exact Or.inl ⟨haC, hab.ne⟩
        · exact Or.inr ⟨hb, hbv⟩
    exact (hmin hvc' Set.sdiff_subset hvC).2 rfl
  · by_contra hvD
    obtain ⟨u, huC, hvu⟩ := hex v hvC
    rcases hD hvu with hv | hu
    · exact hvD hv
    · exact huC (hDC hu)

/-- A finite vertex cover `W` can be shrunk to a minimal vertex cover `C ⊆ W`. -/
theorem exists_isMinimalVertexCover_subset [Finite V] {G : SimpleGraph V} {W : Finset V}
    (hW : G.IsVertexCover (W : Set V)) :
    ∃ C : Finset V, G.IsMinimalVertexCover (C : Set V) ∧ C ⊆ W := by
  classical
  have := Fintype.ofFinite V
  let S : Finset (Finset V) := Finset.univ.filter fun D ↦ D ⊆ W ∧ G.IsVertexCover (D : Set V)
  have hS : S.Nonempty := ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl W, hW⟩⟩
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image S Finset.card hS
  obtain ⟨_, hCW, hCvc⟩ := Finset.mem_filter.mp hC
  refine ⟨C, SimpleGraph.isMinimalVertexCover_iff.mpr ⟨hCvc, fun D hD hDC ↦ ?_⟩, hCW⟩
  have hDfin : D.Finite := C.finite_toSet.subset hDC
  have hDsubC : hDfin.toFinset ⊆ C := by
    rw [← Finset.coe_subset, Set.Finite.coe_toFinset]; exact hDC
  have hDmem : hDfin.toFinset ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hDsubC.trans hCW, by simpa [Set.Finite.coe_toFinset] using hD⟩
  have heq : hDfin.toFinset = C := Finset.eq_of_subset_of_card_le hDsubC (hmin _ hDmem)
  rw [← Set.Finite.coe_toFinset hDfin, heq]

end TauMax

/-! ### 3. Gapfree graphs and co-chordality (`[HV, Cor 6.9]`) -/

section Gapfree

variable {V W : Type*}

/-- A simple graph `G` is **gapfree** if it is connected and contains no induced $2K_2$: for any
two disjoint edges `{u₁, v₁}` and `{u₂, v₂}` of `G`, there is an edge between `{u₁, v₁}` and
`{u₂, v₂}`. -/
def IsGapfree (G : SimpleGraph V) : Prop :=
  G.Connected ∧
    ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
      u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
      G.Adj u₁ u₂ ∨ G.Adj u₁ v₂ ∨ G.Adj v₁ u₂ ∨ G.Adj v₁ v₂

/-- Definitional expansion of `IsGapfree`. -/
lemma isGapfree_def (G : SimpleGraph V) :
    IsGapfree G =
      (G.Connected ∧ ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
        u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
        G.Adj u₁ u₂ ∨ G.Adj u₁ v₂ ∨ G.Adj v₁ u₂ ∨ G.Adj v₁ v₂) := by rfl

/-- Logical characterization of `IsGapfree`. -/
@[simp, grind =]
lemma isGapfree_iff {G : SimpleGraph V} :
    IsGapfree G ↔
      G.Connected ∧ ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
        u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
        G.Adj u₁ u₂ ∨ G.Adj u₁ v₂ ∨ G.Adj v₁ u₂ ∨ G.Adj v₁ v₂ := by rfl

/-- Graph isomorphisms preserve `IsGapfree`. -/
lemma iso_isGapfree_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsGapfree G ↔ IsGapfree H := by
  constructor
  · rintro ⟨hconn, hgf⟩
    refine ⟨e.connected_iff.mp hconn, fun u₁ v₁ u₂ v₂ h1 h2 h12 h14 h32 h34 ↦ ?_⟩
    have := hgf (e.symm.map_adj_iff.mpr h1) (e.symm.map_adj_iff.mpr h2)
      (e.symm.injective.ne h12) (e.symm.injective.ne h14)
      (e.symm.injective.ne h32) (e.symm.injective.ne h34)
    simpa only [e.symm.map_adj_iff] using this
  · rintro ⟨hconn, hgf⟩
    refine ⟨e.connected_iff.mpr hconn, fun u₁ v₁ u₂ v₂ h1 h2 h12 h14 h32 h34 ↦ ?_⟩
    have := hgf (e.map_adj_iff.mpr h1) (e.map_adj_iff.mpr h2)
      (e.injective.ne h12) (e.injective.ne h14)
      (e.injective.ne h32) (e.injective.ne h34)
    simpa only [e.map_adj_iff] using this

/-- Every connected graph on at least `2` vertices has no universal vertex in its complement
(`Gᶜ` has no universal vertex because `G` has no isolated vertices). -/
theorem hasNoUniversalVertex_compl_of_connected [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) : HasNoUniversalVertex Gᶜ := by
  rw [hasNoUniversalVertex_iff_compl_no_isolated, compl_compl]
  exact fun v ↦ hconn.preconnected.not_isIsolated v

private lemma cycleGraph_four_not_adj_zero_two :
    ¬ (SimpleGraph.cycleGraph 4).Adj 0 2 := by
  rw [SimpleGraph.cycleGraph_adj']; decide

private lemma cycleGraph_four_not_adj_one_three :
    ¬ (SimpleGraph.cycleGraph 4).Adj 1 3 := by
  rw [SimpleGraph.cycleGraph_adj']; decide

private lemma cycleGraph_adj_of_val_diff_eq_one {m : ℕ} {a b : Fin m}
    (h : b.val = a.val + 1) : (SimpleGraph.cycleGraph m).Adj a b := by
  rw [SimpleGraph.cycleGraph_adj']
  right
  rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]
  omega

private lemma cycleGraph_not_adj_ge_six {m : ℕ} (hm : 6 ≤ m) {a b : Fin m}
    (hdiff : 2 ≤ Int.natAbs ((a.val : ℤ) - b.val))
    (hwrap : Int.natAbs ((a.val : ℤ) - b.val) ≤ m - 2) :
    ¬ (SimpleGraph.cycleGraph m).Adj a b := by
  rw [SimpleGraph.cycleGraph_adj']
  intro h
  rcases h with h1 | h1
  · by_cases hle : b.val ≤ a.val
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr hle)] at h1; omega
    · have hlt : a.val < b.val := Nat.lt_of_not_ge hle
      rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at h1; omega
  · by_cases hle : a.val ≤ b.val
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr hle)] at h1; omega
    · have hlt : b.val < a.val := Nat.lt_of_not_ge hle
      rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at h1; omega

/-- Every chordal gapfree graph has chordal complement. -/
theorem IsGapfree.isChordal_compl {G : SimpleGraph V} (hch : G.IsChordal) (hgf : IsGapfree G) :
    Gᶜ.IsChordal := by
  rw [SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding] at hch ⊢
  intro m hm
  refine ⟨fun f ↦ ?_⟩
  have hadj_iff : ∀ a b : Fin m, a ≠ b →
      (G.Adj (f a) (f b) ↔ ¬ (SimpleGraph.cycleGraph m).Adj a b) := fun a b hne ↦ by
    have hf : Gᶜ.Adj (f a) (f b) ↔ (SimpleGraph.cycleGraph m).Adj a b := f.map_adj_iff
    rw [SimpleGraph.compl_adj, and_iff_right (f.injective.ne hne)] at hf
    exact ⟨fun h hc ↦ hf.mpr hc h, fun hnc ↦ by_contra fun hnG ↦ hnc (hf.mp hnG)⟩
  rcases eq_or_lt_of_le hm with rfl | hm4
  · have h02 : G.Adj (f 0) (f 2) := (hadj_iff 0 2 (by decide)).mpr cycleGraph_four_not_adj_zero_two
    have h13 : G.Adj (f 1) (f 3) := (hadj_iff 1 3 (by decide)).mpr cycleGraph_four_not_adj_one_three
    have hc := hgf.2 h02 h13 (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.injective.ne (by decide)) (f.injective.ne (by decide))
    rcases hc with h | h | h | h
    · exact (hadj_iff 0 1 (by decide)).mp h (by rw [SimpleGraph.cycleGraph_adj']; decide)
    · exact (hadj_iff 0 3 (by decide)).mp h (by rw [SimpleGraph.cycleGraph_adj']; decide)
    · exact (hadj_iff 2 1 (by decide)).mp h (by rw [SimpleGraph.cycleGraph_adj']; decide)
    · exact (hadj_iff 2 3 (by decide)).mp h (by rw [SimpleGraph.cycleGraph_adj']; decide)
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm4) with rfl | hm5
    · let g : SimpleGraph.cycleGraph 5 ↪g G :=
        { toFun := fun i ↦ f (2 * i)
          inj' := fun i j hij ↦ by
            have := f.injective hij
            fin_cases i <;> fin_cases j <;> simp_all
          map_rel_iff' := fun {i j} ↦ by
            change G.Adj (f (2 * i)) (f (2 * j)) ↔ (SimpleGraph.cycleGraph 5).Adj i j
            by_cases hij : i = j
            · subst hij
              exact ⟨fun h ↦ False.elim (G.loopless.irrefl _ h),
                fun h ↦ False.elim ((SimpleGraph.cycleGraph 5).loopless.irrefl _ h)⟩
            · have h2ne : (2 : Fin 5) * i ≠ 2 * j := by
                fin_cases i <;> fin_cases j
                all_goals first | exact absurd rfl hij | decide
              rw [hadj_iff (2 * i) (2 * j) h2ne, SimpleGraph.cycleGraph_adj',
                SimpleGraph.cycleGraph_adj']
              revert hij
              fin_cases i <;> fin_cases j <;> decide }
      exact (hch 5 (by decide)).false g
    · have hm6 : 6 ≤ m := Nat.succ_le_of_lt hm5
      let v : Fin 4 → Fin m := fun
        | ⟨0, _⟩ => ⟨0, by omega⟩
        | ⟨1, _⟩ => ⟨3, by omega⟩
        | ⟨2, _⟩ => ⟨1, by omega⟩
        | ⟨3, _⟩ => ⟨4, by omega⟩
      have hv_inj : Function.Injective v := fun i j hij ↦ by
        have hval := congrArg Fin.val hij
        fin_cases i <;> fin_cases j
        all_goals first | rfl | (dsimp only [v] at hval; omega)
      let g : SimpleGraph.cycleGraph 4 ↪g G :=
        { toFun := fun i ↦ f (v i)
          inj' := f.injective.comp hv_inj
          map_rel_iff' := fun {i j} ↦ by
            change G.Adj (f (v i)) (f (v j)) ↔ (SimpleGraph.cycleGraph 4).Adj i j
            by_cases hij : i = j
            · subst hij
              exact ⟨fun h ↦ False.elim (G.loopless.irrefl _ h),
                fun h ↦ False.elim ((SimpleGraph.cycleGraph 4).loopless.irrefl _ h)⟩
            · rw [hadj_iff (v i) (v j) (hv_inj.ne hij)]
              fin_cases i <;> fin_cases j
              all_goals try exact absurd rfl hij
              all_goals dsimp only [v]
              · refine ⟨fun _ ↦ by rw [SimpleGraph.cycleGraph_adj']; decide, fun _ ↦ ?_⟩
                exact cycleGraph_not_adj_ge_six hm6 (by dsimp; omega) (by dsimp; omega)
              · refine ⟨fun h ↦ False.elim (h (cycleGraph_adj_of_val_diff_eq_one rfl)),
                  fun h ↦ False.elim (by rw [SimpleGraph.cycleGraph_adj'] at h; revert h; decide)⟩
              · refine ⟨fun _ ↦ by rw [SimpleGraph.cycleGraph_adj']; decide, fun _ ↦ ?_⟩
                exact cycleGraph_not_adj_ge_six hm6 (by dsimp; omega) (by dsimp; omega)
              · refine ⟨fun _ ↦ by rw [SimpleGraph.cycleGraph_adj']; decide, fun _ ↦ ?_⟩
                exact cycleGraph_not_adj_ge_six hm6 (by dsimp; omega) (by dsimp; omega)
              · refine ⟨fun _ ↦ by rw [SimpleGraph.cycleGraph_adj']; decide, fun _ ↦ ?_⟩
                exact cycleGraph_not_adj_ge_six hm6 (by dsimp; omega) (by dsimp; omega)
              · refine ⟨fun h ↦ False.elim (h (cycleGraph_adj_of_val_diff_eq_one rfl)),
                  fun h ↦ False.elim (by rw [SimpleGraph.cycleGraph_adj'] at h; revert h; decide)⟩
              · refine ⟨fun h ↦ False.elim (h (cycleGraph_adj_of_val_diff_eq_one rfl).symm),
                  fun h ↦ False.elim (by rw [SimpleGraph.cycleGraph_adj'] at h; revert h; decide)⟩
              · refine ⟨fun _ ↦ by rw [SimpleGraph.cycleGraph_adj']; decide, fun _ ↦ ?_⟩
                exact cycleGraph_not_adj_ge_six hm6 (by dsimp; omega) (by dsimp; omega)
              · refine ⟨fun _ ↦ by rw [SimpleGraph.cycleGraph_adj']; decide, fun _ ↦ ?_⟩
                exact cycleGraph_not_adj_ge_six hm6 (by dsimp; omega) (by dsimp; omega)
              · refine ⟨fun _ ↦ by rw [SimpleGraph.cycleGraph_adj']; decide, fun _ ↦ ?_⟩
                exact cycleGraph_not_adj_ge_six hm6 (by dsimp; omega) (by dsimp; omega)
              · refine ⟨fun h ↦ False.elim (h (cycleGraph_adj_of_val_diff_eq_one rfl).symm),
                  fun h ↦ False.elim (by rw [SimpleGraph.cycleGraph_adj'] at h; revert h; decide)⟩
              · refine ⟨fun _ ↦ by rw [SimpleGraph.cycleGraph_adj']; decide, fun _ ↦ ?_⟩
                exact cycleGraph_not_adj_ge_six hm6 (by dsimp; omega) (by dsimp; omega) }
      exact (hch 4 le_rfl).false g

end Gapfree

/-! ### 4. Explicit graph families and Figure 1 witnesses -/

section GraphFamilies

/-- The non-chordal comparison graph $G_{2m}$ obtained by deleting the perfect matching
`{0,1}, {2,3}, ..., {2m-2, 2m-1}` from $K_{2m}$. -/
def extEvenGraph (m : ℕ) : SimpleGraph (Fin (2 * m)) where
  Adj u v := u.val / 2 ≠ v.val / 2
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Adjacency characterization of `extEvenGraph`. -/
@[simp, grind =]
lemma extEvenGraph_adj {m : ℕ} {u v : Fin (2 * m)} :
    (extEvenGraph m).Adj u v ↔ u.val / 2 ≠ v.val / 2 := by rfl

/-- Decidable adjacency for `extEvenGraph`. -/
instance instDecidableRelExtEvenGraphAdj (m : ℕ) : DecidableRel (extEvenGraph m).Adj :=
  fun u v ↦ decidable_of_iff (u.val / 2 ≠ v.val / 2) extEvenGraph_adj.symm

/-- The non-chordal comparison graph $H_{2m+1}$ obtained by taking $G_{2m}$ on
`{0, ..., 2m-1}` and connecting vertex `2m` to `{1, ..., 2m-1}`. -/
def extOddGraph (m : ℕ) : SimpleGraph (Fin (2 * m + 1)) where
  Adj u v :=
    (u.val < 2 * m ∧ v.val < 2 * m ∧ u.val / 2 ≠ v.val / 2) ∨
    (u.val = 2 * m ∧ 0 < v.val ∧ v.val < 2 * m) ∨
    (v.val = 2 * m ∧ 0 < u.val ∧ u.val < 2 * m)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> tauto⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, _, h3⟩ | ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;> omega⟩

/-- Adjacency characterization of `extOddGraph`. -/
@[simp, grind =]
lemma extOddGraph_adj {m : ℕ} {u v : Fin (2 * m + 1)} :
    (extOddGraph m).Adj u v ↔
      (u.val < 2 * m ∧ v.val < 2 * m ∧ u.val / 2 ≠ v.val / 2) ∨
      (u.val = 2 * m ∧ 0 < v.val ∧ v.val < 2 * m) ∨
      (v.val = 2 * m ∧ 0 < u.val ∧ u.val < 2 * m) := by rfl

/-- Decidable adjacency for `extOddGraph`. -/
instance instDecidableRelExtOddGraphAdj (m : ℕ) : DecidableRel (extOddGraph m).Adj :=
  fun u v ↦ decidable_of_iff ((u.val < 2 * m ∧ v.val < 2 * m ∧ u.val / 2 ≠ v.val / 2) ∨
    (u.val = 2 * m ∧ 0 < v.val ∧ v.val < 2 * m) ∨
    (v.val = 2 * m ∧ 0 < u.val ∧ u.val < 2 * m)) extOddGraph_adj.symm

/-- Six-vertex chordal$^*$ graph formed by a $K_4$ on `{0, 1, 2, 3}` with vertex `4` adjacent
to `{0, 2}` and vertex `5` adjacent to `{1, 3}`. -/
def figOneLeft : SimpleGraph (Fin 6) where
  Adj u v :=
    (u.val < 4 ∧ v.val < 4 ∧ u ≠ v) ∨
    (u = 4 ∧ (v = 0 ∨ v = 2)) ∨ (v = 4 ∧ (u = 0 ∨ u = 2)) ∨
    (u = 5 ∧ (v = 1 ∨ v = 3)) ∨ (v = 5 ∧ (u = 1 ∨ u = 3))
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨h1, h2, h3⟩ | h | h | h | h <;> tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

/-- Adjacency characterization of `figOneLeft`. -/
@[simp, grind =]
lemma figOneLeft_adj {u v : Fin 6} :
    figOneLeft.Adj u v ↔
      (u.val < 4 ∧ v.val < 4 ∧ u ≠ v) ∨
      (u = 4 ∧ (v = 0 ∨ v = 2)) ∨ (v = 4 ∧ (u = 0 ∨ u = 2)) ∨
      (u = 5 ∧ (v = 1 ∨ v = 3)) ∨ (v = 5 ∧ (u = 1 ∨ u = 3)) := by rfl

/-- Decidable adjacency for `figOneLeft`. -/
instance instDecidableRelFigOneLeftAdj : DecidableRel figOneLeft.Adj :=
  fun u v ↦ decidable_of_iff ((u.val < 4 ∧ v.val < 4 ∧ u ≠ v) ∨
    (u = 4 ∧ (v = 0 ∨ v = 2)) ∨ (v = 4 ∧ (u = 0 ∨ u = 2)) ∨
    (u = 5 ∧ (v = 1 ∨ v = 3)) ∨ (v = 5 ∧ (u = 1 ∨ u = 3))) figOneLeft_adj.symm

/-- Hub index `r` for `gammaGraph n j`: `1` when `j = n - 1` (star), else
`min ((j + 2) / 2) (n - j)`. -/
def gammaHubCount (n j : ℕ) : ℕ :=
  if j = n - 1 then 1 else min ((j + 2) / 2) (n - j)

/-- Definitional expansion of `gammaHubCount`. -/
lemma gammaHubCount_def (n j : ℕ) :
    gammaHubCount n j = if j = n - 1 then 1 else min ((j + 2) / 2) (n - j) := by rfl

/-- Target hub vertex assigned to leaf index `u ≥ r` in `gammaGraph n j`. -/
def gammaLeafHub (n j u : ℕ) : ℕ :=
  let r := gammaHubCount n j
  let P := j + 1 - r
  if u < 2 * r then u - r
  else if u < 2 * r + P - 1 then 0
  else 1 + (u - (2 * r + P - 1)) / max 1 (P - 1)

/-- Definitional expansion of `gammaLeafHub`. -/
lemma gammaLeafHub_def (n j u : ℕ) :
    gammaLeafHub n j u =
      let r := gammaHubCount n j
      let P := j + 1 - r
      if u < 2 * r then u - r
      else if u < 2 * r + P - 1 then 0
      else 1 + (u - (2 * r + P - 1)) / max 1 (P - 1) := by rfl

/-- Explicit gapfree chordal graph $\Gamma_j$ on `n` vertices (`n ≥ 2`,
`⌈2√n - 2⌉ ≤ j ≤ n - 1`): a clique on the first `r = gammaHubCount n j` vertices with `n - r`
pendant leaves attached via `gammaLeafHub n j`. -/
def gammaGraph (n j : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    let r := gammaHubCount n j
    (u.val < r ∧ v.val < r ∧ u ≠ v) ∨
    (u.val < r ∧ r ≤ v.val ∧ gammaLeafHub n j v.val = u.val) ∨
    (v.val < r ∧ r ≤ u.val ∧ gammaLeafHub n j u.val = v.val)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨h1, h2, h3⟩ | h | h <;> tauto⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, _, h3⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩

/-- Adjacency characterization of `gammaGraph`. -/
@[simp, grind =]
lemma gammaGraph_adj {n j : ℕ} {u v : Fin n} :
    (gammaGraph n j).Adj u v ↔
      (u.val < gammaHubCount n j ∧ v.val < gammaHubCount n j ∧ u ≠ v) ∨
      (u.val < gammaHubCount n j ∧ gammaHubCount n j ≤ v.val ∧
        gammaLeafHub n j v.val = u.val) ∨
      (v.val < gammaHubCount n j ∧ gammaHubCount n j ≤ u.val ∧
        gammaLeafHub n j u.val = v.val) := by rfl

/-- Decidable adjacency for `gammaGraph`. -/
instance instDecidableRelGammaGraphAdj (n j : ℕ) : DecidableRel (gammaGraph n j).Adj :=
  fun u v ↦ decidable_of_iff ((u.val < gammaHubCount n j ∧ v.val < gammaHubCount n j ∧
    u ≠ v) ∨
    (u.val < gammaHubCount n j ∧ gammaHubCount n j ≤ v.val ∧
      gammaLeafHub n j v.val = u.val) ∨
    (v.val < gammaHubCount n j ∧ gammaHubCount n j ≤ u.val ∧
      gammaLeafHub n j u.val = v.val)) gammaGraph_adj.symm

end GraphFamilies

end Papers.arxiv_2502_07320
