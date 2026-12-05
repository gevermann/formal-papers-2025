module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Daniel W. Cranston, Jan van den Heuvel, Ross J. Kang, "Reconfiguration of List Colourings",
   arXiv:2505.08020, https://arxiv.org/abs/2505.08020. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08020.RegularGraphs

import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Data.Finset.Card

/-!
# Regular Graph Reconfiguration: Two-Cut Helpers and Claim 2

Proves `2`-cut component structure, clique-cut helpers, and Claim `clm2A` of `arXiv:2505.08020`:
- `compVerts` and its component membership, connectivity, and cardinality API (`mem_compVerts`,
  `mem_compVerts_iff_mem_supp`, `compVerts_notMem`, `compVerts_nonempty`, `compVerts_adj_mem`,
  `compVerts_disjoint`, `compVerts_connected`, `compVerts_card_eq_natCard`,
  `compVerts_exists_other_of_not_connected`, `connected_induce_compl_singleton`).
- `twoCut_other_comp_subset`, `clique_cut_structure`, `exists_seq_of_subset_comp_not_adj`,
  `exists_seq_of_subset_comp_adj`: structural and reconfiguration lemmas for `2`-cuts in
  `2`-connected `\Delta`-regular graphs.
- `regular_clm2A_isVeryGoodPair`, `twoCut_clique_endpoints_ne`, `regular_clm2A` (Claim `clm2A`):
  for any `2`-cut `{z₁, z₂}` and component `C₂`, either `a` recolours to `b` in at most `6n^2`
  steps or some vertex `v ∈ C₂` is not adjacent to both `z₁` and `z₂`, and every good pair of
  such `v` is very good when `C₁` is a maximum-size component of a `2`-cut.

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`,
Section `\label{regular-sec}`, lines 704-903):
- Claim `\label{clm2A}` (lines 704-811): `regular_clm2A_isVeryGoodPair`,
  `twoCut_clique_endpoints_ne`, `regular_clm2A`, and `2`-cut component helpers.
- Claim `\label{clm3A}` setup (lines 830-903): `exists_seq_of_subset_comp_not_adj`,
  `exists_seq_of_subset_comp_adj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

section TwoCutHelpers

variable {V α : Type*}

/-- The finite set of vertices lying in a connected component `C` of `G - T`. -/
noncomputable def compVerts [Fintype V] (G : SimpleGraph V) (T : Set V)
    (C : (G.induce Tᶜ).ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter fun x ↦
    ∃ hx : x ∈ Tᶜ, (G.induce Tᶜ).connectedComponentMk ⟨x, hx⟩ = C

/-- Membership characterization for `compVerts`. -/
lemma mem_compVerts [Fintype V] {G : SimpleGraph V} {T : Set V}
    {C : (G.induce Tᶜ).ConnectedComponent} {x : V} :
    x ∈ compVerts G T C ↔ ∃ hx : x ∈ Tᶜ, (G.induce Tᶜ).connectedComponentMk ⟨x, hx⟩ = C := by
  classical
  simp [compVerts]

/-- Membership in `compVerts` agrees with membership in `C.supp`. -/
lemma mem_compVerts_iff_mem_supp [Fintype V] {G : SimpleGraph V} {T : Set V}
    {C : (G.induce Tᶜ).ConnectedComponent} {x : ↥Tᶜ} :
    x.1 ∈ compVerts G T C ↔ x ∈ C.supp := by
  rw [mem_compVerts, ConnectedComponent.mem_supp_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨x.2, h⟩⟩

/-- Vertices of `compVerts G T C` lie outside `T`. -/
lemma compVerts_notMem [Fintype V] {G : SimpleGraph V} {T : Set V}
    {C : (G.induce Tᶜ).ConnectedComponent} {x : V} (hx : x ∈ compVerts G T C) : x ∉ T :=
  (mem_compVerts.mp hx).1

/-- Every component `compVerts G T C` is nonempty. -/
lemma compVerts_nonempty [Fintype V] {G : SimpleGraph V} {T : Set V}
    (C : (G.induce Tᶜ).ConnectedComponent) : (compVerts G T C).Nonempty := by
  obtain ⟨⟨x, hx⟩, hxc⟩ := C.nonempty_supp
  exact ⟨x, mem_compVerts.mpr ⟨hx, hxc⟩⟩

/-- Adjacency outside `T` preserves membership in `compVerts G T C`. -/
lemma compVerts_adj_mem [Fintype V] {G : SimpleGraph V} {T : Set V}
    {C : (G.induce Tᶜ).ConnectedComponent} {x y : V}
    (hx : x ∈ compVerts G T C) (hxy : G.Adj x y) (hy : y ∉ T) :
    y ∈ compVerts G T C := by
  obtain ⟨hxT, hxC⟩ := mem_compVerts.mp hx
  refine mem_compVerts.mpr ⟨hy, ?_⟩
  rw [← hxC]
  exact (ConnectedComponent.connectedComponentMk_eq_of_adj
    (show (G.induce Tᶜ).Adj ⟨x, hxT⟩ ⟨y, hy⟩ from hxy)).symm

private lemma adj_mem_insert_compVerts [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {z₁ z₂ : V} {C : (G.induce ({z₁, z₂} : Set V)ᶜ).ConnectedComponent}
    {x y : V} (hx : x ∈ compVerts G {z₁, z₂} C) (hxy : G.Adj x y) :
    y ∈ insert z₁ (insert z₂ (compVerts G {z₁, z₂} C)) := by
  by_cases h1 : y = z₁
  · rw [h1]; exact Finset.mem_insert_self _ _
  · by_cases h2 : y = z₂
    · rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · have hyT : y ∉ ({z₁, z₂} : Set V) := by rintro (rfl | rfl) <;> [exact h1 rfl; exact h2 rfl]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (compVerts_adj_mem hx hxy hyT))

/-- Distinct connected components of `G - T` have disjoint `compVerts`. -/
lemma compVerts_disjoint [Fintype V] {G : SimpleGraph V} {T : Set V}
    {C₁ C₂ : (G.induce Tᶜ).ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (compVerts G T C₁) (compVerts G T C₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨_, h₁⟩ := mem_compVerts.mp hx₁
  obtain ⟨_, h₂⟩ := mem_compVerts.mp hx₂
  exact hne (h₁.symm.trans h₂)

/-- The subgraph of `G` induced by `compVerts G T C` is connected. -/
lemma compVerts_connected [Fintype V] {G : SimpleGraph V} {T : Set V}
    (C : (G.induce Tᶜ).ConnectedComponent) :
    (G.induce (compVerts G T C : Set V)).Connected := by
  classical
  refine { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, nonempty := ?_ }
  · obtain ⟨hxT, hxC⟩ := mem_compVerts.mp hx
    obtain ⟨hyT, hyC⟩ := mem_compVerts.mp hy
    obtain ⟨p⟩ := ConnectedComponent.exact (hxC.trans hyC.symm)
    have hsupp : ∀ z ∈ (p.map (Embedding.induce Tᶜ).toHom).support,
        z ∈ (compVerts G T C : Set V) := by
      intro z hz
      simp only [Walk.support_map, List.mem_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have hr : (G.induce Tᶜ).Reachable ⟨x, hxT⟩ w := ⟨p.takeUntil w hw⟩
      exact mem_compVerts.mpr ⟨w.2, (ConnectedComponent.sound hr).symm.trans hxC⟩
    exact ⟨(p.map (Embedding.induce Tᶜ).toHom).induce _ hsupp⟩
  · obtain ⟨x, hx⟩ := compVerts_nonempty C
    exact ⟨⟨x, hx⟩⟩

/-- Cardinality of `compVerts G T C` equals `Nat.card C`. -/
lemma compVerts_card_eq_natCard [Fintype V] {G : SimpleGraph V} {T : Set V}
    (C : (G.induce Tᶜ).ConnectedComponent) : (compVerts G T C).card = Nat.card C := by
  classical
  have hcoe : (compVerts G T C : Set V) = Subtype.val '' C.supp := by
    ext x
    simp only [Finset.mem_coe, mem_compVerts, Set.mem_image, ConnectedComponent.mem_supp_iff,
      Subtype.exists, Set.mem_compl_iff]
    exact ⟨fun ⟨hx, hC⟩ ↦ ⟨x, hx, hC, rfl⟩, fun ⟨y, hy, hyC, hyx⟩ ↦ hyx ▸ ⟨hy, hyC⟩⟩
  rw [← Set.ncard_coe_finset, hcoe, Set.ncard_image_of_injective _ Subtype.val_injective,
    C.ncard_supp]

/-- If `G` is `2`-connected and `G - T` is disconnected for `T.encard ≤ 2`, every component `C`
admits another distinct component `D`. -/
lemma compVerts_exists_other_of_not_connected {G : SimpleGraph V}
    (hconn2 : G.IsVertexConnected 2) {T : Set V} (hT_le : T.encard ≤ 2)
    (hdisc : ¬ (G.induce Tᶜ).Connected) (C : (G.induce Tᶜ).ConnectedComponent) :
    ∃ D : (G.induce Tᶜ).ConnectedComponent, D ≠ C := by
  have hcard3 : (3 : ℕ∞) ≤ ENat.card V := by
    have h := hconn2.add_one_le_card; norm_num at h; exact h
  have hne : Nonempty (Tᶜ : Set V) := by
    by_contra h; rw [nonempty_subtype, not_exists] at h
    have huniv : (Set.univ : Set V) ⊆ T := fun z _ ↦ by by_contra hz; exact h z hz
    have hle : ENat.card V ≤ 2 :=
      (Set.encard_univ V).symm ▸ (Set.encard_le_encard huniv).trans hT_le
    exact absurd (hcard3.trans hle) (by decide)
  have hnotpre : ¬ (G.induce Tᶜ).Preconnected := fun hp ↦ hdisc ⟨hp⟩
  rw [SimpleGraph.Preconnected, not_forall] at hnotpre
  obtain ⟨p, hnp⟩ := hnotpre
  rw [not_forall] at hnp
  obtain ⟨q, hnq⟩ := hnp
  by_cases hpC : (G.induce Tᶜ).connectedComponentMk p = C
  · exact ⟨(G.induce Tᶜ).connectedComponentMk q,
      fun hqC ↦ hnq (ConnectedComponent.exact (hpC.trans hqC.symm))⟩
  · exact ⟨(G.induce Tᶜ).connectedComponentMk p, hpC⟩

private lemma exists_adj_compVerts_of_walk [Fintype V] {G : SimpleGraph V}
    {z₁ z₂ t t' : V} (ht_mem : t = z₁ ∨ t = z₂) (ht'_mem : t' = z₁ ∨ t' = z₂) (htt' : t ≠ t')
    {C : (G.induce ({z₁, z₂} : Set V)ᶜ).ConnectedComponent} :
    ∀ {a b : ↥(({t'} : Set V)ᶜ)}, (G.induce ({t'} : Set V)ᶜ).Walk a b →
      a.1 ∈ compVerts G {z₁, z₂} C → b.1 ∉ compVerts G {z₁, z₂} C →
      ∃ v ∈ compVerts G {z₁, z₂} C, G.Adj t v
  | _, _, Walk.nil, ha, hb => absurd ha hb
  | a, _, Walk.cons hadj p, ha, hb => by
    rename_i y
    by_cases hy : y.1 ∈ compVerts G {z₁, z₂} C
    · exact exists_adj_compVerts_of_walk ht_mem ht'_mem htt' p hy hb
    · have hyt' : y.1 ≠ t' := fun h ↦ y.2 (Set.mem_singleton_iff.mpr h)
      have hyT : y.1 ∈ ({z₁, z₂} : Set V) := by
        by_contra hy_not; exact hy (compVerts_adj_mem ha hadj hy_not)
      have hyt : y.1 = t := by
        rcases ht_mem with h1 | h1 <;> rcases ht'_mem with h2 | h2 <;>
          rcases hyT with h3 | h3 <;> simp_all
      exact ⟨a.1, ha, hyt ▸ hadj.symm⟩

private lemma exists_adj_compVerts_of_mem [Fintype V] {G : SimpleGraph V}
    (hconn2 : G.IsVertexConnected 2) {z₁ z₂ : V} (hzne : z₁ ≠ z₂)
    (hdisc : ¬ (G.induce ({z₁, z₂} : Set V)ᶜ).Connected)
    (C : (G.induce ({z₁, z₂} : Set V)ᶜ).ConnectedComponent)
    {t : V} (ht : t = z₁ ∨ t = z₂) :
    ∃ v ∈ compVerts G {z₁, z₂} C, G.Adj t v := by
  classical
  let t' : V := if t = z₁ then z₂ else z₁
  have ht'_mem : t' = z₁ ∨ t' = z₂ := by by_cases h : t = z₁ <;> simp [t', h]
  have htt' : t ≠ t' := by
    rcases ht with rfl | rfl
    · simpa [t'] using hzne
    · simp [t', hzne.symm]
  have ht'_set : t' ∈ ({z₁, z₂} : Set V) := ht'_mem.elim (fun h ↦ h ▸ Set.mem_insert _ _)
    (fun h ↦ h ▸ Set.mem_insert_of_mem _ rfl)
  have hT_le : ({z₁, z₂} : Set V).encard ≤ 2 :=
    (Set.encard_insert_le {z₂} z₁).trans (by norm_num)
  obtain ⟨D, hDC⟩ := compVerts_exists_other_of_not_connected hconn2 hT_le hdisc C
  obtain ⟨u, hu⟩ := compVerts_nonempty C
  obtain ⟨w, hw⟩ := compVerts_nonempty D
  have hu' : u ∈ ({t'} : Set V)ᶜ := fun h ↦
    compVerts_notMem hu (Set.mem_singleton_iff.mp h ▸ ht'_set)
  have hw' : w ∈ ({t'} : Set V)ᶜ := fun h ↦
    compVerts_notMem hw (Set.mem_singleton_iff.mp h ▸ ht'_set)
  have hpre := (isVertexConnected_iff.mp hconn2).2 (s := {t'}) (by simp)
  obtain ⟨P⟩ := hpre ⟨u, hu'⟩ ⟨w, hw'⟩
  have hw_not_C : w ∉ compVerts G {z₁, z₂} C :=
    Finset.disjoint_left.mp (compVerts_disjoint hDC) hw
  exact exists_adj_compVerts_of_walk ht ht'_mem htt' P hu hw_not_C

/-- Removing any single vertex from a `2`-connected graph leaves a connected induced subgraph. -/
lemma connected_induce_compl_singleton {G : SimpleGraph V}
    (hconn2 : G.IsVertexConnected 2) (u : V) :
    (G.induce ({u} : Set V)ᶜ).Connected := by
  have hcard3 : 3 ≤ ENat.card V := by
    have h := hconn2.add_one_le_card; norm_num at h; exact h
  have hpre := (isVertexConnected_iff.mp hconn2).2 (s := {u}) (by simp)
  have hne : Nonempty (({u} : Set V)ᶜ : Set V) := by
    by_contra h; rw [nonempty_subtype, not_exists] at h
    have huniv : (Set.univ : Set V) ⊆ {u} := fun z _ ↦ by by_contra hz; exact h z hz
    have hle : ENat.card V ≤ 1 := by
      calc ENat.card V = (Set.univ : Set V).encard := (Set.encard_univ V).symm
        _ ≤ ({u} : Set V).encard := Set.encard_le_encard huniv
        _ = 1 := Set.encard_singleton u
    exact absurd (hcard3.trans hle) (by decide)
  exact ⟨hpre⟩

private lemma walk_reroute {G : SimpleGraph V} {u₁ u₂ u₂' : V}
    (hu₂' : u₂' ∉ ({u₁, u₂} : Set V))
    (hr : ∀ y : V, y ∉ ({u₁, u₂} : Set V) → G.Adj u₂ y → y ≠ u₂' → G.Adj u₂' y) :
    ∀ {a b : ↥(({u₁} : Set V)ᶜ)}, (G.induce ({u₁} : Set V)ᶜ).Walk a b →
      ∀ (ha : a.1 ∈ ({u₁, u₂} : Set V)ᶜ) (hb : b.1 ∈ ({u₁, u₂} : Set V)ᶜ),
        (G.induce ({u₁, u₂} : Set V)ᶜ).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩
  | _, _, Walk.nil, ha, hb => Reachable.refl _
  | a, b, Walk.cons hadj₁ p, ha, hb => by
    rename_i y
    by_cases hy : y.1 = u₂
    · cases p with
      | nil => exact absurd hy fun h ↦ hb (by simp [h])
      | @cons _ z _ hadj₂ q =>
        have hz : z.1 ∈ ({u₁, u₂} : Set V)ᶜ := by
          rintro (hz₁ | hz₂)
          · exact z.2 hz₁
          · have hadj₂' : G.Adj y.1 z.1 := hadj₂
            rw [hy, hz₂] at hadj₂'
            exact G.loopless.irrefl u₂ hadj₂'
        have hau₂ : G.Adj u₂ a.1 := hy ▸ hadj₁.symm
        have hzu₂ : G.Adj u₂ z.1 := hy ▸ hadj₂
        have hreach_au : (G.induce ({u₁, u₂} : Set V)ᶜ).Reachable ⟨a.1, ha⟩ ⟨u₂', hu₂'⟩ := by
          by_cases hau : a.1 = u₂'
          · subst hau; exact Reachable.refl _
          · exact Adj.reachable (hr a.1 ha hau₂ hau).symm
        have hreach_uz : (G.induce ({u₁, u₂} : Set V)ᶜ).Reachable ⟨u₂', hu₂'⟩ ⟨z.1, hz⟩ := by
          by_cases hzu : z.1 = u₂'
          · subst hzu; exact Reachable.refl _
          · exact Adj.reachable (hr z.1 hz hzu₂ hzu)
        exact (hreach_au.trans hreach_uz).trans (walk_reroute hu₂' hr q hz hb)
    · have hy_mem : y.1 ∈ ({u₁, u₂} : Set V)ᶜ := by
        rintro (hy₁ | hy₂) <;> [exact y.2 hy₁; exact hy hy₂]
      exact Adj.reachable (show (G.induce _).Adj ⟨a.1, ha⟩ ⟨y.1, hy_mem⟩ from hadj₁)
        |>.trans (walk_reroute hu₂' hr p hy_mem hb)

private lemma connected_induce_pair_compl_of_reroute {G : SimpleGraph V}
    {u₁ u₂ u₂' : V} (hconn1 : (G.induce ({u₁} : Set V)ᶜ).Connected)
    (hu₂' : u₂' ∉ ({u₁, u₂} : Set V))
    (hr : ∀ y : V, y ∉ ({u₁, u₂} : Set V) → G.Adj u₂ y → y ≠ u₂' → G.Adj u₂' y) :
    (G.induce ({u₁, u₂} : Set V)ᶜ).Connected := by
  refine { preconnected := fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ ?_, nonempty := ⟨⟨u₂', hu₂'⟩⟩ }
  have hp₁ : p ∈ ({u₁} : Set V)ᶜ := fun h ↦ hp (by simp at h; simp [h])
  have hq₁ : q ∈ ({u₁} : Set V)ᶜ := fun h ↦ hq (by simp at h; simp [h])
  obtain ⟨W⟩ := hconn1.preconnected ⟨p, hp₁⟩ ⟨q, hq₁⟩
  exact walk_reroute hu₂' hr W hp hq

private lemma isGoodPair_swap_induce_connected {G : SimpleGraph V} {u₁ u₂ : V}
    (hc : (G.induce ({u₂, u₁} : Set V)ᶜ).Connected) :
    (G.induce ({u₁, u₂} : Set V)ᶜ).Connected := by
  have hswap : ({u₁, u₂} : Set V) = {u₂, u₁} := Set.pair_comm u₁ u₂
  let e : (G.induce ({u₁, u₂} : Set V)ᶜ) ≃g (G.induce ({u₂, u₁} : Set V)ᶜ) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hswap ▸ hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, hswap.symm ▸ hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact e.symm.connected_iff.mp hc

/-- Given a `2`-cut `{t₁, t₂}` and a vertex `q ∈ C'` not adjacent to both `t₁` and `t₂` with
neighbours `q₁, q₂`, there is a component `M` of `G - {q₁, q₂}` containing every other component
`E ≠ C'` of `G - {t₁, t₂}` together with `(t₁, t₂) \ {q₁, q₂}` (and at least one of `t₁, t₂`). -/
lemma twoCut_other_comp_subset [Fintype V] {G : SimpleGraph V}
    (hconn2 : G.IsVertexConnected 2) {t₁ t₂ : V}
    (hdisc : ¬ (G.induce ({t₁, t₂} : Set V)ᶜ).Connected)
    {C' : (G.induce ({t₁, t₂} : Set V)ᶜ).ConnectedComponent}
    {q : V} (hqH' : q ∈ compVerts G {t₁, t₂} C') (hq_not : ¬ (G.Adj q t₁ ∧ G.Adj q t₂))
    {q₁ q₂ : V} (hqq₁ : G.Adj q q₁) (hqq₂ : G.Adj q q₂) :
    ∃ M : (G.induce ({q₁, q₂} : Set V)ᶜ).ConnectedComponent,
      (∃ t₀ : V, (t₀ = t₁ ∨ t₀ = t₂) ∧ t₀ ∈ compVerts G {q₁, q₂} M) ∧
      (∀ t : V, (t = t₁ ∨ t = t₂) → t ∈ ({q₁, q₂} : Set V)ᶜ →
        t ∈ compVerts G {q₁, q₂} M) ∧
      (∀ E : (G.induce ({t₁, t₂} : Set V)ᶜ).ConnectedComponent, E ≠ C' →
        compVerts G {t₁, t₂} E ⊆ compVerts G {q₁, q₂} M) := by
  classical
  have htne : t₁ ≠ t₂ := fun h ↦ by
    have hset : ({t₁, t₂} : Set V) = {t₁} := by rw [h, Set.pair_eq_singleton]
    rw [hset] at hdisc
    exact hdisc (connected_induce_compl_singleton hconn2 t₁)
  have ht₀_ex : ∃ t₀ : V, (t₀ = t₁ ∨ t₀ = t₂) ∧ t₀ ∈ ({q₁, q₂} : Set V)ᶜ := by
    by_contra hno; push Not at hno
    have h1 : t₁ ∈ ({q₁, q₂} : Set V) := by by_contra h; exact hno t₁ (Or.inl rfl) h
    have h2 : t₂ ∈ ({q₁, q₂} : Set V) := by by_contra h; exact hno t₂ (Or.inr rfl) h
    apply hq_not; constructor
    · rcases h1 with rfl | rfl <;> [exact hqq₁; exact hqq₂]
    · rcases h2 with rfl | rfl <;> [exact hqq₁; exact hqq₂]
  obtain ⟨t₀, ht₀_mem, ht₀_compl⟩ := ht₀_ex
  let M := (G.induce ({q₁, q₂} : Set V)ᶜ).connectedComponentMk ⟨t₀, ht₀_compl⟩
  have hq₁_in := adj_mem_insert_compVerts hqH' hqq₁
  have hq₂_in := adj_mem_insert_compVerts hqH' hqq₂
  have hnot_q_of_ne : ∀ (E : (G.induce ({t₁, t₂} : Set V)ᶜ).ConnectedComponent), E ≠ C' →
      ∀ y ∈ compVerts G {t₁, t₂} E, y ∈ ({q₁, q₂} : Set V)ᶜ := by
    intro E hEC' y hyE hy
    have hy_in : y ∈ insert t₁ (insert t₂ (compVerts G {t₁, t₂} C')) := by
      rcases hy with rfl | rfl <;> [exact hq₁_in; exact hq₂_in]
    rcases Finset.mem_insert.mp hy_in with hy1 | hy'
    · exact compVerts_notMem hyE (by simp [hy1])
    · rcases Finset.mem_insert.mp hy' with hy2 | hyC'
      · exact compVerts_notMem hyE (by simp [hy2])
      · exact Finset.disjoint_left.mp (compVerts_disjoint hEC') hyE hyC'
  have hE_sub : ∀ E : (G.induce ({t₁, t₂} : Set V)ᶜ).ConnectedComponent, E ≠ C' →
      compVerts G {t₁, t₂} E ⊆ compVerts G {q₁, q₂} M := by
    intro E hEC' y hyE
    have hy_compl := hnot_q_of_ne E hEC' y hyE
    obtain ⟨z, hzE, ht₀z⟩ := exists_adj_compVerts_of_mem hconn2 htne hdisc E ht₀_mem
    have hz_compl := hnot_q_of_ne E hEC' z hzE
    have hr_tz : (G.induce ({q₁, q₂} : Set V)ᶜ).Reachable ⟨t₀, ht₀_compl⟩ ⟨z, hz_compl⟩ :=
      Adj.reachable ht₀z
    obtain ⟨p⟩ := (compVerts_connected E).preconnected ⟨z, hzE⟩ ⟨y, hyE⟩
    have hsupp : ∀ v ∈ (p.map (Embedding.induce (compVerts G {t₁, t₂} E : Set V)).toHom).support,
        v ∈ ({q₁, q₂} : Set V)ᶜ := by
      intro v hv
      simp only [Walk.support_map, List.mem_map] at hv
      obtain ⟨w, _, rfl⟩ := hv
      exact hnot_q_of_ne E hEC' w.1 w.2
    have hr_ty := hr_tz.trans ⟨(p.map (Embedding.induce _).toHom).induce _ hsupp⟩
    exact mem_compVerts.mpr ⟨hy_compl, (ConnectedComponent.sound hr_ty).symm⟩
  have hT_sub : ∀ t : V, (t = t₁ ∨ t = t₂) → t ∈ ({q₁, q₂} : Set V)ᶜ →
      t ∈ compVerts G {q₁, q₂} M := by
    intro t ht_mem ht_compl
    have hT_le : ({t₁, t₂} : Set V).encard ≤ 2 :=
      (Set.encard_insert_le {t₂} t₁).trans (by norm_num)
    obtain ⟨E₀, hE₀C'⟩ := compVerts_exists_other_of_not_connected hconn2 hT_le hdisc C'
    obtain ⟨z', hz'E₀, htz'⟩ := exists_adj_compVerts_of_mem hconn2 htne hdisc E₀ ht_mem
    have hz'_M := hE_sub E₀ hE₀C' hz'E₀
    exact compVerts_adj_mem hz'_M htz'.symm ht_compl
  exact ⟨M, ⟨t₀, ht₀_mem, mem_compVerts.mpr ⟨ht₀_compl, rfl⟩⟩, hT_sub, hE_sub⟩

/-- Structural characterization of a `2`-cut component `C` in which every vertex is adjacent to
both cut vertices `z₁, z₂`: `C` is a `(Δ - 1)`-clique, `z₁` and `z₂` are non-adjacent with unique
external neighbours, and every good pair of `z₁` or `z₂` is very good. -/
lemma clique_cut_structure [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hconn2 : G.IsVertexConnected 2)
    (hreg : G.IsRegularOfDegree Δ) (hΔ : 3 ≤ Δ) {z₁ z₂ : V} (hzne : z₁ ≠ z₂)
    (hdisc : ¬ (G.induce ({z₁, z₂} : Set V)ᶜ).Connected)
    (C : (G.induce ({z₁, z₂} : Set V)ᶜ).ConnectedComponent)
    (hall : ∀ v ∈ compVerts G {z₁, z₂} C, G.Adj v z₁ ∧ G.Adj v z₂) :
    (compVerts G {z₁, z₂} C).card = Δ - 1 ∧
    (∀ u ∈ compVerts G {z₁, z₂} C, ∀ v ∈ compVerts G {z₁, z₂} C, u ≠ v → G.Adj u v) ∧
    (∀ v ∈ compVerts G {z₁, z₂} C,
      G.neighborFinset v ⊆ insert z₁ (insert z₂ ((compVerts G {z₁, z₂} C).erase v))) ∧
    ¬ G.Adj z₁ z₂ ∧
    (∃! u : V, u ∉ compVerts G {z₁, z₂} C ∧ G.Adj z₁ u) ∧
    (∃! u : V, u ∉ compVerts G {z₁, z₂} C ∧ G.Adj z₂ u) ∧
    (∀ {c : G.Coloring α} {t y₁ y₂ : V}, (t = z₁ ∨ t = z₂) →
      IsGoodPair G c t y₁ y₂ → IsVeryGoodPair G c t y₁ y₂) := by
  let H := compVerts G {z₁, z₂} C
  have hT_le : ({z₁, z₂} : Set V).encard ≤ 2 :=
    (Set.encard_insert_le {z₂} z₁).trans (by norm_num)
  obtain ⟨D, hDC⟩ := compVerts_exists_other_of_not_connected hconn2 hT_le hdisc C
  obtain ⟨u₁, hu₁D, hz₁u₁⟩ := exists_adj_compVerts_of_mem hconn2 hzne hdisc D (Or.inl rfl)
  obtain ⟨u₂, hu₂D, hz₂u₂⟩ := exists_adj_compVerts_of_mem hconn2 hzne hdisc D (Or.inr rfl)
  have hu₁H : u₁ ∉ H := Finset.disjoint_left.mp (compVerts_disjoint hDC) hu₁D
  have hu₂H : u₂ ∉ H := Finset.disjoint_left.mp (compVerts_disjoint hDC) hu₂D
  have h_sub_of : ∀ {t u : V}, G.Adj t u → (∀ w ∈ H, G.Adj w t) →
      insert u H ⊆ G.neighborFinset t := fun {t _} htu hall_t w hw ↦
    (G.mem_neighborFinset t w).mpr
      ((Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ htu) (fun hwH ↦ (hall_t w hwH).symm))
  have hz₁_sub := h_sub_of hz₁u₁ (fun w hw ↦ (hall w hw).1)
  have hz₂_sub := h_sub_of hz₂u₂ (fun w hw ↦ (hall w hw).2)
  have hcard_le : H.card + 1 ≤ Δ := by
    rw [← Finset.card_insert_of_notMem hu₁H, ← hreg.degree_eq z₁,
      ← G.card_neighborFinset_eq_degree z₁]
    exact Finset.card_le_card hz₁_sub
  have hN_sub : ∀ v ∈ H, G.neighborFinset v ⊆ insert z₁ (insert z₂ (H.erase v)) := by
    intro v hv w hw
    rw [mem_neighborFinset] at hw
    by_cases h1 : w = z₁
    · exact h1 ▸ Finset.mem_insert_self _ _
    · by_cases h2 : w = z₂
      · exact h2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have hwT : w ∉ ({z₁, z₂} : Set V) := by
          rintro (rfl | rfl) <;> [exact h1 rfl; exact h2 rfl]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hw.ne', compVerts_adj_mem hv hw hwT⟩))
  have hnot_ins : ∀ u ∈ H, z₁ ∉ insert z₂ (H.erase u) ∧ z₂ ∉ H.erase u := fun u _ ↦
    ⟨fun h ↦ (Finset.mem_insert.mp h).elim hzne fun h' ↦
      compVerts_notMem (Finset.erase_subset u H h') (by simp),
     fun h ↦ compVerts_notMem (Finset.erase_subset u H h) (by simp)⟩
  have hcard_ge : Δ ≤ H.card + 1 := by
    obtain ⟨v₀, hv₀⟩ := compVerts_nonempty C
    change v₀ ∈ H at hv₀
    have hle := Finset.card_le_card (hN_sub v₀ hv₀)
    have ⟨hn1, hn2⟩ := hnot_ins v₀ hv₀
    rw [G.card_neighborFinset_eq_degree, hreg.degree_eq v₀, Finset.card_insert_of_notMem hn1,
      Finset.card_insert_of_notMem hn2, Finset.card_erase_of_mem hv₀] at hle
    have hpos : 1 ≤ H.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
    omega
  have hH_card : H.card = Δ - 1 := by omega
  have hclique : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v := fun u hu v hv huv ↦ by
    have ⟨hn1, hn2⟩ := hnot_ins u hu
    have heq := Finset.eq_of_subset_of_card_le (hN_sub u hu) (by
      rw [G.card_neighborFinset_eq_degree, hreg.degree_eq u, Finset.card_insert_of_notMem hn1,
        Finset.card_insert_of_notMem hn2, Finset.card_erase_of_mem hu]
      omega)
    have hv_mem : v ∈ insert z₁ (insert z₂ (H.erase u)) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩))
    exact (G.mem_neighborFinset u v).mp (heq ▸ hv_mem)
  have h_nbr_eq : ∀ {t u : V}, u ∉ H → G.Adj t u → insert u H ⊆ G.neighborFinset t →
      G.neighborFinset t = insert u H ∧ (∃! w : V, w ∉ H ∧ G.Adj t w) := by
    intro t u huH htu hsub
    have heq : G.neighborFinset t = insert u H := (Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_insert_of_notMem huH, G.card_neighborFinset_eq_degree, hreg.degree_eq t]
      omega)).symm
    refine ⟨heq, u, ⟨huH, htu⟩, fun w ⟨hwH, htw⟩ ↦ ?_⟩
    exact (Finset.mem_insert.mp (heq ▸ (G.mem_neighborFinset t w).mpr htw)).resolve_right hwH
  obtain ⟨hz₁_eq, huniq₁⟩ := h_nbr_eq hu₁H hz₁u₁ hz₁_sub
  obtain ⟨hz₂_eq, huniq₂⟩ := h_nbr_eq hu₂H hz₂u₂ hz₂_sub
  have hznadj : ¬ G.Adj z₁ z₂ := fun hadj ↦ by
    rcases Finset.mem_insert.mp (hz₁_eq ▸ (G.mem_neighborFinset z₁ z₂).mpr hadj) with rfl | h
    · exact compVerts_notMem hu₁D (by simp)
    · exact compVerts_notMem h (by simp)
  have hvg_t : ∀ {c : G.Coloring α} {t y₁ y₂ : V}, (t = z₁ ∨ t = z₂) →
      IsGoodPair G c t y₁ y₂ → IsVeryGoodPair G c t y₁ y₂ := fun {c t y₁ y₂} ht hgp ↦ by
    refine ⟨hgp, ?_⟩
    have hsplit : ∀ y, G.Adj t y → y ∈ H ∨ (t = z₁ ∧ y = u₁) ∨ (t = z₂ ∧ y = u₂) := fun y hty ↦ by
      rcases ht with ht1 | ht2
      · rw [ht1] at hty
        rcases Finset.mem_insert.mp (hz₁_eq ▸ (G.mem_neighborFinset z₁ y).mpr hty) with rfl | h
        · exact Or.inr (Or.inl ⟨ht1, rfl⟩)
        · exact Or.inl h
      · rw [ht2] at hty
        rcases Finset.mem_insert.mp (hz₂_eq ▸ (G.mem_neighborFinset z₂ y).mpr hty) with rfl | h
        · exact Or.inr (Or.inr ⟨ht2, rfl⟩)
        · exact Or.inl h
    have hr_reroute : ∀ {p q : V}, p ∉ H → q ∈ H →
        (G.induce ({p, q} : Set V)ᶜ).Connected := fun {p q} hpH hqH ↦ by
      obtain ⟨q', hq'_mem⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hqH]; omega :
        0 < (H.erase q).card)
      obtain ⟨hq'ne, hq'H⟩ := Finset.mem_erase.mp hq'_mem
      have hq'_not : q' ∉ ({p, q} : Set V) := by
        rintro (rfl | rfl) <;> [exact hpH hq'H; exact hq'ne rfl]
      refine connected_induce_pair_compl_of_reroute
        (connected_induce_compl_singleton hconn2 p) hq'_not fun y _ hqy hyq' ↦ ?_
      rcases Finset.mem_insert.mp (hN_sub q hqH ((G.mem_neighborFinset q y).mpr hqy))
        with rfl | hy_mem'
      · exact (hall q' hq'H).1
      · rcases Finset.mem_insert.mp hy_mem' with rfl | hyH
        · exact (hall q' hq'H).2
        · exact hclique q' hq'H y (Finset.erase_subset q H hyH) hyq'.symm
    rcases hsplit y₁ hgp.2.1 with hy₁H | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hsplit y₂ hgp.2.2.1 with hy₂H | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (hclique y₁ hy₁H y₂ hy₂H hgp.1) hgp.not_adj
      · exact isGoodPair_swap_induce_connected (hr_reroute hu₁H hy₁H)
      · exact isGoodPair_swap_induce_connected (hr_reroute hu₂H hy₁H)
    · rcases hsplit y₂ hgp.2.2.1 with hy₂H | ⟨_, rfl⟩ | ⟨h12, _⟩
      · exact hr_reroute hu₁H hy₂H
      · exact absurd rfl hgp.1
      · exact absurd h12 hzne
    · rcases hsplit y₂ hgp.2.2.1 with hy₂H | ⟨h21, _⟩ | ⟨_, rfl⟩
      · exact hr_reroute hu₂H hy₂H
      · exact absurd h21.symm hzne
      · exact absurd rfl hgp.1
  exact ⟨hH_card, hclique, hN_sub, hznadj, huniq₁, huniq₂, @hvg_t⟩

private lemma clique_cut_recolor_avoid [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ)
    {S : Finset α} (hS : S.card = Δ + 1)
    (H : Finset V) (hH2 : 2 ≤ H.card) (hclique : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v)
    {z₁ z₂ : V} (hall : ∀ v ∈ H, G.Adj v z₁ ∧ G.Adj v z₂)
    (hN_sub : ∀ v ∈ H, G.neighborFinset v ⊆ insert z₁ (insert z₂ (H.erase v)))
    {b' : G.Coloring α} (hb' : b'.RespectsList (fun _ ↦ S))
    {y₁ y₂ : V} (hy₁_adj : G.Adj z₂ y₁) (hy₁_not : y₁ ∉ H) (hy₂H : y₂ ∈ H)
    (hb'_eq : b' y₁ = b' y₂) (hz₂_unf : IsVertexUnfrozen G (fun _ ↦ S) b' z₂) :
    ∃ (b'' : G.Coloring α) (seq : List (G.Coloring α)) (y₂' : V),
      IsListRecoloringSeqFrom (fun _ ↦ S) b' b'' seq ∧
      y₂' ∈ H ∧ y₂' ≠ y₂ ∧ b'' y₁ = b' y₁ ∧ b'' y₂' = b' y₁ ∧ seq.length - 1 ≤ 3 := by
  classical
  have hplus := isPlusList_const_of_isRegular hreg hS
  have recolor_of_unfrozen : ∀ (c : G.Coloring α), c.RespectsList (fun _ ↦ S) →
      c y₁ = b' y₁ → c y₂ = b' y₁ → IsVertexUnfrozen G (fun _ ↦ S) c y₂ →
      ∃ (b'' : G.Coloring α) (seq : List (G.Coloring α)) (y₂' : V),
        IsListRecoloringSeqFrom (fun _ ↦ S) c b'' seq ∧
        y₂' ∈ H ∧ y₂' ≠ y₂ ∧ b'' y₁ = b' y₁ ∧ b'' y₂' = b' y₁ ∧ seq.length - 1 ≤ 2 := by
    intro c hcL hcy₁ hcy₂ hy₂_unf
    obtain ⟨col, hcolS, hcolne, hcolnbr⟩ := hy₂_unf
    let c₁ := c.recolorVertex y₂ col hcolnbr
    have hs₁ := IsListRecoloringSeqFrom.of_recolorVertex hcL y₂ col hcolnbr hcolS
    have hc₁L := hs₁.2 c₁ (by simp [c₁])
    obtain ⟨y₂', hy₂'_mem⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hy₂H]; omega : 0 < (H.erase y₂).card)
    obtain ⟨hy₂'_ne, hy₂'H⟩ := Finset.mem_erase.mp hy₂'_mem
    have hy₂'_free : ∀ u : V, G.Adj y₂' u → c₁ u ≠ b' y₁ := fun u hu ↦ by
      rcases Finset.mem_insert.mp (hN_sub y₂' hy₂'H ((G.mem_neighborFinset y₂' u).mpr hu))
        with rfl | hu_mem'
      · rw [c.recolorVertex_of_ne y₂ col hcolnbr (hall y₂ hy₂H).1.ne']
        exact fun h ↦ c.valid (hall y₂ hy₂H).1.symm (h.trans hcy₂.symm)
      · rcases Finset.mem_insert.mp hu_mem' with rfl | huH
        · rw [c.recolorVertex_of_ne y₂ col hcolnbr (hall y₂ hy₂H).2.ne']
          exact fun h ↦ c.valid hy₁_adj (h.trans hcy₁.symm)
        · by_cases huy₂ : u = y₂
          · subst huy₂; simpa [c₁, hcy₂] using hcolne
          · rw [c.recolorVertex_of_ne y₂ col hcolnbr huy₂]
            exact fun h ↦ c.valid (hclique y₂ hy₂H u (Finset.erase_subset y₂' H huH)
              (Ne.symm huy₂)) (hcy₂.trans h.symm)
    let b'' := c₁.recolorVertex y₂' (b' y₁) hy₂'_free
    have hb''y₁ : b'' y₁ = b' y₁ := by
      rw [c₁.recolorVertex_of_ne y₂' (b' y₁) hy₂'_free (by rintro rfl; exact hy₁_not hy₂'H),
        c.recolorVertex_of_ne y₂ col hcolnbr (by rintro rfl; exact hy₁_not hy₂H), hcy₁]
    have hs₂ := IsListRecoloringSeqFrom.of_recolorVertex hc₁L y₂' (b' y₁) hy₂'_free (hb' y₁)
    exact ⟨b'', [c, c₁] ++ [c₁, b''].tail, y₂', hs₁.append hs₂, hy₂'H, hy₂'_ne, hb''y₁,
      by simp [b''], by simp⟩
  by_cases hy₂_unf : IsVertexUnfrozen G (fun _ ↦ S) b' y₂
  · obtain ⟨b'', seq, y₂', hseq, hy₂'H, hy₂'_ne, hb''₁, hb''₂, hlen⟩ :=
      recolor_of_unfrozen b' hb' rfl hb'_eq.symm hy₂_unf
    exact ⟨b'', seq, y₂', hseq, hy₂'H, hy₂'_ne, hb''₁, hb''₂, hlen.trans (by omega)⟩
  · obtain ⟨col, hcolS, hcolne, hcolnbr⟩ := hz₂_unf
    let b₀ := b'.recolorVertex z₂ col hcolnbr
    have hs₀ := IsListRecoloringSeqFrom.of_recolorVertex hb' z₂ col hcolnbr hcolS
    have hb₀y₁ : b₀ y₁ = b' y₁ := b'.recolorVertex_of_ne z₂ col hcolnbr hy₁_adj.ne'
    have hb₀y₂ : b₀ y₂ = b' y₁ := by
      rw [b'.recolorVertex_of_ne z₂ col hcolnbr (hall y₂ hy₂H).2.ne, hb'_eq]
    have hy₂_unf₀ : IsVertexUnfrozen G (fun _ ↦ S) b₀ y₂ :=
      isVertexUnfrozen_of_recolor_neighbor (hplus y₂) (hall y₂ hy₂H).2.symm hy₂_unf
        (by simpa [b₀] using hcolne) (fun u hu ↦ b'.recolorVertex_of_ne z₂ col hcolnbr hu)
    obtain ⟨b'', seq', y₂', hseq', hy₂'H, hy₂'_ne, hb''₁, hb''₂, hlen'⟩ :=
      recolor_of_unfrozen b₀ (hs₀.2 b₀ (by simp [b₀])) hb₀y₁ hb₀y₂ hy₂_unf₀
    refine ⟨b'', [b', b₀] ++ seq'.tail, y₂', hs₀.append hseq', hy₂'H, hy₂'_ne, hb''₁, hb''₂, ?_⟩
    rw [append_length_sub_one hs₀.1.ne_nil hseq'.1.ne_nil]
    simp only [List.length_cons, List.length_nil] at *; omega

/-- Recolouring between `a'` and `b'` when `z₁, z₂` are non-adjacent, `C` has a common neighbour
`z` of `z₁` and `z₂`, and both very good pairs lie inside `C`. -/
lemma exists_seq_of_subset_comp_not_adj [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ) (hΔ : 3 ≤ Δ)
    {S : Finset α} (hS : S.card = Δ + 1) {z₁ z₂ : V} (hzne : z₁ ≠ z₂)
    (hznadj : ¬ G.Adj z₁ z₂) (C : (G.induce ({z₁, z₂} : Set V)ᶜ).ConnectedComponent)
    {z : V} (hz : z ∈ compVerts G {z₁, z₂} C) (hzz₁ : G.Adj z z₁) (hzz₂ : G.Adj z z₂)
    {a' b' : G.Coloring α}
    (ha' : a'.RespectsList (fun _ ↦ S)) (hb' : b'.RespectsList (fun _ ↦ S))
    {v₁ x₁ x₂ v₂ y₁ y₂ : V}
    (hvg_a : IsVeryGoodPair G a' v₁ x₁ x₂) (hvg_b : IsVeryGoodPair G b' v₂ y₁ y₂)
    (hx₁H : x₁ ∈ compVerts G {z₁, z₂} C) (hx₂H : x₂ ∈ compVerts G {z₁, z₂} C)
    (hy₁H : y₁ ∈ compVerts G {z₁, z₂} C) (hy₂H : y₂ ∈ compVerts G {z₁, z₂} C) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom (fun _ ↦ S) a' b' seq ∧
      seq.length - 1 ≤ 3 * ((3 * (Fintype.card V - 2) ^ 2 + 5 * (Fintype.card V - 2)) / 2) := by
  classical
  let H := compVerts G {z₁, z₂} C
  have hplus := isPlusList_const_of_isRegular hreg hS
  let avail := (S.erase (a' x₁)).erase (b' y₁)
  have havail_pos : 0 < avail.card := by
    have h1 : (S.erase (a' x₁)).card = Δ := by rw [Finset.card_erase_of_mem (ha' x₁), hS]; omega
    have h' := Finset.pred_card_le_card_erase (s := S.erase (a' x₁)) (a := b' y₁)
    rw [h1] at h'
    change Δ - 1 ≤ avail.card at h'; omega
  obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp havail_pos
  have hc_ne_b : c ≠ b' y₁ := (Finset.mem_erase.mp hc_mem).1
  have hc_ne_a : c ≠ a' x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).1
  have hcS : c ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).2
  have hdisj_xz : ({x₁, x₂} : Set V) ∩ {z₁, z₂} = ∅ := pair_set_disjoint
    (fun h ↦ compVerts_notMem hx₁H (h ▸ Set.mem_insert _ _))
    (fun h ↦ compVerts_notMem hx₁H (h ▸ Set.mem_insert_of_mem _ rfl))
    (fun h ↦ compVerts_notMem hx₂H (h ▸ Set.mem_insert _ _))
    (fun h ↦ compVerts_notMem hx₂H (h ▸ Set.mem_insert_of_mem _ rfl))
  obtain ⟨c₁, hc₁L, hc₁x₁, hc₁x₂, hc₁z₁, hc₁z₂⟩ := exists_extending_two_pairs hplus
    hvg_a.1.not_adj hznadj hdisj_xz (ha' x₁) hcS hc_ne_a.symm
  let L_H := listRestrict G (fun _ ↦ S) c₁ (H : Set V)
  have hL_H_sup : ∀ u : (H : Set V), S.erase c ⊆ L_H u := fun u col hcol ↦ by
    obtain ⟨hcolne, hcolS⟩ := Finset.mem_erase.mp hcol
    refine mem_listRestrict_iff.mpr ⟨hcolS, fun w huw hwH hcw ↦ ?_⟩
    have hwT : w ∈ ({z₁, z₂} : Set V) := by
      by_contra hw_not; exact hwH (compVerts_adj_mem u.2 huw hw_not)
    rcases hwT with rfl | rfl <;>
      [exact hcolne (hc₁z₁.symm.trans hcw).symm; exact hcolne (hc₁z₂.symm.trans hcw).symm]
  have hplus_H : IsPlusList (G.induce (H : Set V)) L_H 1 :=
    fun u ↦ isPlusListAt_listRestrict c₁ (H : Set V) (hplus u.1)
  have hz_plus2 : IsPlusListAt (G.induce (H : Set V)) L_H 2 ⟨z, hz⟩ :=
    isPlusListAt_two_listRestrict_same_color c₁ (H : Set V) hz (hplus z) hzne hzz₁ hzz₂
      (fun h ↦ compVerts_notMem h (by simp)) (fun h ↦ compVerts_notMem h (by simp))
      fun w hzw hwH ↦ by
        have hwT : w ∈ ({z₁, z₂} : Set V) := by
          by_contra hw_not; exact hwH (compVerts_adj_mem hz hzw hw_not)
        rcases hwT with rfl | rfl <;> [rfl; exact hc₁z₂.trans hc₁z₁.symm]
  let U_H : Finset (H : Set V) := {⟨y₁, hy₁H⟩, ⟨y₂, hy₂H⟩}
  let c₂_part : ((G.induce (H : Set V)).induce (U_H : Set (H : Set V))).Coloring α :=
    Coloring.mk (fun _ ↦ b' y₁) fun {p q} hpq ↦ by
      exfalso; have hpqG : G.Adj p.1.1 q.1.1 := hpq
      have hp_mem := p.2; have hq_mem := q.2
      simp only [Finset.mem_coe, U_H, Finset.mem_insert, Finset.mem_singleton,
        Subtype.ext_iff] at hp_mem hq_mem
      rcases hp_mem with h1 | h1 <;> rcases hq_mem with h2 | h2 <;> rw [h1, h2] at hpqG
      · exact G.loopless.irrefl _ hpqG
      · exact hvg_b.1.not_adj hpqG
      · exact hvg_b.1.not_adj hpqG.symm
      · exact G.loopless.irrefl _ hpqG
  obtain ⟨c₂_H, hc₂_HL, hc₂_H_ext⟩ := exists_respectsList_extending_all hplus_H U_H c₂_part
    (fun v ↦ hL_H_sup v.1 (Finset.mem_erase.mpr ⟨hc_ne_b.symm, hb' y₁⟩))
  let c₂ := overrideColoring c₁ (H : Set V) c₂_H hc₂_HL
  have hc₂L : c₂.RespectsList (fun _ ↦ S) := overrideColoring_respectsList hc₁L c₂_H hc₂_HL
  have hc₂y₁ : c₂ y₁ = b' y₁ :=
    (overrideColoring_apply_mem c₁ c₂_H hc₂_HL hy₁H).trans
      ((hc₂_H_ext ⟨⟨y₁, hy₁H⟩, by simp [U_H]⟩).trans rfl)
  have hc₂y₂ : c₂ y₂ = b' y₁ :=
    (overrideColoring_apply_mem c₁ c₂_H hc₂_HL hy₂H).trans
      ((hc₂_H_ext ⟨⟨y₂, hy₂H⟩, by simp [U_H]⟩).trans rfl)
  have hvg_c₁_a : IsVeryGoodPair G c₁ v₁ x₁ x₂ :=
    ⟨⟨hvg_a.1.1, hvg_a.1.2.1, hvg_a.1.2.2.1, hc₁x₁.trans hc₁x₂.symm⟩, hvg_a.2⟩
  have hvg_c₂_b : IsVeryGoodPair G c₂ v₂ y₁ y₂ :=
    ⟨⟨hvg_b.1.1, hvg_b.1.2.1, hvg_b.1.2.2.1, hc₂y₁.trans hc₂y₂.symm⟩, hvg_b.2⟩
  obtain ⟨s₁, hs₁, _, hl₁⟩ := twomatch_exists_seq hplus ha' hc₁L hvg_a hvg_c₁_a hc₁x₁.symm
  obtain ⟨s₂_H, hs₂_H, hl₂_H⟩ := keyLemma_exists_seq (compVerts_connected C) hplus_H
    ⟨⟨z, hz⟩, hz_plus2⟩ (induce_respectsList_listRestrict hc₁L (H : Set V)) hc₂_HL
  obtain ⟨hc₂_H', s₂, hs₂, hl₂, _⟩ := lift_listRecoloringSeq_of_induce hc₁L hs₂_H
  have hc₂_eq : overrideColoring c₁ (H : Set V) c₂_H hc₂_H' = c₂ := rfl
  rw [hc₂_eq] at hs₂
  obtain ⟨s₃, hs₃, _, hl₃⟩ := twomatch_exists_seq hplus hc₂L hb' hvg_c₂_b hvg_b hc₂y₁
  have hH_card_le : Fintype.card (H : Set V) ≤ Fintype.card V - 2 := by
    dsimp only [H]; simp only [Finset.coe_sort_coe, Fintype.card_coe]
    have hdisj_HT : Disjoint (compVerts G {z₁, z₂} C) {z₁, z₂} :=
      Finset.disjoint_right.mpr fun u hu hmem ↦ compVerts_notMem hmem (by simpa using hu)
    have hle := Finset.card_le_univ (compVerts G {z₁, z₂} C ∪ {z₁, z₂})
    rw [Finset.card_union_of_disjoint hdisj_HT, Finset.card_pair hzne] at hle
    omega
  have hH_eq : Fintype.card (compVerts G {z₁, z₂} C : Set V) = Fintype.card (H : Set V) := rfl
  have hsq : Fintype.card (H : Set V) ^ 2 ≤ (Fintype.card V - 2) ^ 2 :=
    Nat.pow_le_pow_left hH_card_le 2
  have hl₂_le :
      s₂.length - 1 ≤ (3 * (Fintype.card V - 2) ^ 2 + 5 * (Fintype.card V - 2)) / 2 := by
    rw [hl₂]; refine hl₂_H.trans (Nat.div_le_div_right ?_); rw [hH_eq]; omega
  exact prefix_seq (hs₁.append hs₂) hs₃ (by
    rw [append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil]; omega)

/-- Recolouring from `a'` to `b` when `z₁, z₂` are adjacent and `a'` has a very good pair inside
component `C₂`, obtained via minimal `2`-cut descent inside a distinct component `C₁`. -/
lemma exists_seq_of_subset_comp_adj [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hconn2 : G.IsVertexConnected 2)
    (hreg : G.IsRegularOfDegree Δ) (hΔ : 3 ≤ Δ) {S : Finset α} (hS : S.card = Δ + 1)
    {z₁ z₂ : V} (hzne : z₁ ≠ z₂) (hadj_z : G.Adj z₁ z₂)
    (hdisc : ¬ (G.induce ({z₁, z₂} : Set V)ᶜ).Connected)
    {C₁ C₂ : (G.induce ({z₁, z₂} : Set V)ᶜ).ConnectedComponent} (hC_ne : C₁ ≠ C₂)
    {a' b : G.Coloring α}
    (ha' : a'.RespectsList (fun _ ↦ S)) (hb : b.RespectsList (fun _ ↦ S))
    (hub : IsColoringUnfrozen G (fun _ ↦ S) b)
    {v₁ x₁ x₂ : V} (hvg_a : IsVeryGoodPair G a' v₁ x₁ x₂)
    (hx₁H : x₁ ∈ compVerts G {z₁, z₂} C₂) (hx₂H : x₂ ∈ compVerts G {z₁, z₂} C₂) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom (fun _ ↦ S) a' b seq ∧
      seq.length - 1 ≤
        6 * (Fintype.card V - 2) ^ 2 + 10 * (Fintype.card V - 2) + (Fintype.card V - 1) := by
  classical
  let H₁ := compVerts G {z₁, z₂} C₁
  let H₂ := compVerts G {z₁, z₂} C₂
  let P (k : ℕ) : Prop :=
    ∃ (t₁ t₂ : V) (_ : t₁ ≠ t₂) (_ : ¬ (G.induce ({t₁, t₂} : Set V)ᶜ).Connected)
      (C' : (G.induce ({t₁, t₂} : Set V)ᶜ).ConnectedComponent),
      compVerts G {t₁, t₂} C' ⊆ H₁ ∧ (compVerts G {t₁, t₂} C').card = k
  have hP_ex : ∃ k, P k := ⟨H₁.card, z₁, z₂, hzne, hdisc, C₁, Subset.rfl, rfl⟩
  let k₀ := Nat.find hP_ex
  obtain ⟨t₁, t₂, htne, hd', C', hH'_sub, hH'_card⟩ := Nat.find_spec hP_ex
  let H' := compVerts G {t₁, t₂} C'
  have ht₁_in : t₁ ∈ insert z₁ (insert z₂ H₁) := by
    obtain ⟨w, hwH', htw⟩ := exists_adj_compVerts_of_mem hconn2 htne hd' C' (Or.inl rfl)
    exact adj_mem_insert_compVerts (hH'_sub hwH') htw.symm
  have ht₂_in : t₂ ∈ insert z₁ (insert z₂ H₁) := by
    obtain ⟨w, hwH', htw⟩ := exists_adj_compVerts_of_mem hconn2 htne hd' C' (Or.inr rfl)
    exact adj_mem_insert_compVerts (hH'_sub hwH') htw.symm
  have hH₂_disj : ∀ u ∈ insert z₁ (insert z₂ H₁), u ∉ H₂ := fun u hu hu₂ ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact compVerts_notMem hu₂ (by simp)
    · rcases Finset.mem_insert.mp hu' with rfl | hu₁
      · exact compVerts_notMem hu₂ (by simp)
      · exact Finset.disjoint_left.mp (compVerts_disjoint hC_ne) hu₁ hu₂
  have finish_b : ∀ {b' : G.Coloring α} {sb : List (G.Coloring α)},
      IsListRecoloringSeqFrom (fun _ ↦ S) b b' sb → sb.length - 1 ≤ Fintype.card V - 1 →
      ∀ {q q₁ q₂ : V}, IsVeryGoodPair G b' q q₁ q₂ →
        q₁ ∈ insert z₁ (insert z₂ H₁) → q₂ ∈ insert z₁ (insert z₂ H₁) →
        ∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom (fun _ ↦ S) a' b seq ∧
          seq.length - 1 ≤ 6 * (Fintype.card V - 2) ^ 2 + 10 * (Fintype.card V - 2) +
            (Fintype.card V - 1) := by
    intro b' sb hsb hlb q q₁ q₂ hvg_b hq₁ hq₂
    have hb'L := hsb.2 b' (List.mem_of_getLast? hsb.1.2.2)
    have hdisj : ({x₁, x₂} : Set V) ∩ {q₁, q₂} = ∅ := pair_set_disjoint
      (fun h ↦ hH₂_disj _ hq₁ (h ▸ hx₁H)) (fun h ↦ hH₂_disj _ hq₂ (h ▸ hx₁H))
      (fun h ↦ hH₂_disj _ hq₁ (h ▸ hx₂H)) (fun h ↦ hH₂_disj _ hq₂ (h ▸ hx₂H))
    obtain ⟨seq₂, hseq₂, hlen₂⟩ :=
      disjoint_veryGoodPairs_exists_seq hreg hΔ hS ha' hb'L hvg_a hvg_b hdisj
    exact rev_sandwich_seq hseq₂ hsb (by omega)
  have hplus := isPlusList_const_of_isRegular hreg hS
  have hconn : G.Connected := hconn2.connected (by decide)
  by_cases hnot_all : ∃ q ∈ H', ¬ (G.Adj q t₁ ∧ G.Adj q t₂)
  · obtain ⟨q, hqH', hq_not⟩ := hnot_all
    obtain ⟨b', seq₁, hseq₁, hqb', hlen₁⟩ :=
      exists_unfrozen_at_of_isColoringUnfrozen hconn hplus hb hub q
    have hb'L := hseq₁.2 b' (List.mem_of_getLast? hseq₁.1.2.2)
    obtain ⟨q₁, q₂, hgp_b⟩ :=
      exists_isGoodPair_of_isVertexUnfrozen hS hb'L (hreg.degree_eq q) hqb'
    have hq₁_in := adj_mem_insert_compVerts hqH' hgp_b.2.1
    have hq₂_in := adj_mem_insert_compVerts hqH' hgp_b.2.2.1
    have hq_in_big : ∀ u ∈ insert t₁ (insert t₂ H'), u ∈ insert z₁ (insert z₂ H₁) := fun u hu ↦ by
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact ht₁_in
      · rcases Finset.mem_insert.mp hu' with rfl | huH'
        · exact ht₂_in
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hH'_sub huH'))
    have hvg_b : IsVeryGoodPair G b' q q₁ q₂ := by
      refine ⟨hgp_b, ?_⟩
      by_contra hq_disc
      obtain ⟨M, _, hT_M, hE_M⟩ :=
        twoCut_other_comp_subset hconn2 hd' hqH' hq_not hgp_b.2.1 hgp_b.2.2.1
      have hT'_le : ({q₁, q₂} : Set V).encard ≤ 2 :=
        (Set.encard_insert_le {q₂} q₁).trans (by norm_num)
      obtain ⟨K, hKM⟩ := compVerts_exists_other_of_not_connected hconn2 hT'_le hq_disc M
      have hK_sub_H' : compVerts G {q₁, q₂} K ⊆ H' := fun k hkK ↦ by
        have hk_compl := compVerts_notMem hkK
        have hk_not_M : k ∉ compVerts G {q₁, q₂} M :=
          Finset.disjoint_left.mp (compVerts_disjoint hKM) hkK
        have hkT' : k ∈ ({t₁, t₂} : Set V)ᶜ := by
          rintro (rfl | rfl) <;> exact hk_not_M (hT_M k (by simp) hk_compl)
        let Dk := (G.induce ({t₁, t₂} : Set V)ᶜ).connectedComponentMk ⟨k, hkT'⟩
        by_contra hk_not_H'
        exact hk_not_M (hE_M Dk (fun h ↦ hk_not_H' (mem_compVerts.mpr ⟨hkT', h⟩))
          (mem_compVerts.mpr ⟨hkT', rfl⟩))
      have hnb := not_both_in_pair_of_not_adj_both hq_not hgp_b.1 hgp_b.2.1 hgp_b.2.2.1
      have hq_in_H' : q₁ ∈ H' ∨ q₂ ∈ H' := by
        by_cases h1 : q₁ ∈ ({t₁, t₂} : Set V)
        · have h2 : q₂ ∉ ({t₁, t₂} : Set V) := fun h2 ↦ hnb ⟨h1, h2⟩
          exact Or.inr (mem_of_mem_insert_pair hq₂_in
            (fun h ↦ h2 (h ▸ Set.mem_insert _ _)) (fun h ↦ h2 (h ▸ Set.mem_insert_of_mem _ rfl)))
        · exact Or.inl (mem_of_mem_insert_pair hq₁_in
            (fun h ↦ h1 (h ▸ Set.mem_insert _ _)) (fun h ↦ h1 (h ▸ Set.mem_insert_of_mem _ rfl)))
      have hK_lt : (compVerts G {q₁, q₂} K).card < k₀ := by
        dsimp only [k₀]; rw [← hH'_card]
        refine Finset.card_lt_card ⟨hK_sub_H', fun hsub ↦ ?_⟩
        rcases hq_in_H' with hq1 | hq2 <;> [exact compVerts_notMem (hsub hq1) (by simp);
          exact compVerts_notMem (hsub hq2) (by simp)]
      exact Nat.find_min hP_ex hK_lt ⟨q₁, q₂, hgp_b.1, hq_disc, K, hK_sub_H'.trans hH'_sub, rfl⟩
    exact finish_b hseq₁ hlen₁ hvg_b (hq_in_big q₁ hq₁_in) (hq_in_big q₂ hq₂_in)
  · push Not at hnot_all
    obtain ⟨_, _, _, _, huniq₁, _, hvg_t⟩ :=
      clique_cut_structure (α := α) hconn2 hreg hΔ htne hd' C' hnot_all
    have ht₁_not_T : t₁ ∉ ({z₁, z₂} : Set V) := by
      have chk : ∀ {z z' : V}, (z = z₁ ∨ z = z₂) → z' ∈ ({z₁, z₂} : Set V) → G.Adj z z' →
          t₁ = z → False := fun {z z'} hz hz' hzz' heq ↦ by
        obtain ⟨w₂, hw₂H₂, hzw₂⟩ := exists_adj_compVerts_of_mem hconn2 hzne hdisc C₂ hz
        have hw_eq := huniq₁.unique
          ⟨fun h ↦ hH₂_disj w₂ (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (hH'_sub h))) hw₂H₂, heq ▸ hzw₂⟩
          ⟨fun h ↦ compVerts_notMem (hH'_sub h) hz', heq ▸ hzz'⟩
        exact compVerts_notMem hw₂H₂ (hw_eq ▸ hz')
      rintro (h1 | h2)
      · exact chk (Or.inl rfl) (Set.mem_insert_of_mem _ rfl) hadj_z h1
      · exact chk (Or.inr rfl) (Set.mem_insert _ _) hadj_z.symm h2
    have ht₁H₁ : t₁ ∈ H₁ := mem_of_mem_insert_pair ht₁_in
      (fun h ↦ ht₁_not_T (h ▸ Set.mem_insert _ _))
      (fun h ↦ ht₁_not_T (h ▸ Set.mem_insert_of_mem _ rfl))
    obtain ⟨b', seq₁, hseq₁, htb', hlen₁⟩ :=
      exists_unfrozen_at_of_isColoringUnfrozen hconn hplus hb hub t₁
    have hb'L := hseq₁.2 b' (List.mem_of_getLast? hseq₁.1.2.2)
    obtain ⟨q₁, q₂, hgp_b⟩ :=
      exists_isGoodPair_of_isVertexUnfrozen hS hb'L (hreg.degree_eq t₁) htb'
    exact finish_b hseq₁ hlen₁ (@hvg_t b' _ _ _ (Or.inl rfl) hgp_b)
      (adj_mem_insert_compVerts ht₁H₁ hgp_b.2.1) (adj_mem_insert_compVerts ht₁H₁ hgp_b.2.2.1)

end TwoCutHelpers

section RegularTwoCut

variable {V α : Type*}

/-- Claim `clm2A(ii)`: for a maximum-component `2`-cut `{z₁, z₂}` with component `C₁` of maximal
size and another component `C₂`, any vertex `v ∈ C₂` not adjacent to both `z₁` and `z₂` has the
property that every good pair for `v` is a very good pair. -/
theorem regular_clm2A_isVeryGoodPair [Finite V] {G : SimpleGraph V}
    (hconn2 : G.IsVertexConnected 2) {z₁ z₂ : V}
    (hdisc : ¬ (G.induce ({z₁, z₂} : Set V)ᶜ).Connected)
    {C₁ C₂ : (G.induce ({z₁, z₂} : Set V)ᶜ).ConnectedComponent} (hC_ne : C₁ ≠ C₂)
    (hmax : ∀ t₁ t₂ : V, t₁ ≠ t₂ → ¬ (G.induce ({t₁, t₂} : Set V)ᶜ).Connected →
      ∀ C' : (G.induce ({t₁, t₂} : Set V)ᶜ).ConnectedComponent,
        Nat.card C' ≤ Nat.card C₁)
    {v : ↥(({z₁, z₂} : Set V)ᶜ)} (hvC₂ : v ∈ C₂.supp)
    (hv_not : ¬ (G.Adj v.1 z₁ ∧ G.Adj v.1 z₂))
    {c : G.Coloring α} {w₁ w₂ : V} (hgp : IsGoodPair G c v.1 w₁ w₂) :
    IsVeryGoodPair G c v.1 w₁ w₂ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine ⟨hgp, ?_⟩
  by_contra hq_disc
  have hvH₂ : v.1 ∈ compVerts G {z₁, z₂} C₂ := mem_compVerts_iff_mem_supp.mpr hvC₂
  obtain ⟨M, ⟨t₀, ht₀_T, ht₀_M⟩, _, hE_M⟩ :=
    twoCut_other_comp_subset hconn2 hdisc hvH₂ hv_not hgp.2.1 hgp.2.2.1
  have ht₀_not_C₁ : t₀ ∉ compVerts G {z₁, z₂} C₁ := fun h ↦
    compVerts_notMem h (by rcases ht₀_T with rfl | rfl <;> simp)
  have hlt : (compVerts G {z₁, z₂} C₁).card < (compVerts G {w₁, w₂} M).card :=
    Finset.card_lt_card ⟨hE_M C₁ hC_ne, fun hrev ↦ ht₀_not_C₁ (hrev ht₀_M)⟩
  rw [compVerts_card_eq_natCard, compVerts_card_eq_natCard] at hlt
  exact absurd (hmax w₁ w₂ hgp.1 hq_disc M) (not_le_of_gt hlt)

/-- The unique external neighbours `u₁, u₂` of `z₁, z₂` outside a `(Δ - 1)`-clique `2`-cut
component `H` are distinct when `G` is `2`-connected and `Δ`-regular (`Δ ≥ 3`). -/
lemma twoCut_clique_endpoints_ne [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hconn2 : G.IsVertexConnected 2)
    (hreg : G.IsRegularOfDegree Δ) (hΔ : 3 ≤ Δ) {z₁ z₂ : V} (H : Finset V)
    (hN_sub : ∀ v ∈ H, G.neighborFinset v ⊆ insert z₁ (insert z₂ (H.erase v)))
    {u₁ u₂ : V} (hu₁H : u₁ ∉ H) (hz₁u₁ : G.Adj z₁ u₁) (huniq₁ : ∀ w, w ∉ H → G.Adj z₁ w → w = u₁)
    (hz₂u₂ : G.Adj z₂ u₂) (huniq₂ : ∀ w, w ∉ H → G.Adj z₂ w → w = u₂) : u₁ ≠ u₂ := by
  intro heq; subst heq
  have hdiff : (G.neighborFinset u₁ \ {z₁, z₂}).Nonempty := Finset.card_pos.mp (by
    have h1 := Finset.card_sdiff_add_card_inter (G.neighborFinset u₁) {z₁, z₂}
    have h2 : (G.neighborFinset u₁ ∩ {z₁, z₂}).card ≤ ({z₁, z₂} : Finset V).card :=
      Finset.card_le_card Finset.inter_subset_right
    have h3 : ({z₁, z₂} : Finset V).card ≤ 2 := Finset.card_le_two
    rw [G.card_neighborFinset_eq_degree, hreg.degree_eq u₁] at h1; omega)
  obtain ⟨w, hw⟩ := hdiff
  obtain ⟨hwN, hwT⟩ := Finset.mem_sdiff.mp hw
  have hu₁w : G.Adj u₁ w := (G.mem_neighborFinset u₁ w).mp hwN
  have hwz₁ : w ≠ z₁ := fun h ↦ hwT (h ▸ Finset.mem_insert_self _ _)
  have hwz₂ : w ≠ z₂ := fun h ↦ hwT (Finset.mem_insert_of_mem (h ▸ Finset.mem_singleton_self _))
  have hwH : w ∉ H := fun hwH ↦ by
    rcases Finset.mem_insert.mp (hN_sub w hwH ((G.mem_neighborFinset w u₁).mpr hu₁w.symm))
      with rfl | hm'
    · exact G.loopless.irrefl _ hz₁u₁
    · rcases Finset.mem_insert.mp hm' with rfl | hm''
      · exact G.loopless.irrefl _ hz₂u₂
      · exact hu₁H (Finset.erase_subset w H hm'')
  obtain ⟨P⟩ := (connected_induce_compl_singleton hconn2 u₁).preconnected
    ⟨z₁, fun h ↦ hz₁u₁.ne (Set.mem_singleton_iff.mp h)⟩
    ⟨w, fun h ↦ hu₁w.ne' (Set.mem_singleton_iff.mp h)⟩
  have hw_not_S : w ∉ insert z₁ (insert z₂ H) := fun h ↦ by
    rw [Finset.mem_insert, Finset.mem_insert] at h
    rcases h with h1 | h2 | hH <;> [exact hwz₁ h1; exact hwz₂ h2; exact hwH hH]
  obtain ⟨d, _, hpS, hqS⟩ := P.exists_boundary_dart
    {x : ↥(({u₁} : Set V)ᶜ) | x.1 ∈ insert z₁ (insert z₂ H)}
    (Finset.mem_insert_self _ _) hw_not_S
  change d.fst.1 ∈ insert z₁ (insert z₂ H) at hpS
  change d.snd.1 ∉ insert z₁ (insert z₂ H) at hqS
  have hqu₁ : d.snd.1 ∈ ({u₁} : Set V)ᶜ := d.snd.2
  have hpq : G.Adj d.fst.1 d.snd.1 := d.adj
  have hqH : d.snd.1 ∉ H :=
    fun h ↦ hqS (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  rcases Finset.mem_insert.mp hpS with hp1 | hp'
  · exact hqu₁ (Set.mem_singleton_iff.mpr (huniq₁ d.snd.1 hqH (hp1 ▸ hpq)))
  · rcases Finset.mem_insert.mp hp' with hp2 | hpH
    · exact hqu₁ (Set.mem_singleton_iff.mpr (huniq₂ d.snd.1 hqH (hp2 ▸ hpq)))
    · exact hqS (Finset.insert_subset_insert z₁
        (Finset.insert_subset_insert z₂ (Finset.erase_subset d.fst.1 H))
        (hN_sub d.fst.1 hpH ((G.mem_neighborFinset d.fst.1 d.snd.1).mpr hpq)))

/-- Claim `clm2A(i)`: for any `2`-cut `{z₁, z₂}` and component `C₂`, either `a` recolours to `b`
in at most `6n^2` steps, or some vertex `v ∈ C₂` is not adjacent to both `z₁` and `z₂`. -/
theorem regular_clm2A [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hconn2 : G.IsVertexConnected 2) (hreg : G.IsRegularOfDegree Δ) (hΔ : 3 ≤ Δ)
    {S : Finset α} (hS : S.card = Δ + 1) {z₁ z₂ : V}
    (hdisc : ¬ (G.induce ({z₁, z₂} : Set V)ᶜ).Connected)
    (C₂ : (G.induce ({z₁, z₂} : Set V)ᶜ).ConnectedComponent)
    {a b : G.Coloring α} (ha : a.RespectsList (fun _ ↦ S)) (hb : b.RespectsList (fun _ ↦ S))
    (hua : IsColoringUnfrozen G (fun _ ↦ S) a) (hub : IsColoringUnfrozen G (fun _ ↦ S) b) :
    (∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom (fun _ ↦ S) a b seq ∧
      seq.length - 1 ≤ 6 * Fintype.card V ^ 2) ∨
    (∃ v : ↥(({z₁, z₂} : Set V)ᶜ), v ∈ C₂.supp ∧ ¬ (G.Adj v.1 z₁ ∧ G.Adj v.1 z₂)) := by
  classical
  by_cases hnot : ∃ v : ↥(({z₁, z₂} : Set V)ᶜ), v ∈ C₂.supp ∧ ¬ (G.Adj v.1 z₁ ∧ G.Adj v.1 z₂)
  · exact Or.inr hnot
  · left
    have hzne : z₁ ≠ z₂ := fun h ↦ by
      have hset : ({z₁, z₂} : Set V) = {z₁} := by rw [h, Set.pair_eq_singleton]
      rw [hset] at hdisc; exact hdisc (connected_induce_compl_singleton hconn2 z₁)
    have hall : ∀ v ∈ compVerts G {z₁, z₂} C₂, G.Adj v z₁ ∧ G.Adj v z₂ := fun v hv ↦ by
      by_contra hbad
      exact hnot ⟨⟨v, compVerts_notMem hv⟩, mem_compVerts_iff_mem_supp.mp hv, hbad⟩
    let H₂ := compVerts G {z₁, z₂} C₂
    obtain ⟨hH₂_card, hclique, hN_sub, _, huniq₁, huniq₂, hvg_t⟩ :=
      clique_cut_structure (α := α) hconn2 hreg hΔ hzne hdisc C₂ hall
    obtain ⟨u₁, ⟨hu₁H, hz₁u₁⟩, huniq₁_u⟩ := huniq₁
    obtain ⟨u₂, ⟨hu₂H, hz₂u₂⟩, huniq₂_u⟩ := huniq₂
    have hu₁₂ : u₁ ≠ u₂ := twoCut_clique_endpoints_ne hconn2 hreg hΔ H₂ hN_sub
      hu₁H hz₁u₁ (fun w h1 h2 ↦ huniq₁_u w ⟨h1, h2⟩) hz₂u₂ (fun w h1 h2 ↦ huniq₂_u w ⟨h1, h2⟩)
    have hplus := isPlusList_const_of_isRegular hreg hS
    have hconn : G.Connected := hconn2.connected (by decide)
    obtain ⟨a', seq₁, hseq₁, hz₁a', hlen₁⟩ :=
      exists_unfrozen_at_of_isColoringUnfrozen hconn hplus ha hua z₁
    have ha'L := hseq₁.2 a' (List.mem_of_getLast? hseq₁.1.2.2)
    obtain ⟨x₁', x₂', hgp_a0⟩ :=
      exists_isGoodPair_of_isVertexUnfrozen hS ha'L (hreg.degree_eq z₁) hz₁a'
    have hpair_orient : ∀ {c : G.Coloring α} {t p₁ p₂ : V}, (t = z₁ ∨ t = z₂) →
        IsVeryGoodPair G c t p₁ p₂ →
        ∃ q₁ q₂ : V, IsVeryGoodPair G c t q₁ q₂ ∧ q₁ ∉ H₂ ∧ q₂ ∈ H₂ := by
      intro c t p₁ p₂ ht hvg
      have huniq_t : ∀ q ∉ H₂, G.Adj t q → q = if t = z₁ then u₁ else u₂ := fun q hqH htq ↦ by
        rcases ht with rfl | rfl
        · simpa using huniq₁_u q ⟨hqH, htq⟩
        · simpa [hzne.symm] using huniq₂_u q ⟨hqH, htq⟩
      by_cases hp₁H : p₁ ∈ H₂
      · exact ⟨p₂, p₁, isVeryGoodPair_symm hvg,
          fun h ↦ hvg.1.not_adj (hclique p₁ hp₁H p₂ h hvg.1.1), hp₁H⟩
      · refine ⟨p₁, p₂, hvg, hp₁H, ?_⟩
        by_contra hp₂_not
        exact hvg.1.1 ((huniq_t p₁ hp₁H hvg.1.2.1).trans (huniq_t p₂ hp₂_not hvg.1.2.2.1).symm)
    obtain ⟨x₁, x₂, hvg_a, hx₁H, hx₂H⟩ :=
      hpair_orient (Or.inl rfl) (@hvg_t a' z₁ x₁' x₂' (Or.inl rfl) hgp_a0)
    have hx₁_eq : x₁ = u₁ := huniq₁_u x₁ ⟨hx₁H, hvg_a.1.2.1⟩
    obtain ⟨b', seq₂, hseq₂, hz₂b', hlen₂⟩ :=
      exists_unfrozen_at_of_isColoringUnfrozen hconn hplus hb hub z₂
    have hb'L := hseq₂.2 b' (List.mem_of_getLast? hseq₂.1.2.2)
    obtain ⟨y₁', y₂', hgp_b0⟩ :=
      exists_isGoodPair_of_isVertexUnfrozen hS hb'L (hreg.degree_eq z₂) hz₂b'
    obtain ⟨y₁, y₂, hvg_b, hy₁H, hy₂H⟩ :=
      hpair_orient (Or.inr rfl) (@hvg_t b' z₂ y₁' y₂' (Or.inr rfl) hgp_b0)
    have hy₁_eq : y₁ = u₂ := huniq₂_u y₁ ⟨hy₁H, hvg_b.1.2.1⟩
    have hx₁y₁ : x₁ ≠ y₁ := hx₁_eq ▸ hy₁_eq ▸ hu₁₂
    have hcard3 : 3 ≤ Fintype.card V := by simpa using hconn2.add_one_le_natCard
    have hq := quad_bound_helper (n := Fintype.card V) (by omega)
    by_cases hxy₂ : x₂ = y₂
    · have hH₂_2 : 2 ≤ H₂.card := by dsimp only [H₂]; omega
      obtain ⟨b'', seq₃, y₂', hseq₃, hy₂'H, hy₂'_ne, hb''₁, hb''₂, hlen₃⟩ :=
        clique_cut_recolor_avoid hreg hS H₂ hH₂_2 hclique hall hN_sub hb'L
          hvg_b.1.2.1 hy₁H hy₂H hvg_b.1.2.2.2 hz₂b'
      have hb''L := hseq₃.2 b'' (List.mem_of_getLast? hseq₃.1.2.2)
      have hvg_b'' := @hvg_t b'' z₂ y₁ y₂' (Or.inr rfl)
        ⟨fun h ↦ hy₁H (h ▸ hy₂'H), hvg_b.1.2.1, (hall y₂' hy₂'H).2.symm, hb''₁.trans hb''₂.symm⟩
      have hdisj : ({x₁, x₂} : Set V) ∩ {y₁, y₂'} = ∅ := pair_set_disjoint hx₁y₁
        (fun h ↦ hx₁H (h ▸ hy₂'H)) (fun h ↦ hy₁H (h ▸ hx₂H)) (hxy₂ ▸ hy₂'_ne.symm)
      obtain ⟨seq_m, hseq_m, hm_len⟩ :=
        disjoint_veryGoodPairs_exists_seq hreg hΔ hS ha'L hb''L hvg_a hvg_b'' hdisj
      exact sandwich_seq hseq₁ hseq_m (hseq₂.append hseq₃) (by
        rw [append_length_sub_one hseq₂.1.ne_nil hseq₃.1.ne_nil]; omega)
    · have hdisj : ({x₁, x₂} : Set V) ∩ {y₁, y₂} = ∅ := pair_set_disjoint hx₁y₁
        (fun h ↦ hx₁H (h ▸ hy₂H)) (fun h ↦ hy₁H (h ▸ hx₂H)) hxy₂
      obtain ⟨seq_m, hseq_m, hm_len⟩ :=
        disjoint_veryGoodPairs_exists_seq hreg hΔ hS ha'L hb'L hvg_a hvg_b hdisj
      exact sandwich_seq hseq₁ hseq_m hseq₂ (by omega)

end RegularTwoCut

end Papers.arxiv_2505_08020
