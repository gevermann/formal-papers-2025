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

public import Papers.arxiv_2505_08020.RegularTwoCut

import Mathlib.Data.Finset.Card

/-!
# Regular Graph Reconfiguration: Claim 3 and Main Regular Theorem

Proves Claim `clm3A` and Theorem `regular-thm` of `arXiv:2505.08020`:
- `regular_clm3A` (Claim `clm3A`): for a maximum-component `2`-cut `{z₁, z₂}` with maximal
  component `C₁` and another component `C₂`, either `a` recolours to `b` in at most `6n^2` steps,
  or `C₂` contains a common neighbour of `z₁, z₂` and every vertex of `C₂` is adjacent to `z₁`
  or `z₂`.
- `twoConnected_regular_exists_seq`, `twoConnected_regular_equiv`,
  `twoConnected_regular_unfrozen_preconnected`, `twoConnected_regular_unfrozen_connected`
  (Theorem `regular-thm`): recolouring between unfrozen `(\Delta + 1)`-colourings of a
  `2`-connected `\Delta`-regular graph (`\Delta \ge 3`) in at most `6n^2` steps.

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`,
Section `\label{regular-sec}`, lines 674-685 and 813-916):
- Claim `\label{clm3A}` (lines 813-903): `regular_clm3A`.
- Theorem `\label{regular-thm}` (lines 674-685, 905-916): `twoConnected_regular_exists_seq`,
  `twoConnected_regular_equiv`, `twoConnected_regular_unfrozen_preconnected`,
  `twoConnected_regular_unfrozen_connected`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

section RegularTheorem

variable {V α : Type*}

private lemma twoCut_subset_comp_seq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hconn2 : G.IsVertexConnected 2) (hreg : G.IsRegularOfDegree Δ) (hΔ : 3 ≤ Δ)
    {S : Finset α} (hS : S.card = Δ + 1) {z₁ z₂ : V} (hzne : z₁ ≠ z₂)
    (hdisc : ¬ (G.induce ({z₁, z₂} : Set V)ᶜ).Connected)
    {C₁ C₂ : (G.induce ({z₁, z₂} : Set V)ᶜ).ConnectedComponent} (hC_ne : C₁ ≠ C₂)
    {z : V} (hzH : z ∈ compVerts G {z₁, z₂} C₂) (hzz₁ : G.Adj z z₁) (hzz₂ : G.Adj z z₂)
    {a a' b b' : G.Coloring α} {sa sb : List (G.Coloring α)}
    (hsa : IsListRecoloringSeqFrom (fun _ ↦ S) a a' sa)
    (hsb : IsListRecoloringSeqFrom (fun _ ↦ S) b b' sb)
    (hla : sa.length - 1 ≤ Fintype.card V - 1) (hlb : sb.length - 1 ≤ Fintype.card V - 1)
    (hb : b.RespectsList (fun _ ↦ S)) (hub : IsColoringUnfrozen G (fun _ ↦ S) b)
    {v₁ x₁ x₂ v₂ y₁ y₂ : V}
    (hvg_a : IsVeryGoodPair G a' v₁ x₁ x₂) (hvg_b : IsVeryGoodPair G b' v₂ y₁ y₂)
    (hx₁H : x₁ ∈ compVerts G {z₁, z₂} C₂) (hx₂H : x₂ ∈ compVerts G {z₁, z₂} C₂)
    (hy₁H : y₁ ∈ compVerts G {z₁, z₂} C₂) (hy₂H : y₂ ∈ compVerts G {z₁, z₂} C₂) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom (fun _ ↦ S) a b seq ∧ seq.length - 1 ≤ 6 * Fintype.card V ^ 2 := by
  have ha'L := hsa.2 a' (List.mem_of_getLast? hsa.1.2.2)
  have hb'L := hsb.2 b' (List.mem_of_getLast? hsb.1.2.2)
  have hcard3 : 3 ≤ Fintype.card V := by simpa using hconn2.add_one_le_natCard
  by_cases hadj_z : G.Adj z₁ z₂
  · obtain ⟨seq_m, hseq_m, hm_len⟩ := exists_seq_of_subset_comp_adj hconn2 hreg hΔ hS
      hzne hadj_z hdisc hC_ne ha'L hb hub hvg_a hx₁H hx₂H
    have hq := quad_bound_helper (n := Fintype.card V) (by omega)
    exact prefix_seq hsa hseq_m (by omega)
  · obtain ⟨seq_m, hseq_m, hm_len⟩ := exists_seq_of_subset_comp_not_adj hreg hΔ hS
      hzne hadj_z C₂ hzH hzz₁ hzz₂ ha'L hb'L hvg_a hvg_b hx₁H hx₂H hy₁H hy₂H
    have hq := quad_three_halves_bound (n := Fintype.card V) (by omega)
    exact sandwich_seq hsa hseq_m hsb (by omega)

/-- Claim `clm3A`: for a maximum-component `2`-cut `{z₁, z₂}` with maximal component `C₁` and
another component `C₂`, either `a` recolours to `b` in at most `6n^2` steps, or `C₂` contains a
common neighbour of `z₁, z₂` and every vertex of `C₂` is adjacent to `z₁` or `z₂`. -/
theorem regular_clm3A [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hconn2 : G.IsVertexConnected 2) (hreg : G.IsRegularOfDegree Δ) (hΔ : 3 ≤ Δ)
    {S : Finset α} (hS : S.card = Δ + 1) {z₁ z₂ : V}
    (hdisc : ¬ (G.induce ({z₁, z₂} : Set V)ᶜ).Connected)
    {C₁ C₂ : (G.induce ({z₁, z₂} : Set V)ᶜ).ConnectedComponent} (hC_ne : C₁ ≠ C₂)
    (hmax : ∀ t₁ t₂ : V, t₁ ≠ t₂ → ¬ (G.induce ({t₁, t₂} : Set V)ᶜ).Connected →
      ∀ C' : (G.induce ({t₁, t₂} : Set V)ᶜ).ConnectedComponent,
        Nat.card C' ≤ Nat.card C₁)
    {a b : G.Coloring α} (ha : a.RespectsList (fun _ ↦ S)) (hb : b.RespectsList (fun _ ↦ S))
    (hua : IsColoringUnfrozen G (fun _ ↦ S) a) (hub : IsColoringUnfrozen G (fun _ ↦ S) b) :
    (∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom (fun _ ↦ S) a b seq ∧
      seq.length - 1 ≤ 6 * Fintype.card V ^ 2) ∨
    ((∃ z : ↥(({z₁, z₂} : Set V)ᶜ), z ∈ C₂.supp ∧ G.Adj z.1 z₁ ∧ G.Adj z.1 z₂) ∧
      ∀ w : ↥(({z₁, z₂} : Set V)ᶜ), w ∈ C₂.supp → G.Adj w.1 z₁ ∨ G.Adj w.1 z₂) := by
  classical
  have hzne : z₁ ≠ z₂ := fun h ↦ by
    have hset : ({z₁, z₂} : Set V) = {z₁} := by rw [h, Set.pair_eq_singleton]
    rw [hset] at hdisc; exact hdisc (connected_induce_compl_singleton hconn2 z₁)
  have hplus := isPlusList_const_of_isRegular hreg hS
  have hconn : G.Connected := hconn2.connected (by decide)
  have hcard3 : 3 ≤ Fintype.card V := by simpa using hconn2.add_one_le_natCard
  rcases regular_clm2A hconn2 hreg hΔ hS hdisc C₂ ha hb hua hub with hex | ⟨v, hvC₂, hv_not⟩
  · exact Or.inl hex
  · obtain ⟨a', seq₁, hseq₁, hva', hlen₁⟩ :=
      exists_unfrozen_at_of_isColoringUnfrozen hconn hplus ha hua v.1
    have ha'L := hseq₁.2 a' (List.mem_of_getLast? hseq₁.1.2.2)
    obtain ⟨w₁', w₂', hgp_a0⟩ :=
      exists_isGoodPair_of_isVertexUnfrozen hS ha'L (hreg.degree_eq v.1) hva'
    have hvg_a0 := regular_clm2A_isVeryGoodPair hconn2 hdisc hC_ne hmax hvC₂ hv_not hgp_a0
    have hnb := not_both_in_pair_of_not_adj_both hv_not hgp_a0.1 hgp_a0.2.1 hgp_a0.2.2.1
    obtain ⟨w₁, w₂, hvg_a, hw₁T⟩ :
        ∃ w₁ w₂ : V, IsVeryGoodPair G a' v.1 w₁ w₂ ∧ w₁ ∉ ({z₁, z₂} : Set V) := by
      by_cases hw₁'T : w₁' ∈ ({z₁, z₂} : Set V)
      · exact ⟨w₂', w₁', isVeryGoodPair_symm hvg_a0, fun hw₂T ↦ hnb ⟨hw₁'T, hw₂T⟩⟩
      · exact ⟨w₁', w₂', hvg_a0, hw₁'T⟩
    have hw₁H₂ : w₁ ∈ compVerts G {z₁, z₂} C₂ :=
      compVerts_adj_mem (mem_compVerts_iff_mem_supp.mpr hvC₂) hvg_a.1.2.1 hw₁T
    have hw₁C₂ : (⟨w₁, hw₁T⟩ : ↥(({z₁, z₂} : Set V)ᶜ)) ∈ C₂.supp :=
      mem_compVerts_iff_mem_supp.mp hw₁H₂
    by_cases hw₁_all : G.Adj w₁ z₁ ∧ G.Adj w₁ z₂
    · by_cases hw_ex : ∃ w : ↥(({z₁, z₂} : Set V)ᶜ), w ∈ C₂.supp ∧ ¬ (G.Adj w.1 z₁ ∨ G.Adj w.1 z₂)
      · obtain ⟨w, hwC₂, hw_nadj⟩ := hw_ex
        have hw_not : ¬ (G.Adj w.1 z₁ ∧ G.Adj w.1 z₂) := fun h ↦ hw_nadj (Or.inl h.1)
        have hnot_T : ∀ {u : V}, G.Adj w.1 u → u ∉ ({z₁, z₂} : Set V) := fun hwu hu ↦
          hw_nadj (by rcases hu with rfl | rfl <;> [exact Or.inl hwu; exact Or.inr hwu])
        obtain ⟨a'', sa, hsa, hwa'', hla⟩ :=
          exists_unfrozen_at_of_isColoringUnfrozen hconn hplus ha hua w.1
        obtain ⟨b'', sb, hsb, hwb'', hlb⟩ :=
          exists_unfrozen_at_of_isColoringUnfrozen hconn hplus hb hub w.1
        obtain ⟨x₁, x₂, hgp_x⟩ := exists_isGoodPair_of_isVertexUnfrozen hS
          (hsa.2 a'' (List.mem_of_getLast? hsa.1.2.2)) (hreg.degree_eq w.1) hwa''
        obtain ⟨y₁, y₂, hgp_y⟩ := exists_isGoodPair_of_isVertexUnfrozen hS
          (hsb.2 b'' (List.mem_of_getLast? hsb.1.2.2)) (hreg.degree_eq w.1) hwb''
        have hwH₂ := mem_compVerts_iff_mem_supp.mpr hwC₂
        exact Or.inl (twoCut_subset_comp_seq hconn2 hreg hΔ hS hzne hdisc hC_ne
          hw₁H₂ hw₁_all.1 hw₁_all.2 hsa hsb hla hlb hb hub
          (regular_clm2A_isVeryGoodPair hconn2 hdisc hC_ne hmax hwC₂ hw_not hgp_x)
          (regular_clm2A_isVeryGoodPair hconn2 hdisc hC_ne hmax hwC₂ hw_not hgp_y)
          (compVerts_adj_mem hwH₂ hgp_x.2.1 (hnot_T hgp_x.2.1))
          (compVerts_adj_mem hwH₂ hgp_x.2.2.1 (hnot_T hgp_x.2.2.1))
          (compVerts_adj_mem hwH₂ hgp_y.2.1 (hnot_T hgp_y.2.1))
          (compVerts_adj_mem hwH₂ hgp_y.2.2.1 (hnot_T hgp_y.2.2.1)))
      · push Not at hw_ex
        exact Or.inr ⟨⟨⟨w₁, hw₁T⟩, hw₁C₂, hw₁_all⟩, hw_ex⟩
    · obtain ⟨b', seq₂, hseq₂, hw₁b', hlen₂⟩ :=
        exists_unfrozen_at_of_isColoringUnfrozen hconn hplus hb hub w₁
      have hb'L := hseq₂.2 b' (List.mem_of_getLast? hseq₂.1.2.2)
      obtain ⟨x₁, x₂, hgp_b⟩ :=
        exists_isGoodPair_of_isVertexUnfrozen hS hb'L (hreg.degree_eq w₁) hw₁b'
      have hvg_b := regular_clm2A_isVeryGoodPair hconn2 hdisc hC_ne hmax hw₁C₂ hw₁_all hgp_b
      have hdisj : ({w₁, w₂} : Set V) ∩ {x₁, x₂} = ∅ := pair_set_disjoint
        hgp_b.2.1.ne hgp_b.2.2.1.ne
        (fun h ↦ hvg_a.1.not_adj (h ▸ hgp_b.2.1)) (fun h ↦ hvg_a.1.not_adj (h ▸ hgp_b.2.2.1))
      obtain ⟨seq_m, hseq_m, hm_len⟩ :=
        disjoint_veryGoodPairs_exists_seq hreg hΔ hS ha'L hb'L hvg_a hvg_b hdisj
      have hq := quad_bound_helper (n := Fintype.card V) (by omega)
      exact Or.inl (sandwich_seq hseq₁ hseq_m hseq₂ (by omega))

private lemma exists_max_twoCut_of_not_threeConnected [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hconn2 : G.IsVertexConnected 2)
    (hreg : G.IsRegularOfDegree Δ) (hΔ : 3 ≤ Δ) (hnot3 : ¬ G.IsVertexConnected 3) :
    ∃ (z₁ z₂ : V) (_ : ¬ (G.induce ({z₁, z₂} : Set V)ᶜ).Connected)
      (C₁ : (G.induce ({z₁, z₂} : Set V)ᶜ).ConnectedComponent),
      z₁ ≠ z₂ ∧
      ∀ t₁ t₂ : V, t₁ ≠ t₂ → ¬ (G.induce ({t₁, t₂} : Set V)ᶜ).Connected →
        ∀ C' : (G.induce ({t₁, t₂} : Set V)ᶜ).ConnectedComponent, Nat.card C' ≤ Nat.card C₁ := by
  classical
  obtain ⟨v₀⟩ := hconn2.nonempty
  have hcard4 : 4 ≤ Fintype.card V := by
    have hle := Finset.card_le_card (Finset.subset_univ (insert v₀ (G.neighborFinset v₀)))
    rw [Finset.card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree,
      hreg.degree_eq v₀, Finset.card_univ] at hle
    omega
  have hcard4E : (3 : ℕ∞) + 1 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card]; exact_mod_cast hcard4
  have hnot_pre : ¬ ∀ ⦃s : Set V⦄, s.encard < 3 → (G.induce sᶜ).Preconnected :=
    fun h ↦ hnot3 (isVertexConnected_iff.mpr ⟨hcard4E, h⟩)
  push Not at hnot_pre
  obtain ⟨T, hT3, hTnp⟩ := hnot_pre
  have hT_ge2 : ¬ T.encard < 2 := fun hlt ↦ hTnp ((isVertexConnected_iff.mp hconn2).2 hlt)
  have hT_nt : T.encard ≠ ⊤ := fun htop ↦ by rw [htop] at hT3; exact not_top_lt hT3
  have hT2 : T.encard = 2 := by
    have hcoe : (T.encard.toNat : ℕ∞) = T.encard := ENat.natCast_toNat hT_nt
    have h1 : T.encard.toNat < 3 := by
      exact_mod_cast (hcoe ▸ hT3 : (T.encard.toNat : ℕ∞) < (3 : ℕ))
    have h2 : ¬ T.encard.toNat < 2 := fun h ↦ hT_ge2 (hcoe ▸ by exact_mod_cast h)
    have hnat : T.encard.toNat = 2 := by omega
    rw [← hcoe, hnat]; rfl
  obtain ⟨t₁, t₂, _, rfl⟩ := Set.encard_eq_two.mp hT2
  have hdisc0 : ¬ (G.induce ({t₁, t₂} : Set V)ᶜ).Connected := fun hc ↦ hTnp hc.preconnected
  have hne0 : (Finset.univ \ ({t₁, t₂} : Finset V)).Nonempty := Finset.card_pos.mp (by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) {t₁, t₂}
    have h2 : (Finset.univ ∩ ({t₁, t₂} : Finset V)).card ≤ ({t₁, t₂} : Finset V).card :=
      Finset.card_le_card Finset.inter_subset_right
    have h3 : ({t₁, t₂} : Finset V).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ] at h1; omega)
  obtain ⟨u₀, hu₀⟩ := hne0
  let C₀ := (G.induce ({t₁, t₂} : Set V)ᶜ).connectedComponentMk
    ⟨u₀, by simpa using (Finset.mem_sdiff.mp hu₀).2⟩
  let Q (m : ℕ) : Prop :=
    ∃ (a b : V) (_ : ¬ (G.induce ({a, b} : Set V)ᶜ).Connected)
      (C : (G.induce ({a, b} : Set V)ᶜ).ConnectedComponent), (compVerts G {a, b} C).card = m
  let S_fin := (Finset.range (Fintype.card V + 1)).filter Q
  have hS_ne : S_fin.Nonempty := ⟨(compVerts G {t₁, t₂} C₀).card, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)), t₁, t₂, hdisc0, C₀, rfl⟩⟩
  obtain ⟨z₁, z₂, hdisc, C₁, hcard⟩ := (Finset.mem_filter.mp (S_fin.max'_mem hS_ne)).2
  have hzne : z₁ ≠ z₂ := fun h ↦ by
    have hset : ({z₁, z₂} : Set V) = {z₁} := by rw [h, Set.pair_eq_singleton]
    rw [hset] at hdisc; exact hdisc (connected_induce_compl_singleton hconn2 z₁)
  refine ⟨z₁, z₂, hdisc, C₁, hzne, fun a b _ hd C' ↦ ?_⟩
  rw [← compVerts_card_eq_natCard C', ← compVerts_card_eq_natCard C₁, hcard]
  exact Finset.le_max' S_fin _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)), a, b, hd, C', rfl⟩)

private lemma twoCut_pair_inter_seq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hconn2 : G.IsVertexConnected 2) (hreg : G.IsRegularOfDegree Δ) (hΔ : 3 ≤ Δ)
    {S : Finset α} (hS : S.card = Δ + 1) {z₁ z₂ : V}
    (hdisc : ¬ (G.induce ({z₁, z₂} : Set V)ᶜ).Connected)
    {C₁ C₂ : (G.induce ({z₁, z₂} : Set V)ᶜ).ConnectedComponent} (hC_ne : C₁ ≠ C₂)
    (hmax : ∀ t₁ t₂ : V, t₁ ≠ t₂ → ¬ (G.induce ({t₁, t₂} : Set V)ᶜ).Connected →
      ∀ C' : (G.induce ({t₁, t₂} : Set V)ᶜ).ConnectedComponent, Nat.card C' ≤ Nat.card C₁)
    {v : ↥(({z₁, z₂} : Set V)ᶜ)} (hvC₂ : v ∈ C₂.supp)
    (hv_not : ¬ (G.Adj v.1 z₁ ∧ G.Adj v.1 z₂))
    {a a' b : G.Coloring α} {sa : List (G.Coloring α)}
    (hsa : IsListRecoloringSeqFrom (fun _ ↦ S) a a' sa)
    (hla : sa.length - 1 ≤ Fintype.card V - 1)
    (hb : b.RespectsList (fun _ ↦ S)) (hub : IsColoringUnfrozen G (fun _ ↦ S) b)
    {w₁ w₂ : V} (hgp : IsGoodPair G a' v.1 w₁ w₂)
    (hinter : w₁ ∈ ({z₁, z₂} : Set V) ∨ w₂ ∈ ({z₁, z₂} : Set V)) :
    ∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom (fun _ ↦ S) a b seq ∧
      seq.length - 1 ≤ 6 * Fintype.card V ^ 2 := by
  classical
  have hplus := isPlusList_const_of_isRegular hreg hS
  have hconn : G.Connected := hconn2.connected (by decide)
  have ha'L := hsa.2 a' (List.mem_of_getLast? hsa.1.2.2)
  have hvg0 := regular_clm2A_isVeryGoodPair hconn2 hdisc hC_ne hmax hvC₂ hv_not hgp
  obtain ⟨u₁, u₂, hvg_a, hu₁T⟩ :
      ∃ u₁ u₂ : V, IsVeryGoodPair G a' v.1 u₁ u₂ ∧ u₁ ∈ ({z₁, z₂} : Set V) := by
    by_cases h1 : w₁ ∈ ({z₁, z₂} : Set V)
    · exact ⟨w₁, w₂, hvg0, h1⟩
    · exact ⟨w₂, w₁, isVeryGoodPair_symm hvg0, hinter.resolve_left h1⟩
  have hu₂T : u₂ ∉ ({z₁, z₂} : Set V) := fun hu₂T ↦
    not_both_in_pair_of_not_adj_both hv_not hvg_a.1.1 hvg_a.1.2.1 hvg_a.1.2.2.1 ⟨hu₁T, hu₂T⟩
  have hu₂C₂ : (⟨u₂, hu₂T⟩ : ↥(({z₁, z₂} : Set V)ᶜ)) ∈ C₂.supp := mem_compVerts_iff_mem_supp.mp
    (compVerts_adj_mem (mem_compVerts_iff_mem_supp.mpr hvC₂) hvg_a.1.2.2.1 hu₂T)
  have hu₂_not : ¬ (G.Adj u₂ z₁ ∧ G.Adj u₂ z₂) := fun ⟨h1, h2⟩ ↦ by
    rcases hu₁T with rfl | rfl
    · exact hvg_a.1.not_adj h1.symm
    · exact hvg_a.1.not_adj h2.symm
  obtain ⟨b', sb, hsb, hu₂b', hlb⟩ :=
    exists_unfrozen_at_of_isColoringUnfrozen hconn hplus hb hub u₂
  have hb'L := hsb.2 b' (List.mem_of_getLast? hsb.1.2.2)
  obtain ⟨x₁, x₂, hgp_b⟩ :=
    exists_isGoodPair_of_isVertexUnfrozen hS hb'L (hreg.degree_eq u₂) hu₂b'
  have hvg_b := regular_clm2A_isVeryGoodPair hconn2 hdisc hC_ne hmax hu₂C₂ hu₂_not hgp_b
  have hdisj : ({u₁, u₂} : Set V) ∩ {x₁, x₂} = ∅ := pair_set_disjoint
    (fun h ↦ hvg_a.1.not_adj (h ▸ hgp_b.2.1.symm))
    (fun h ↦ hvg_a.1.not_adj (h ▸ hgp_b.2.2.1.symm))
    hgp_b.2.1.ne hgp_b.2.2.1.ne
  obtain ⟨seq_m, hseq_m, hm_len⟩ :=
    disjoint_veryGoodPairs_exists_seq hreg hΔ hS ha'L hb'L hvg_a hvg_b hdisj
  have hcard3 : 3 ≤ Fintype.card V := by simpa using hconn2.add_one_le_natCard
  have hq := quad_bound_helper (n := Fintype.card V) (by omega)
  exact sandwich_seq hsa hseq_m hsb (by omega)

/-- Theorem `regular-thm` (sequence form): any two unfrozen `(Δ + 1)`-colourings `a` and `b` of
a `2`-connected `Δ`-regular graph (`Δ ≥ 3`) can be recoloured into one another in at most `6n^2`
steps. -/
theorem twoConnected_regular_exists_seq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hconn2 : G.IsVertexConnected 2) (hreg : G.IsRegularOfDegree Δ) (hΔ : 3 ≤ Δ)
    {S : Finset α} (hS : S.card = Δ + 1) {a b : G.Coloring α}
    (ha : a.RespectsList (fun _ ↦ S)) (hb : b.RespectsList (fun _ ↦ S))
    (hua : IsColoringUnfrozen G (fun _ ↦ S) a) (hub : IsColoringUnfrozen G (fun _ ↦ S) b) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom (fun _ ↦ S) a b seq ∧
      seq.length - 1 ≤ 6 * Fintype.card V ^ 2 := by
  classical
  by_cases hconn3 : G.IsVertexConnected 3
  · exact threeConnected_regular_exists_seq hconn3 hreg hS ha hb hua hub
  · obtain ⟨z₁, z₂, hdisc, C₁, hzne, hmax⟩ :=
      exists_max_twoCut_of_not_threeConnected hconn2 hreg hΔ hconn3
    have hT_le : ({z₁, z₂} : Set V).encard ≤ 2 :=
      (Set.encard_insert_le {z₂} z₁).trans (by norm_num)
    obtain ⟨C₂, hC_ne⟩ := compVerts_exists_other_of_not_connected hconn2 hT_le hdisc C₁
    rcases regular_clm3A hconn2 hreg hΔ hS hdisc hC_ne.symm hmax ha hb hua hub with
      hex | ⟨⟨z, hzC₂, hzz₁, hzz₂⟩, _⟩
    · exact hex
    · rcases regular_clm2A hconn2 hreg hΔ hS hdisc C₂ ha hb hua hub with hex | ⟨v, hvC₂, hv_not⟩
      · exact hex
      · have hplus := isPlusList_const_of_isRegular hreg hS
        have hconn : G.Connected := hconn2.connected (by decide)
        obtain ⟨a', sa, hsa, hva', hla⟩ :=
          exists_unfrozen_at_of_isColoringUnfrozen hconn hplus ha hua v.1
        obtain ⟨b', sb, hsb, hvb', hlb⟩ :=
          exists_unfrozen_at_of_isColoringUnfrozen hconn hplus hb hub v.1
        obtain ⟨w₁, w₂, hgp_a⟩ := exists_isGoodPair_of_isVertexUnfrozen hS
          (hsa.2 a' (List.mem_of_getLast? hsa.1.2.2)) (hreg.degree_eq v.1) hva'
        obtain ⟨y₁, y₂, hgp_b⟩ := exists_isGoodPair_of_isVertexUnfrozen hS
          (hsb.2 b' (List.mem_of_getLast? hsb.1.2.2)) (hreg.degree_eq v.1) hvb'
        by_cases hw_int : w₁ ∈ ({z₁, z₂} : Set V) ∨ w₂ ∈ ({z₁, z₂} : Set V)
        · exact twoCut_pair_inter_seq hconn2 hreg hΔ hS hdisc hC_ne.symm hmax hvC₂ hv_not
            hsa hla hb hub hgp_a hw_int
        · by_cases hy_int : y₁ ∈ ({z₁, z₂} : Set V) ∨ y₂ ∈ ({z₁, z₂} : Set V)
          · obtain ⟨seq, hseq, hlen⟩ := twoCut_pair_inter_seq hconn2 hreg hΔ hS hdisc hC_ne.symm
              hmax hvC₂ hv_not hsb hlb ha hua hgp_b hy_int
            exact ⟨seq.reverse, hseq.reverse, by simpa [List.length_reverse] using hlen⟩
          · push Not at hw_int hy_int
            have hvH₂ := mem_compVerts_iff_mem_supp.mpr hvC₂
            exact twoCut_subset_comp_seq hconn2 hreg hΔ hS hzne hdisc hC_ne.symm
              (mem_compVerts_iff_mem_supp.mpr hzC₂) hzz₁ hzz₂ hsa hsb hla hlb hb hub
              (regular_clm2A_isVeryGoodPair hconn2 hdisc hC_ne.symm hmax hvC₂ hv_not hgp_a)
              (regular_clm2A_isVeryGoodPair hconn2 hdisc hC_ne.symm hmax hvC₂ hv_not hgp_b)
              (compVerts_adj_mem hvH₂ hgp_a.2.1 hw_int.1)
              (compVerts_adj_mem hvH₂ hgp_a.2.2.1 hw_int.2)
              (compVerts_adj_mem hvH₂ hgp_b.2.1 hy_int.1)
              (compVerts_adj_mem hvH₂ hgp_b.2.2.1 hy_int.2)

/-- Theorem `regular-thm` (`ListRecoloringEquiv` form). -/
theorem twoConnected_regular_equiv [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hconn2 : G.IsVertexConnected 2) (hreg : G.IsRegularOfDegree Δ) (hΔ : 3 ≤ Δ)
    {S : Finset α} (hS : S.card = Δ + 1) {a b : G.Coloring α}
    (ha : a.RespectsList (fun _ ↦ S)) (hb : b.RespectsList (fun _ ↦ S))
    (hua : IsColoringUnfrozen G (fun _ ↦ S) a) (hub : IsColoringUnfrozen G (fun _ ↦ S) b) :
    ListRecoloringEquiv G (fun _ ↦ S) a b :=
  let ⟨_, hseq, _⟩ := twoConnected_regular_exists_seq hconn2 hreg hΔ hS ha hb hua hub
  hseq.equiv

/-- Theorem `regular-thm` (preconnectedness of the unfrozen reconfiguration graph). -/
theorem twoConnected_regular_unfrozen_preconnected [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hconn2 : G.IsVertexConnected 2)
    (hreg : G.IsRegularOfDegree Δ) (hΔ : 3 ≤ Δ) {S : Finset α} (hS : S.card = Δ + 1) :
    (unfrozenListRecoloringGraph G (fun _ ↦ S)).Preconnected :=
  fun ⟨_, ha, hua⟩ ⟨_, hb, hub⟩ ↦
    (twoConnected_regular_equiv hconn2 hreg hΔ hS ha hb hua hub).unfrozen_reachable hua hub

/-- Theorem `regular-thm` (connectedness of the unfrozen reconfiguration graph when nonempty). -/
theorem twoConnected_regular_unfrozen_connected [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hconn2 : G.IsVertexConnected 2)
    (hreg : G.IsRegularOfDegree Δ) (hΔ : 3 ≤ Δ) {S : Finset α} (hS : S.card = Δ + 1)
    (hne : ∃ a : G.Coloring α, a.RespectsList (fun _ ↦ S) ∧ IsColoringUnfrozen G (fun _ ↦ S) a) :
    (unfrozenListRecoloringGraph G (fun _ ↦ S)).Connected :=
  let ⟨a, ha, hua⟩ := hne
  { preconnected := twoConnected_regular_unfrozen_preconnected hconn2 hreg hΔ hS
    nonempty := ⟨⟨a, ha, hua⟩⟩ }

end RegularTheorem

end Papers.arxiv_2505_08020
