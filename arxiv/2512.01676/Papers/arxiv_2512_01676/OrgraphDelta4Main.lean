module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Gregory Gutin, Xiangzhou Liu,
   Anders Yeo, Yacong Zhou, "Feedback vertex sets of digraphs with bounded maximum degree",
   arXiv:2512.01676 (v1), https://arxiv.org/abs/2512.01676. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.FeedbackVertexSet
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import Papers.arxiv_2512_01676.ClassH
public import Papers.arxiv_2512_01676.ClassHLemma
public import Papers.arxiv_2512_01676.ClassHTree
public import Papers.arxiv_2512_01676.OrgraphDelta4Setup
public import Papers.arxiv_2512_01676.OrgraphDelta4Cuts
public import Papers.arxiv_2512_01676.OrgraphDelta4Regular
public import Papers.arxiv_2512_01676.OrgraphDelta4Reducible
public import Papers.arxiv_2512_01676.OrgraphDelta4Triangles
public import Papers.arxiv_2512_01676.FeedbackArcBounds
public import Papers.arxiv_2512_01676.Tightness

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Claims N, O, P, Main Theorem `main4`, Corollary `mainCor`, and Exact Supremum Values

This module completes the proof of Theorem `main4` of `arXiv:2512.01676v1` (`fvs(D) ≤
(|V(D)| + |A(D)| + h(D)) / 7` for finite oriented graphs `D` with `Δ(D) ≤ 4`) by ruling out
undirected 4-cycles (Claim N), non-directed 5-cycles (Claim O), and any remaining minimal
counterexample (Claim P), deduces Corollary `mainCor` (`fvs(D) ≤ 3 |V(D)| / 7`), and proves the
exact extremal supremum values `f(4) = 3 / 7` and `f(5) = 1 / 2`.

## Main declarations

- `claimN_no_undirected_four_cycle`: `UG(D)` has no `4`-cycle in a minimal counterexample `D`.
- `claimO_five_cycle_directed`: every `5`-cycle in `UG(D)` is a directed `5`-cycle in `D`.
- `claimP_false`: no minimal counterexample `D` to `main4` exists.
- `main4_nat`, `main4`: `7 * fvs(D) ≤ |V(D)| + |A(D)| + h(D)` for oriented `D` with `Δ(D) ≤ 4`.
- `mainCor_nat`, `mainCor`: `7 * fvs(D) ≤ 3 * |V(D)|` for oriented `D` with `Δ(D) ≤ 4`.
- `orientedMaxDegreeFvsSup_four_eq`: `Digraph.orientedMaxDegreeFvsSup 4 = 3 / 7`.
- `orientedMaxDegreeFvsSup_five_eq`: `Digraph.orientedMaxDegreeFvsSup 5 = 1 / 2`.

## Source correspondence

- `main-2.tex` (`arXiv:2512.01676v1`, `\label{4orient}` and
  `\label{sec:conclusions}`): Claims N, O, P (lines 1403–1659), Theorem `\label{main4}` and
  Corollary `\label{mainCor}` (lines 327–344), and `f(4) = 3/7`, `f(5) = 1/2` (line 1862).

## Formalization notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2512_01676

universe u

/-! ### Section 1: Private Neighborhood, Degree, and Graph Helpers -/

section Helpers

private lemma ug_adj_of_adj {V : Type u} {D : Digraph V} (hl : D.IsLoopless) {u v : V}
    (h : D.Adj u v) : D.toSimpleGraphInclusive.Adj u v := ⟨hl.ne_of_adj h, .inl h⟩

private lemma ug_adj_of_adj' {V : Type u} {D : Digraph V} (hl : D.IsLoopless) {u v : V}
    (h : D.Adj u v) : D.toSimpleGraphInclusive.Adj v u := (ug_adj_of_adj hl h).symm

private lemma card_compl_add_eq {V : Type u} [Fintype V] [DecidableEq V]
    (S : Finset V) {k : ℕ} (hk : S.card = k) :
    Fintype.card ((S : Set V)ᶜ : Set V) + k = Fintype.card V := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    Set.ncard_compl, Set.ncard_coe_finset, hk, Nat.card_eq_fintype_card]
  have : k ≤ Fintype.card V := hk ▸ Finset.card_le_univ S; omega

private lemma forall_outNeighbor_pair {V : Type u} [Fintype V] {D : Digraph V} {v a b : V}
    (hout : D.outDegree v = 2) (hab : a ≠ b) (ha : D.Adj v a) (hb : D.Adj v b) :
    ∀ z : V, D.Adj v z → z = a ∨ z = b := by
  have heq : ({a, b} : Set V) = D.outNeighborSet v :=
    Set.eq_of_subset_of_ncard_le (by rintro w (rfl | rfl); exacts [ha, hb])
      (by rw [← Digraph.outDegree_eq_ncard, hout, Set.ncard_pair hab]) (Set.toFinite _)
  intro z hz; change z ∈ D.outNeighborSet v at hz; rwa [← heq] at hz

private lemma forall_inNeighbor_pair {V : Type u} [Fintype V] {D : Digraph V} {v a b : V}
    (hin : D.inDegree v = 2) (hab : a ≠ b) (ha : D.Adj a v) (hb : D.Adj b v) :
    ∀ z : V, D.Adj z v → z = a ∨ z = b :=
  forall_outNeighbor_pair (D := D.reverse) (by simpa using hin) hab ha hb

private lemma exists_other_outNeighbor_of_two {V : Type u} [Fintype V] {D : Digraph V} {v a : V}
    (hout : D.outDegree v = 2) (ha : D.Adj v a) :
    ∃ b : V, b ≠ a ∧ D.Adj v b ∧ ∀ z : V, D.Adj v z → z = a ∨ z = b := by
  obtain ⟨b, hb_eq⟩ := Set.ncard_eq_one.mp (by rw [Set.ncard_sdiff
    (Set.singleton_subset_iff.mpr ha) (Set.toFinite _), Set.ncard_singleton,
    ← Digraph.outDegree_eq_ncard, hout] : (D.outNeighborSet v \ {a}).ncard = 1)
  have hb : b ∈ D.outNeighborSet v \ {a} := hb_eq.symm ▸ Set.mem_singleton b
  exact ⟨b, hb.2, hb.1, forall_outNeighbor_pair hout (Ne.symm hb.2) ha hb.1⟩

private lemma exists_other_inNeighbor_of_two {V : Type u} [Fintype V] {D : Digraph V} {v a : V}
    (hin : D.inDegree v = 2) (ha : D.Adj a v) :
    ∃ b : V, b ≠ a ∧ D.Adj b v ∧ ∀ z : V, D.Adj z v → z = a ∨ z = b :=
  exists_other_outNeighbor_of_two (D := D.reverse) (by simpa using hin) ha

private lemma exists_pair_outNeighbor_of_two {V : Type u} [Fintype V] {D : Digraph V} {v : V}
    (hout : D.outDegree v = 2) :
    ∃ a b : V, a ≠ b ∧ D.Adj v a ∧ D.Adj v b ∧ ∀ z : V, D.Adj v z → z = a ∨ z = b := by
  obtain ⟨a, b, hab, heq⟩ := Set.ncard_eq_two.mp
    (by rwa [← Digraph.outDegree_eq_ncard] : (D.outNeighborSet v).ncard = 2)
  have ha : D.Adj v a := by change a ∈ D.outNeighborSet v; rw [heq]; simp
  have hb : D.Adj v b := by change b ∈ D.outNeighborSet v; rw [heq]; simp
  exact ⟨a, b, hab, ha, hb, forall_outNeighbor_pair hout hab ha hb⟩

private lemma induce_outDegree_eq_of_closed {V : Type u} [Fintype V] {D : Digraph V}
    {S : Set V} [Fintype S] (v : S) (hcl : ∀ u : V, D.Adj v.1 u → u ∈ S) :
    (D.induce S).outDegree v = D.outDegree v.1 := by classical
  rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1; ext u; exact ⟨fun ⟨w, hw, hwu⟩ ↦ hwu ▸ Digraph.induce_adj.mp hw,
    fun hvu ↦ ⟨⟨u, hcl u hvu⟩, Digraph.induce_adj.mpr hvu, rfl⟩⟩

private lemma wcc_out_in_degree_eq {V : Type u} [Fintype V] {D : Digraph V}
    (W : D.WCC) [Fintype W.carrier] (w : W.carrier) :
    (D.induce W.carrier).outDegree w = D.outDegree w.1 ∧
      (D.induce W.carrier).inDegree w = D.inDegree w.1 :=
  ⟨induce_outDegree_eq_of_closed w fun _ ↦ Digraph.WCC.mem_carrier_of_adj_left w.2,
    by simpa [Digraph.outDegree_reverse, ← Digraph.reverse_induce] using
      induce_outDegree_eq_of_closed (D := D.reverse) (S := W.carrier) w fun _ ↦
        Digraph.WCC.mem_carrier_of_adj_right w.2⟩

private lemma wcc_totalDegree_eq {V : Type u} [Fintype V] {D : Digraph V}
    (W : D.WCC) [Fintype W.carrier] (w : W.carrier) :
    (D.induce W.carrier).totalDegree w = D.totalDegree w.1 := by
  have ⟨ho, hi⟩ := wcc_out_in_degree_eq W w; simp [Digraph.totalDegree_def, ho, hi]

private lemma wcc_sum_four_sub_totalDegree {V : Type u} [Fintype V] {D : Digraph V}
    (W : D.WCC) [Fintype W.carrier] :
    ∑ r : W.carrier, (4 - (D.induce W.carrier).totalDegree r) =
      ∑ w ∈ W.finset, (4 - D.totalDegree w) :=
  Finset.sum_bij (fun r _ ↦ r.1) (fun r _ ↦ Digraph.WCC.mem_finset.mpr r.2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun u hu ↦ ⟨⟨u, Digraph.WCC.mem_finset.mp hu⟩,
      Finset.mem_univ _, rfl⟩) (fun r _ ↦ by rw [wcc_totalDegree_eq W r])

private lemma exists_inClassH_wcc_of_hCount_pos {V : Type u} [Finite V] {D : Digraph V}
    (hpos : 1 ≤ hCount D) : ∃ W : D.WCC, InClassH (D.induce W.carrier) := by classical
  have : Fintype D.WCC := Fintype.ofFinite _; by_contra hno; push Not at hno
  exact absurd (by rw [hCount_eq_card_filter, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]; exact fun W _ ↦ hno W : hCount D = 0) (by omega)

private lemma exists_h1_wcc {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {S : Set V}
    (hpos : 1 ≤ hCount (D.induce Sᶜ)) :
    ∃ R : (D.induce Sᶜ).WCC, InClassH ((D.induce Sᶜ).induce R.carrier) ∧
      ∀ C : ((D.induce Sᶜ).induce R.carrier).SCC,
        Nonempty ((((D.induce Sᶜ).induce R.carrier).induce C.carrier).Iso H1) := by
  obtain ⟨R, hR⟩ := exists_inClassH_wcc_of_hCount_pos hpos
  refine ⟨R, hR, hR.forall_scc_iso_H1_of_no_transitive_triangle fun a b c hab hbc hac ↦
    claimH_no_transitive_triangle hmin ⟨a.1.1, b.1.1, c.1.1,
      Digraph.induce_adj.mp (Digraph.induce_adj.mp hab),
      Digraph.induce_adj.mp (Digraph.induce_adj.mp hbc),
      Digraph.induce_adj.mp (Digraph.induce_adj.mp hac)⟩⟩

private lemma h1_three_cycle_neighbors {V : Type u} {H : Digraph V}
    (hH1 : ∀ C : H.SCC, Nonempty ((H.induce C.carrier).Iso H1)) (z : V) :
    ∃ yo yi : V, yo ≠ yi ∧ H.Adj z yo ∧ H.Adj yi z ∧ H.Adj yo yi := by
  have hH1_cyc : ∀ k : Fin 3, H1.Adj k (k + 1) ∧ H1.Adj (k + 2) k ∧ H1.Adj (k + 1) (k + 2) :=
    fun k ↦ by fin_cases k <;> simp [H1_adj]
  have hne12 : ∀ k : Fin 3, k + 1 ≠ k + 2 := by decide
  obtain ⟨φ⟩ := hH1 (H.toSCC z); let kz := φ ⟨z, rfl⟩
  have hzs : φ.symm kz = ⟨z, rfl⟩ := φ.symm_apply_apply ⟨z, rfl⟩
  exact ⟨(φ.symm (kz + 1)).1, (φ.symm (kz + 2)).1,
    fun h ↦ hne12 kz (by simpa using congrArg φ (Subtype.ext h)),
    Digraph.induce_adj.mp (hzs ▸ φ.symm.map_rel_iff.mpr (hH1_cyc kz).1),
    Digraph.induce_adj.mp (hzs ▸ φ.symm.map_rel_iff.mpr (hH1_cyc kz).2.1),
    Digraph.induce_adj.mp (φ.symm.map_rel_iff.mpr (hH1_cyc kz).2.2)⟩

private lemma matching_pair_other {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {v a b c d : V}
    (hva : D.toSimpleGraphInclusive.Adj v a) (hvb : D.toSimpleGraphInclusive.Adj v b)
    (hvc : D.toSimpleGraphInclusive.Adj v c) (hvd : D.toSimpleGraphInclusive.Adj v d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcd_adj : D.toSimpleGraphInclusive.Adj c d) : D.toSimpleGraphInclusive.Adj a b := by
  have hnbr_eq : D.toSimpleGraphInclusive.neighborSet v = ({a, b, c, d} : Set V) :=
    (Set.eq_of_subset_of_ncard_le (by rintro z (rfl | rfl | rfl | rfl); exacts [hva, hvb, hvc, hvd])
      (by rw [claimM_neighborSet_ncard hmin v, Set.ncard_insert_of_notMem (by simp [hab, hac, had]),
        Set.ncard_insert_of_notMem (by simp [hbc, hbd]), Set.ncard_pair hcd])
      (Set.toFinite _)).symm
  let m := claimM_nbr_matching_equiv hmin v
  have hm_pc : m ⟨c, hvc⟩ = ⟨d, hvd⟩ :=
    ((claimM_nbr_matching_equiv_adj_iff hmin v ⟨c, hvc⟩ ⟨d, hvd⟩).mp hcd_adj).symm
  have hm_pd : m ⟨d, hvd⟩ = ⟨c, hvc⟩ := hm_pc ▸ claimM_nbr_matching_equiv_involutive hmin v ⟨c, hvc⟩
  rcases (hnbr_eq ▸ (m ⟨a, hva⟩).2 : (m ⟨a, hva⟩).1 ∈ ({a, b, c, d} : Set V)) with h | h | h | h
  · exact (claimM_nbr_matching_equiv_ne hmin v ⟨a, hva⟩ (Subtype.ext h)).elim
  · exact (claimM_nbr_matching_equiv_adj_iff hmin v ⟨a, hva⟩ ⟨b, hvb⟩).mpr (Subtype.ext h.symm)
  · exact (had (congrArg Subtype.val (m.injective ((Subtype.ext h).trans hm_pd.symm)))).elim
  · exact (hac (congrArg Subtype.val
      (m.injective ((Subtype.ext (Set.mem_singleton_iff.mp h)).trans hm_pc.symm)))).elim

private lemma degree_two_in_H_gives_ext_three_cycle {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) (hreg : D.IsRegularOfDegree 2)
    (S : Set V) (R : (D.induce Sᶜ).WCC) [Fintype R.carrier]
    (hH1 : ∀ C : ((D.induce Sᶜ).induce R.carrier).SCC,
      Nonempty ((((D.induce Sᶜ).induce R.carrier).induce C.carrier).Iso H1))
    (z : R.carrier) (hz : ((D.induce Sᶜ).induce R.carrier).totalDegree z = 2) :
    ∃ s t : V, s ∈ S ∧ t ∈ S ∧ D.Adj z.1.1 s ∧ D.Adj s t ∧ D.Adj t z.1.1 := by
  have : Fintype (Sᶜ : Set V) := Fintype.ofFinite _
  obtain ⟨wo, wi, _, hzw, hwz, hwoi_adj⟩ := h1_three_cycle_neighbors hH1 z
  have ⟨ho, hi⟩ := wcc_out_in_degree_eq R z; rw [Digraph.totalDegree_def, ho, hi] at hz
  have hzw' : (D.induce Sᶜ).Adj z.1 wo.1 := Digraph.induce_adj.mp hzw
  have hwz' : (D.induce Sᶜ).Adj wi.1 z.1 := Digraph.induce_adj.mp hwz
  have hpo := Digraph.outDegree_pos_iff.mpr ⟨wo.1, hzw'⟩
  have hpi := Digraph.inDegree_pos_iff.mpr ⟨wi.1, hwz'⟩
  have hzw_D := Digraph.induce_adj.mp hzw'; have hwz_D := Digraph.induce_adj.mp hwz'
  have hwoi_D : D.Adj wo.1.1 wi.1.1 := Digraph.induce_adj.mp (Digraph.induce_adj.mp hwoi_adj)
  obtain ⟨s, hs_ne, hzs, _⟩ := exists_other_outNeighbor_of_two (hreg.outDegree_eq z.1.1) hzw_D
  obtain ⟨t, ht_ne, htz, _⟩ := exists_other_inNeighbor_of_two (hreg.inDegree_eq z.1.1) hwz_D
  have hs_S : s ∈ S := by_contra fun h ↦ hs_ne (congrArg Subtype.val
    (unique_out_neighbor_of_eq_one (by omega) hzw'
      (Digraph.induce_adj.mpr hzs : (D.induce Sᶜ).Adj z.1 ⟨s, h⟩)))
  have ht_S : t ∈ S := by_contra fun h ↦ ht_ne (congrArg Subtype.val
    (unique_in_neighbor_of_eq_one (by omega) hwz'
      (Digraph.induce_adj.mpr htz : (D.induce Sᶜ).Adj ⟨t, h⟩ z.1)))
  have hts_ug := matching_pair_other hmin (ug_adj_of_adj' hmin.isLoopless htz)
    (ug_adj_of_adj hmin.isLoopless hzs) (ug_adj_of_adj hmin.isLoopless hzw_D)
    (ug_adj_of_adj' hmin.isLoopless hwz_D) (fun h ↦ hmin.isOriented.not_adj_symm htz (h ▸ hzs))
    (fun h ↦ wo.1.2 (h ▸ ht_S)) (fun h ↦ wi.1.2 (h ▸ ht_S))
    (fun h ↦ wo.1.2 (h ▸ hs_S)) (fun h ↦ wi.1.2 (h ▸ hs_S))
    (hmin.isLoopless.ne_of_adj hwoi_D) (ug_adj_of_adj hmin.isLoopless hwoi_D)
  exact hts_ug.2.elim
    (fun hts ↦ (claimH_no_transitive_triangle hmin ⟨t, z.1.1, s, htz, hzs, hts⟩).elim)
    fun hst ↦ ⟨s, t, hs_S, ht_S, hzs, hst, htz⟩

private lemma pair_out_ncard_eq_four {V : Type u} [Fintype V] {D : Digraph V}
    (hreg : D.IsRegularOfDegree 2) {y₁ y₂ : V} (hy12 : y₁ ≠ y₂) :
    {p : V × V | (p.1 = y₁ ∨ p.1 = y₂) ∧ D.Adj p.1 p.2}.ncard = 4 := by
  have hOy : ∀ y : V, {p : V × V | p.1 = y ∧ D.Adj p.1 p.2}.ncard = 2 := fun y ↦ by
    have himg : Prod.mk y '' D.outNeighborSet y = {p : V × V | p.1 = y ∧ D.Adj p.1 p.2} := by
      ext ⟨a, b⟩; simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Set.mem_ofPred_eq,
        Prod.mk.injEq]; exact ⟨fun ⟨z, hz, ha, hb⟩ ↦ ⟨ha.symm, ha ▸ hb ▸ hz⟩,
        fun ⟨ha, hab⟩ ↦ ⟨b, ha ▸ hab, ha.symm, rfl⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ (Prod.mk_right_injective y),
      ← Digraph.outDegree_eq_ncard, hreg.outDegree_eq y]
  have hdisj : Disjoint {p : V × V | p.1 = y₁ ∧ D.Adj p.1 p.2}
      {p : V × V | p.1 = y₂ ∧ D.Adj p.1 p.2} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hy12 (h1.1.symm.trans h2.1)
  rw [show {p : V × V | (p.1 = y₁ ∨ p.1 = y₂) ∧ D.Adj p.1 p.2} =
      {p | p.1 = y₁ ∧ D.Adj p.1 p.2} ∪ {p | p.1 = y₂ ∧ D.Adj p.1 p.2} from (by
        ext p; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto),
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hOy y₁, hOy y₂]

private lemma walk_cases_le_three {V : Type u} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v) (hpos : 0 < p.length) (hle : p.length ≤ 3) :
    G.Adj u v ∨ (∃ w, G.Adj u w ∧ G.Adj w v) ∨
      (∃ w₁ w₂, u ≠ w₂ ∧ w₁ ≠ v ∧ G.Adj u w₁ ∧ G.Adj w₁ w₂ ∧ G.Adj w₂ v) := by
  cases p with
  | nil => simp at hpos
  | cons h1 p1 => cases p1 with
    | nil => exact .inl h1
    | cons h2 p2 => cases p2 with
      | nil => exact .inr (.inl ⟨_, h1, h2⟩)
      | cons h3 p3 => cases p3 with
        | nil =>
          refine .inr (.inr ⟨_, _, fun h ↦ ?_, fun h ↦ ?_, h1, h2, h3⟩)
          · have hd := G.dist_le (SimpleGraph.Walk.cons (h ▸ h3) .nil); simp at hp hd; omega
          · have hd := G.dist_le (SimpleGraph.Walk.cons (h ▸ h1) .nil); simp at hp hd; omega
        | cons _ _ => simp [SimpleGraph.Walk.length_cons] at hle; omega

end Helpers

/-! ### Section 2: Claim N (`UG(D)` Contains No `4`-Cycle) -/

section ClaimN

private lemma four_cycle_distinct_nonadj {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {c₁ c₂ c₃ c₄ : V} (h13 : c₁ ≠ c₃) (h24 : c₂ ≠ c₄)
    (h12 : D.toSimpleGraphInclusive.Adj c₁ c₂) (h23 : D.toSimpleGraphInclusive.Adj c₂ c₃)
    (h34 : D.toSimpleGraphInclusive.Adj c₃ c₄) (h41 : D.toSimpleGraphInclusive.Adj c₄ c₁) :
    c₁ ≠ c₂ ∧ c₂ ≠ c₃ ∧ c₃ ≠ c₄ ∧ c₄ ≠ c₁ ∧
      ¬ D.toSimpleGraphInclusive.Adj c₁ c₃ ∧ ¬ D.toSimpleGraphInclusive.Adj c₂ c₄ := by
  refine ⟨h12.ne, h23.ne, h34.ne, h41.ne, fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨_, _, huniq⟩ := claimM_unique_three_cycle_undirected hmin h
    exact h24 ((huniq c₂ ⟨h12, h23.symm⟩).trans (huniq c₄ ⟨h41.symm, h34⟩).symm)
  · obtain ⟨_, _, huniq⟩ := claimM_unique_three_cycle_undirected hmin h
    exact h13 ((huniq c₁ ⟨h12.symm, h41⟩).trans (huniq c₃ ⟨h23, h34.symm⟩).symm)

private lemma four_cycle_induce_arcCount {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hmin : IsMinCounterexample D) {c₁ c₂ c₃ c₄ : V}
    (h12_ne : c₁ ≠ c₂) (h13_ne : c₁ ≠ c₃) (h14_ne : c₁ ≠ c₄) (h23_ne : c₂ ≠ c₃)
    (h24_ne : c₂ ≠ c₄) (h34_ne : c₃ ≠ c₄) (h12 : D.toSimpleGraphInclusive.Adj c₁ c₂)
    (h23 : D.toSimpleGraphInclusive.Adj c₂ c₃) (h34 : D.toSimpleGraphInclusive.Adj c₃ c₄)
    (h41 : D.toSimpleGraphInclusive.Adj c₄ c₁) (hn13 : ¬ D.toSimpleGraphInclusive.Adj c₁ c₃)
    (hn24 : ¬ D.toSimpleGraphInclusive.Adj c₂ c₄) :
    let S : Finset V := {c₁, c₂, c₃, c₄}
    S.card = 4 ∧ (D.induce (S : Set V)).arcCount = 4 := by classical
  intro S; have hS_card : S.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12_ne, h13_ne, h14_ne]),
      Finset.card_insert_of_notMem (by simp [h23_ne, h24_ne]), Finset.card_pair h34_ne]
  let c : Fin 4 → V := ![c₁, c₂, c₃, c₄]
  have hc_inj : Injective c := fun i j hij ↦ by_contra fun _ ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [c]
  have hc_adj : ∀ i j : Fin 4, D.toSimpleGraphInclusive.Adj (c i) (c j) ↔
      j = i + 1 ∨ j = i - 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, Fin.reduceSub,
        Fin.reduceEq, or_self, or_false, or_true, SimpleGraph.irrefl, h12, h23, h34, h41,
        h12.symm, h23.symm, h34.symm, h41.symm, hn13, hn24, mt SimpleGraph.Adj.symm hn13,
        mt SimpleGraph.Adj.symm hn24]
  have hc_mem : ∀ k : Fin 4, c k ∈ (S : Set V) := fun k ↦ by fin_cases k <;> simp [S, c]
  have hc_idx : ∀ v ∈ (S : Set V), ∃ i : Fin 4, c i = v := fun v hv ↦ by
    rcases (by simpa [S] using hv : v = c₁ ∨ v = c₂ ∨ v = c₃ ∨ v = c₄) with rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  have hdeg2 : ∀ v : (S : Set V), (D.induce (S : Set V)).totalDegree v = 2 := fun ⟨v, hv⟩ ↦ by
    obtain ⟨i, hi⟩ := hc_idx v hv
    have hDS : (D.induce (S : Set V)).IsOrientationOf
        (D.induce (S : Set V)).toSimpleGraphInclusive := ⟨hmin.isOriented.induce _, rfl⟩
    have hset : (D.induce (S : Set V)).toSimpleGraphInclusive.neighborSet ⟨v, hv⟩ =
        {⟨c (i + 1), hc_mem _⟩, ⟨c (i - 1), hc_mem _⟩} := by
      ext ⟨z, hz⟩; obtain ⟨j, hj⟩ := hc_idx z hz
      simp only [SimpleGraph.mem_neighborSet, Digraph.toSimpleGraphInclusive,
        SimpleGraph.fromRel_adj, Digraph.induce_adj, Set.mem_insert_iff,
        Set.mem_singleton_iff, Subtype.ext_iff, ← hi, ← hj]
      exact ⟨fun ⟨hne, h⟩ ↦ ((hc_adj i j).mp ⟨fun h' ↦ hne (Subtype.ext h'), h⟩).imp
        (congrArg c) (congrArg c), fun h ↦ have hadj := (hc_adj i j).mpr (h.imp hc_inj.eq_iff.mp
          hc_inj.eq_iff.mp); ⟨fun h' ↦ hadj.1 (congrArg Subtype.val h'), hadj.2⟩⟩
    rw [Digraph.totalDegree_def, hDS.outDegree_add_inDegree, ← SimpleGraph.ncard_neighborSet, hset,
      Set.ncard_pair (fun h ↦ hc_inj.ne ((by decide : ∀ k : Fin 4, k + 1 ≠ k - 1) i)
        (congrArg Subtype.val h))]
  have hsum := (D.induce (S : Set V)).sum_totalDegree_eq_two_mul_arcCount
  simp only [hdeg2, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, Set.ncard_coe_finset, hS_card] at hsum; exact ⟨hS_card, by omega⟩

private def fourCycleCaseB {V : Type u} (D : Digraph V) (c₁ c₃ ci : V) : Prop :=
  (D.Adj c₁ ci ∧ D.Adj ci c₃) ∨ (D.Adj c₃ ci ∧ D.Adj ci c₁)

private structure FourCycleBridgeProp {V : Type u} (D : Digraph V) (S : Finset V)
    (c₁ c₃ ci u v : V) : Prop where
  u_not_S : fourCycleCaseB D c₁ c₃ ci → u ∉ S
  v_not_S : fourCycleCaseB D c₁ c₃ ci → v ∉ S
  u_adj : fourCycleCaseB D c₁ c₃ ci → D.Adj u ci
  v_adj : fourCycleCaseB D c₁ c₃ ci → D.Adj ci v
  u_ne_v : fourCycleCaseB D c₁ c₃ ci → u ≠ v
  not_ug_uv : fourCycleCaseB D c₁ c₃ ci → ¬ D.toSimpleGraphInclusive.Adj u v
  in_uniq : fourCycleCaseB D c₁ c₃ ci → ∀ a : V, a ≠ c₁ → a ≠ c₃ → D.Adj a ci → a = u
  out_uniq : fourCycleCaseB D c₁ c₃ ci → ∀ b : V, b ≠ c₁ → b ≠ c₃ → D.Adj ci b → b = v
  caseA_in_or_out : ¬ fourCycleCaseB D c₁ c₃ ci →
    (∀ a : V, D.Adj a ci → a = c₁ ∨ a = c₃) ∨ (∀ b : V, D.Adj ci b → b = c₁ ∨ b = c₃)

private lemma exists_four_cycle_bridge {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) (S : Finset V)
    {c₁ c₃ ci cj : V} (hS : ∀ z : V, z ∈ S ↔ z = c₁ ∨ z = ci ∨ z = c₃ ∨ z = cj)
    (h13_ne : c₁ ≠ c₃) (h1i : D.toSimpleGraphInclusive.Adj c₁ ci)
    (hi3 : D.toSimpleGraphInclusive.Adj ci c₃) (hn13 : ¬ D.toSimpleGraphInclusive.Adj c₁ c₃)
    (hnij : ¬ D.toSimpleGraphInclusive.Adj ci cj) :
    ∃ u v : V, FourCycleBridgeProp D S c₁ c₃ ci u v := by
  have hreg := claimF_two_regular hmin
  by_cases hB : fourCycleCaseB D c₁ c₃ ci
  · have hmk : ∀ {x y : V}, (x = c₁ ∧ y = c₃) ∨ (x = c₃ ∧ y = c₁) →
        D.Adj x ci → D.Adj ci y → ∃ u v : V, FourCycleBridgeProp D S c₁ c₃ ci u v := by
      intro x y hxy hxci hciy
      obtain ⟨u, hux, hui, hin_u⟩ := exists_other_inNeighbor_of_two (hreg.inDegree_eq ci) hxci
      obtain ⟨v, hvy, hiv, hout_v⟩ := exists_other_outNeighbor_of_two (hreg.outDegree_eq ci) hciy
      have huy : u ≠ y := fun h ↦ hmin.isOriented.not_adj_symm hciy (h ▸ hui)
      have hvx : v ≠ x := fun h ↦ hmin.isOriented.not_adj_symm hxci (h ▸ hiv)
      have hu_c : u ≠ c₁ ∧ u ≠ c₃ := hxy.elim (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ hux, h2 ▸ huy⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ huy, h1 ▸ hux⟩)
      have hv_c : v ≠ c₁ ∧ v ≠ c₃ := hxy.elim (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ hvx, h2 ▸ hvy⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ hvy, h1 ▸ hvx⟩)
      have huS : u ∉ S := fun h ↦ by
        rcases (hS u).mp h with rfl | rfl | rfl | rfl
        exacts [hu_c.1 rfl, hmin.isLoopless _ hui, hu_c.2 rfl,
          hnij (ug_adj_of_adj' hmin.isLoopless hui)]
      have hvS : v ∉ S := fun h ↦ by
        rcases (hS v).mp h with rfl | rfl | rfl | rfl
        exacts [hv_c.1 rfl, hmin.isLoopless _ hiv, hv_c.2 rfl,
          hnij (ug_adj_of_adj hmin.isLoopless hiv)]
      exact ⟨u, v, ⟨fun _ ↦ huS, fun _ ↦ hvS, fun _ ↦ hui, fun _ ↦ hiv,
        fun _ h ↦ hmin.isOriented.not_adj_symm hui (h ▸ hiv),
        fun _ huv_adj ↦ hn13 <| matching_pair_other hmin h1i.symm hi3
          (ug_adj_of_adj' hmin.isLoopless hui) (ug_adj_of_adj hmin.isLoopless hiv) h13_ne
          hu_c.1.symm hv_c.1.symm hu_c.2.symm hv_c.2.symm
          (fun h ↦ hmin.isOriented.not_adj_symm hui (h ▸ hiv)) huv_adj,
        fun _ a ha1 ha3 hai ↦ (hin_u a hai).elim (fun hax ↦ False.elim <| hxy.elim
          (fun h ↦ ha1 (hax.trans h.1)) (fun h ↦ ha3 (hax.trans h.1))) id,
        fun _ b hb1 hb3 hib ↦ (hout_v b hib).elim (fun hby ↦ False.elim <| hxy.elim
          (fun h ↦ hb3 (hby.trans h.2)) (fun h ↦ hb1 (hby.trans h.2))) id,
        fun hnB ↦ (hnB hB).elim⟩⟩
    exact hB.elim (fun ⟨h1, h2⟩ ↦ hmk (.inl ⟨rfl, rfl⟩) h1 h2)
      (fun ⟨h1, h2⟩ ↦ hmk (.inr ⟨rfl, rfl⟩) h1 h2)
  · refine ⟨c₁, c₁, ⟨fun hb ↦ (hB hb).elim, fun hb ↦ (hB hb).elim, fun hb ↦ (hB hb).elim,
      fun hb ↦ (hB hb).elim, fun hb ↦ (hB hb).elim, fun hb ↦ (hB hb).elim,
      fun hb ↦ (hB hb).elim, fun hb ↦ (hB hb).elim, fun _ ↦ ?_⟩⟩
    rcases h1i.2 with h1 | h1 <;> rcases hi3.2 with h2 | h2; exacts [(hB (.inl ⟨h1, h2⟩)).elim,
      .inl (forall_inNeighbor_pair (hreg.inDegree_eq ci) h13_ne h1 h2),
      .inr (forall_outNeighbor_pair (hreg.outDegree_eq ci) h13_ne h1 h2),
      (hB (.inr ⟨h2, h1⟩)).elim]

private lemma four_cycle_bridges_disjoint_pair {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {S : Finset V} {c₁ c₂ c₃ c₄ u₂ v₂ u₄ v₄ : V}
    (h24_ne : c₂ ≠ c₄) (h12 : D.toSimpleGraphInclusive.Adj c₁ c₂)
    (h41 : D.toSimpleGraphInclusive.Adj c₄ c₁) (hn13 : ¬ D.toSimpleGraphInclusive.Adj c₁ c₃)
    (br2 : FourCycleBridgeProp D S c₁ c₃ c₂ u₂ v₂)
    (br4 : FourCycleBridgeProp D S c₁ c₃ c₄ u₄ v₄)
    (hb2 : fourCycleCaseB D c₁ c₃ c₂) (hb4 : fourCycleCaseB D c₁ c₃ c₄) :
    ¬ ((u₂ = u₄ ∧ v₂ = v₄) ∨ (u₂ = v₄ ∧ v₂ = u₄)) := by
  intro heq; let m := claimM_nbr_matching_equiv hmin c₂; let z := (m ⟨c₁, h12.symm⟩).1
  have hz_c2 : D.toSimpleGraphInclusive.Adj c₂ z := (m ⟨c₁, h12.symm⟩).2
  have hz_c1 :=
    (claimM_nbr_matching_equiv_adj_iff hmin c₂ ⟨c₁, h12.symm⟩ (m ⟨c₁, h12.symm⟩)).mpr rfl
  have hz1 : z ≠ c₁ := hz_c1.ne.symm; have hz3 : z ≠ c₃ := fun h ↦ hn13 (h ▸ hz_c1)
  have hz_2 : z = u₂ ∨ z = v₂ := hz_c2.2.elim
    (fun h ↦ .inr (br2.out_uniq hb2 z hz1 hz3 h)) (fun h ↦ .inl (br2.in_uniq hb2 z hz1 hz3 h))
  have hz_4 : z = u₄ ∨ z = v₄ := by
    rcases hz_2 with h | h <;> rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    exacts [.inl (h.trans hu), .inr (h.trans hu), .inr (h.trans hv), .inl (h.trans hv)]
  have hz_c4 : D.toSimpleGraphInclusive.Adj c₄ z := hz_4.elim
    (fun h ↦ h ▸ ug_adj_of_adj' hmin.isLoopless (br4.u_adj hb4))
    (fun h ↦ h ▸ ug_adj_of_adj hmin.isLoopless (br4.v_adj hb4))
  obtain ⟨_, _, huniq⟩ := claimM_nbr_induced_matching hmin z c₁ hz_c1.symm
  exact h24_ne ((huniq c₂ ⟨hz_c2.symm, h12⟩).trans (huniq c₄ ⟨hz_c4.symm, h41.symm⟩).symm)

private lemma add_two_arcs_outDegree_le {V : Type u} [Fintype V] {D : Digraph V}
    {S : Finset V} {c₁ c₂ c₃ c₄ : V} (h12_ne : c₁ ≠ c₂) (h14_ne : c₁ ≠ c₄)
    (h23_ne : c₂ ≠ c₃) (h24_ne : c₂ ≠ c₄) (h34_ne : c₃ ≠ c₄)
    (hS : ∀ z : V, z ∈ S ↔ z = c₁ ∨ z = c₂ ∨ z = c₃ ∨ z = c₄)
    (P₂ P₄ : Prop) (u₂ v₂ u₄ v₄ : V) (hu2 : P₂ → D.Adj u₂ c₂) (hu4 : P₄ → D.Adj u₄ c₄)
    [Fintype ((S : Set V)ᶜ : Set V)] (E : Digraph ((S : Set V)ᶜ : Set V))
    (hE : ∀ a b : ((S : Set V)ᶜ : Set V), E.Adj a b ↔ D.Adj a.1 b.1 ∨
      (P₂ ∧ a.1 = u₂ ∧ b.1 = v₂) ∨ (P₄ ∧ a.1 = u₄ ∧ b.1 = v₄))
    (w : ((S : Set V)ᶜ : Set V)) : E.outDegree w ≤ D.outDegree w.1 ∧
      (∀ c : V, (c = c₁ ∨ c = c₃) → D.Adj w.1 c → E.outDegree w + 1 ≤ D.outDegree w.1) := by
    classical
  let f : E.outNeighborSet w → V := fun z ↦
    if D.Adj w.1 z.1.1 then z.1.1 else if P₂ ∧ w.1 = u₂ ∧ z.1.1 = v₂ then c₂ else c₄
  have hf_mem : ∀ z, f z ∈ D.outNeighborSet w.1 := fun z ↦ by
    dsimp only [f]; split_ifs with hD h2; exacts [hD, h2.2.1 ▸ hu2 h2.1,
      ((((hE w z.1).mp z.2).resolve_left hD).resolve_left h2).2.1 ▸
        hu4 ((((hE w z.1).mp z.2).resolve_left hD).resolve_left h2).1]
  have hf_inj : Injective f := fun z₁ z₂ heq ↦ Subtype.ext <| Subtype.ext <| by
    dsimp only [f] at heq
    by_cases hD1 : D.Adj w.1 z₁.1.1 <;> by_cases hD2 : D.Adj w.1 z₂.1.1 <;>
      simp only [hD1, hD2, ↓reduceIte] at heq
    · exact heq
    · exfalso; apply z₁.1.2; rw [heq]; split_ifs <;> simp [hS]
    · exfalso; apply z₂.1.2; rw [← heq]; split_ifs <;> simp [hS]
    · split_ifs at heq with h21 h22 h22; exacts [h21.2.2.trans h22.2.2.symm,
        (h24_ne heq).elim, (h24_ne heq.symm).elim,
        ((((hE w z₁.1).mp z₁.2).resolve_left hD1).resolve_left h21).2.2.trans
          ((((hE w z₂.1).mp z₂.2).resolve_left hD2).resolve_left h22).2.2.symm]
  have hcard_f : (f '' Set.univ).ncard = E.outDegree w := by
    rw [Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ, Nat.card_coe_set_eq,
      ← Digraph.outDegree_eq_ncard]
  refine ⟨?_, fun c hc hwc ↦ ?_⟩
  · rw [← hcard_f, Digraph.outDegree_eq_ncard]
    exact Set.ncard_le_ncard (by rintro _ ⟨z, _, rfl⟩; exact hf_mem z) (Set.toFinite _)
  · have hf_ne : ∀ z, f z ≠ c := fun z hfc ↦ by
      dsimp only [f] at hfc; split_ifs at hfc
      · exact z.1.2 (hfc ▸ (hS _).mpr (hc.elim .inl (fun h ↦ .inr (.inr (.inl h)))))
      · rcases hc with rfl | rfl; exacts [h12_ne.symm hfc, h23_ne hfc]
      · rcases hc with rfl | rfl; exacts [h14_ne.symm hfc, h34_ne.symm hfc]
    have hle : E.outDegree w ≤ (D.outNeighborSet w.1 \ {c}).ncard := hcard_f ▸
      Set.ncard_le_ncard (by rintro _ ⟨z, _, rfl⟩; exact ⟨hf_mem z, hf_ne z⟩) (Set.toFinite _)
    have hpos : 1 ≤ D.outDegree w.1 := Digraph.outDegree_pos_iff.mpr ⟨c, hwc⟩
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hwc) (Set.toFinite _),
      Set.ncard_singleton, ← Digraph.outDegree_eq_ncard] at hle; omega

private lemma d2_degree_bounds {V : Type u} [Fintype V] {D : Digraph V}
    {S : Finset V} {c₁ c₂ c₃ c₄ u₂ v₂ u₄ v₄ : V} (h12_ne : c₁ ≠ c₂) (h14_ne : c₁ ≠ c₄)
    (h23_ne : c₂ ≠ c₃) (h24_ne : c₂ ≠ c₄) (h34_ne : c₃ ≠ c₄)
    (hS : ∀ z : V, z ∈ S ↔ z = c₁ ∨ z = c₂ ∨ z = c₃ ∨ z = c₄)
    (br2 : FourCycleBridgeProp D S c₁ c₃ c₂ u₂ v₂)
    (br4 : FourCycleBridgeProp D S c₁ c₃ c₄ u₄ v₄)
    [Fintype ((S : Set V)ᶜ : Set V)] (D₂ : Digraph ((S : Set V)ᶜ : Set V))
    (hD₂ : ∀ a b : ((S : Set V)ᶜ : Set V), D₂.Adj a b ↔ D.Adj a.1 b.1 ∨
      (fourCycleCaseB D c₁ c₃ c₂ ∧ a.1 = u₂ ∧ b.1 = v₂) ∨
      (fourCycleCaseB D c₁ c₃ c₄ ∧ a.1 = u₄ ∧ b.1 = v₄)) (w : ((S : Set V)ᶜ : Set V)) :
    (D₂.outDegree w ≤ D.outDegree w.1 ∧
      ∀ c : V, (c = c₁ ∨ c = c₃) → D.Adj w.1 c → D₂.outDegree w + 1 ≤ D.outDegree w.1) ∧
    (D₂.inDegree w ≤ D.inDegree w.1 ∧
      ∀ c : V, (c = c₁ ∨ c = c₃) → D.Adj c w.1 → D₂.inDegree w + 1 ≤ D.inDegree w.1) := by
  refine ⟨add_two_arcs_outDegree_le h12_ne h14_ne h23_ne h24_ne h34_ne hS
    (fourCycleCaseB D c₁ c₃ c₂) (fourCycleCaseB D c₁ c₃ c₄) u₂ v₂ u₄ v₄
    br2.u_adj br4.u_adj D₂ hD₂ w, ?_⟩
  simpa [Digraph.outDegree_reverse] using add_two_arcs_outDegree_le (D := D.reverse)
    h12_ne h14_ne h23_ne h24_ne h34_ne hS (fourCycleCaseB D c₁ c₃ c₂)
    (fourCycleCaseB D c₁ c₃ c₄) v₂ u₂ v₄ u₄ br2.v_adj br4.v_adj D₂.reverse (fun a b ↦ by
      change D₂.Adj b a ↔ D.Adj b.1 a.1 ∨ _; rw [hD₂ b a]; tauto) w

private lemma four_cycle_fvs_le {V : Type u} [Finite V] {D : Digraph V}
    {S : Finset V} {c₁ c₂ c₃ c₄ u₂ v₂ u₄ v₄ : V}
    (hS : ∀ z : V, z ∈ S ↔ z = c₁ ∨ z = c₂ ∨ z = c₃ ∨ z = c₄)
    (br2 : FourCycleBridgeProp D S c₁ c₃ c₂ u₂ v₂)
    (br4 : FourCycleBridgeProp D S c₁ c₃ c₄ u₄ v₄) (D₂ : Digraph ((S : Set V)ᶜ : Set V))
    (hD₂ : ∀ a b : ((S : Set V)ᶜ : Set V), D₂.Adj a b ↔ D.Adj a.1 b.1 ∨
      (fourCycleCaseB D c₁ c₃ c₂ ∧ a.1 = u₂ ∧ b.1 = v₂) ∨
      (fourCycleCaseB D c₁ c₃ c₄ ∧ a.1 = u₄ ∧ b.1 = v₄)) :
    D.feedbackVertexNumber ≤ D₂.feedbackVertexNumber + 2 := by classical
  obtain ⟨F₂, hF₂, hF₂_card⟩ := D₂.exists_isFeedbackVertexSet_ncard_eq
  let W := ((S : Set V)ᶜ : Set V); let F : Set V := Subtype.val '' F₂ ∪ {c₁, c₃}
  have hF : D.IsFeedbackVertexSet F := by
    rw [Digraph.isFeedbackVertexSet_iff] at hF₂ ⊢
    let mkF2 (z : (Fᶜ : Set V)) (hz : z.1 ∈ W) : (F₂ᶜ : Set W) :=
      ⟨⟨z.1, hz⟩, fun h ↦ z.2 (.inl ⟨_, h, rfl⟩)⟩
    have hnot13 : ∀ z : (Fᶜ : Set V), z.1 ≠ c₁ ∧ z.1 ≠ c₃ := fun z ↦
      ⟨fun h ↦ z.2 (.inr (h ▸ .inl rfl)), fun h ↦ z.2 (.inr (h ▸ .inr rfl))⟩
    have hmem_W_or : ∀ z : (Fᶜ : Set V), z.1 ∈ W ∨ z.1 = c₂ ∨ z.1 = c₄ := fun z ↦ by_cases
      (fun hzS ↦ by rcases (hS z.1).mp hzS with h | h | h | h; exacts
        [((hnot13 z).1 h).elim, .inr (.inl h), ((hnot13 z).2 h).elim, .inr (.inr h)]) .inl
    have hstep_ci : ∀ {ci u v : V} (br : FourCycleBridgeProp D S c₁ c₃ ci u v)
        (x y : (Fᶜ : Set V)), (D.induce Fᶜ).Adj x y →
          (y.1 = ci → (¬ ∀ a, D.Adj a ci → a = c₁ ∨ a = c₃) ∧
            (∀ hb : fourCycleCaseB D c₁ c₃ ci, x.1 = u ∧ x.1 ∈ W)) ∧
          (x.1 = ci → (¬ ∀ b, D.Adj ci b → b = c₁ ∨ b = c₃) ∧
            (∀ hb : fourCycleCaseB D c₁ c₃ ci, y.1 = v ∧ y.1 ∈ W)) := fun br x y hxy ↦
      ⟨fun hy ↦ ⟨fun hall ↦ (hall x.1 (hy ▸ Digraph.induce_adj.mp hxy)).elim (hnot13 x).1
          (hnot13 x).2, fun hb ↦ by
            have h := br.in_uniq hb x.1 (hnot13 x).1 (hnot13 x).2 (hy ▸ Digraph.induce_adj.mp hxy)
            exact ⟨h, h ▸ br.u_not_S hb⟩⟩,
       fun hx ↦ ⟨fun hall ↦ (hall y.1 (hx ▸ Digraph.induce_adj.mp hxy)).elim (hnot13 y).1
          (hnot13 y).2, fun hb ↦ by
            have h := br.out_uniq hb y.1 (hnot13 y).1 (hnot13 y).2 (hx ▸ Digraph.induce_adj.mp hxy)
            exact ⟨h, h ▸ br.v_not_S hb⟩⟩⟩
    let ReachBr (ci u v : V) (br : FourCycleBridgeProp D S c₁ c₃ ci u v)
        (a : (Fᶜ : Set V)) (haW : a.1 ∈ W) : Prop :=
      (¬ ∀ p, D.Adj p ci → p = c₁ ∨ p = c₃) ∧
        ∀ hb : fourCycleCaseB D c₁ c₃ ci, ∃ hu : ⟨u, br.u_not_S hb⟩ ∈ F₂ᶜ,
          ReflTransGen (D₂.induce F₂ᶜ).Adj (mkF2 a haW) ⟨⟨u, br.u_not_S hb⟩, hu⟩
    have hstep_to_ci : ∀ {a x b : (Fᶜ : Set V)} {ci u v : V} (haW : a.1 ∈ W) (hxW : x.1 ∈ W)
        (br : FourCycleBridgeProp D S c₁ c₃ ci u v), (D.induce Fᶜ).Adj x b → b.1 = ci →
        ReflTransGen (D₂.induce F₂ᶜ).Adj (mkF2 a haW) (mkF2 x hxW) → ReachBr ci u v br a haW :=
      fun {_ x _ _ u _} haW hxW br hxb hb hw ↦ let ⟨hno, hu⟩ := (hstep_ci br x _ hxb).1 hb;
      ⟨hno, fun hbi ↦ ⟨fun hf ↦ x.2 (.inl ⟨_, hf, (hu hbi).1.symm⟩), (Subtype.ext (Subtype.ext
        (hu hbi).1) : mkF2 x hxW = ⟨⟨u, br.u_not_S hbi⟩, _⟩) ▸ hw⟩⟩
    have hadv : ∀ {a y b : (Fᶜ : Set V)} {ci u v : V} (haW : a.1 ∈ W)
        (br : FourCycleBridgeProp D S c₁ c₃ ci u v), (D.induce Fᶜ).Adj y b → y.1 = ci →
        ReachBr ci u v br a haW →
        (∀ hbi : fourCycleCaseB D c₁ c₃ ci, D₂.Adj ⟨u, br.u_not_S hbi⟩ ⟨v, br.v_not_S hbi⟩) →
        ∃ hbW : b.1 ∈ W, TransGen (D₂.induce F₂ᶜ).Adj (mkF2 a haW) (mkF2 b hbW) :=
      fun {_ y b _ u v} haW br hyb hy ih hadd ↦ by
        obtain ⟨hno_out, hv⟩ := (hstep_ci br y b hyb).2 hy
        have hbi : fourCycleCaseB D c₁ c₃ _ :=
          by_contra fun hnB ↦ (br.caseA_in_or_out hnB).elim ih.1 hno_out
        obtain ⟨hbv, hbW⟩ := hv hbi; obtain ⟨_, hw⟩ := ih.2 hbi
        refine ⟨hbW, TransGen.tail' hw (Digraph.induce_adj.mpr ?_)⟩
        simpa [mkF2, hbv] using hadd hbi
    have hpath : ∀ {a b : (Fᶜ : Set V)} (haW : a.1 ∈ W), TransGen (D.induce Fᶜ).Adj a b →
        (∃ hbW : b.1 ∈ W, TransGen (D₂.induce F₂ᶜ).Adj (mkF2 a haW) (mkF2 b hbW)) ∨
        (b.1 = c₂ ∧ ReachBr c₂ u₂ v₂ br2 a haW) ∨ (b.1 = c₄ ∧ ReachBr c₄ u₄ v₄ br4 a haW) := by
      intro a b haW hab; induction hab with
      | @single b h =>
        rcases hmem_W_or b with hbW | rfl | rfl
        · exact .inl ⟨hbW, .single (Digraph.induce_adj.mpr
            ((hD₂ _ _).mpr (.inl (Digraph.induce_adj.mp h : D.Adj a.1 b.1))))⟩
        · exact .inr (.inl ⟨rfl, hstep_to_ci haW haW br2 h rfl .refl⟩)
        · exact .inr (.inr ⟨rfl, hstep_to_ci haW haW br4 h rfl .refl⟩)
      | @tail y b _ hyb ih =>
        rcases ih with ⟨hyW, ihy⟩ | ⟨hy2, ih2⟩ | ⟨hy4, ih4⟩
        · rcases hmem_W_or b with hbW | rfl | rfl
          · exact .inl ⟨hbW, ihy.tail (Digraph.induce_adj.mpr
              ((hD₂ _ _).mpr (.inl (Digraph.induce_adj.mp hyb : D.Adj y.1 b.1))))⟩
          · exact .inr (.inl ⟨rfl, hstep_to_ci haW hyW br2 hyb rfl ihy.to_reflTransGen⟩)
          · exact .inr (.inr ⟨rfl, hstep_to_ci haW hyW br4 hyb rfl ihy.to_reflTransGen⟩)
        · exact .inl (hadv haW br2 hyb hy2 ih2
            fun hb2 ↦ (hD₂ _ _).mpr (.inr (.inl ⟨hb2, rfl, rfl⟩)))
        · exact .inl (hadv haW br4 hyb hy4 ih4
            fun hb4 ↦ (hD₂ _ _).mpr (.inr (.inr ⟨hb4, rfl, rfl⟩)))
    have hclose : ∀ {z : (Fᶜ : Set V)}, z.1 ∈ W → TransGen (D.induce Fᶜ).Adj z z → False := by
      intro z hzW hzz; rcases hpath hzW hzz with ⟨_, hcyc⟩ | ⟨hc2, _⟩ | ⟨hc4, _⟩; exacts
        [hF₂ _ hcyc, hzW (hc2 ▸ (hS c₂).mpr (.inr (.inl rfl))),
         hzW (hc4 ▸ (hS c₄).mpr (.inr (.inr (.inr rfl))))]
    have hci : ∀ {ci u v : V} (br : FourCycleBridgeProp D S c₁ c₃ ci u v) {w : (Fᶜ : Set V)},
        w.1 = ci → TransGen (D.induce Fᶜ).Adj w w → False := fun br w hw hww ↦ by
      obtain ⟨y, hwy, hyw⟩ := TransGen.head'_iff.mp hww
      obtain ⟨p, -, hpw⟩ := TransGen.tail'_iff.mp hww
      exact hclose ((hstep_ci br w y hwy).2 hw |>.2 (by_contra fun hnB ↦
        (br.caseA_in_or_out hnB).elim ((hstep_ci br p w hpw).1 hw).1
          ((hstep_ci br w y hwy).2 hw).1)).2 (TransGen.tail' hyw hwy)
    intro w hww; rcases hmem_W_or w with hwW | hw2 | hw4
    exacts [hclose hwW hww, hci br2 hw2 hww, hci br4 hw4 hww]
  refine (Digraph.feedbackVertexNumber_le_of_isFeedbackVertexSet hF).trans
    ((Set.ncard_union_le _ _).trans ?_)
  rw [Set.ncard_image_of_injective _ Subtype.val_injective, hF₂_card]
  exact Nat.add_le_add_left ((Set.ncard_insert_le _ _).trans (by simp)) _

private lemma four_cycle_directed_contra {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {S : Finset V} {c₁ c₂ c₃ c₄ u₂ v₂ u₄ v₄ : V} (h13_ne : c₁ ≠ c₃)
    (h12 : D.toSimpleGraphInclusive.Adj c₁ c₂) (h23 : D.toSimpleGraphInclusive.Adj c₂ c₃)
    (h34 : D.toSimpleGraphInclusive.Adj c₃ c₄) (h41 : D.toSimpleGraphInclusive.Adj c₄ c₁)
    (hn13 : ¬ D.toSimpleGraphInclusive.Adj c₁ c₃)
    (hS : ∀ z : V, z ∈ S ↔ z = c₁ ∨ z = c₂ ∨ z = c₃ ∨ z = c₄)
    (br2 : FourCycleBridgeProp D S c₁ c₃ c₂ u₂ v₂) (br4 : FourCycleBridgeProp D S c₁ c₃ c₄ u₄ v₄)
    (hb2 : fourCycleCaseB D c₁ c₃ c₂) (hb4 : fourCycleCaseB D c₁ c₃ c₄)
    (hc12 : D.Adj c₁ c₂) (hc23 : D.Adj c₂ c₃) (hc34 : D.Adj c₃ c₄) (hc41 : D.Adj c₄ c₁)
    [Fintype ((S : Set V)ᶜ : Set V)] (D₂ : Digraph ((S : Set V)ᶜ : Set V))
    (hD₂ : ∀ a b : ((S : Set V)ᶜ : Set V), D₂.Adj a b ↔ D.Adj a.1 b.1 ∨
      (fourCycleCaseB D c₁ c₃ c₂ ∧ a.1 = u₂ ∧ b.1 = v₂) ∨
      (fourCycleCaseB D c₁ c₃ c₄ ∧ a.1 = u₄ ∧ b.1 = v₄))
    (hD₂_deg : ∀ w, D₂.totalDegree w ≤ 4)
    (hD₂_out_c : ∀ w c, (c = c₁ ∨ c = c₃) → D.Adj w.1 c → D₂.totalDegree w ≤ 3)
    (hD₂_in_c : ∀ w c, (c = c₁ ∨ c = c₃) → D.Adj c w.1 → D₂.totalDegree w ≤ 3)
    (hD₂_sum : ∑ w, (4 - D₂.totalDegree w) = 4) (hh₂ : hCount D₂ = 1) : False := by classical
  have hbridge_step : ∀ {ci u v cp cn : V} (br : FourCycleBridgeProp D S c₁ c₃ ci u v),
      fourCycleCaseB D c₁ c₃ ci → (cp = c₁ ∧ cn = c₃ ∨ cp = c₃ ∧ cn = c₁) →
      D.Adj cp ci → D.Adj ci cn → D.toSimpleGraphInclusive.Adj cp ci →
      D.toSimpleGraphInclusive.Adj ci cn → D.Adj v cp ∧ D.Adj cn u := by
    intro ci u v cp cn br hb hcpn hpi hin hpi_g hin_g
    have hnotS : ∀ z : V, z ∉ S → z ≠ cp ∧ z ≠ cn := fun z hz ↦
      ⟨fun h ↦ hz ((hS _).mpr (by rcases hcpn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)),
       fun h ↦ hz ((hS _).mpr (by rcases hcpn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto))⟩
    obtain ⟨huc_ne, hun_ne⟩ := hnotS u (br.u_not_S hb)
    obtain ⟨hvc_ne, hvn_ne⟩ := hnotS v (br.v_not_S hb)
    have hpn_ne := hcpn.elim (fun h ↦ h.1 ▸ h.2 ▸ h13_ne) (fun h ↦ h.1 ▸ h.2 ▸ h13_ne.symm)
    have hnc_pn : ¬ D.toSimpleGraphInclusive.Adj cp cn :=
      hcpn.elim (fun h ↦ h.1 ▸ h.2 ▸ hn13) (fun h g ↦ hn13 (h.1 ▸ h.2 ▸ g.symm))
    have huc := br.u_adj hb; have hvc := br.v_adj hb
    have hnc_pu : ¬ D.toSimpleGraphInclusive.Adj cp u := fun h ↦ h.2.elim
      (fun h1 ↦ claimH_no_transitive_triangle hmin ⟨cp, u, ci, h1, huc, hpi⟩)
      (fun h1 ↦ claimH_no_transitive_triangle hmin ⟨u, cp, ci, h1, hpi, huc⟩)
    let m := claimM_nbr_matching_equiv hmin ci
    let pcp : D.toSimpleGraphInclusive.neighborSet ci := ⟨cp, hpi_g.symm⟩
    have hz_cp := (claimM_nbr_matching_equiv_adj_iff hmin ci pcp (m pcp)).mpr rfl
    have hnbr_eq : D.toSimpleGraphInclusive.neighborSet ci = ({cp, v, cn, u} : Set V) :=
      (Set.eq_of_subset_of_ncard_le (by
          rintro x (rfl | rfl | rfl | rfl)
          exacts [hpi_g.symm, ug_adj_of_adj hmin.isLoopless hvc, hin_g,
            ug_adj_of_adj' hmin.isLoopless huc])
        (by rw [claimM_neighborSet_ncard hmin ci,
          Set.ncard_insert_of_notMem (by simp [hvc_ne.symm, hpn_ne, huc_ne.symm]),
          Set.ncard_insert_of_notMem (by simp [hvn_ne, (br.u_ne_v hb).symm]),
          Set.ncard_pair hun_ne.symm]) (Set.toFinite _)).symm
    have hpv_g : D.toSimpleGraphInclusive.Adj cp v := by rcases (hnbr_eq ▸ (m pcp).2 :
        (m pcp).1 ∈ ({cp, v, cn, u} : Set V)) with h | h | h | h; exacts
      [(claimM_nbr_matching_equiv_ne hmin ci pcp (Subtype.ext h)).elim,
        h ▸ hz_cp, (hnc_pn (h ▸ hz_cp)).elim, (hnc_pu (h ▸ hz_cp)).elim]
    have hcnu_g := matching_pair_other hmin hin_g (ug_adj_of_adj' hmin.isLoopless huc)
      hpi_g.symm (ug_adj_of_adj hmin.isLoopless hvc) hun_ne.symm hpn_ne.symm hvn_ne.symm
      huc_ne (br.u_ne_v hb) hvc_ne.symm hpv_g
    exact ⟨hpv_g.2.elim (fun h1 ↦ (claimH_no_transitive_triangle hmin
      ⟨cp, ci, v, hpi, hvc, h1⟩).elim) id, hcnu_g.2.elim id fun h1 ↦
      (claimH_no_transitive_triangle hmin ⟨u, ci, cn, huc, hin, h1⟩).elim⟩
  obtain ⟨hv2c1, hc3u2⟩ := hbridge_step br2 hb2 (.inl ⟨rfl, rfl⟩) hc12 hc23 h12 h23
  obtain ⟨hv4c3, hc1u4⟩ := hbridge_step br4 hb4 (.inr ⟨rfl, rfl⟩) hc34 hc41 h34 h41
  have hu2_le3 := hD₂_in_c ⟨u₂, br2.u_not_S hb2⟩ c₃ (.inr rfl) hc3u2
  have hv2_le3 := hD₂_out_c ⟨v₂, br2.v_not_S hb2⟩ c₁ (.inl rfl) hv2c1
  have hu4_le3 := hD₂_in_c ⟨u₄, br4.u_not_S hb4⟩ c₁ (.inl rfl) hc1u4
  have hv4_le3 := hD₂_out_c ⟨v₄, br4.v_not_S hb4⟩ c₃ (.inr rfl) hv4c3
  obtain ⟨R₀, hR₀⟩ := exists_inClassH_wcc_of_hCount_pos (by omega : 1 ≤ hCount D₂)
  have : Fintype R₀.carrier := Fintype.ofFinite _; let R := D₂.induce R₀.carrier
  have hnot4 : ∀ z : R₀.carrier, R.totalDegree z = 4 →
      z.1.1 ≠ u₂ ∧ z.1.1 ≠ v₂ ∧ z.1.1 ≠ u₄ ∧ z.1.1 ≠ v₄ := fun z hz ↦ by
    rw [wcc_totalDegree_eq R₀ z] at hz
    have hne : ∀ {w : ((S : Set V)ᶜ : Set V)}, D₂.totalDegree w ≤ 3 → z.1.1 ≠ w.1 :=
      fun _ h ↦ by have : z.1 = _ := Subtype.ext h; rw [this] at hz; omega
    exact ⟨hne hu2_le3, hne hv2_le3, hne hu4_le3, hne hv4_le3⟩
  have hR_deg4 : ∀ {x y : R₀.carrier}, R.Adj x y →
      R.totalDegree x = 4 ∨ R.totalDegree y = 4 → D.Adj x.1.1 y.1.1 := fun hxy hd4 ↦
    ((hD₂ _ _).mp (Digraph.induce_adj.mp hxy)).elim id fun h ↦ by
      rcases h with ⟨_, hx, hy⟩ | ⟨_, hx, hy⟩ <;> rcases hd4 with h | h
      exacts [((hnot4 _ h).1 hx).elim, ((hnot4 _ h).2.1 hy).elim,
        ((hnot4 _ h).2.2.1 hx).elim, ((hnot4 _ h).2.2.2 hy).elim]
  have hR_sum_le : ∑ r : R₀.carrier, (4 - R.totalDegree r) ≤ 4 :=
    (wcc_sum_four_sub_totalDegree R₀).trans_le
      ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq hD₂_sum)
  have hR_max : R.maxTotalDegree ≤ 4 := (Digraph.maxTotalDegree_induce_le D₂ R₀.carrier).trans
    (Digraph.maxTotalDegree_le_iff.mpr hD₂_deg)
  have hR_iso : Nonempty (R.Iso H2) ∨ Nonempty (R.Iso H3) := by
    by_contra hno; push Not at hno
    have h6 := Hlemma_c_sum hR₀ hR_max hno.1 hno.2; dsimp only [R] at hR_sum_le; omega
  rcases hR_iso with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
  · let a := φ.symm 2; let b := φ.symm 0
    have ha4 : R.totalDegree a = 4 := by rw [← φ.totalDegree_eq a]; simp [a, H2_totalDegree]
    have hb4' : R.totalDegree b = 4 := by rw [← φ.totalDegree_eq b]; simp [b, H2_totalDegree]
    exact claimH_no_transitive_triangle hmin ⟨a.1.1, b.1.1, (φ.symm 3).1.1,
      hR_deg4 (φ.symm.map_rel_iff.mpr (by simp [H2_adj])) (.inl ha4),
      hR_deg4 (φ.symm.map_rel_iff.mpr (by simp [H2_adj])) (.inl hb4'),
      hR_deg4 (φ.symm.map_rel_iff.mpr (by simp [H2_adj])) (.inl ha4)⟩
  · let v := fun i : Fin 5 ↦ φ.symm i
    have hadj3 : ∀ i j : Fin 5, H3.Adj i j → R.Adj (v i) (v j) :=
      fun _ _ h ↦ φ.symm.map_rel_iff.mpr h
    have hv2 : R.totalDegree (v 2) = 4 := by rw [← φ.totalDegree_eq (v 2)]; simp [v, H3_totalDegree]
    have h12_D := hR_deg4 (hadj3 1 2 (by simp [H3_adj])) (.inr hv2)
    have h23_D := hR_deg4 (hadj3 2 3 (by simp [H3_adj])) (.inl hv2)
    have h42_D := hR_deg4 (hadj3 4 2 (by simp [H3_adj])) (.inr hv2)
    have h20_D := hR_deg4 (hadj3 2 0 (by simp [H3_adj])) (.inl hv2)
    have hbr : ∀ i j : Fin 5, R.Adj (v i) (v j) → ¬ D.Adj (v i).1.1 (v j).1.1 →
        ((v i).1.1 = u₂ ∧ (v j).1.1 = v₂) ∨ ((v i).1.1 = u₄ ∧ (v j).1.1 = v₄) :=
      fun _ _ hr hnD ↦ ((hD₂ _ _).mp (Digraph.induce_adj.mp hr)).elim
        (fun h ↦ (hnD h).elim) (fun h ↦ h.imp (fun p ↦ p.2) (fun p ↦ p.2))
    have h13_br := hbr 1 3 (hadj3 1 3 (by simp [H3_adj]))
      (fun hD ↦ claimH_no_transitive_triangle hmin ⟨_, _, _, h12_D, h23_D, hD⟩)
    have h40_br := hbr 4 0 (hadj3 4 0 (by simp [H3_adj]))
      (fun hD ↦ claimH_no_transitive_triangle hmin ⟨_, _, _, h42_D, h20_D, hD⟩)
    have h14_ne : (v 1).1.1 ≠ (v 4).1.1 := fun h ↦ (by decide : (1 : Fin 5) ≠ 4)
      (by simpa [v] using congrArg φ (Subtype.ext (Subtype.ext h) : v 1 = v 4))
    have hsplit : ((v 1).1.1 = u₂ ∧ (v 0).1.1 = v₄) ∨ ((v 1).1.1 = u₄ ∧ (v 0).1.1 = v₂) := by
      rcases h13_br with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases h40_br with ⟨h4, h0⟩ | ⟨h4, h0⟩; exacts
        [(h14_ne (h1.trans h4.symm)).elim, .inl ⟨h1, h0⟩, .inr ⟨h1, h0⟩,
         (h14_ne (h1.trans h4.symm)).elim]
    have h01_D : D.Adj (v 0).1.1 (v 1).1.1 := by
      rcases (hD₂ _ _).mp (Digraph.induce_adj.mp (hadj3 0 1 (by simp [H3_adj]))) with
        hD | ⟨_, h0, h1⟩ | ⟨_, h0, h1⟩
      · exact hD
      · exact (hsplit.elim (fun h ↦ br2.u_ne_v hb2 (h.1.symm.trans h1))
          (fun h ↦ br2.u_ne_v hb2 (h0.symm.trans h.2))).elim
      · exact (hsplit.elim (fun h ↦ br4.u_ne_v hb4 (h0.symm.trans h.2))
          (fun h ↦ br4.u_ne_v hb4 (h.1.symm.trans h1))).elim
    rcases hsplit with ⟨h1, h0⟩ | ⟨h1, h0⟩
    · exact claimH_no_transitive_triangle hmin ⟨_, c₃, _, h0 ▸ hv4c3, h1 ▸ hc3u2, h01_D⟩
    · exact claimH_no_transitive_triangle hmin ⟨_, c₁, _, h0 ▸ hv2c1, h1 ▸ hc1u4, h01_D⟩

/-- **Claim N**: the underlying undirected graph `UG(D)` of a minimal counterexample `D` contains
no `4`-cycle. -/
theorem claimN_no_undirected_four_cycle {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) :
    ¬ ∃ c₁ c₂ c₃ c₄ : V, c₁ ≠ c₃ ∧ c₂ ≠ c₄ ∧
      D.toSimpleGraphInclusive.Adj c₁ c₂ ∧ D.toSimpleGraphInclusive.Adj c₂ c₃ ∧
      D.toSimpleGraphInclusive.Adj c₃ c₄ ∧ D.toSimpleGraphInclusive.Adj c₄ c₁ := by classical
  rintro ⟨c₁, c₂, c₃, c₄, h13_ne, h24_ne, h12, h23, h34, h41⟩
  have hreg := claimF_two_regular hmin
  obtain ⟨h12_ne, h23_ne, h34_ne, h41_ne, hn13, hn24⟩ :=
    four_cycle_distinct_nonadj hmin h13_ne h24_ne h12 h23 h34 h41
  let S : Finset V := {c₁, c₂, c₃, c₄}
  have hS : ∀ z : V, z ∈ S ↔ z = c₁ ∨ z = c₂ ∨ z = c₃ ∨ z = c₄ := fun z ↦ by simp [S]
  have hS_rev : ∀ z : V, z ∈ S ↔ z = c₁ ∨ z = c₄ ∨ z = c₃ ∨ z = c₂ := fun z ↦ by rw [hS]; tauto
  obtain ⟨hS_card, hS_arc⟩ := four_cycle_induce_arcCount hmin h12_ne h13_ne h41_ne.symm
    h23_ne h24_ne h34_ne h12 h23 h34 h41 hn13 hn24
  change S.card = 4 at hS_card; change (D.induce (S : Set V)).arcCount = 4 at hS_arc
  obtain ⟨u₂, v₂, br2⟩ := exists_four_cycle_bridge hmin S hS h13_ne h12 h23 hn13 hn24
  obtain ⟨u₄, v₄, br4⟩ := exists_four_cycle_bridge hmin S hS_rev h13_ne h41.symm h34.symm
    hn13 (fun h ↦ hn24 h.symm)
  let W := ((S : Set V)ᶜ : Set V)
  let D₂ : Digraph W := ⟨fun a b ↦ D.Adj a.1 b.1 ∨ (fourCycleCaseB D c₁ c₃ c₂ ∧ a.1 = u₂ ∧
    b.1 = v₂) ∨ (fourCycleCaseB D c₁ c₃ c₄ ∧ a.1 = u₄ ∧ b.1 = v₄)⟩
  have hD₂_adj : ∀ a b : W, D₂.Adj a b ↔ D.Adj a.1 b.1 ∨ (fourCycleCaseB D c₁ c₃ c₂ ∧
    a.1 = u₂ ∧ b.1 = v₂) ∨ (fourCycleCaseB D c₁ c₃ c₄ ∧ a.1 = u₄ ∧ b.1 = v₄) := fun _ _ ↦ .rfl
  have hdisj_uv := four_cycle_bridges_disjoint_pair hmin h24_ne h12 h41 hn13 br2 br4
  have hD₂_or : D₂.IsOriented := fun a b hab hba ↦ by
    rcases (hD₂_adj a b).mp hab with h1 | ⟨hb2, ha2, hb2'⟩ | ⟨hb4, ha4, hb4'⟩ <;>
      rcases (hD₂_adj b a).mp hba with h2 | ⟨hb2_, hb2e, ha2e⟩ | ⟨hb4_, hb4e, ha4e⟩; exacts
      [hmin.isOriented.not_adj_symm h1 h2,
       br2.not_ug_uv hb2_ (ug_adj_of_adj' hmin.isLoopless (hb2e ▸ ha2e ▸ h1)),
       br4.not_ug_uv hb4_ (ug_adj_of_adj' hmin.isLoopless (hb4e ▸ ha4e ▸ h1)),
       br2.not_ug_uv hb2 (ug_adj_of_adj' hmin.isLoopless (ha2 ▸ hb2' ▸ h2)),
       br2.u_ne_v hb2 (ha2.symm.trans ha2e),
       hdisj_uv hb2 hb4_ (.inr ⟨ha2.symm.trans ha4e, hb2'.symm.trans hb4e⟩),
       br4.not_ug_uv hb4 (ug_adj_of_adj' hmin.isLoopless (ha4 ▸ hb4' ▸ h2)),
       hdisj_uv hb2_ hb4 (.inr ⟨hb2e.symm.trans hb4', ha2e.symm.trans ha4⟩),
       br4.u_ne_v hb4 (ha4.symm.trans ha4e)]
  have hD₂_deg_bounds :=
    d2_degree_bounds h12_ne h41_ne.symm h23_ne h24_ne h34_ne hS br2 br4 D₂ hD₂_adj
  have hD₂_deg_w : ∀ w : W, D₂.totalDegree w ≤ 4 := fun w ↦ by
    rw [Digraph.totalDegree_def]; linarith [(hD₂_deg_bounds w).1.1,
      (hD₂_deg_bounds w).2.1, hreg.outDegree_eq w.1, hreg.inDegree_eq w.1]
  have hD₂_max : D₂.maxTotalDegree ≤ 4 := Digraph.maxTotalDegree_le_iff.mpr hD₂_deg_w
  let q₂ : ℕ := if fourCycleCaseB D c₁ c₃ c₂ then 1 else 0
  let q₄ : ℕ := if fourCycleCaseB D c₁ c₃ c₄ then 1 else 0; let q : ℕ := q₂ + q₄
  have hD₂_arc : D₂.arcCount + 12 = D.arcCount + q := by
    let A0 : Set (W × W) := (D.induce W).arcSet
    let P2 : Set (W × W) := {p | fourCycleCaseB D c₁ c₃ c₂ ∧ p.1.1 = u₂ ∧ p.2.1 = v₂}
    let P4 : Set (W × W) := {p | fourCycleCaseB D c₁ c₃ c₄ ∧ p.1.1 = u₄ ∧ p.2.1 = v₄}
    have hcov : D₂.arcSet = (A0 ∪ P2) ∪ P4 := by
      ext ⟨a, b⟩; simp only [Digraph.mem_arcSet_iff, A0, P2, P4, Set.mem_union,
        Set.mem_ofPred_eq, Digraph.induce_adj]; exact (hD₂_adj a b).trans or_assoc.symm
    have hdisj02 : Disjoint A0 P2 := Set.disjoint_left.mpr fun _ h0 ⟨hb2, ha, hb⟩ ↦
      br2.not_ug_uv hb2 (ug_adj_of_adj hmin.isLoopless (ha ▸ hb ▸ Digraph.induce_adj.mp h0))
    have hdisj04 : Disjoint A0 P4 := Set.disjoint_left.mpr fun _ h0 ⟨hb4, ha, hb⟩ ↦
      br4.not_ug_uv hb4 (ug_adj_of_adj hmin.isLoopless (ha ▸ hb ▸ Digraph.induce_adj.mp h0))
    have hdisj24 : Disjoint P2 P4 := Set.disjoint_left.mpr fun _ ⟨hb2, ha2, hb2'⟩ ⟨hb4, ha4, hb4'⟩ ↦
      hdisj_uv hb2 hb4 (.inl ⟨ha2.symm.trans ha4, hb2'.symm.trans hb4'⟩)
    have hP_card : ∀ (P : Prop) (u v : V), (P → u ∈ W) → (P → v ∈ W) →
        {p : W × W | P ∧ p.1.1 = u ∧ p.2.1 = v}.ncard = if P then 1 else 0 := fun P u v hu hv ↦ by
      split_ifs with hP
      · rw [show {p : W × W | P ∧ p.1.1 = u ∧ p.2.1 = v} = {(⟨u, hu hP⟩, ⟨v, hv hP⟩)} from by
          ext ⟨a, b⟩; simp [hP, Prod.ext_iff, Subtype.ext_iff], Set.ncard_singleton]
      · simp [hP]
    have hD₂_eq : D₂.arcCount = (D.induce (S : Set V)ᶜ).arcCount + q := by
      rw [Digraph.arcCount_def, hcov, Set.ncard_union_eq (Set.disjoint_union_left.mpr
        ⟨hdisj04, hdisj24⟩) (Set.toFinite _) (Set.toFinite _), Set.ncard_union_eq hdisj02
        (Set.toFinite _) (Set.toFinite _), ← Digraph.arcCount_def,
        hP_card _ _ _ br2.u_not_S br2.v_not_S, hP_card _ _ _ br4.u_not_S br4.v_not_S, Nat.add_assoc]
    have harc_compl := two_regular_arcCount_compl hreg S; rw [hS_card] at harc_compl
    have hbd := two_regular_two_mul_arcCount_induce_add_boundary hreg S
    rw [hS_card, hS_arc] at hbd; omega
  have hcard_split : Fintype.card W + 4 = Fintype.card V := card_compl_add_eq S hS_card
  have hD₂_sum : ∑ w : W, (4 - D₂.totalDegree w) = 8 - 2 * q := by
    have hD_arc_2 : 2 * D.arcCount = 4 * Fintype.card V := by
      rw [← D.sum_totalDegree_eq_two_mul_arcCount]
      simp [Digraph.totalDegree_def, hreg.outDegree_eq, hreg.inDegree_eq, mul_comm]
    have hD₂_arc_2 : (∑ w : W, (4 - D₂.totalDegree w)) + 2 * D₂.arcCount = 4 * Fintype.card W := by
      rw [← D₂.sum_totalDegree_eq_two_mul_arcCount, ← Finset.sum_add_distrib]
      simp [fun w ↦ Nat.sub_add_cancel (hD₂_deg_w w), mul_comm]
    omega
  have hh_le : 4 * hCount D₂ ≤ ∑ w : W, (4 - D₂.totalDegree w) := by
    have : Fintype D₂.WCC := Fintype.ofFinite _
    let HW : Finset D₂.WCC := Finset.univ.filter fun R : D₂.WCC ↦ InClassH (D₂.induce R.carrier)
    calc 4 * hCount D₂ = ∑ _R ∈ HW, 4 := by
          rw [hCount_eq_card_filter]; change 4 * HW.card = _; simp [mul_comm]
      _ ≤ ∑ R ∈ HW, ∑ w ∈ R.finset, (4 - D₂.totalDegree w) := Finset.sum_le_sum fun R hR ↦
          (InClassH.four_le_sum_four_sub_totalDegree (Finset.mem_filter.mp hR).2
            ((Digraph.maxTotalDegree_induce_le D₂ R.carrier).trans hD₂_max)).trans_eq
            (wcc_sum_four_sub_totalDegree R)
      _ = ∑ w ∈ HW.biUnion Digraph.WCC.finset, (4 - D₂.totalDegree w) :=
        (Finset.sum_biUnion fun _ _ _ _ hne ↦ Digraph.WCC.disjoint_finset_of_ne hne).symm
      _ ≤ ∑ w : W, (4 - D₂.totalDegree w) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hfvs_le := four_cycle_fvs_le hS br2 br4 D₂ hD₂_adj
  have hbound := hmin.bound_of_lt (by omega : Fintype.card W < Fintype.card V) hD₂_or hD₂_max
  have hlt := hmin.lt_seven_mul_fvs; have hhD := claimA_hCount_eq_zero hmin
  have hq24_le : q₂ ≤ 1 ∧ q₄ ≤ 1 := by dsimp only [q₂, q₄]; constructor <;> split_ifs <;> omega
  have hq_eq : q = 2 := (by omega); have hh₂ : hCount D₂ = 1 := by omega
  have hb2 : fourCycleCaseB D c₁ c₃ c₂ :=
    by_contra fun h ↦ absurd (show q₂ = 0 by simp [q₂, h]) (by omega)
  have hb4 : fourCycleCaseB D c₁ c₃ c₄ :=
    by_contra fun h ↦ absurd (show q₄ = 0 by simp [q₄, h]) (by omega)
  have hD₂_out_c : ∀ w : W, ∀ c : V, (c = c₁ ∨ c = c₃) → D.Adj w.1 c → D₂.totalDegree w ≤ 3 :=
    fun w c hc hwc ↦ by rw [Digraph.totalDegree_def]; linarith [(hD₂_deg_bounds w).1.2 c hc hwc,
      (hD₂_deg_bounds w).2.1, hreg.outDegree_eq w.1, hreg.inDegree_eq w.1]
  have hD₂_in_c : ∀ w : W, ∀ c : V, (c = c₁ ∨ c = c₃) → D.Adj c w.1 → D₂.totalDegree w ≤ 3 :=
    fun w c hc hcw ↦ by rw [Digraph.totalDegree_def]; linarith [(hD₂_deg_bounds w).1.1,
      (hD₂_deg_bounds w).2.2 c hc hcw, hreg.outDegree_eq w.1, hreg.inDegree_eq w.1]
  rcases id hb2 with ⟨hc12, hc23⟩ | ⟨hc32, hc21⟩ <;>
    rcases id hb4 with ⟨hc14, hc43⟩ | ⟨hc34, hc41⟩
  · exact claimJ_no_subgraph_Q hmin ⟨c₁, c₃, c₂, c₄, h24_ne, hc12, hc23, hc14, hc43⟩
  · exact four_cycle_directed_contra hmin h13_ne h12 h23 h34 h41 hn13 hS br2 br4 hb2 hb4
      hc12 hc23 hc34 hc41 D₂ hD₂_adj hD₂_deg_w hD₂_out_c hD₂_in_c (by rw [hD₂_sum, hq_eq]) hh₂
  · exact four_cycle_directed_contra hmin h13_ne h41.symm h34.symm h23.symm h12.symm hn13
      hS_rev br4 br2 hb4 hb2 hc14 hc43 hc32 hc21 D₂ (fun a b ↦ by
        rw [hD₂_adj a b, or_comm (a := fourCycleCaseB D c₁ c₃ c₂ ∧ a.1 = u₂ ∧ _)])
      hD₂_deg_w hD₂_out_c hD₂_in_c (by rw [hD₂_sum, hq_eq]) hh₂
  · exact claimJ_no_subgraph_Q hmin ⟨c₃, c₁, c₂, c₄, h24_ne, hc32, hc21, hc34, hc41⟩

end ClaimN

/-! ### Section 3: Claim O (Every `5`-Cycle in `UG(D)` Is Directed) -/

section ClaimO

private lemma isAcyclic_of_path_adj {n : ℕ} {E : Digraph (Fin n)} (hor : E.IsOriented)
    (hstep : ∀ i j : Fin n, E.Adj i j → i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) : E.IsAcyclic := by
  have hmono : ∀ (s : Int) (hs : s = 1 ∨ s = -1) {x y z : Fin n}, E.Adj x y →
      (y.1 : ℤ) - x.1 = s → ReflTransGen E.Adj y z → s * (y.1 : ℤ) ≤ s * (z.1 : ℤ) := by
    intro s hs x y z hxy h1 hyz; induction hyz with
    | refl => exact le_rfl
    | @tail w z _ hwz ih =>
      rcases hstep w z hwz with h2 | h2 <;> by_cases hyw : y.1 = w.1 <;>
        rcases hs with rfl | rfl <;> try omega
      all_goals exact (hor.not_adj_symm hxy
        ((Fin.ext hyw.symm : w = y) ▸ (Fin.ext (by omega) : z = x) ▸ hwz)).elim
  intro v hvv; obtain ⟨y, hvy, hyw⟩ := TransGen.head'_iff.mp hvv
  rcases hstep v y hvy with h1 | h1
  · have := hmono 1 (.inl rfl) hvy (by omega) hyw; omega
  · have := hmono (-1) (.inr rfl) hvy (by omega) hyw; omega

private lemma fin5_cycle_chordless {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) (c : Fin 5 → V) (hinj : Injective c)
    (hc : ∀ i : Fin 5, D.toSimpleGraphInclusive.Adj (c i) (c (i + 1))) :
    ∀ i j : Fin 5, D.toSimpleGraphInclusive.Adj (c i) (c j) → j = i + 1 ∨ j = i - 1 := by
  have hdec : ∀ i j : Fin 5, i ≠ j → j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i + 3 := by decide
  have hadd : ∀ i : Fin 5, i + 4 + 1 = i ∧ i + 1 + 1 = i + 2 ∧ i + 2 + 1 = i + 3 ∧
      i + 3 + 1 = i + 4 ∧ i ≠ i + 3 ∧ i + 2 ≠ i + 4 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 3 := by decide
  intro i j hij
  rcases hdec i j (fun h ↦ D.toSimpleGraphInclusive.loopless.irrefl (c i) (h ▸ hij)) with
    rfl | rfl | rfl | rfl
  exacts [.inl rfl, .inr rfl,
    (claimN_no_undirected_four_cycle hmin ⟨c i, c (i + 2), c (i + 3), c (i + 4),
      hinj.ne (hadd i).2.2.2.2.1, hinj.ne (hadd i).2.2.2.2.2.1, hij, (hadd i).2.2.1 ▸ hc (i + 2),
      (hadd i).2.2.2.1 ▸ hc (i + 3), by simpa [(hadd i).1] using hc (i + 4)⟩).elim,
    (claimN_no_undirected_four_cycle hmin ⟨c i, c (i + 1), c (i + 2), c (i + 3),
      hinj.ne (hadd i).2.2.2.2.2.2.1, hinj.ne (hadd i).2.2.2.2.2.2.2, hc i,
      (hadd i).2.1 ▸ hc (i + 1), (hadd i).2.2.1 ▸ hc (i + 2), hij.symm⟩).elim]

private lemma fin5_non_directed_isAcyclic {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) (c : Fin 5 → V) (hinj : Injective c)
    (hc : ∀ i : Fin 5, D.toSimpleGraphInclusive.Adj (c i) (c (i + 1)))
    (hchord : ∀ i j : Fin 5, D.toSimpleGraphInclusive.Adj (c i) (c j) → j = i + 1 ∨ j = i - 1)
    (hnfwd : ¬ ∀ i : Fin 5, D.Adj (c i) (c (i + 1)))
    (hnbwd : ¬ ∀ i : Fin 5, D.Adj (c (i + 1)) (c i)) :
    (D.induce (Set.range c)).IsAcyclic := by classical
  push Not at hnfwd hnbwd; obtain ⟨i₀, hi₀⟩ := hnfwd; obtain ⟨i₁, hi₁⟩ := hnbwd
  have hP1 : D.Adj (c i₁) (c (i₁ + 1)) := (hc i₁).2.resolve_right hi₁
  have hk : ∃ k : Fin 5, D.Adj (c k) (c (k + 1)) ∧ ¬ D.Adj (c (k + 1)) (c (k + 2)) := by
    by_contra hno; push Not at hno
    have hall : ∀ m : ℕ, D.Adj (c (i₁ + ⟨m % 5, Nat.mod_lt _ (by decide)⟩))
        (c (i₁ + ⟨m % 5, Nat.mod_lt _ (by decide)⟩ + 1)) := fun m ↦ by
      induction m with
      | zero => simpa using hP1
      | succ m ih =>
        have heq : (⟨(m + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
            ⟨m % 5, Nat.mod_lt _ (by decide)⟩ + 1 :=
          Fin.ext (by simp [Fin.val_add, Nat.mod_add_mod])
        simpa [heq, add_assoc] using hno _ ih
    have hfin : (⟨(i₀ - i₁).1 % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i₀ - i₁ :=
      Fin.ext (Nat.mod_eq_of_lt (i₀ - i₁).2)
    have hd := hall (i₀ - i₁).1; rw [hfin, add_sub_cancel] at hd; exact hi₀ hd
  obtain ⟨k, hk_fwd, hk_nfwd⟩ := hk; let s : Fin 5 := k + 1
  have hs_sink : ∀ z : Set.range c, ¬ (D.induce (Set.range c)).Adj ⟨c s, ⟨s, rfl⟩⟩ z := by
    rintro ⟨_, ⟨j, rfl⟩⟩ hsz
    rcases hchord s j (ug_adj_of_adj hmin.isLoopless (Digraph.induce_adj.mp hsz)) with h1 | h1
    · rw [h1] at hsz; exact hk_nfwd (by simpa [s, add_assoc] using Digraph.induce_adj.mp hsz)
    · have hj : j = k := by simp [s, h1]
      rw [hj] at hsz; exact hmin.isOriented.not_adj_symm hk_fwd (Digraph.induce_adj.mp hsz)
  let f4 : Fin 4 → Fin 5 := Fin.castLE (by decide); let p : Fin 4 → V := fun a ↦ c (s + 1 + f4 a)
  have hp_inj : Injective p := fun a b hab ↦
    Fin.ext (show (f4 a).1 = (f4 b).1 from congrArg Fin.val (add_left_cancel (hinj hab)))
  let E : Digraph (Fin 4) := ⟨fun a b ↦ D.Adj (p a) (p b)⟩
  have hE_acyc : E.IsAcyclic := isAcyclic_of_path_adj
    (fun _ _ hab hba ↦ hmin.isOriented.not_adj_symm hab hba) fun a b hab ↦ by
    rcases hchord _ _ (ug_adj_of_adj hmin.isLoopless hab) with h1 | h1
    · exact .inl ((by decide : ∀ x y : Fin 4, f4 y = f4 x + 1 ↔ x.1 + 1 = y.1) a b |>.mp
        (add_left_cancel (a := s + 1) (by simpa [add_assoc] using h1)))
    · exact .inr ((by decide : ∀ x y : Fin 4, f4 y = f4 x - 1 ↔ y.1 + 1 = x.1) a b |>.mp
        (add_left_cancel (h1.trans (add_sub_assoc (s + 1) (f4 a) 1))))
  have hf4_ex : ∀ j : Fin 5, j ≠ s → ∃ a : Fin 4, p a = c j := fun j hjs ↦ by
    obtain ⟨a, ha⟩ := (by decide : ∀ x y : Fin 5, x ≠ y → ∃ a : Fin 4, f4 a = x - (y + 1)) j s hjs
    exact ⟨a, by simp [p, ha]⟩
  have hstep_ne : ∀ {x y : Set.range c}, (D.induce (Set.range c)).Adj x y → x.1 ≠ c s :=
    fun {x _} hxy hx ↦ hs_sink _ (by convert hxy; exact Subtype.ext hx.symm)
  have hwalk : ∀ {a b : Set.range c}, TransGen (D.induce (Set.range c)).Adj a b → b.1 ≠ c s →
      ∀ ia : Fin 4, p ia = a.1 → ∃ ib : Fin 4, p ib = b.1 ∧ TransGen E.Adj ia ib := by
    intro a b hab; induction hab with
    | @single b h =>
      intro hb ia hia; obtain ⟨j, hj⟩ := b.2
      obtain ⟨ib, hib⟩ := hf4_ex j fun hjs ↦ hb (hj.symm.trans (congrArg c hjs))
      exact ⟨ib, hib.trans hj, .single (by simpa [E, hia, hib, hj] using Digraph.induce_adj.mp h)⟩
    | @tail y b _ hyb ih =>
      intro hb ia hia; obtain ⟨iy, hiy, hpath⟩ := ih (hstep_ne hyb) ia hia; obtain ⟨j, hj⟩ := b.2
      obtain ⟨ib, hib⟩ := hf4_ex j fun hjs ↦ hb (hj.symm.trans (congrArg c hjs))
      exact ⟨ib, hib.trans hj,
        hpath.tail (by simpa [E, hiy, hib, hj] using Digraph.induce_adj.mp hyb)⟩
  intro v hvv; obtain ⟨j, hj⟩ := v.2; obtain ⟨w, hvw, _⟩ := TransGen.head'_iff.mp hvv
  have hv_ne := hstep_ne hvw
  obtain ⟨iv, hiv⟩ := hf4_ex j fun hjs ↦ hv_ne (hj.symm.trans (congrArg c hjs))
  obtain ⟨iv', hiv', hcyc⟩ := hwalk hvv hv_ne iv (hiv.trans hj)
  exact hE_acyc iv ((hp_inj (hiv'.trans (hiv.trans hj).symm)) ▸ hcyc)

/-- **Claim O**: every `5`-cycle in `UG(D)` is a directed `5`-cycle in `D`. -/
theorem claimO_five_cycle_directed {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {c₁ c₂ c₃ c₄ c₅ : V}
    (hnodup : [c₁, c₂, c₃, c₄, c₅].Nodup)
    (h12 : D.toSimpleGraphInclusive.Adj c₁ c₂) (h23 : D.toSimpleGraphInclusive.Adj c₂ c₃)
    (h34 : D.toSimpleGraphInclusive.Adj c₃ c₄) (h45 : D.toSimpleGraphInclusive.Adj c₄ c₅)
    (h51 : D.toSimpleGraphInclusive.Adj c₅ c₁) :
    (D.Adj c₁ c₂ ∧ D.Adj c₂ c₃ ∧ D.Adj c₃ c₄ ∧ D.Adj c₄ c₅ ∧ D.Adj c₅ c₁) ∨
    (D.Adj c₁ c₅ ∧ D.Adj c₅ c₄ ∧ D.Adj c₄ c₃ ∧ D.Adj c₃ c₂ ∧ D.Adj c₂ c₁) := by classical
  have hreg := claimF_two_regular hmin; let c : Fin 5 → V := ![c₁, c₂, c₃, c₄, c₅]
  have hc_inj : Injective c := fun i j hij ↦ by_contra fun hne ↦ by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      List.nodup_nil, and_true] at hnodup; fin_cases i <;> fin_cases j <;> simp_all [c]
  have hc_adj : ∀ i : Fin 5, D.toSimpleGraphInclusive.Adj (c i) (c (i + 1)) := fun i ↦ by
    fin_cases i <;> simp [c, h12, h23, h34, h45, h51]
  by_contra hno
  have hnfwd : ¬ ∀ i : Fin 5, D.Adj (c i) (c (i + 1)) :=
    fun h ↦ hno (.inl ⟨h 0, h 1, h 2, h 3, h 4⟩)
  have hnbwd : ¬ ∀ i : Fin 5, D.Adj (c (i + 1)) (c i) :=
    fun h ↦ hno (.inr ⟨h 4, h 3, h 2, h 1, h 0⟩)
  have hchord := fin5_cycle_chordless hmin c hc_inj hc_adj
  have hY_acyc := fin5_non_directed_isAcyclic hmin c hc_inj hc_adj hchord hnfwd hnbwd
  have hx_ex : ∀ i : Fin 5, ∃ w : V,
      D.toSimpleGraphInclusive.Adj (c i) w ∧ D.toSimpleGraphInclusive.Adj (c (i + 1)) w :=
    fun i ↦ let ⟨w, hw, _⟩ := claimM_unique_three_cycle_undirected hmin (hc_adj i); ⟨w, hw⟩
  choose x hx_c1 hx_c2 using hx_ex
  have hx_not_Y : ∀ i : Fin 5, x i ∉ Set.range c := fun i ⟨k, hk⟩ ↦
    (by decide : ∀ a b : Fin 5, (b = a + 1 ∨ b = a - 1) → ¬ (b = a + 1 + 1 ∨ b = a + 1 - 1))
      i k (hchord i k (hk ▸ hx_c1 i)) (hchord (i + 1) k (hk ▸ hx_c2 i))
  have hsub5 : ∀ i j : Fin 5, i ≠ j → j = i + 1 ∨ j = i + 2 ∨ i = j + 1 ∨ i = j + 2 := by decide
  have h5 : ∀ a : Fin 5, a + 1 + 1 = a + 2 ∧ a ≠ a + 1 ∧ a ≠ a + 2 ∧
      a - 1 ≠ a + 1 ∧ a - 1 ≠ a := by decide
  have hx_inj : Injective x := fun i j hij ↦ by_contra fun hne ↦ by
    have h4 : ∀ a b : Fin 5, b = a + 1 ∨ b = a + 2 → x a = x b → False := fun a b h hab ↦
      claimN_no_undirected_four_cycle hmin ⟨c a, c (a + 1), c (a + 2), x a,
        hc_inj.ne (h5 a).2.2.1, fun h' ↦ hx_not_Y a ⟨a + 1, h'⟩, hc_adj a,
        (h5 a).1 ▸ hc_adj (a + 1), h.elim (fun h' ↦ (h' ▸ hab).symm ▸ (h5 a).1 ▸ hx_c2 (a + 1))
          (fun h' ↦ (h' ▸ hab).symm ▸ hx_c1 (a + 2)), (hx_c1 a).symm⟩
    rcases hsub5 i j hne with h | h | h | h
    exacts [h4 i j (.inl h) hij, h4 i j (.inr h) hij,
      h4 j i (.inl h) hij.symm, h4 j i (.inr h) hij.symm]
  have hx_indep : ∀ i j : Fin 5, ¬ D.toSimpleGraphInclusive.Adj (x i) (x j) := fun i j hij ↦ by
    have hne : i ≠ j := fun h ↦ D.toSimpleGraphInclusive.loopless.irrefl (x i) (h ▸ hij)
    have h12' : ∀ a b : Fin 5, (b = a + 1 ∨ b = a + 2) →
        ¬ D.toSimpleGraphInclusive.Adj (x a) (x b) :=
      fun a b h hab ↦ h.elim
        (fun h ↦ claimN_no_undirected_four_cycle hmin ⟨x a, c a, c (a + 1), x b,
          fun h' ↦ hx_not_Y a ⟨a + 1, h'.symm⟩, fun h' ↦ hx_not_Y b ⟨a, h'⟩,
          (hx_c1 a).symm, hc_adj a, h ▸ hx_c1 b, hab.symm⟩)
        (fun h ↦ claimN_no_undirected_four_cycle hmin ⟨x a, c (a + 1), c (a + 2), x b,
          fun h' ↦ hx_not_Y a ⟨a + 2, h'.symm⟩, fun h' ↦ hx_not_Y b ⟨a + 1, h'⟩,
          (hx_c2 a).symm, (h5 a).1 ▸ hc_adj (a + 1), h ▸ hx_c1 b, hab.symm⟩)
    rcases hsub5 i j hne with h | h | h | h
    exacts [h12' i j (.inl h) hij, h12' i j (.inr h) hij,
      h12' j i (.inl h) hij.symm, h12' j i (.inr h) hij.symm]
  let X : Set V := Set.range x; let Y : Set V := Set.range c
  have hdisj : Disjoint X Y := Set.disjoint_left.mpr fun _ ⟨i, hi⟩ hzY ↦ hx_not_Y i (hi ▸ hzY)
  have hY_nbr : ∀ i : Fin 5, D.toSimpleGraphInclusive.neighborSet (c i) =
      ({c (i - 1), c (i + 1), x (i - 1), x i} : Set V) := fun i ↦ by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
    · rintro z (rfl | rfl | rfl | rfl)
      exacts [(by simpa using hc_adj (i - 1) : D.toSimpleGraphInclusive.Adj (c (i - 1)) (c i)).symm,
        hc_adj i, by simpa using hx_c2 (i - 1), hx_c1 i]
    · rw [claimM_neighborSet_ncard hmin (c i), Set.ncard_insert_of_notMem (by
        rintro (h | h | h); exacts [hc_inj.ne (h5 i).2.2.2.1 h,
          hx_not_Y (i - 1) ⟨i - 1, h⟩, hx_not_Y i ⟨i - 1, h⟩]), Set.ncard_insert_of_notMem (by
        rintro (h | h); exacts [hx_not_Y (i - 1) ⟨i + 1, h⟩, hx_not_Y i ⟨i + 1, h⟩]),
        Set.ncard_pair (hx_inj.ne (h5 i).2.2.2.2)]
  have hY_closed : ∀ y ∈ Y, ∀ u : V, (D.Adj u y ∨ D.Adj y u) → u ∈ X ∪ Y := by
    rintro _ ⟨i, rfl⟩ u h
    have hu : u ∈ D.toSimpleGraphInclusive.neighborSet (c i) :=
      h.elim (ug_adj_of_adj' hmin.isLoopless) (ug_adj_of_adj hmin.isLoopless)
    rw [hY_nbr i] at hu; rcases hu with rfl | rfl | rfl | rfl
    exacts [.inr ⟨i - 1, rfl⟩, .inr ⟨i + 1, rfl⟩, .inl ⟨i - 1, rfl⟩, .inl ⟨i, rfl⟩]
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hY_acyc
  let rk : V → ℕ := fun z ↦ if hz : z ∈ Y then (σ ⟨z, hz⟩).1 else 0
  have hred : IsReduciblePair D X Y := isReduciblePair_of_in_rank hdisj rk fun y hy u huy ↦
    if huY : u ∈ Y then .inr ⟨huY, by simpa [rk, hy, huY] using hσ (Digraph.induce_adj.mpr huy)⟩
    else .inl ((hY_closed y hy u (.inl huy)).resolve_right huY)
  let S : Finset V := Finset.univ.image x ∪ Finset.univ.image c
  have hS_set : (S : Set V) = X ∪ Y := by ext z; simp [S, X, Y]
  have hnc5 : ∀ {f : Fin 5 → V}, Injective f → (Set.range f).ncard = 5 := fun hf ↦ by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_fin]
  have hX_card : X.ncard = 5 := hnc5 hx_inj; have hY_card : Y.ncard = 5 := hnc5 hc_inj
  have hS_card : S.card = 10 := by
    rw [← Set.ncard_coe_finset, hS_set, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      hX_card, hY_card]
  have hcS : ∀ i : Fin 5, c i ∈ (S : Set V) := fun i ↦ hS_set ▸ .inr ⟨i, rfl⟩
  have hxS : ∀ i : Fin 5, x i ∈ (S : Set V) := fun i ↦ hS_set ▸ .inl ⟨i, rfl⟩
  have hdeg_Y : ∀ i : Fin 5, (D.induce (S : Set V)).totalDegree ⟨c i, hcS i⟩ = 4 := fun i ↦ by
    have ho := induce_outDegree_eq_of_closed (D := D) (S := (S : Set V)) ⟨c i, hcS i⟩ fun u h ↦
      hS_set ▸ hY_closed (c i) ⟨i, rfl⟩ u (.inr h)
    have hi : (D.induce (S : Set V)).inDegree ⟨c i, hcS i⟩ = D.inDegree (c i) := by
      simpa [Digraph.outDegree_reverse, ← Digraph.reverse_induce] using
        induce_outDegree_eq_of_closed (D := D.reverse) (S := (S : Set V)) ⟨c i, hcS i⟩ fun u h ↦
          hS_set ▸ hY_closed (c i) ⟨i, rfl⟩ u (.inl h)
    rw [Digraph.totalDegree_def, ho, hi, hreg.outDegree_eq (c i), hreg.inDegree_eq (c i)]
  have hdeg_X : ∀ i : Fin 5, (D.induce (S : Set V)).totalDegree ⟨x i, hxS i⟩ = 2 := fun i ↦ by
    let DS := D.induce (S : Set V)
    have hDS_or : DS.IsOrientationOf DS.toSimpleGraphInclusive := ⟨hmin.isOriented.induce _, rfl⟩
    have hnbr : DS.toSimpleGraphInclusive.neighborSet ⟨x i, hxS i⟩ =
        {⟨c i, hcS i⟩, ⟨c (i + 1), hcS (i + 1)⟩} := by
      ext ⟨z, hz⟩; simp only [SimpleGraph.mem_neighborSet, Digraph.toSimpleGraphInclusive,
        SimpleGraph.fromRel_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
      exact ⟨fun ⟨hne, h⟩ ↦ by
          have hxz : D.toSimpleGraphInclusive.Adj (x i) z := ⟨fun h' ↦ hne (Subtype.ext h'),
            h.imp Digraph.induce_adj.mp Digraph.induce_adj.mp⟩
          rcases hS_set.subset hz with ⟨j, rfl⟩ | ⟨k, rfl⟩
          · exact (hx_indep i j hxz).elim
          · have hxmem : x i ∈ D.toSimpleGraphInclusive.neighborSet (c k) := hxz.symm
            rcases hY_nbr k ▸ hxmem with h' | h' | h' | h'
            exacts [(hx_not_Y i ⟨k - 1, h'.symm⟩).elim, (hx_not_Y i ⟨k + 1, h'.symm⟩).elim,
              .inr (by rw [hx_inj h', sub_add_cancel]), .inl (by rw [hx_inj h'])],
        fun h ↦ by
          rcases h with rfl | rfl
          exacts [⟨fun h' ↦ hx_not_Y i ⟨i, (congrArg Subtype.val h').symm⟩,
              (hx_c1 i).symm.2.imp Digraph.induce_adj.mpr Digraph.induce_adj.mpr⟩,
            ⟨fun h' ↦ hx_not_Y i ⟨i + 1, (congrArg Subtype.val h').symm⟩,
              (hx_c2 i).symm.2.imp Digraph.induce_adj.mpr Digraph.induce_adj.mpr⟩]⟩
    rw [Digraph.totalDegree_def, hDS_or.outDegree_add_inDegree, ← SimpleGraph.ncard_neighborSet,
      hnbr, Set.ncard_pair (fun h ↦ hc_inj.ne (h5 i).2.1 (congrArg Subtype.val h))]
  have hbd_sum : ∑ v : (S : Set V), (4 - (D.induce (S : Set V)).totalDegree v) = 10 := by
    let e : Fin 5 ⊕ Fin 5 ≃ (S : Set V) := Equiv.ofBijective
      (Sum.elim (fun i ↦ ⟨x i, hxS i⟩) (fun i ↦ ⟨c i, hcS i⟩))
      ⟨by rintro (i | i) (j | j) h; exacts [congrArg Sum.inl (hx_inj (congrArg Subtype.val h)),
          (Set.disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨j, (congrArg Subtype.val h).symm⟩).elim,
          (Set.disjoint_left.mp hdisj ⟨j, rfl⟩ ⟨i, congrArg Subtype.val h⟩).elim,
          congrArg Sum.inr (hc_inj (congrArg Subtype.val h))],
        fun ⟨_, hz⟩ ↦ (hS_set.subset hz).elim
          (fun ⟨i, hi⟩ ↦ ⟨.inl i, Subtype.ext hi⟩) (fun ⟨i, hi⟩ ↦ ⟨.inr i, Subtype.ext hi⟩)⟩
    have he : ∀ a, e a = Sum.elim (fun i ↦ ⟨x i, hxS i⟩) (fun i ↦ ⟨c i, hcS i⟩) a := fun _ ↦ rfl
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; simp [he, hdeg_X, hdeg_Y]
  have hbd_eq := two_regular_arcCountBetween_eq_sum hreg S; rw [hbd_sum] at hbd_eq
  let D' := D.induce (S : Set V)ᶜ
  have harc_D := two_regular_arcCount_compl hreg S; rw [hS_card, ← hbd_eq] at harc_D
  have hcard_split : Fintype.card ((S : Set V)ᶜ : Set V) + 10 = Fintype.card V :=
    card_compl_add_eq S hS_card
  have hD'_bound := hmin.bound_of_lt (by omega : Fintype.card ((S : Set V)ᶜ : Set V) <
    Fintype.card V) (hmin.isOriented.induce _)
    ((Digraph.maxTotalDegree_induce_le D _).trans hmin.maxTotalDegree_le)
  have hD'_iso : (D.induce (X ∪ Y)ᶜ).Iso D' := isoInduceOfEq D (by rw [hS_set])
  have hfvs_le := hred.fvs_le; rw [← hD'_iso.feedbackVertexNumber_eq, hX_card] at hfvs_le
  change 7 * D'.feedbackVertexNumber ≤
    Fintype.card ((S : Set V)ᶜ : Set V) + D'.arcCount + hCount D' at hD'_bound
  change D.arcCount = D'.arcCount + 2 * 10 + 10 / 2 at harc_D
  have hhD'_pos : 1 ≤ hCount D' := by
    by_contra h0; have hlt := hmin.lt_seven_mul_fvs; have hhD := claimA_hCount_eq_zero hmin; omega
  obtain ⟨R, hR, hH1⟩ := exists_h1_wcc hmin hhD'_pos
  have : Fintype R.carrier := Fintype.ofFinite _
  have hZ_ne : {z : R.carrier | (D'.induce R.carrier).totalDegree z = 2}.ncard ≠ 0 := by
    have := InClassH.card_totalDegree_eq_two_ge_of_all_H1 hR hH1; dsimp only [D']; omega
  obtain ⟨y₁, hy₁_deg⟩ := Set.nonempty_of_ncard_ne_zero hZ_ne
  obtain ⟨s, t, hs_S, ht_S, hys, hst, hty⟩ :=
    degree_two_in_H_gives_ext_three_cycle hmin hreg (S : Set V) R hH1 y₁ hy₁_deg
  have hs_X : s ∈ X := (hS_set.subset hs_S).elim id fun h ↦
    (y₁.1.2 (hS_set.symm.subset (hY_closed s h y₁.1.1 (.inl hys)))).elim
  have ht_X : t ∈ X := (hS_set.subset ht_S).elim id fun h ↦
    (y₁.1.2 (hS_set.symm.subset (hY_closed t h y₁.1.1 (.inr hty)))).elim
  obtain ⟨is, his⟩ := hs_X; obtain ⟨it, hit⟩ := ht_X
  exact hx_indep is it (his ▸ hit ▸ ug_adj_of_adj hmin.isLoopless hst)

end ClaimO

/-! ### Section 4: Claim P (No Minimal Counterexample Exists) -/

section ClaimP

/-- **Claim P**: no minimal counterexample `D` can exist. -/
theorem claimP_false {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) : False := by classical
  obtain ⟨x₂⟩ := hmin.nonempty; have hreg := claimF_two_regular hmin
  obtain ⟨y₁, y₂, hy12, hx2y1, hx2y2, _⟩ := exists_pair_outNeighbor_of_two (hreg.outDegree_eq x₂)
  obtain ⟨x₁, hx12, hx1y1, hy1_in⟩ := exists_other_inNeighbor_of_two (hreg.inDegree_eq y₁) hx2y1
  obtain ⟨x₃, hx32, hx3y2, hy2_in⟩ := exists_other_inNeighbor_of_two (hreg.inDegree_eq y₂) hx2y2
  have hx13 : x₁ ≠ x₃ := fun h ↦ claimN_no_undirected_four_cycle hmin ⟨x₂, y₁, x₁, y₂, hx12.symm,
    hy12, ug_adj_of_adj hmin.isLoopless hx2y1, ug_adj_of_adj' hmin.isLoopless hx1y1,
    ug_adj_of_adj hmin.isLoopless (h ▸ hx3y2), ug_adj_of_adj' hmin.isLoopless hx2y2⟩
  have hx2y1_ne := hmin.isLoopless.ne_of_adj hx2y1; have hx2y2_ne := hmin.isLoopless.ne_of_adj hx2y2
  have hx1y1_ne := hmin.isLoopless.ne_of_adj hx1y1; have hx3y2_ne := hmin.isLoopless.ne_of_adj hx3y2
  have hx1y2_ne : x₁ ≠ y₂ :=
    fun h ↦ claimH_no_transitive_triangle hmin ⟨x₂, y₂, y₁, hx2y2, h ▸ hx1y1, hx2y1⟩
  have hx3y1_ne : x₃ ≠ y₁ :=
    fun h ↦ claimH_no_transitive_triangle hmin ⟨x₂, y₁, y₂, hx2y1, h ▸ hx3y2, hx2y2⟩
  have hnt_ug : ∀ {a b c : V}, D.Adj a c → D.Adj b c → ¬ D.toSimpleGraphInclusive.Adj a b :=
    fun {a b c} hac hbc hab ↦ hab.2.elim
      (fun h ↦ claimH_no_transitive_triangle hmin ⟨a, b, c, h, hbc, hac⟩)
      (fun h ↦ claimH_no_transitive_triangle hmin ⟨b, a, c, h, hac, hbc⟩)
  have hn_x1x2 := hnt_ug hx1y1 hx2y1; have hn_x2x3 := hnt_ug hx2y2 hx3y2
  have hn_x1y2 : ¬ D.toSimpleGraphInclusive.Adj x₁ y₂ := fun h ↦
    claimN_no_undirected_four_cycle hmin ⟨x₁, y₁, x₂, y₂, hx12, hy12, ug_adj_of_adj
      hmin.isLoopless hx1y1, ug_adj_of_adj' hmin.isLoopless hx2y1,
      ug_adj_of_adj hmin.isLoopless hx2y2, h.symm⟩
  have hn_x3y1 : ¬ D.toSimpleGraphInclusive.Adj x₃ y₁ := fun h ↦
    claimN_no_undirected_four_cycle hmin ⟨x₃, y₂, x₂, y₁, hx32, hy12.symm, ug_adj_of_adj
      hmin.isLoopless hx3y2, ug_adj_of_adj' hmin.isLoopless hx2y2,
      ug_adj_of_adj hmin.isLoopless hx2y1, h.symm⟩
  have hn_x1x3 : ¬ D.toSimpleGraphInclusive.Adj x₁ x₃ := fun h ↦ by
    have hnodup : [x₁, y₁, x₂, y₂, x₃].Nodup := by simp [hx1y1_ne, hx12, hx1y2_ne, hx13,
      hx2y1_ne.symm, hy12, hx3y1_ne.symm, hx2y2_ne, hx32.symm, hx3y2_ne.symm]
    rcases claimO_five_cycle_directed hmin hnodup (ug_adj_of_adj hmin.isLoopless hx1y1)
        (ug_adj_of_adj' hmin.isLoopless hx2y1) (ug_adj_of_adj hmin.isLoopless hx2y2)
        (ug_adj_of_adj' hmin.isLoopless hx3y2) h.symm with ⟨_, h', _⟩ | ⟨_, _, _, _, h'⟩
    exacts [hmin.isOriented.not_adj_symm hx2y1 h', hmin.isOriented.not_adj_symm hx1y1 h']
  let X : Set V := {x₁, x₂, x₃}; let Y : Set V := {y₁, y₂}
  have hdisj : Disjoint X Y := Set.disjoint_left.mpr fun _ hzX hzY ↦ by
    rcases hzX with rfl | rfl | rfl <;> rcases hzY with rfl | rfl
    exacts [hx1y1_ne rfl, hx1y2_ne rfl, hx2y1_ne rfl, hx2y2_ne rfl, hx3y1_ne rfl, hx3y2_ne rfl]
  have hred : IsReduciblePair D X Y := isReduciblePair_of_in_rank hdisj (fun _ ↦ 0) fun y hy u huy ↦
    .inl (by rcases hy with rfl | rfl <;> [rcases hy1_in u huy with h | h;
      rcases hy2_in u huy with h | h] <;> simp [X, h])
  let S : Finset V := {x₁, x₂, x₃, y₁, y₂}
  have hS_set : (S : Set V) = X ∪ Y := by ext z; simp [S, X, Y]; tauto
  have hX_card : X.ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hx12, hx13]), Set.ncard_pair hx32.symm]
  have hS_card : S.card = 5 := by rw [← Set.ncard_coe_finset, hS_set,
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hX_card, Set.ncard_pair hy12]
  have harc_S_only : ∀ a b : V, a ∈ S → b ∈ S → D.Adj a b →
      (a = x₁ ∧ b = y₁) ∨ (a = x₂ ∧ b = y₁) ∨ (a = x₂ ∧ b = y₂) ∨ (a = x₃ ∧ b = y₂) := by
    intro a b ha hb hab; have ug := ug_adj_of_adj hmin.isLoopless hab
    have no : ∀ {u v : V}, D.Adj u v → ¬ D.Adj v u := hmin.isOriented.not_adj_symm
    have ha' : a = x₁ ∨ a = x₂ ∨ a = x₃ ∨ a = y₁ ∨ a = y₂ := by simpa [S] using ha
    rcases (by simpa [S] using hb : b = x₁ ∨ b = x₂ ∨ b = x₃ ∨ b = y₁ ∨ b = y₂) with
      rfl | rfl | rfl | rfl | rfl
    · rcases ha' with rfl | rfl | rfl | rfl | rfl; exacts [(hmin.isLoopless _ hab).elim,
        (hn_x1x2 ug.symm).elim, (hn_x1x3 ug.symm).elim, (no hx1y1 hab).elim, (hn_x1y2 ug.symm).elim]
    · rcases ha' with rfl | rfl | rfl | rfl | rfl; exacts [(hn_x1x2 ug).elim,
        (hmin.isLoopless _ hab).elim, (hn_x2x3 ug.symm).elim, (no hx2y1 hab).elim,
        (no hx2y2 hab).elim]
    · rcases ha' with rfl | rfl | rfl | rfl | rfl; exacts [(hn_x1x3 ug).elim, (hn_x2x3 ug).elim,
        (hmin.isLoopless _ hab).elim, (hn_x3y1 ug.symm).elim, (no hx3y2 hab).elim]
    · rcases hy1_in a hab with h | h <;> simp [h]
    · rcases hy2_in a hab with h | h <;> simp [h]
  have hS_arc : (D.induce (S : Set V)).arcCount = 4 := by
    have harc_eq : (D.induce (S : Set V)).arcSet =
        {(⟨x₁, by simp [S]⟩, ⟨y₁, by simp [S]⟩), (⟨x₂, by simp [S]⟩, ⟨y₁, by simp [S]⟩),
         (⟨x₂, by simp [S]⟩, ⟨y₂, by simp [S]⟩), (⟨x₃, by simp [S]⟩, ⟨y₂, by simp [S]⟩)} := by
      ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; simp only [Digraph.mem_arcSet_iff, Digraph.induce_adj,
        Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Subtype.ext_iff]
      exact ⟨fun h ↦ harc_S_only a b ha hb h, fun h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hx1y1, hx2y1, hx2y2, hx3y2]⟩
    rw [Digraph.arcCount_def, harc_eq, Set.ncard_insert_of_notMem (by simp [hx12, hy12]),
      Set.ncard_insert_of_notMem (by simp [hy12]),
      Set.ncard_insert_of_notMem (by simp [hx32.symm]), Set.ncard_singleton]
  have hbd_eq := two_regular_two_mul_arcCount_induce_add_boundary hreg S
  rw [hS_card, hS_arc] at hbd_eq; let D' := D.induce (S : Set V)ᶜ
  have harc_D := two_regular_arcCount_compl hreg S; rw [hS_card] at harc_D
  have hcard_split : Fintype.card ((S : Set V)ᶜ : Set V) + 5 = Fintype.card V :=
    card_compl_add_eq S hS_card
  have hD'_bound := hmin.bound_of_lt (by omega : Fintype.card ((S : Set V)ᶜ : Set V) <
    Fintype.card V) (hmin.isOriented.induce _)
    ((Digraph.maxTotalDegree_induce_le D _).trans hmin.maxTotalDegree_le)
  have hD'_iso : (D.induce (X ∪ Y)ᶜ).Iso D' := isoInduceOfEq D (by rw [hS_set])
  have hfvs_le := hred.fvs_le; rw [← hD'_iso.feedbackVertexNumber_eq, hX_card] at hfvs_le
  change 7 * D'.feedbackVertexNumber ≤
    Fintype.card ((S : Set V)ᶜ : Set V) + D'.arcCount + hCount D' at hD'_bound
  change D.arcCount = D'.arcCount + 2 * 5 +
    (D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S) / 2 at harc_D
  have hhD'_pos : 1 ≤ hCount D' := by
    by_contra h0; have hlt := hmin.lt_seven_mul_fvs; have hhD := claimA_hCount_eq_zero hmin; omega
  obtain ⟨R, hR, hH1⟩ := exists_h1_wcc hmin hhD'_pos
  have : Fintype R.carrier := Fintype.ofFinite _; let H' := D'.induce R.carrier
  let Z : Set R.carrier := {z : R.carrier | H'.totalDegree z = 2}
  have hZ_ge : Nat.card H'.SCC + 2 ≤ Z.ncard := InClassH.card_totalDegree_eq_two_ge_of_all_H1 hR hH1
  have ⟨vR⟩ := hR.nonempty
  have hscc_pos : 1 ≤ Nat.card H'.SCC := @Nat.card_pos _ ⟨H'.toSCC vR⟩ inferInstance
  have hz_out_Y : ∀ z : Z, ∃ t : V, (t = y₁ ∨ t = y₂) ∧ D.Adj t z.1.1.1 := fun ⟨z, hz_deg⟩ ↦ by
    obtain ⟨s, t, hs_S, ht_S, _, hst, htz⟩ :=
      degree_two_in_H_gives_ext_three_cycle hmin hreg (S : Set V) R hH1 z hz_deg
    rcases harc_S_only s t hs_S ht_S hst with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    exacts [⟨y₁, .inl rfl, h ▸ htz⟩, ⟨y₁, .inl rfl, h ▸ htz⟩,
      ⟨y₂, .inr rfl, h ▸ htz⟩, ⟨y₂, .inr rfl, h ▸ htz⟩]
  choose tz htz_Y htz_adj using hz_out_Y
  have hZ_le4 : Z.ncard ≤ 4 := by
    rw [← pair_out_ncard_eq_four hreg hy12, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective (fun z : Z ↦ (⟨(tz z, z.1.1.1), htz_Y z, htz_adj z⟩ :
        {p : V × V | (p.1 = y₁ ∨ p.1 = y₂) ∧ D.Adj p.1 p.2}))
      fun _ _ heq ↦ Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun p ↦ p.1.2) heq)))
  have hscc_le2 : Nat.card H'.SCC ≤ 2 := by omega
  have : Fintype Z := Fintype.ofFinite Z
  obtain ⟨z₁, z₂, hz12_ne, hz_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun z : Z ↦ (⟨tz z, Finset.mem_insert.mpr ((htz_Y z).imp id Finset.mem_singleton.mpr)⟩ :
      ({y₁, y₂} : Finset V)))
    (by rw [Fintype.card_coe, Finset.card_pair hy12, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]; omega)
  let y₀ := tz z₁
  have hy0_S : y₀ ∈ S := by rcases htz_Y z₁ with h | h <;> simp [y₀, S, h]
  have hy0_z2 : D.Adj y₀ z₂.1.1.1 :=
    (show y₀ = tz z₂ from congrArg Subtype.val hz_eq) ▸ htz_adj z₂
  have hz12_V : z₁.1.1.1 ≠ z₂.1.1.1 := fun h ↦ hz12_ne (Subtype.ext (Subtype.ext (Subtype.ext h)))
  have hdist_le : H'.toSimpleGraphInclusive.dist z₁.1 z₂.1 ≤ 3 :=
    InClassH.dist_le_three_of_all_H1_of_card_scc_le_two hR hH1 hscc_le2 z₁.1 z₂.1
  obtain ⟨p, hp⟩ := hR.connected.exists_walk_length_eq_dist z₁.1 z₂.1
  have hwalk_ug : ∀ {a b : R.carrier}, H'.toSimpleGraphInclusive.Adj a b →
      D.toSimpleGraphInclusive.Adj a.1.1 b.1.1 := fun hadj ↦ ⟨fun h ↦ hadj.1 (Subtype.ext
    (Subtype.ext h)), hadj.2.imp (Digraph.induce_adj.mp ∘ Digraph.induce_adj.mp)
    (Digraph.induce_adj.mp ∘ Digraph.induce_adj.mp)⟩
  rcases walk_cases_le_three p hp (hp.symm ▸ (hR.connected z₁.1 z₂.1).pos_dist_of_ne
      (fun h ↦ hz12_ne (Subtype.ext h))) (hp.symm ▸ hdist_le) with
    hadj | ⟨w, h1, h2⟩ | ⟨w₁, w₂, hz1_w2, hw1_z2, h1, h2, h3⟩
  · rcases (hwalk_ug hadj).2 with h1 | h1
    · exact claimH_no_transitive_triangle hmin ⟨y₀, z₁.1.1.1, z₂.1.1.1, htz_adj z₁, h1, hy0_z2⟩
    · exact claimH_no_transitive_triangle hmin ⟨y₀, z₂.1.1.1, z₁.1.1.1, hy0_z2, h1, htz_adj z₁⟩
  · exact claimN_no_undirected_four_cycle hmin ⟨y₀, z₁.1.1.1, w.1.1, z₂.1.1.1,
      fun h ↦ w.1.2 (h ▸ hy0_S), hz12_V, ug_adj_of_adj hmin.isLoopless (htz_adj z₁),
      hwalk_ug h1, hwalk_ug h2, ug_adj_of_adj' hmin.isLoopless hy0_z2⟩
  · have hn0 : ∀ {w : R.carrier}, y₀ ≠ w.1.1 := fun {w} h ↦ w.1.2 (h.symm ▸ hy0_S)
    have hne : ∀ {a b : R.carrier}, a ≠ b → a.1.1 ≠ b.1.1 :=
      fun hab h ↦ hab (Subtype.ext (Subtype.ext h))
    have hnodup : [y₀, z₁.1.1.1, w₁.1.1, w₂.1.1, z₂.1.1.1].Nodup := by
      simp [hn0, hz12_V, hne h1.ne, hne hz1_w2, hne h2.ne, hne hw1_z2, hne h3.ne]
    rcases claimO_five_cycle_directed hmin hnodup (ug_adj_of_adj hmin.isLoopless (htz_adj z₁))
        (hwalk_ug h1) (hwalk_ug h2) (hwalk_ug h3) (ug_adj_of_adj' hmin.isLoopless hy0_z2) with
        ⟨_, _, _, _, hbad⟩ | ⟨_, _, _, _, hbad⟩
    exacts [hmin.isOriented.not_adj_symm hy0_z2 hbad,
      hmin.isOriented.not_adj_symm (htz_adj z₁) hbad]

end ClaimP

/-! ### Section 5: Theorem `main4`, Corollary `mainCor`, and Exact Extremal Values -/

section MainBounds

private lemma main4_fin : ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsOriented → D.maxTotalDegree ≤ 4 →
    7 * D.feedbackVertexNumber ≤ n + D.arcCount + hCount D := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hor hdeg; by_contra hlt; push Not at hlt
    have hmin : IsMinCounterexample D := by
      rw [isMinCounterexample_def, isCounterexample_iff]
      exact ⟨⟨hor, hdeg, by simpa [Fintype.card_fin] using hlt⟩,
        by simpa [Fintype.card_fin] using ih⟩
    exact claimP_false hmin

/-- **Theorem (`main4`, integer form)**: every finite oriented graph `D` with maximum total
degree at most `4` satisfies `7 * fvs(D) ≤ |V(D)| + |A(D)| + h(D)`. -/
theorem main4_nat {V : Type u} [Fintype V] {D : Digraph V}
    (hor : D.IsOriented) (hdeg : D.maxTotalDegree ≤ 4) :
    7 * D.feedbackVertexNumber ≤ Fintype.card V + D.arcCount + hCount D := by
  let e := Fintype.equivFin V; let φ := D.isoMapEquiv e
  have hle := main4_fin (Fintype.card V) (D.mapEquiv e) (φ.isOriented_iff.mp hor)
    (φ.maxTotalDegree_eq.le.trans hdeg)
  rwa [φ.feedbackVertexNumber_eq, φ.arcCount_eq, hCount_iso φ] at hle

/-- **Theorem (`main4`)**: every finite oriented graph `D` with maximum total degree at most `4`
satisfies `fvs(D) ≤ (|V(D)| + |A(D)| + h(D)) / 7`. -/
theorem main4 {V : Type u} [Fintype V] {D : Digraph V}
    (hor : D.IsOriented) (hdeg : D.maxTotalDegree ≤ 4) :
    (D.feedbackVertexNumber : ℝ) ≤
      ((Fintype.card V : ℝ) + (D.arcCount : ℝ) + (hCount D : ℝ)) / 7 := by
  linarith [show (7 * D.feedbackVertexNumber : ℝ) ≤ (Fintype.card V : ℝ) + (D.arcCount : ℝ) +
    (hCount D : ℝ) by exact_mod_cast main4_nat hor hdeg]

private lemma mainCor_nat_connected {W : Type u} [Fintype W] {E : Digraph W}
    (hor : E.IsOriented) (hconn : E.toSimpleGraphInclusive.Connected)
    (hdeg : E.maxTotalDegree ≤ 4) :
    7 * E.feedbackVertexNumber ≤ 3 * Fintype.card W := by
  have hmain := main4_nat hor hdeg
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hCount_le_one_of_connected hconn) with h0 | h1
  · have harc : 2 * E.arcCount ≤ 4 * Fintype.card W := by
      rw [← E.sum_totalDegree_eq_two_mul_arcCount]
      exact (Finset.sum_le_sum fun v _ ↦ (E.totalDegree_le_maxTotalDegree v).trans hdeg).trans_eq
        (by simp [mul_comm])
    omega
  · have harc := ((hCount_eq_one_iff_of_connected hconn).mp h1).two_mul_arcCount_add_four_le; omega

/-- **Corollary (`mainCor`, integer form)**: every finite oriented graph `D` with maximum total
degree at most `4` satisfies `7 * fvs(D) ≤ 3 * |V(D)|`. -/
theorem mainCor_nat {V : Type u} [Fintype V] {D : Digraph V}
    (hor : D.IsOriented) (hdeg : D.maxTotalDegree ≤ 4) :
    7 * D.feedbackVertexNumber ≤ 3 * Fintype.card V := by classical
  have : Fintype D.WCC := Fintype.ofFinite D.WCC
  have hcomp : ∀ W : D.WCC,
      7 * (D.induce W.carrier).feedbackVertexNumber ≤ 3 * W.finset.card := fun W ↦ by
    have hcard : Fintype.card W.carrier = W.finset.card := by
      rw [Digraph.WCC.card_finset_eq_ncard, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [← hcard]; exact mainCor_nat_connected (hor.induce W.carrier) (connected_induce_wcc D W)
      ((Digraph.maxTotalDegree_induce_le D W.carrier).trans hdeg)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset D.WCC)) fun W _ ↦ hcomp W
  simp_rw [← Finset.mul_sum] at hsum
  rwa [← Digraph.feedbackVertexNumber_eq_sum_wcc D, ← card_eq_sum_wcc D] at hsum

/-- **Corollary (`mainCor`)**: every finite oriented graph `D` with maximum total degree at most `4`
satisfies `fvs(D) ≤ 3 * |V(D)| / 7`. -/
theorem mainCor {V : Type u} [Fintype V] {D : Digraph V}
    (hor : D.IsOriented) (hdeg : D.maxTotalDegree ≤ 4) :
    (D.feedbackVertexNumber : ℝ) ≤ 3 * (Fintype.card V : ℝ) / 7 := by
  linarith [show (7 * D.feedbackVertexNumber : ℝ) ≤ 3 * (Fintype.card V : ℝ) by
    exact_mod_cast mainCor_nat hor hdeg]

/-- The extremal oriented-graph feedback vertex set supremum at maximum total degree `4` equals
`3 / 7`. -/
theorem orientedMaxDegreeFvsSup_four_eq : Digraph.orientedMaxDegreeFvsSup 4 = 3 / 7 := by
  refine le_antisymm (Digraph.orientedMaxDegreeFvsSup_le fun n hn D hor hdeg ↦ ?_)
    three_sevenths_le_orientedMaxDegreeFvsSup_four
  have h := mainCor hor hdeg; rw [Fintype.card_fin] at h
  exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by linarith)

/-- The extremal oriented-graph feedback vertex set supremum at maximum total degree `5` equals
`1 / 2`. -/
theorem orientedMaxDegreeFvsSup_five_eq : Digraph.orientedMaxDegreeFvsSup 5 = 1 / 2 := by
  refine le_antisymm (Digraph.orientedMaxDegreeFvsSup_le fun n hn D hor hdeg ↦ ?_)
    one_half_le_orientedMaxDegreeFvsSup_five
  have h := thm_fvs5o hor hdeg; rw [Fintype.card_fin] at h
  exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by linarith)

end MainBounds

end Papers.arxiv_2512_01676
