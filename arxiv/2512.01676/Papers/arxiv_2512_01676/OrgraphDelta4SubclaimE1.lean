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
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import Papers.arxiv_2512_01676.ClassH
public import Papers.arxiv_2512_01676.ClassHLemma
public import Papers.arxiv_2512_01676.ClassHTree
public import Papers.arxiv_2512_01676.OrgraphDelta4Setup
public import Papers.arxiv_2512_01676.OrgraphDelta4Cuts

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Subclaim E.1 and Structural Helpers for Degree-2 Vertices

This module proves Subclaim E.1 of `arXiv:2512.01676v1`, the deletion lemma
`subclaimE2_induce_compl_yx` showing `D - {y, x} ∈ ℋ` when `d(x) = 2` and `d(y) = 4`, and small
combinatorial and isomorphism helpers used in `OrgraphDelta4MinDeg` and `OrgraphDelta4Regular`.

## Main declarations

- `unique_in_neighbor_of_eq_one`, `unique_out_neighbor_of_eq_one`.
- `subclaimE1_adj`: if `d(x) = 2` with `N^-(x) = {y}` and `N^+(x) = {z}`, then `z → y` in `D`.
- `fvs_insert_of_in_degree_one`, `subclaimE2_induce_compl_yx`.
- `inClassH_transGen_self`, `transGen_split_avoiding`, `H2_iso_of_finset`,
  `H2_compl_one_stronglyConnected`, `totalDegree_compl_pair_eq_two`.

## Source correspondence

- `main-2.tex` (`arXiv:2512.01676v1`):
  Subclaim E.1 and setup of Subclaim E.2.

## Formalization notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2512_01676

universe u

section SubclaimE1

/-- If `x` has in-degree `1` and `y → x`, then every in-neighbour of `x` equals `y`. -/
lemma unique_in_neighbor_of_eq_one {V : Type u} [Fintype V] {D : Digraph V} {x y : V}
    (hin : D.inDegree x = 1) (hyx : D.Adj y x) {u : V} (hux : D.Adj u x) : u = y := by
  by_contra hne
  have h2 : 2 ≤ D.inDegree x := by
    rw [Digraph.inDegree_eq_ncard, ← Set.ncard_pair hne]
    exact Set.ncard_le_ncard (fun w hw ↦ hw.elim (· ▸ hux) (· ▸ hyx)) (Set.toFinite _)
  omega

/-- If `x` has out-degree `1` and `x → z`, then every out-neighbour of `x` equals `z`. -/
lemma unique_out_neighbor_of_eq_one {V : Type u} [Fintype V] {D : Digraph V} {x z : V}
    (hout : D.outDegree x = 1) (hxz : D.Adj x z) {w : V} (hxw : D.Adj x w) : w = z := by
  by_contra hne
  have h2 : 2 ≤ D.outDegree x := by
    rw [Digraph.outDegree_eq_ncard, ← Set.ncard_pair hne]
    exact Set.ncard_le_ncard (fun v hv ↦ hv.elim (· ▸ hxw) (· ▸ hxz)) (Set.toFinite _)
  omega

/-- Complement of a singleton has one fewer vertex than `V`. -/
lemma card_compl_singleton {V : Type u} [Fintype V] (x : V)
    [Fintype (({x} : Set V)ᶜ : Set V)] :
    Fintype.card (({x} : Set V)ᶜ : Set V) + 1 = Fintype.card V := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  omega

/-- Complement of a distinct pair `{a, b}` has two fewer vertices than `V`. -/
lemma card_compl_pair {V : Type u} [Fintype V] {a b : V} (hne : a ≠ b)
    [Fintype (({a, b} : Set V)ᶜ : Set V)] :
    Fintype.card (({a, b} : Set V)ᶜ : Set V) + 2 = Fintype.card V := by
  classical
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    Set.ncard_compl, Set.ncard_pair hne, Nat.card_eq_fintype_card]
  have h2 : 2 ≤ Fintype.card V := by
    have : ({a, b} : Finset V).card = 2 := Finset.card_pair hne
    exact this ▸ Finset.card_le_univ _
  omega

/-- **Subclaim E.1**: if `x` has total degree `2` in a minimal counterexample `D`, with unique
in-neighbour `y` and unique out-neighbour `z`, then `z → y` is an arc of `D`. -/
theorem subclaimE1_adj {V : Type u} [Fintype V] {D : Digraph V} (hmin : IsMinCounterexample D)
    {x y z : V} (hout : D.outDegree x = 1) (hin : D.inDegree x = 1)
    (hyx : D.Adj y x) (hxz : D.Adj x z) : D.Adj z y := by
  classical
  by_contra hzy
  have hy_ne : y ≠ x := hmin.isLoopless.ne_of_adj hyx
  have hz_ne : z ≠ x := (hmin.isLoopless.ne_of_adj hxz).symm
  have hyz : y ≠ z := fun h ↦ hmin.isOriented.not_adj_symm hyx (h ▸ hxz)
  let S : Set V := ({x} : Set V)ᶜ
  let D' : Digraph S := ⟨fun a b ↦ D.Adj a.1 b.1 ∨ (a.1 = y ∧ b.1 = z)⟩
  have hD'_or : D'.IsOriented := fun a b hab hba ↦ by
    rcases hab with h1 | ⟨ha1, hb1⟩ <;> rcases hba with h2 | ⟨hb2, ha2⟩
    · exact hmin.isOriented.not_adj_symm h1 h2
    · exact hzy (hb2 ▸ ha2 ▸ h1)
    · exact hzy (ha1 ▸ hb1 ▸ h2)
    · exact hyz (ha1.symm.trans ha2)
  have hD'_deg : D'.maxTotalDegree ≤ 4 := by
    rw [Digraph.maxTotalDegree_le_iff]; intro v
    have hout_le : D'.outDegree v ≤ D.outDegree v.1 := by
      by_cases hvy : v.1 = y
      · have hx_mem : x ∈ D.outNeighborSet v.1 := hvy ▸ hyx
        have hsub : Subtype.val '' (D'.outNeighborSet v) ⊆
            insert z (D.outNeighborSet v.1 \ {x}) := by
          rintro _ ⟨w, hw, rfl⟩
          rcases hw with hvw | ⟨_, rfl⟩
          · exact .inr ⟨hvw, w.2⟩
          · exact .inl rfl
        have h1 : D'.outDegree v ≤ (insert z (D.outNeighborSet v.1 \ {x})).ncard := by
          rw [Digraph.outDegree_eq_ncard, ← Set.ncard_image_of_injective _ Subtype.val_injective]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        have hpos : 1 ≤ D.outDegree v.1 := by
          rw [Digraph.outDegree_eq_ncard, ← Set.ncard_singleton x]
          exact Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hx_mem) (Set.toFinite _)
        have h2 : (D.outNeighborSet v.1 \ {x}).ncard = D.outDegree v.1 - 1 := by
          rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hx_mem) (Set.toFinite _),
            Set.ncard_singleton, Digraph.outDegree_eq_ncard]
        have h3 := Set.ncard_insert_le z (D.outNeighborSet v.1 \ {x})
        omega
      · rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard,
          ← Set.ncard_image_of_injective (D'.outNeighborSet v) Subtype.val_injective]
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        rintro _ ⟨w, hw, rfl⟩
        exact hw.elim id fun ⟨h, _⟩ ↦ (hvy h).elim
    have hin_le : D'.inDegree v ≤ D.inDegree v.1 := by
      by_cases hvz : v.1 = z
      · have hx_mem : x ∈ D.inNeighborSet v.1 := hvz ▸ hxz
        have hsub : Subtype.val '' (D'.inNeighborSet v) ⊆
            insert y (D.inNeighborSet v.1 \ {x}) := by
          rintro _ ⟨u, hu, rfl⟩
          rcases hu with huv | ⟨rfl, _⟩
          · exact .inr ⟨huv, u.2⟩
          · exact .inl rfl
        have h1 : D'.inDegree v ≤ (insert y (D.inNeighborSet v.1 \ {x})).ncard := by
          rw [Digraph.inDegree_eq_ncard, ← Set.ncard_image_of_injective _ Subtype.val_injective]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        have hpos : 1 ≤ D.inDegree v.1 := by
          rw [Digraph.inDegree_eq_ncard, ← Set.ncard_singleton x]
          exact Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hx_mem) (Set.toFinite _)
        have h2 : (D.inNeighborSet v.1 \ {x}).ncard = D.inDegree v.1 - 1 := by
          rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hx_mem) (Set.toFinite _),
            Set.ncard_singleton, Digraph.inDegree_eq_ncard]
        have h3 := Set.ncard_insert_le y (D.inNeighborSet v.1 \ {x})
        omega
      · rw [Digraph.inDegree_eq_ncard, Digraph.inDegree_eq_ncard,
          ← Set.ncard_image_of_injective (D'.inNeighborSet v) Subtype.val_injective]
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        rintro _ ⟨u, hu, rfl⟩
        exact hu.elim id fun ⟨_, h⟩ ↦ (hvz h).elim
    rw [Digraph.totalDegree_def]
    have hD_deg := hmin.totalDegree_le v.1
    rw [Digraph.totalDegree_def] at hD_deg
    omega
  have hyS : y ∈ S := hy_ne
  have hzS : z ∈ S := hz_ne
  have hD'_conn : D'.toSimpleGraphInclusive.Connected := by
    have : Nonempty S := ⟨⟨y, hyS⟩⟩
    have hyz_adj : D'.toSimpleGraphInclusive.Adj ⟨y, hyS⟩ ⟨z, hzS⟩ :=
      ⟨fun h ↦ hyz (congrArg Subtype.val h), .inl (.inr ⟨rfl, rfl⟩)⟩
    have hstep_S : ∀ {a b : V} (ha : a ∈ S) (hb : b ∈ S),
        D.toSimpleGraphInclusive.Adj a b → D'.toSimpleGraphInclusive.Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
      fun ha hb hab ↦ ⟨fun h ↦ hab.1 (congrArg Subtype.val h),
        hab.2.elim (fun h ↦ .inl (.inl h)) (fun h ↦ .inr (.inl h))⟩
    have hto_y : ∀ {w : V} (hw : w ∈ S), D'.toSimpleGraphInclusive.Reachable ⟨w, hw⟩ ⟨y, hyS⟩ := by
      intro w hw
      obtain ⟨p⟩ := (claimA_connected hmin).preconnected w y
      have hwalk : ∀ (k : ℕ) {a : V} (q : D.toSimpleGraphInclusive.Walk a y),
          q.length ≤ k → (ha : a ∈ S) → D'.toSimpleGraphInclusive.Reachable ⟨a, ha⟩ ⟨y, hyS⟩ := by
        intro k; induction k with
        | zero =>
          intro a q hlen _; cases q with | nil => exact .refl _ | cons _ _ => simp at hlen
        | succ k ih =>
          intro a q hlen ha
          cases q with
          | nil => exact .refl _
          | @cons _ m _ ham qm =>
            by_cases hm : m = x
            · subst hm
              cases qm with
              | nil => exact (hy_ne rfl).elim
              | @cons _ c _ hxc qc =>
                have hax_or : a = y ∨ a = z := by
                  rcases ham.2 with h | h
                  · exact .inl (unique_in_neighbor_of_eq_one hin hyx h)
                  · exact .inr (unique_out_neighbor_of_eq_one hout hxz h)
                have hcx_or : c = y ∨ c = z := by
                  rcases hxc.2 with h | h
                  · exact .inr (unique_out_neighbor_of_eq_one hout hxz h)
                  · exact .inl (unique_in_neighbor_of_eq_one hin hyx h)
                have hcS : c ∈ S := by rcases hcx_or with rfl | rfl <;> assumption
                have hac_reach : D'.toSimpleGraphInclusive.Reachable ⟨a, ha⟩ ⟨c, hcS⟩ := by
                  rcases hax_or with rfl | rfl <;> rcases hcx_or with rfl | rfl
                  · exact .refl _
                  · exact hyz_adj.reachable
                  · exact hyz_adj.symm.reachable
                  · exact .refl _
                simp only [SimpleGraph.Walk.length_cons] at hlen
                exact hac_reach.trans (ih qc (by omega) hcS)
            · simp only [SimpleGraph.Walk.length_cons] at hlen
              exact (hstep_S ha hm ham).reachable.trans (ih qm (by omega) hm)
      exact hwalk p.length p le_rfl hw
    exact ⟨fun a b ↦ (hto_y a.2).trans (hto_y b.2).symm⟩
  have hh_le : hCount D' ≤ 1 := hCount_le_one_of_connected hD'_conn
  have hS_lt : Fintype.card S < Fintype.card V := by
    have := card_compl_singleton x; dsimp only [S]; omega
  have hD'_bound := hmin.bound_of_lt hS_lt hD'_or hD'_deg
  have harc_le : D'.arcCount + 1 ≤ D.arcCount := by
    rw [Digraph.arcCount_eq_card_filter, Digraph.arcCount_eq_card_filter]
    let A' := Finset.univ.filter fun p : S × S ↦ D'.Adj p.1 p.2
    let A := Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2
    let f : S × S → V × V := fun p ↦ if p.1.1 = y ∧ p.2.1 = z then (x, z) else (p.1.1, p.2.1)
    have hf_mem : ∀ p ∈ A', f p ∈ A.erase (y, x) := fun p hp ↦ by
      have hp' := (Finset.mem_filter.mp hp).2
      dsimp only [f]
      split_ifs with hp_yz
      · exact Finset.mem_erase.mpr ⟨fun h ↦ hy_ne (Prod.mk.inj h).1.symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩⟩
      · have hadj : D.Adj p.1.1 p.2.1 := hp'.elim id fun h ↦ (hp_yz h).elim
        exact Finset.mem_erase.mpr ⟨fun h ↦ p.2.2 (Prod.mk.inj h).2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
    have hf_inj : ∀ p₁ ∈ A', ∀ p₂ ∈ A', f p₁ = f p₂ → p₁ = p₂ := by
      intro p₁ _ p₂ _ heq
      dsimp only [f] at heq
      split_ifs at heq with h1 h2 h2
      · exact Prod.ext (Subtype.ext (h1.1.trans h2.1.symm)) (Subtype.ext (h1.2.trans h2.2.symm))
      · exact (p₂.1.2 (Prod.mk.inj heq).1.symm).elim
      · exact (p₁.1.2 (Prod.mk.inj heq).1).elim
      · exact Prod.ext (Subtype.ext (Prod.mk.inj heq).1) (Subtype.ext (Prod.mk.inj heq).2)
    have hcard_le := Finset.card_le_card_of_injOn f hf_mem hf_inj
    have hyx_mem : (y, x) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩
    have hA_card : (A.erase (y, x)).card + 1 = A.card := Finset.card_erase_add_one hyx_mem
    change A'.card + 1 ≤ A.card
    omega
  have hfvs_le : D.feedbackVertexNumber ≤ D'.feedbackVertexNumber := by
    obtain ⟨F', hF', hF'card⟩ := D'.exists_isFeedbackVertexSet_ncard_eq
    have hF : D.IsFeedbackVertexSet (Subtype.val '' F') := by
      rw [Digraph.isFeedbackVertexSet_iff] at hF' ⊢
      let F : Set V := Subtype.val '' F'
      have hpath : ∀ {a b : (Fᶜ : Set V)},
          TransGen (D.induce Fᶜ).Adj a b → (ha : a.1 ∈ S) →
          (b.1 = x ∧ ∃ hy : y ∈ (Fᶜ : Set V),
            ReflTransGen (D'.induce F'ᶜ).Adj
              ⟨⟨a.1, ha⟩, fun h ↦ a.2 ⟨_, h, rfl⟩⟩ ⟨⟨y, hyS⟩, fun h ↦ hy ⟨_, h, rfl⟩⟩) ∨
          (∃ hb : b.1 ∈ S,
            TransGen (D'.induce F'ᶜ).Adj
              ⟨⟨a.1, ha⟩, fun h ↦ a.2 ⟨_, h, rfl⟩⟩ ⟨⟨b.1, hb⟩, fun h ↦ b.2 ⟨_, h, rfl⟩⟩) := by
        intro a b hab
        induction hab with
        | @single c hac =>
          intro ha
          by_cases hcx : c.1 = x
          · have hcy : a.1 = y := unique_in_neighbor_of_eq_one hin hyx
              (hcx ▸ (Digraph.induce_adj (D := D) (S := Fᶜ)).mp hac)
            refine .inl ⟨hcx, hcy ▸ a.2, ?_⟩
            have haeq : (⟨⟨a.1, ha⟩, fun h ↦ a.2 ⟨_, h, rfl⟩⟩ : (F'ᶜ : Set S)) =
                ⟨⟨y, hyS⟩, fun h ↦ (hcy ▸ a.2) ⟨_, h, rfl⟩⟩ :=
              Subtype.ext (Subtype.ext hcy)
            exact haeq ▸ .refl
          · refine .inr ⟨hcx, .single (Digraph.induce_adj.mpr
              (show D'.Adj ⟨a.1, ha⟩ ⟨c.1, hcx⟩ from
                .inl ((Digraph.induce_adj (D := D) (S := Fᶜ)).mp hac)))⟩
        | @tail m c _ hmc ih =>
          intro ha
          rcases ih ha with ⟨hm, hyF, hpm⟩ | ⟨hm, hpm⟩
          · have hcz : c.1 = z := unique_out_neighbor_of_eq_one hout hxz
              (hm ▸ (Digraph.induce_adj (D := D) (S := Fᶜ)).mp hmc)
            refine .inr ⟨hcz ▸ hzS, ?_⟩
            have hyz_adj' : (D'.induce F'ᶜ).Adj
                ⟨⟨y, hyS⟩, fun h ↦ hyF ⟨_, h, rfl⟩⟩ ⟨⟨c.1, hcz ▸ hzS⟩, fun h ↦ c.2 ⟨_, h, rfl⟩⟩ :=
              Digraph.induce_adj.mpr (.inr ⟨rfl, hcz⟩)
            exact TransGen.tail'_iff.mpr ⟨_, hpm, hyz_adj'⟩
          · by_cases hcx : c.1 = x
            · have hmy : m.1 = y := unique_in_neighbor_of_eq_one hin hyx
                (hcx ▸ (Digraph.induce_adj (D := D) (S := Fᶜ)).mp hmc)
              refine .inl ⟨hcx, hmy ▸ m.2, ?_⟩
              have hmeq : (⟨⟨m.1, hm⟩, fun h ↦ m.2 ⟨_, h, rfl⟩⟩ : (F'ᶜ : Set S)) =
                  ⟨⟨y, hyS⟩, fun h ↦ (hmy ▸ m.2) ⟨_, h, rfl⟩⟩ :=
                Subtype.ext (Subtype.ext hmy)
              exact (hmeq ▸ hpm).to_reflTransGen
            · exact .inr ⟨hcx, hpm.tail (Digraph.induce_adj.mpr
                (show D'.Adj ⟨m.1, hm⟩ ⟨c.1, hcx⟩ from
                  .inl ((Digraph.induce_adj (D := D) (S := Fᶜ)).mp hmc)))⟩
      intro v hvv
      by_cases hvx : v.1 = x
      · obtain ⟨w, hvw, hwv⟩ := TransGen.head'_iff.mp hvv
        have hwz : w.1 = z := unique_out_neighbor_of_eq_one hout hxz
          (hvx ▸ (Digraph.induce_adj (D := D) (S := Fᶜ)).mp hvw)
        have hw_ne : w.1 ∈ S := hwz ▸ hzS
        have hww : TransGen (D.induce Fᶜ).Adj w w := TransGen.tail'_iff.mpr ⟨v, hwv, hvw⟩
        rcases hpath hww hw_ne with ⟨hbx, _⟩ | ⟨hb, hcyc⟩
        · exact (hw_ne hbx).elim
        · exact hF' _ hcyc
      · rcases hpath hvv hvx with ⟨hbx, _⟩ | ⟨hb, hcyc⟩
        · exact (hvx hbx).elim
        · exact hF' _ hcyc
    rw [← hF'card, ← Set.ncard_image_of_injective F' Subtype.val_injective]
    exact Digraph.feedbackVertexNumber_le_of_isFeedbackVertexSet hF
  have hcard_S := card_compl_singleton x
  have hlt := hmin.lt_seven_mul_fvs
  have hhD := claimA_hCount_eq_zero hmin
  dsimp only [S] at hcard_S hD'_bound hfvs_le hh_le harc_le
  omega

/-- If `x` has in-degree `1` with unique in-neighbour `y`, then inserting `y` into any feedback
vertex set of `D - {y, x}` yields a feedback vertex set of `D`. -/
lemma fvs_insert_of_in_degree_one {V : Type u} [Fintype V] {D : Digraph V}
    {x y : V} (hin : D.inDegree x = 1) (hyx : D.Adj y x) :
    D.feedbackVertexNumber ≤ (D.induce (({y, x} : Set V)ᶜ : Set V)).feedbackVertexNumber + 1 := by
  classical
  let D' := D.induce (({y, x} : Set V)ᶜ : Set V)
  obtain ⟨F', hF', hF'card⟩ := D'.exists_isFeedbackVertexSet_ncard_eq
  let F : Set V := insert y (Subtype.val '' F')
  have hF : D.IsFeedbackVertexSet F := by
    rw [Digraph.isFeedbackVertexSet_iff] at hF' ⊢
    have hno_in_x : ∀ a b : (Fᶜ : Set V), (D.induce Fᶜ).Adj a b → b.1 ≠ x := by
      intro a b hab hbx
      have ha_adj : D.Adj a.1 x := hbx ▸ (Digraph.induce_adj (D := D) (S := Fᶜ)).mp hab
      have hay : a.1 = y := unique_in_neighbor_of_eq_one hin hyx ha_adj
      exact a.2 (hay ▸ Set.mem_insert y _)
    have hmem_compl : ∀ {a : (Fᶜ : Set V)}, a.1 ≠ x → a.1 ∈ (({y, x} : Set V)ᶜ : Set V) :=
      fun {a} hax h ↦ h.elim (fun hay ↦ a.2 (hay ▸ Set.mem_insert y _)) hax
    have hlift : ∀ {a b : (Fᶜ : Set V)}, (hab : TransGen (D.induce Fᶜ).Adj a b) →
        (ha : a.1 ≠ x) →
        TransGen (D'.induce F'ᶜ).Adj
          ⟨⟨a.1, hmem_compl ha⟩, fun h ↦ a.2 (.inr ⟨_, h, rfl⟩)⟩
          ⟨⟨b.1, hmem_compl (fun hbx ↦ by
            cases hab with
            | single h => exact hno_in_x a b h hbx
            | tail _ h => exact hno_in_x _ b h hbx)⟩, fun h ↦ b.2 (.inr ⟨_, h, rfl⟩)⟩ := by
      intro a b hab
      induction hab with
      | @single c h =>
        intro ha
        have hc : c.1 ≠ x := hno_in_x a c h
        exact .single (Digraph.induce_adj.mpr (show D'.Adj ⟨a.1, hmem_compl ha⟩
          ⟨c.1, hmem_compl hc⟩ from Digraph.induce_adj.mpr
            ((Digraph.induce_adj (D := D) (S := Fᶜ)).mp h)))
      | @tail m c hma hmc ih =>
        intro ha
        have hm : m.1 ≠ x := by
          cases hma with
          | single h => exact hno_in_x a m h
          | tail _ h => exact hno_in_x _ m h
        have hc : c.1 ≠ x := hno_in_x m c hmc
        exact (ih ha).tail (Digraph.induce_adj.mpr (show D'.Adj ⟨m.1, hmem_compl hm⟩
          ⟨c.1, hmem_compl hc⟩ from Digraph.induce_adj.mpr
            ((Digraph.induce_adj (D := D) (S := Fᶜ)).mp hmc)))
    intro v hvv
    have hvx : v.1 ≠ x := by
      cases hvv with
      | single h => exact hno_in_x v v h
      | tail _ h => exact hno_in_x _ v h
    exact hF' _ (hlift hvv hvx)
  have hle_ncard : F.ncard ≤ F'.ncard + 1 := by
    refine (Set.ncard_insert_le y (Subtype.val '' F')).trans_eq ?_
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, add_comm]
  dsimp only [D'] at hF'card
  exact (Digraph.feedbackVertexNumber_le_of_isFeedbackVertexSet hF).trans (by omega)

private lemma boundaryFinset_subset_compl {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} {S : Finset V} (W : (D.induce (S : Set V)ᶜ).WCC) :
    boundaryFinset D (W.finset.image Subtype.val) ⊆ boundaryFinset D S := by
  classical
  let T : Finset V := W.finset.image Subtype.val
  intro p hp
  have hT_sub : T ⊆ Sᶜ := fun x hx ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_compl.mpr y.2
  rw [mem_boundaryFinset] at hp ⊢
  rcases hp with ⟨hab, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have h1Sc : p.1 ∈ Sᶜ := hT_sub h1
    by_cases hp2S : p.2 ∈ S
    · exact ⟨hab, .inr ⟨Finset.mem_compl.mp h1Sc, hp2S⟩⟩
    · obtain ⟨y₁, hy₁, hy₁eq⟩ := Finset.mem_image.mp h1
      have hy₂ : (⟨p.2, hp2S⟩ : ((S : Set V)ᶜ : Set V)) ∈ W.finset :=
        Digraph.WCC.mem_finset_of_adj_left hy₁ (Digraph.induce_adj.mpr (hy₁eq.symm ▸ hab))
      exact (h2 (Finset.mem_image.mpr ⟨⟨p.2, hp2S⟩, hy₂, rfl⟩)).elim
  · have h2Sc : p.2 ∈ Sᶜ := hT_sub h2
    by_cases hp1S : p.1 ∈ S
    · exact ⟨hab, .inl ⟨hp1S, Finset.mem_compl.mp h2Sc⟩⟩
    · obtain ⟨y₂, hy₂, hy₂eq⟩ := Finset.mem_image.mp h2
      have hy₁ : (⟨p.1, hp1S⟩ : ((S : Set V)ᶜ : Set V)) ∈ W.finset :=
        Digraph.WCC.mem_finset_of_adj_right hy₂ (Digraph.induce_adj.mpr (hy₂eq.symm ▸ hab))
      exact (h1 (Finset.mem_image.mpr ⟨⟨p.1, hp1S⟩, hy₁, rfl⟩)).elim

private lemma boundaryFinset_disjoint_wcc {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} {S : Finset V} {W₁ W₂ : (D.induce (S : Set V)ᶜ).WCC} (hne : W₁ ≠ W₂) :
    Disjoint (boundaryFinset D (W₁.finset.image Subtype.val))
      (boundaryFinset D (W₂.finset.image Subtype.val)) := by
  classical
  let T₁ : Finset V := W₁.finset.image Subtype.val
  let T₂ : Finset V := W₂.finset.image Subtype.val
  have hT₁_sub : T₁ ⊆ Sᶜ := fun x hx ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_compl.mpr y.2
  have hT₂_sub : T₂ ⊆ Sᶜ := fun x hx ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_compl.mpr y.2
  have hdisj : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_image.mp hx₂
    exact Finset.disjoint_left.mp (Digraph.WCC.disjoint_finset_of_ne hne)
      hy₁ ((Subtype.ext heq.symm : y₁ = y₂) ▸ hy₂)
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
  have hpS := mem_boundaryFinset.mp (boundaryFinset_subset_compl W₁ hp₁)
  rw [mem_boundaryFinset] at hp₁ hp₂
  rcases hpS.2 with ⟨hp1S, _⟩ | ⟨_, hp2S⟩
  · have hp2_T₁ : p.2 ∈ T₁ := hp₁.2.elim
      (fun h ↦ ((Finset.mem_compl.mp (hT₁_sub h.1)) hp1S).elim) (fun h ↦ h.2)
    have hp2_T₂ : p.2 ∈ T₂ := hp₂.2.elim
      (fun h ↦ ((Finset.mem_compl.mp (hT₂_sub h.1)) hp1S).elim) (fun h ↦ h.2)
    exact Finset.disjoint_left.mp hdisj hp2_T₁ hp2_T₂
  · have hp1_T₁ : p.1 ∈ T₁ := hp₁.2.elim
      (fun h ↦ h.1) (fun h ↦ ((Finset.mem_compl.mp (hT₁_sub h.2)) hp2S).elim)
    have hp1_T₂ : p.1 ∈ T₂ := hp₂.2.elim
      (fun h ↦ h.1) (fun h ↦ ((Finset.mem_compl.mp (hT₂_sub h.2)) hp2S).elim)
    exact Finset.disjoint_left.mp hdisj hp1_T₁ hp1_T₂

/-- In Subclaim E.2, when `d(x) = 2`, `d^-(x) = 1` with `y → x`, and `d(y) = 4`, deleting `{y, x}`
from `D` yields a digraph in `InClassH`. -/
theorem subclaimE2_induce_compl_yx {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {x y : V} (hx_deg : D.totalDegree x = 2)
    (hin : D.inDegree x = 1) (hyx : D.Adj y x) (hy_deg : D.totalDegree y = 4) :
    InClassH (D.induce (({y, x} : Set V)ᶜ : Set V)) := by
  classical
  have hy_ne : y ≠ x := hmin.isLoopless.ne_of_adj hyx
  let S : Finset V := {y, x}
  let PS : Set V := (S : Set V)
  let D' := D.induce PSᶜ
  have hS_set : PS = {y, x} := by simp [PS, S]
  have hD'_iso : D'.Iso (D.induce (({y, x} : Set V)ᶜ : Set V)) :=
    isoInduceOfEq D (by rw [hS_set])
  have h_arc_S : (D.induce PS).arcCount = 1 := by
    rw [Digraph.arcCount_eq_card_filter]
    have huniq : (Finset.univ.filter fun p : PS × PS ↦
        (D.induce PS).Adj p.1 p.2) =
        {(⟨y, by simp [PS, S]⟩, ⟨x, by simp [PS, S]⟩)} := by
      ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.induce_adj,
        Finset.mem_singleton, Prod.mk.injEq, Subtype.mk.injEq]
      simp only [PS, S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      refine ⟨fun hab ↦ ?_, fun ⟨ha', hb'⟩ ↦ ha'.symm ▸ hb'.symm ▸ hyx⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hmin.isLoopless _ hab).elim
      · exact ⟨rfl, rfl⟩
      · exact (hmin.isOriented.not_adj_symm hyx hab).elim
      · exact (hmin.isLoopless _ hab).elim
    rw [huniq, Finset.card_singleton]
  have hsum_deg_S : ∑ v : PS, (D.induce PS).totalDegree v = 2 := by
    rw [(D.induce PS).sum_totalDegree_eq_two_mul_arcCount, h_arc_S]
  have hsum_deg_D : ∑ v : PS, D.totalDegree v.1 = 6 := by
    have hcoe : ∑ v : PS, D.totalDegree v.1 = ∑ v ∈ S, D.totalDegree v :=
      Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ v.2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hcoe, show S = {y, x} from rfl, Finset.sum_pair hy_ne, hy_deg, hx_deg]
  have hle_S : ∀ v : PS, (D.induce PS).totalDegree v ≤ D.totalDegree v.1 :=
    fun v ↦ D.totalDegree_induce_le PS v
  have hbd_eq : D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S = 4 := by
    rw [← sum_totalDegree_sub_induce_eq_arcCountBetween D S]
    have hsplit : (∑ v : PS, (D.totalDegree v.1 - (D.induce PS).totalDegree v)) +
        ∑ v : PS, (D.induce PS).totalDegree v =
        ∑ v : PS, D.totalDegree v.1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hle_S v)
    dsimp only [PS] at hsplit hsum_deg_S hsum_deg_D
    omega
  have harc_split := arcCount_eq_induce_add_boundary D S
  have hh_le : hCount D' ≤ 1 := hCount_induce_compl_le_one_of_boundary_le_five hmin (by omega)
  have hcard_D' : Fintype.card (PSᶜ : Set V) + 2 = Fintype.card V := by
    have := card_compl_pair hy_ne
    have heq : (PSᶜ : Set V) = (({y, x} : Set V)ᶜ : Set V) := by rw [hS_set]
    simpa [heq] using this
  have hD'_lt : Fintype.card (PSᶜ : Set V) < Fintype.card V := by omega
  have hD'_bound := hmin.bound_of_lt hD'_lt (hmin.isOriented.induce _)
    ((Digraph.maxTotalDegree_induce_le D _).trans hmin.maxTotalDegree_le)
  have hfvs_le : D.feedbackVertexNumber ≤ D'.feedbackVertexNumber + 1 := by
    simpa [D', hD'_iso.feedbackVertexNumber_eq] using fvs_insert_of_in_degree_one hin hyx
  have hh_pos : hCount D' = 1 := by
    by_contra hne
    have h0 : hCount D' = 0 := by omega
    have hlt := hmin.lt_seven_mul_fvs
    have hhD := claimA_hCount_eq_zero hmin
    dsimp only [PS] at h_arc_S
    dsimp only [D', PS] at hcard_D' hD'_bound hfvs_le h0
    omega
  have hconn : D'.toSimpleGraphInclusive.Connected := by
    have : Fintype D'.WCC := Fintype.ofFinite _
    have hW1_ex : ∃ W₁ : D'.WCC, InClassH (D'.induce W₁.carrier) := by
      by_contra hno; push Not at hno
      have h0 : hCount D' = 0 := by
        rw [hCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro W _; exact hno W
      omega
    obtain ⟨W₁, hW₁⟩ := hW1_ex
    obtain ⟨a₀, ha₀⟩ := W₁.carrier_nonempty
    have : Nonempty ((S : Set V)ᶜ : Set V) := ⟨a₀⟩
    refine ⟨fun a b ↦ ?_⟩
    rw [← Digraph.toWCC_eq_iff_reachable]
    by_contra hne_ab
    have hW2_ex : ∃ W₂ : D'.WCC, W₂ ≠ W₁ := by
      by_cases h1 : D'.toWCC a = W₁
      · exact ⟨D'.toWCC b, fun h ↦ hne_ab (h1.trans h.symm)⟩
      · exact ⟨D'.toWCC a, h1⟩
    obtain ⟨W₂, hW2_ne⟩ := hW2_ex
    let T₁ : Finset V := W₁.finset.image Subtype.val
    let T₂ : Finset V := W₂.finset.image Subtype.val
    have hT₁_set : (T₁ : Set V) = Subtype.val '' W₁.carrier := by
      ext v; simp [T₁, Digraph.WCC.coe_finset]
    have hT₁_inH : InClassH (D.induce (T₁ : Set V)) :=
      hW₁.iso ((isoInduceSubtypeImage D _ W₁.carrier).trans (isoInduceOfEq D hT₁_set.symm))
    have h3 := claimC_three_le_boundary_arcs hmin hT₁_inH
    have hT₂_ne : T₂.Nonempty := by
      obtain ⟨w, hw⟩ := W₂.finset_nonempty; exact ⟨w.1, Finset.mem_image_of_mem _ hw⟩
    have hT₂_nu : T₂ ≠ Finset.univ := fun huniv ↦ by
      have hy_mem : y ∈ T₂ := huniv ▸ Finset.mem_univ y
      obtain ⟨w, _, hwy⟩ := Finset.mem_image.mp hy_mem
      exact w.2 (hwy ▸ hS_set ▸ Or.inl rfl)
    have h2 := claimA_two_le_boundary_arcs hmin hT₂_ne hT₂_nu
    have hsum_le := Finset.card_le_card (Finset.union_subset
      (boundaryFinset_subset_compl W₁) (boundaryFinset_subset_compl W₂))
    rw [Finset.card_union_of_disjoint (boundaryFinset_disjoint_wcc hW2_ne.symm),
      boundaryFinset_card, boundaryFinset_card, boundaryFinset_card] at hsum_le
    dsimp only [T₁, T₂] at h3 h2
    omega
  exact ((hCount_eq_one_iff_of_connected hconn).mp hh_pos).iso hD'_iso

private instance instDecidableRelH1Adj' : DecidableRel H1.Adj :=
  fun u v ↦ decidable_of_iff' _ (H1_adj u v)
private instance instDecidableRelH2Adj' : DecidableRel H2.Adj :=
  fun u v ↦ decidable_of_iff' _ (H2_adj u v)
private instance instDecidableRelH3Adj' : DecidableRel H3.Adj :=
  fun u v ↦ decidable_of_iff' _ (H3_adj u v)

private lemma H1_step_exists (i : Fin 3) : ∃ j : Fin 3, H1.Adj i j := by fin_cases i <;> decide
private lemma H2_step_exists (i : Fin 5) : ∃ j : Fin 5, H2.Adj i j := by fin_cases i <;> decide
private lemma H3_step_exists (i : Fin 5) : ∃ j : Fin 5, H3.Adj i j := by fin_cases i <;> decide

/-- Explicit arc `0 → 1` of `H2`. -/
lemma H2_adj_01 : H2.Adj 0 1 := by decide
/-- Explicit arc `1 → 2` of `H2`. -/
lemma H2_adj_12 : H2.Adj 1 2 := by decide
/-- Explicit arc `2 → 0` of `H2`. -/
lemma H2_adj_20 : H2.Adj 2 0 := by decide
/-- Explicit arc `0 → 3` of `H2`. -/
lemma H2_adj_03 : H2.Adj 0 3 := by decide
/-- Explicit arc `3 → 4` of `H2`. -/
lemma H2_adj_34 : H2.Adj 3 4 := by decide
/-- Explicit arc `4 → 2` of `H2`. -/
lemma H2_adj_42 : H2.Adj 4 2 := by decide
/-- Explicit arc `4 → 0` of `H2`. -/
lemma H2_adj_40 : H2.Adj 4 0 := by decide

/-- Splitting a nontrivial reachability path either through a vertex `y` or avoiding `y`. -/
lemma transGen_split_avoiding {α : Type*} (r : α → α → Prop) (y : α) {a b : α}
    (hab : TransGen r a b) (ha : a ≠ y) (hb : b ≠ y) :
    (ReflTransGen r a y ∧ ReflTransGen r y b) ∨
      TransGen (fun u v ↦ r u v ∧ u ≠ y ∧ v ≠ y) a b := by
  induction hab with
  | @single c h => exact .inr (.single ⟨h, ha, hb⟩)
  | @tail m c hma hmc ih =>
    by_cases hm : m = y
    · subst hm; exact .inl ⟨hma.to_reflTransGen, ReflTransGen.single hmc⟩
    · rcases ih hm with ⟨hay, hym⟩ | htrans
      · exact .inl ⟨hay, hym.tail hmc⟩
      · exact .inr (htrans.tail ⟨hmc, hm, hb⟩)

/-- Every vertex of a digraph in `InClassH` lies on a directed cycle. -/
lemma inClassH_transGen_self {W : Type u} {E : Digraph W} (hE : InClassH E) (v : W) :
    TransGen E.Adj v v := by
  have hlift : ∀ {A : Digraph (E.toSCC v).carrier} (φ : A.Iso H1 ⊕ A.Iso H2 ⊕ A.Iso H3),
      ∀ u : (E.toSCC v).carrier, TransGen A.Adj u u := by
    intro A φ u
    rcases φ with φ | φ | φ
    · obtain ⟨j, hj⟩ := H1_step_exists (φ u)
      have htg : TransGen H1.Adj (φ u) (φ u) :=
        TransGen.head'_iff.mpr ⟨j, hj, H1_isStronglyConnected j (φ u)⟩
      have back : ∀ {x y : Fin 3}, TransGen H1.Adj x y → TransGen A.Adj (φ.symm x) (φ.symm y) := by
        intro x y hxy; induction hxy with
        | single h => exact .single (φ.symm.map_rel_iff.mpr h)
        | tail _ h ih => exact ih.tail (φ.symm.map_rel_iff.mpr h)
      simpa using back htg
    · obtain ⟨j, hj⟩ := H2_step_exists (φ u)
      have htg : TransGen H2.Adj (φ u) (φ u) :=
        TransGen.head'_iff.mpr ⟨j, hj, H2_isStronglyConnected j (φ u)⟩
      have back : ∀ {x y : Fin 5}, TransGen H2.Adj x y → TransGen A.Adj (φ.symm x) (φ.symm y) := by
        intro x y hxy; induction hxy with
        | single h => exact .single (φ.symm.map_rel_iff.mpr h)
        | tail _ h ih => exact ih.tail (φ.symm.map_rel_iff.mpr h)
      simpa using back htg
    · obtain ⟨j, hj⟩ := H3_step_exists (φ u)
      have htg : TransGen H3.Adj (φ u) (φ u) :=
        TransGen.head'_iff.mpr ⟨j, hj, H3_isStronglyConnected j (φ u)⟩
      have back : ∀ {x y : Fin 5}, TransGen H3.Adj x y → TransGen A.Adj (φ.symm x) (φ.symm y) := by
        intro x y hxy; induction hxy with
        | single h => exact .single (φ.symm.map_rel_iff.mpr h)
        | tail _ h ih => exact ih.tail (φ.symm.map_rel_iff.mpr h)
      simpa using back htg
  have ht : TransGen (E.induce (E.toSCC v).carrier).Adj ⟨v, rfl⟩ ⟨v, rfl⟩ := by
    rcases hE.scc_iso (E.toSCC v) with h1 | h2 | h3
    · obtain ⟨φ⟩ := h1; exact hlift (.inl φ) ⟨v, rfl⟩
    · obtain ⟨φ⟩ := h2; exact hlift (.inr (.inl φ)) ⟨v, rfl⟩
    · obtain ⟨φ⟩ := h3; exact hlift (.inr (.inr φ)) ⟨v, rfl⟩
  have hdown : ∀ {a b : (E.toSCC v).carrier},
      TransGen (E.induce (E.toSCC v).carrier).Adj a b → TransGen E.Adj a.1 b.1 := by
    intro a b hab; induction hab with
    | single h => exact .single (Digraph.induce_adj.mp h)
    | tail _ h ih => exact ih.tail (Digraph.induce_adj.mp h)
  exact hdown ht

/-- Cyclic step property for `H1` starting at any vertex `i : Fin 3`. -/
lemma H1_cycle_step (i : Fin 3) :
    H1.Adj i (i + 1) ∧ H1.Adj (i + 1) (i + 2) ∧ H1.Adj (i + 2) i ∧
      i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by
  fin_cases i <;> decide

/-- Given `H1.Adj u v` on three distinct vertices `u, v, w : Fin 3`, we get `v → w → u`. -/
lemma H1_third_arc {u v w : Fin 3} (hne1 : u ≠ v) (hne2 : u ≠ w) (hne3 : v ≠ w)
    (huv : H1.Adj u v) : H1.Adj v w ∧ H1.Adj w u := by
  fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all [H1_adj]

/-- Every `k : Fin 3` equals `i`, `i + 1`, or `i + 2`. -/
lemma fin3_eq_shift (i k : Fin 3) : k = i ∨ k = i + 1 ∨ k = i + 2 := by
  fin_cases i <;> fin_cases k <;> decide

/-- Element of `Fin 5` different from `0, 1, 2` is `3` or `4`. -/
lemma fin5_eq_34 {k : Fin 5} (h0 : k ≠ 0) (h1 : k ≠ 1) (h2 : k ≠ 2) :
    k = 3 ∨ k = 4 := by fin_cases k <;> simp_all

/-- Element of `Fin 5` different from `1, 3, 4` is `0` or `2`. -/
lemma fin5_eq_02 {k : Fin 5} (h1 : k ≠ 1) (h3 : k ≠ 3) (h4 : k ≠ 4) :
    k = 0 ∨ k = 2 := by fin_cases k <;> simp_all

/-- Map `ReflTransGen` along an implication of relations. -/
lemma lift_rtg_first {α : Type*} {r s : α → α → Prop} (h : ∀ {a b}, r a b → s a b)
    {a b : α} (hab : ReflTransGen r a b) : ReflTransGen s a b := by
  induction hab with
  | refl => exact .refl
  | tail _ hxy ih => exact ih.tail (h hxy)

/-- Injectivity helper for a `Fin 5 → V` tuple with pairwise distinct entries. -/
lemma fin5_fun_inj {V : Type u} (g : Fin 5 → V)
    (h01 : g 0 ≠ g 1) (h02 : g 0 ≠ g 2) (h03 : g 0 ≠ g 3) (h04 : g 0 ≠ g 4)
    (h12 : g 1 ≠ g 2) (h13 : g 1 ≠ g 3) (h14 : g 1 ≠ g 4)
    (h23 : g 2 ≠ g 3) (h24 : g 2 ≠ g 4) (h34 : g 3 ≠ g 4) : Injective g := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first
    | rfl | exact (h01 hab).elim | exact (h02 hab).elim | exact (h03 hab).elim
    | exact (h04 hab).elim | exact (h12 hab).elim | exact (h13 hab).elim | exact (h14 hab).elim
    | exact (h23 hab).elim | exact (h24 hab).elim | exact (h34 hab).elim
    | exact (h01 hab.symm).elim | exact (h02 hab.symm).elim | exact (h03 hab.symm).elim
    | exact (h04 hab.symm).elim | exact (h12 hab.symm).elim | exact (h13 hab.symm).elim
    | exact (h14 hab.symm).elim | exact (h23 hab.symm).elim | exact (h24 hab.symm).elim
    | exact (h34 hab.symm).elim

private lemma bijective_of_fin5_tuple {V : Type u} {S : Finset V} {g : Fin 5 → V}
    (hinj : Injective g) (hmem : ∀ k : Fin 5, g k ∈ (S : Set V))
    (hbij : ∀ w ∈ (S : Set V), ∃ k : Fin 5, g k = w) :
    Bijective (fun k : Fin 5 ↦ (⟨g k, hmem k⟩ : (S : Set V))) :=
  ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
   fun ⟨w, hw⟩ ↦ let ⟨k, hk⟩ := hbij w hw; ⟨k, Subtype.ext hk⟩⟩

/-- Construct an isomorphism `H2.Iso (D.induce S)` from an explicit 5-vertex enumeration. -/
noncomputable def H2_iso_of_finset {V : Type u} {D : Digraph V}
    (hor : D.IsOriented) {S : Finset V} {g : Fin 5 → V} (hinj : Injective g)
    (hmem : ∀ k : Fin 5, g k ∈ (S : Set V))
    (hbij : ∀ w ∈ (S : Set V), ∃ k : Fin 5, g k = w)
    (h01 : D.Adj (g 0) (g 1)) (h12 : D.Adj (g 1) (g 2)) (h20 : D.Adj (g 2) (g 0))
    (h34 : D.Adj (g 3) (g 4)) (h40 : D.Adj (g 4) (g 0)) (h03 : D.Adj (g 0) (g 3))
    (h42 : D.Adj (g 4) (g 2)) (h23 : D.Adj (g 2) (g 3))
    (hn13 : ¬ D.Adj (g 1) (g 3)) (hn31 : ¬ D.Adj (g 3) (g 1))
    (hn14 : ¬ D.Adj (g 1) (g 4)) (hn41 : ¬ D.Adj (g 4) (g 1)) :
    H2.Iso (D.induce (S : Set V)) :=
  { toEquiv := Equiv.ofBijective (fun k ↦ ⟨g k, hmem k⟩) (bijective_of_fin5_tuple hinj hmem hbij)
    map_rel_iff' := by
      intro a b
      rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, Digraph.induce_adj]
      symm
      rw [H2_adj]
      fin_cases a <;> fin_cases b
      · exact iff_of_false (by decide) (hor.isLoopless _)
      · exact iff_of_true (by decide) h01
      · exact iff_of_false (by decide) (hor.not_adj_symm h20)
      · exact iff_of_true (by decide) h03
      · exact iff_of_false (by decide) (hor.not_adj_symm h40)
      · exact iff_of_false (by decide) (hor.not_adj_symm h01)
      · exact iff_of_false (by decide) (hor.isLoopless _)
      · exact iff_of_true (by decide) h12
      · exact iff_of_false (by decide) hn13
      · exact iff_of_false (by decide) hn14
      · exact iff_of_true (by decide) h20
      · exact iff_of_false (by decide) (hor.not_adj_symm h12)
      · exact iff_of_false (by decide) (hor.isLoopless _)
      · exact iff_of_true (by decide) h23
      · exact iff_of_false (by decide) (hor.not_adj_symm h42)
      · exact iff_of_false (by decide) (hor.not_adj_symm h03)
      · exact iff_of_false (by decide) hn31
      · exact iff_of_false (by decide) (hor.not_adj_symm h23)
      · exact iff_of_false (by decide) (hor.isLoopless _)
      · exact iff_of_true (by decide) h34
      · exact iff_of_true (by decide) h40
      · exact iff_of_false (by decide) hn41
      · exact iff_of_true (by decide) h42
      · exact iff_of_false (by decide) (hor.not_adj_symm h34)
      · exact iff_of_false (by decide) (hor.isLoopless _) }

/-- Vertex-level action of `H2_iso_of_finset`. -/
lemma H2_iso_of_finset_apply_val {V : Type u} {D : Digraph V}
    (hor : D.IsOriented) {S : Finset V} {g : Fin 5 → V} (hinj : Injective g)
    (hmem : ∀ k : Fin 5, g k ∈ (S : Set V))
    (hbij : ∀ w ∈ (S : Set V), ∃ k : Fin 5, g k = w)
    (h01 : D.Adj (g 0) (g 1)) (h12 : D.Adj (g 1) (g 2)) (h20 : D.Adj (g 2) (g 0))
    (h34 : D.Adj (g 3) (g 4)) (h40 : D.Adj (g 4) (g 0)) (h03 : D.Adj (g 0) (g 3))
    (h42 : D.Adj (g 4) (g 2)) (h23 : D.Adj (g 2) (g 3))
    (hn13 : ¬ D.Adj (g 1) (g 3)) (hn31 : ¬ D.Adj (g 3) (g 1))
    (hn14 : ¬ D.Adj (g 1) (g 4)) (hn41 : ¬ D.Adj (g 4) (g 1)) (k : Fin 5) :
    (H2_iso_of_finset hor hinj hmem hbij h01 h12 h20 h34 h40 h03 h42 h23
      hn13 hn31 hn14 hn41 k).1 = g k := by
  simp [H2_iso_of_finset]

/-- Deletion of the degree-2 vertex `1` from `H2` leaves a strongly connected digraph. -/
lemma H2_compl_one_stronglyConnected :
    (H2.induce (({1} : Set (Fin 5))ᶜ : Set (Fin 5))).IsStronglyConnected := by
  let G := H2.induce (({1} : Set (Fin 5))ᶜ : Set (Fin 5))
  have h20 : G.Adj ⟨2, by decide⟩ ⟨0, by decide⟩ := Digraph.induce_adj.mpr H2_adj_20
  have h03 : G.Adj ⟨0, by decide⟩ ⟨3, by decide⟩ := Digraph.induce_adj.mpr H2_adj_03
  have h34 : G.Adj ⟨3, by decide⟩ ⟨4, by decide⟩ := Digraph.induce_adj.mpr H2_adj_34
  have h42 : G.Adj ⟨4, by decide⟩ ⟨2, by decide⟩ := Digraph.induce_adj.mpr H2_adj_42
  intro ⟨a, ha⟩ ⟨b, hb⟩
  have h03r : ReflTransGen G.Adj ⟨0, by decide⟩ ⟨3, by decide⟩ := ReflTransGen.single h03
  have h04r : ReflTransGen G.Adj ⟨0, by decide⟩ ⟨4, by decide⟩ := h03r.tail h34
  have h02r : ReflTransGen G.Adj ⟨0, by decide⟩ ⟨2, by decide⟩ := h04r.tail h42
  have h32r : ReflTransGen G.Adj ⟨3, by decide⟩ ⟨2, by decide⟩ := (ReflTransGen.single h34).tail h42
  have h30r : ReflTransGen G.Adj ⟨3, by decide⟩ ⟨0, by decide⟩ := h32r.tail h20
  have h40r : ReflTransGen G.Adj ⟨4, by decide⟩ ⟨0, by decide⟩ := (ReflTransGen.single h42).tail h20
  have h43r : ReflTransGen G.Adj ⟨4, by decide⟩ ⟨3, by decide⟩ := h40r.tail h03
  have h23r : ReflTransGen G.Adj ⟨2, by decide⟩ ⟨3, by decide⟩ := (ReflTransGen.single h20).tail h03
  have h24r : ReflTransGen G.Adj ⟨2, by decide⟩ ⟨4, by decide⟩ := h23r.tail h34
  fin_cases a <;> fin_cases b <;> dsimp only
  all_goals first
    | exact (ha rfl).elim | exact (hb rfl).elim | exact .refl
    | exact ReflTransGen.single h20 | exact ReflTransGen.single h03 | exact ReflTransGen.single h34
    | exact ReflTransGen.single h42 | exact h04r | exact h02r | exact h32r | exact h30r
    | exact h40r | exact h43r | exact h23r | exact h24r

/-- Deleting `{a, b}` from `D` drops the total degree of `z` by `2` when `b → z → a`. -/
lemma totalDegree_compl_pair_eq_two {V : Type u} [Fintype V] {D : Digraph V}
    (hor : D.IsOriented) {a b z : V} (haz : a ≠ z) (hbz : b ≠ z)
    [Fintype (({a, b} : Set V)ᶜ : Set V)]
    (hdeg : D.totalDegree z = 4) (h1 : D.Adj b z) (h2 : D.Adj z a) :
    (D.induce (({a, b} : Set V)ᶜ : Set V)).totalDegree ⟨z, fun h ↦ h.elim haz.symm hbz.symm⟩ =
      2 := by
  classical
  let S : Set V := ({a, b} : Set V)ᶜ
  let hz : z ∈ S := fun h ↦ h.elim haz.symm hbz.symm
  have hout : (D.induce S).outNeighborSet ⟨z, hz⟩ = Subtype.val ⁻¹' (D.outNeighborSet z \ {a}) := by
    ext ⟨w, hw⟩; simp only [Digraph.mem_outNeighborSet_iff, Digraph.induce_adj, Set.mem_preimage,
      Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨h, fun hwa ↦ hw (hwa ▸ Or.inl rfl)⟩, fun ⟨h, _⟩ ↦ h⟩
  have hin : (D.induce S).inNeighborSet ⟨z, hz⟩ = Subtype.val ⁻¹' (D.inNeighborSet z \ {b}) := by
    ext ⟨w, hw⟩; simp only [Digraph.mem_inNeighborSet_iff, Digraph.induce_adj, Set.mem_preimage,
      Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨h, fun hwb ↦ hw (hwb ▸ Or.inr rfl)⟩, fun ⟨h, _⟩ ↦ h⟩
  have hco_out :
      Subtype.val '' ((D.induce S).outNeighborSet ⟨z, hz⟩) = D.outNeighborSet z \ {a} := by
    ext w; simp only [hout, Set.mem_image, Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff,
      Subtype.exists]
    refine ⟨fun ⟨_, _, hw, rfl⟩ ↦ hw, fun ⟨hzw, hwa⟩ ↦ ?_⟩
    refine ⟨w, fun h ↦ h.elim hwa (fun hwb ↦ hor.not_adj_symm h1 (hwb ▸ hzw)), ⟨hzw, hwa⟩, rfl⟩
  have hco_in : Subtype.val '' ((D.induce S).inNeighborSet ⟨z, hz⟩) = D.inNeighborSet z \ {b} := by
    ext w; simp only [hin, Set.mem_image, Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff,
      Subtype.exists]
    refine ⟨fun ⟨_, _, hw, rfl⟩ ↦ hw, fun ⟨hwz, hwb⟩ ↦ ?_⟩
    refine ⟨w, fun h ↦ h.elim (fun hwa ↦ hor.not_adj_symm h2 (hwa ▸ hwz)) hwb, ⟨hwz, hwb⟩, rfl⟩
  have hod : (D.induce S).outDegree ⟨z, hz⟩ + 1 = D.outDegree z := by
    rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard,
      ← Set.ncard_image_of_injective _ Subtype.val_injective, hco_out,
      Set.ncard_sdiff (Set.singleton_subset_iff.mpr h2) (Set.toFinite _), Set.ncard_singleton]
    have hpos : 1 ≤ (D.outNeighborSet z).ncard := by
      rw [← Set.ncard_singleton a]
      exact Set.ncard_le_ncard (Set.singleton_subset_iff.mpr h2) (Set.toFinite _)
    omega
  have hid : (D.induce S).inDegree ⟨z, hz⟩ + 1 = D.inDegree z := by
    rw [Digraph.inDegree_eq_ncard, Digraph.inDegree_eq_ncard,
      ← Set.ncard_image_of_injective _ Subtype.val_injective, hco_in,
      Set.ncard_sdiff (Set.singleton_subset_iff.mpr h1) (Set.toFinite _), Set.ncard_singleton]
    have hpos : 1 ≤ (D.inNeighborSet z).ncard := by
      rw [← Set.ncard_singleton b]
      exact Set.ncard_le_ncard (Set.singleton_subset_iff.mpr h1) (Set.toFinite _)
    omega
  dsimp only [S] at hod hid
  rw [Digraph.totalDegree_def] at hdeg ⊢
  omega

end SubclaimE1

end Papers.arxiv_2512_01676
