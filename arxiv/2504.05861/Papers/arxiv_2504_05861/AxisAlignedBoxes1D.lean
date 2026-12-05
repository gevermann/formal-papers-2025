module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: 1D Linear-Size 3-Hop Spanners and Slab Decomposition Helpers (`arXiv:2504.05861`)

This module formalizes:
1. A linear-size (`≤ 2 |P| + |I|`) 3-hop spanner for 1D point-interval incidence graphs via
   greedy stabbing blocks, yielding a `≤ 3 (|U| + |V|)` 3-hop spanner for 1D bipartite interval
   intersection graphs.
2. Median splitting and slab case-analysis helpers for the $d$-dimensional slab recursion in
   `Papers.arxiv_2504_05861.AxisAlignedBoxes`.

## Main results

* `exists_threeHopSpanner_point_interval_1d`: linear-size 3-hop spanner for 1D point-interval
  incidence graphs.
* `exists_threeHopSpanner_intervals_1d`: linear-size 3-hop spanner for 1D bipartite interval
  intersection graphs.
* `slabEndpointCount`, `nat_log_two_div_two_add_one`: slab-recursion endpoint counter and
  logarithmic halving bound.
-/

public section

namespace Papers.arxiv_2504_05861

open SimpleGraph

/-! ### 1. 1D Linear-Size 3-Hop Spanners for Point-Interval & Interval Graphs -/

/-- Helper: building a bipartite subgraph from a `Finset (U × V)` of cross-edges and bounding its
`edgeSet.ncard` by the finset cardinality. -/
private def bipartiteFromFinset {U V : Type*} (E : Finset (U × V)) : SimpleGraph (U ⊕ V) :=
  bipartiteGraph fun u v ↦ (u, v) ∈ E

private lemma bipartiteFromFinset_edgeSet_ncard_le {U V : Type*}
    (E : Finset (U × V)) :
    (bipartiteFromFinset E).edgeSet.ncard ≤ E.card := by
  classical
  let f : U × V → Sym2 (U ⊕ V) := fun p ↦ s(Sum.inl p.1, Sum.inr p.2)
  have hsub : (bipartiteFromFinset E).edgeSet ⊆ (E.image f : Set (Sym2 (U ⊕ V))) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeSet, Finset.mem_coe, Finset.mem_image, f] at he ⊢
      rcases x with u | v <;> rcases y with u' | v'
      · exact he.elim
      · exact ⟨(u, v'), he, rfl⟩
      · exact ⟨(u', v), he, Sym2.eq_swap⟩
      · exact he.elim
  calc (bipartiteFromFinset E).edgeSet.ncard
      ≤ ((E.image f : Finset (Sym2 (U ⊕ V))) : Set (Sym2 (U ⊕ V))).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (E.image f).card := Set.ncard_coe_finset _
    _ ≤ E.card := Finset.card_image_le

/-- **1D Point-Interval 3-Hop Spanner** (greedy stabbing induction): for any finite sets `S` of
points `x : U → ℝ` and `I` of closed intervals `[lo v, hi v]`, the point-interval incidence graph
admits a 3-hop spanner `H` with at most `2 * S.card + I.card` edges such that if `a ∈ S` is the
strictly unique minimizer of `x` on `S`, then `H` contains every direct edge `(a, v)` for `v ∈ I`
containing `x a`. -/
theorem exists_threeHopSpanner_point_interval_1d {U V : Type*}
    (x : U → ℝ) (lo hi : V → ℝ) (S : Finset U) (I : Finset V) :
    ∃ H : SimpleGraph (U ⊕ V),
      IsHopSpanner
        (bipartiteGraph fun u v ↦ u ∈ S ∧ v ∈ I ∧ lo v ≤ x u ∧ x u ≤ hi v) 3 H ∧
      H.edgeSet.ncard ≤ 2 * S.card + I.card ∧
      (∀ a ∈ S, (∀ u ∈ S, u ≠ a → x a < x u) →
        ∀ v ∈ I, lo v ≤ x a → x a ≤ hi v → H.Adj (Sum.inl a) (Sum.inr v)) := by
  classical
  -- Strong induction on S.card
  suffices hmain : ∀ k : ℕ, ∀ (S : Finset U) (I : Finset V), S.card = k →
      ∃ H : SimpleGraph (U ⊕ V),
        IsHopSpanner
          (bipartiteGraph fun u v ↦ u ∈ S ∧ v ∈ I ∧ lo v ≤ x u ∧ x u ≤ hi v) 3 H ∧
        H.edgeSet.ncard ≤ 2 * S.card + I.card ∧
        (∀ a ∈ S, (∀ u ∈ S, u ≠ a → x a < x u) →
          ∀ v ∈ I, lo v ≤ x a → x a ≤ hi v → H.Adj (Sum.inl a) (Sum.inr v)) from
    hmain S.card S I rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S I hScard
    by_cases hS : S.Nonempty
    · obtain ⟨a, haS, ha_min⟩ := Finset.exists_min_image S x hS
      let Ia : Finset V := I.filter fun v ↦ lo v ≤ x a ∧ x a ≤ hi v
      by_cases hIa : Ia.Nonempty
      · -- Pick interval v_a ∈ Ia maximizing hi
        obtain ⟨va, hvaIa, hva_max⟩ := Finset.exists_max_image Ia hi hIa
        have hvaI : va ∈ I := (Finset.mem_filter.mp hvaIa).1
        have hva_hit : lo va ≤ x a ∧ x a ≤ hi va := (Finset.mem_filter.mp hvaIa).2
        let B : Finset U := S.filter fun u ↦ x u ≤ hi va
        have haB : a ∈ B := Finset.mem_filter.mpr ⟨haS, hva_hit.2⟩
        have hB_sub : B ⊆ S := Finset.filter_subset _ _
        let Irem : Finset V := I \ Ia
        let Iin : Finset V := Irem.filter fun v ↦ hi v ≤ hi va
        let Icross : Finset V := Irem.filter fun v ↦ hi va < hi v
        have hIpart : Ia.card + Iin.card + Icross.card = I.card := by
          have hIa_sub : Ia ⊆ I := Finset.filter_subset _ _
          have h1 : Iin.card + Icross.card = Irem.card := by
            have hdisj : Disjoint Iin Icross := by
              rw [Finset.disjoint_left]
              intro v hv1 hv2
              have hle := (Finset.mem_filter.mp hv1).2
              have hlt := (Finset.mem_filter.mp hv2).2
              linarith
            have hun : Iin ∪ Icross = Irem := by
              ext v
              simp only [Finset.mem_union, Iin, Icross, Finset.mem_filter]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro h
                rcases le_or_gt (hi v) (hi va) with hle | hgt
                · exact Or.inl ⟨h, hle⟩
                · exact Or.inr ⟨h, hgt⟩
            rw [← Finset.card_union_of_disjoint hdisj, hun]
          have h2 : Ia.card + Irem.card = I.card := by
            rw [add_comm, Finset.card_sdiff_add_card_eq_card hIa_sub]
          omega
        -- Local edges E_loc: star (B, va), star (a, Ia), and one witness (w(v), v) for each v ∈ Iin
        let hasWit : V → Prop := fun v ↦ ∃ u ∈ B, lo v ≤ x u ∧ x u ≤ hi v
        let E1 : Finset (U × V) := B.image fun u ↦ (u, va)
        let E2 : Finset (U × V) := Ia.image fun v ↦ (a, v)
        let E3 : Finset (U × V) := (Iin.filter hasWit).attach.image fun ⟨v, hv⟩ ↦
          (Classical.choose (Finset.mem_filter.mp hv).2, v)
        let Eloc : Finset (U × V) := E1 ∪ E2 ∪ E3
        let Hloc : SimpleGraph (U ⊕ V) := bipartiteFromFinset Eloc
        have hHloc_le : Hloc ≤
            bipartiteGraph fun u v ↦ u ∈ S ∧ v ∈ I ∧ lo v ≤ x u ∧ x u ≤ hi v := by
          rintro (u | v) (u' | v') hxy
          · exact hxy.elim
          · simp only [Hloc, bipartiteFromFinset, bipartiteGraph_adj_inl_inr, Eloc,
              Finset.mem_union] at hxy
            rcases hxy with (h1 | h2) | h3
            · obtain ⟨u₀, hu₀B, heq⟩ := Finset.mem_image.mp h1
              cases heq
              have huS : u ∈ S := (Finset.mem_filter.mp hu₀B).1
              have huhi : x u ≤ hi va := (Finset.mem_filter.mp hu₀B).2
              exact ⟨huS, hvaI, hva_hit.1.trans (ha_min u huS), huhi⟩
            · obtain ⟨v₀, hv₀Ia, heq⟩ := Finset.mem_image.mp h2
              cases heq
              exact ⟨haS, (Finset.mem_filter.mp hv₀Ia).1, (Finset.mem_filter.mp hv₀Ia).2⟩
            · obtain ⟨⟨v₀, hv₀⟩, _, heq⟩ := Finset.mem_image.mp h3
              cases heq
              have hvIin : v' ∈ Iin := (Finset.mem_filter.mp hv₀).1
              have hvI : v' ∈ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvIin).1).1
              have hspec := Classical.choose_spec (Finset.mem_filter.mp hv₀).2
              exact ⟨hB_sub hspec.1, hvI, hspec.2⟩
          · simp only [Hloc, bipartiteFromFinset, bipartiteGraph_adj_inr_inl, Eloc,
              Finset.mem_union] at hxy
            rcases hxy with (h1 | h2) | h3
            · obtain ⟨u₀, hu₀B, heq⟩ := Finset.mem_image.mp h1
              cases heq
              have huS : u' ∈ S := (Finset.mem_filter.mp hu₀B).1
              have huhi : x u' ≤ hi va := (Finset.mem_filter.mp hu₀B).2
              exact ⟨huS, hvaI, hva_hit.1.trans (ha_min u' huS), huhi⟩
            · obtain ⟨v₀, hv₀Ia, heq⟩ := Finset.mem_image.mp h2
              cases heq
              exact ⟨haS, (Finset.mem_filter.mp hv₀Ia).1, (Finset.mem_filter.mp hv₀Ia).2⟩
            · obtain ⟨⟨v₀, hv₀⟩, _, heq⟩ := Finset.mem_image.mp h3
              cases heq
              have hvIin : v ∈ Iin := (Finset.mem_filter.mp hv₀).1
              have hvI : v ∈ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvIin).1).1
              have hspec := Classical.choose_spec (Finset.mem_filter.mp hv₀).2
              exact ⟨hB_sub hspec.1, hvI, hspec.2⟩
          · exact hxy.elim
        have hHloc_card : Hloc.edgeSet.ncard ≤ B.card + Ia.card + Iin.card := by
          calc Hloc.edgeSet.ncard ≤ Eloc.card := bipartiteFromFinset_edgeSet_ncard_le Eloc
            _ ≤ (E1 ∪ E2).card + E3.card := Finset.card_union_le _ _
            _ ≤ E1.card + E2.card + E3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
            _ ≤ B.card + Ia.card + Iin.card := by
                have h1 : E1.card ≤ B.card := Finset.card_image_le
                have h2 : E2.card ≤ Ia.card := Finset.card_image_le
                have h3 : E3.card ≤ Iin.card := by
                  calc E3.card ≤ (Iin.filter hasWit).attach.card := Finset.card_image_le
                    _ = (Iin.filter hasWit).card := Finset.card_attach
                    _ ≤ Iin.card := Finset.card_filter_le _ _
                omega
        -- Helper: Hloc covers every edge incident to Ia ∪ Iin in ≤ 3 hops
        have hHloc_cov : ∀ (u : U) (v : V), u ∈ S → (v ∈ Ia ∨ v ∈ Iin) →
            lo v ≤ x u → x u ≤ hi v →
            ∃ p : Hloc.Walk (Sum.inl u) (Sum.inr v), p.length ≤ 3 := by
          intro u v huS hv_or hlo hhi
          rcases hv_or with hvIa | hvIin
          · have hv_le : hi v ≤ hi va := hva_max v hvIa
            have huB : u ∈ B := Finset.mem_filter.mpr ⟨huS, hhi.trans hv_le⟩
            have h1 : Hloc.Adj (Sum.inl u) (Sum.inr va) :=
              Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, huB, rfl⟩))
            have h2 : Hloc.Adj (Sum.inr va) (Sum.inl a) :=
              Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, haB, rfl⟩))
            have h3 : Hloc.Adj (Sum.inl a) (Sum.inr v) :=
              Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨v, hvIa, rfl⟩))
            exact ⟨Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil)), by simp⟩
          · have hv_le : hi v ≤ hi va := (Finset.mem_filter.mp hvIin).2
            have huB : u ∈ B := Finset.mem_filter.mpr ⟨huS, hhi.trans hv_le⟩
            have hvf : v ∈ Iin.filter hasWit :=
              Finset.mem_filter.mpr ⟨hvIin, ⟨u, huB, hlo, hhi⟩⟩
            let w : U := Classical.choose (Finset.mem_filter.mp hvf).2
            have hw_spec := Classical.choose_spec (Finset.mem_filter.mp hvf).2
            have h1 : Hloc.Adj (Sum.inl u) (Sum.inr va) :=
              Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, huB, rfl⟩))
            have h2 : Hloc.Adj (Sum.inr va) (Sum.inl w) :=
              Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨w, hw_spec.1, rfl⟩))
            have h3 : Hloc.Adj (Sum.inl w) (Sum.inr v) :=
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨v, hvf⟩, Finset.mem_attach _ _, rfl⟩)
            exact ⟨Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil)), by simp⟩
        -- Maximize x over B to decide whether we keep rightmost b ∈ B in the recursion
        obtain ⟨b, hbB, hb_max⟩ := Finset.exists_max_image B x ⟨a, haB⟩
        have hbS : b ∈ S := hB_sub hbB
        have hba_le : x a ≤ x b := ha_min b hbS
        have hIcross_sub : Icross ⊆ I :=
          (Finset.filter_subset _ _).trans Finset.sdiff_subset
        by_cases hxb : x a = x b
        · -- Every u ∈ B has x u = x a, so no v ∈ Icross can hit any u ∈ B
          let S' : Finset U := S \ B
          have hS'_lt : S'.card < k := by
            have hpos : 0 < B.card := Finset.card_pos.mpr ⟨a, haB⟩
            have hsum : S'.card + B.card = S.card := Finset.card_sdiff_add_card_eq_card hB_sub
            omega
          obtain ⟨Hrec, hHrec_span, hHrec_card, _⟩ := ih S'.card hS'_lt S' Icross rfl
          let H : SimpleGraph (U ⊕ V) := Hloc ⊔ Hrec
          refine ⟨H, ?_, ?_, ?_⟩
          · rw [isHopSpanner_iff_walk]
            have hHrec_le : Hrec ≤
                bipartiteGraph fun u v ↦ u ∈ S ∧ v ∈ I ∧ lo v ≤ x u ∧ x u ≤ hi v := by
              refine hHrec_span.le.trans ?_
              rintro (u | v) (u' | v') h
              · exact h.elim
              · exact ⟨Finset.sdiff_subset h.1, hIcross_sub h.2.1, h.2.2⟩
              · exact ⟨Finset.sdiff_subset h.1, hIcross_sub h.2.1, h.2.2⟩
              · exact h.elim
            refine ⟨sup_le hHloc_le hHrec_le, fun z₁ z₂ hz ↦ ?_⟩
            have hpair : ∀ (u : U) (v : V), u ∈ S → v ∈ I → lo v ≤ x u → x u ≤ hi v →
                ∃ p : H.Walk (Sum.inl u) (Sum.inr v), p.length ≤ 3 := by
              intro u v huS hvI hlo hhi
              by_cases hvIa : v ∈ Ia
              · obtain ⟨p, hp⟩ := hHloc_cov u v huS (Or.inl hvIa) hlo hhi
                exact ⟨p.map (Hom.ofLE le_sup_left), by simpa using hp⟩
              · have hvRem : v ∈ Irem := Finset.mem_sdiff.mpr ⟨hvI, hvIa⟩
                by_cases hhi_le : hi v ≤ hi va
                · have hvIin : v ∈ Iin := Finset.mem_filter.mpr ⟨hvRem, hhi_le⟩
                  obtain ⟨p, hp⟩ := hHloc_cov u v huS (Or.inr hvIin) hlo hhi
                  exact ⟨p.map (Hom.ofLE le_sup_left), by simpa using hp⟩
                · push Not at hhi_le
                  have hvIcross : v ∈ Icross := Finset.mem_filter.mpr ⟨hvRem, hhi_le⟩
                  have hu_not_B : u ∉ B := by
                    intro huB
                    have hux : x u = x a := le_antisymm ((hb_max u huB).trans hxb.symm.le)
                      (ha_min u huS)
                    exact hvIa (Finset.mem_filter.mpr ⟨hvI, hux ▸ hlo, hux ▸ hhi⟩)
                  have huS' : u ∈ S' := Finset.mem_sdiff.mpr ⟨huS, hu_not_B⟩
                  obtain ⟨p, hp⟩ := (isHopSpanner_iff_walk.mp hHrec_span).2 (Sum.inl u) (Sum.inr v)
                    ⟨huS', hvIcross, hlo, hhi⟩
                  exact ⟨p.map (Hom.ofLE le_sup_right), by simpa using hp⟩
            rcases z₁ with u | v <;> rcases z₂ with u' | v'
            · exact hz.elim
            · exact hpair u v' hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
            · obtain ⟨p, hp⟩ := hpair u' v hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
              exact ⟨p.reverse, by simpa using hp⟩
            · exact hz.elim
          · have hsumS : S'.card + B.card = S.card := Finset.card_sdiff_add_card_eq_card hB_sub
            calc H.edgeSet.ncard
                ≤ Hloc.edgeSet.ncard + Hrec.edgeSet.ncard := edgeSet_ncard_sup_le _ _
              _ ≤ (B.card + Ia.card + Iin.card) + (2 * S'.card + Icross.card) :=
                  Nat.add_le_add hHloc_card hHrec_card
              _ ≤ 2 * S.card + I.card := by omega
          · intro a' ha'S ha'_uniq v hvI hlo hhi
            have ha'eq : a' = a := by
              by_contra hne
              have h1 := ha'_uniq a haS (Ne.symm hne)
              have h2 := ha_min a' ha'S
              linarith
            subst ha'eq
            have hvIa : v ∈ Ia := Finset.mem_filter.mpr ⟨hvI, hlo, hhi⟩
            exact le_sup_left (a := Hloc) (b := Hrec)
              (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨v, hvIa, rfl⟩)))
        · -- x a < x b, so b ≠ a and B.card ≥ 2; keep b as unique minimum of S' = insert b (S \ B)
          have haxb : x a < x b := lt_of_le_of_ne hba_le hxb
          have hba_ne : b ≠ a := by rintro rfl; exact lt_irrefl _ haxb
          have hB_ge2 : 2 ≤ B.card := by
            have hsub2 : ({a, b} : Finset U) ⊆ B := by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> assumption
            calc 2 = ({a, b} : Finset U).card := (Finset.card_pair hba_ne.symm).symm
              _ ≤ B.card := Finset.card_le_card hsub2
          let S' : Finset U := insert b (S \ B)
          have hb_not_sdiff : b ∉ S \ B := fun h ↦ (Finset.mem_sdiff.mp h).2 hbB
          have hS'_card : S'.card = (S \ B).card + 1 := Finset.card_insert_of_notMem hb_not_sdiff
          have hsumS := Finset.card_sdiff_add_card_eq_card hB_sub
          have hS'_lt : S'.card < k := by omega
          have hS'_sub : S' ⊆ S := Finset.insert_subset hbS Finset.sdiff_subset
          have hb_uniq : ∀ u ∈ S', u ≠ b → x b < x u := by
            intro u huS' hub
            have hu_sdiff : u ∈ S \ B := (Finset.mem_insert.mp huS').resolve_left hub
            have huS : u ∈ S := (Finset.mem_sdiff.mp hu_sdiff).1
            have hu_notB : u ∉ B := (Finset.mem_sdiff.mp hu_sdiff).2
            have hgt : hi va < x u := by
              by_contra hle; push Not at hle
              exact hu_notB (Finset.mem_filter.mpr ⟨huS, hle⟩)
            have hble : x b ≤ hi va := (Finset.mem_filter.mp hbB).2
            linarith
          obtain ⟨Hrec, hHrec_span, hHrec_card, hHrec_min⟩ := ih S'.card hS'_lt S' Icross rfl
          let H : SimpleGraph (U ⊕ V) := Hloc ⊔ Hrec
          refine ⟨H, ?_, ?_, ?_⟩
          · rw [isHopSpanner_iff_walk]
            have hHrec_le : Hrec ≤
                bipartiteGraph fun u v ↦ u ∈ S ∧ v ∈ I ∧ lo v ≤ x u ∧ x u ≤ hi v := by
              refine hHrec_span.le.trans ?_
              rintro (u | v) (u' | v') h
              · exact h.elim
              · exact ⟨hS'_sub h.1, hIcross_sub h.2.1, h.2.2⟩
              · exact ⟨hS'_sub h.1, hIcross_sub h.2.1, h.2.2⟩
              · exact h.elim
            refine ⟨sup_le hHloc_le hHrec_le, fun z₁ z₂ hz ↦ ?_⟩
            have hpair : ∀ (u : U) (v : V), u ∈ S → v ∈ I → lo v ≤ x u → x u ≤ hi v →
                ∃ p : H.Walk (Sum.inl u) (Sum.inr v), p.length ≤ 3 := by
              intro u v huS hvI hlo hhi
              by_cases hvIa : v ∈ Ia
              · obtain ⟨p, hp⟩ := hHloc_cov u v huS (Or.inl hvIa) hlo hhi
                exact ⟨p.map (Hom.ofLE le_sup_left), by simpa using hp⟩
              · have hvRem : v ∈ Irem := Finset.mem_sdiff.mpr ⟨hvI, hvIa⟩
                by_cases hhi_le : hi v ≤ hi va
                · have hvIin : v ∈ Iin := Finset.mem_filter.mpr ⟨hvRem, hhi_le⟩
                  obtain ⟨p, hp⟩ := hHloc_cov u v huS (Or.inr hvIin) hlo hhi
                  exact ⟨p.map (Hom.ofLE le_sup_left), by simpa using hp⟩
                · push Not at hhi_le
                  have hvIcross : v ∈ Icross := Finset.mem_filter.mpr ⟨hvRem, hhi_le⟩
                  by_cases huB : u ∈ B
                  · -- u ∈ B and v ∈ Icross ⇒ lo v ≤ x u ≤ x b ≤ hi va < hi v ⇒ (b, v) in Hrec
                    have hxb_lo : lo v ≤ x b := hlo.trans (hb_max u huB)
                    have hxb_hi : x b ≤ hi v := ((Finset.mem_filter.mp hbB).2).trans hhi_le.le
                    have h1 : H.Adj (Sum.inl u) (Sum.inr va) :=
                      le_sup_left (a := Hloc) (b := Hrec)
                        (Finset.mem_union_left _ (Finset.mem_union_left _
                          (Finset.mem_image.mpr ⟨u, huB, rfl⟩)))
                    have h2 : H.Adj (Sum.inr va) (Sum.inl b) :=
                      le_sup_left (a := Hloc) (b := Hrec)
                        (Finset.mem_union_left _ (Finset.mem_union_left _
                          (Finset.mem_image.mpr ⟨b, hbB, rfl⟩)))
                    have h3 : H.Adj (Sum.inl b) (Sum.inr v) :=
                      le_sup_right (a := Hloc) (b := Hrec)
                        (hHrec_min b (Finset.mem_insert_self b _) hb_uniq v hvIcross hxb_lo hxb_hi)
                    exact ⟨Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil)), by simp⟩
                  · have huS' : u ∈ S' :=
                      Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨huS, huB⟩)
                    obtain ⟨p, hp⟩ :=
                      (isHopSpanner_iff_walk.mp hHrec_span).2 (Sum.inl u) (Sum.inr v)
                      ⟨huS', hvIcross, hlo, hhi⟩
                    exact ⟨p.map (Hom.ofLE le_sup_right), by simpa using hp⟩
            rcases z₁ with u | v <;> rcases z₂ with u' | v'
            · exact hz.elim
            · exact hpair u v' hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
            · obtain ⟨p, hp⟩ := hpair u' v hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
              exact ⟨p.reverse, by simpa using hp⟩
            · exact hz.elim
          · calc H.edgeSet.ncard
                ≤ Hloc.edgeSet.ncard + Hrec.edgeSet.ncard := edgeSet_ncard_sup_le _ _
              _ ≤ (B.card + Ia.card + Iin.card) + (2 * S'.card + Icross.card) :=
                  Nat.add_le_add hHloc_card hHrec_card
              _ ≤ 2 * S.card + I.card := by omega
          · intro a' ha'S ha'_uniq v hvI hlo hhi
            have ha'eq : a' = a := by
              by_contra hne
              have h1 := ha'_uniq a haS (Ne.symm hne)
              have h2 := ha_min a' ha'S
              linarith
            subst ha'eq
            have hvIa : v ∈ Ia := Finset.mem_filter.mpr ⟨hvI, hlo, hhi⟩
            exact le_sup_left (a := Hloc) (b := Hrec)
              (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨v, hvIa, rfl⟩)))
      · -- Ia is empty: drop a from S and recurse on S.erase a
        let S' : Finset U := S.erase a
        have hS'_lt : S'.card < k := (Finset.card_erase_lt_of_mem haS).trans_eq hScard
        obtain ⟨Hrec, hHrec_span, hHrec_card, _⟩ := ih S'.card hS'_lt S' I rfl
        have hGeq : (bipartiteGraph fun u v ↦ u ∈ S' ∧ v ∈ I ∧ lo v ≤ x u ∧ x u ≤ hi v) =
            (bipartiteGraph fun u v ↦ u ∈ S ∧ v ∈ I ∧ lo v ≤ x u ∧ x u ≤ hi v) := by
          ext z₁ z₂
          have hnoa : ∀ v ∈ I, ¬ (lo v ≤ x a ∧ x a ≤ hi v) := fun v hvI h ↦
            hIa ⟨v, Finset.mem_filter.mpr ⟨hvI, h⟩⟩
          rcases z₁ with u | v <;> rcases z₂ with u' | v'
          · rfl
          · simp only [bipartiteGraph_adj_inl_inr, S', Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, huS⟩, h⟩; exact ⟨huS, h⟩
            · rintro ⟨huS, hvI, hlo, hhi⟩
              refine ⟨⟨?_, huS⟩, hvI, hlo, hhi⟩
              rintro rfl; exact hnoa v' hvI ⟨hlo, hhi⟩
          · simp only [bipartiteGraph_adj_inr_inl, S', Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, huS⟩, h⟩; exact ⟨huS, h⟩
            · rintro ⟨huS, hvI, hlo, hhi⟩
              refine ⟨⟨?_, huS⟩, hvI, hlo, hhi⟩
              rintro rfl; exact hnoa v hvI ⟨hlo, hhi⟩
          · rfl
        rw [hGeq] at hHrec_span
        refine ⟨Hrec, hHrec_span, hHrec_card.trans (by omega), ?_⟩
        intro a' ha'S ha'_uniq v hvI hlo hhi
        have ha'eq : a' = a := by
          by_contra hne
          have h1 := ha'_uniq a haS (Ne.symm hne)
          have h2 := ha_min a' ha'S
          linarith
        subst ha'eq
        exact (hIa ⟨v, Finset.mem_filter.mpr ⟨hvI, hlo, hhi⟩⟩).elim
    · -- S is empty
      have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst hSempty
      refine ⟨⊥, ?_, by simp, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      rw [isHopSpanner_iff_walk]
      refine ⟨bot_le, ?_⟩
      rintro (u | v) (u' | v') h
      · exact h.elim
      · exact (Finset.notMem_empty u h.1).elim
      · exact (Finset.notMem_empty u' h.1).elim
      · exact h.elim

/-- **1D Bipartite Interval 3-Hop Spanner**: any bipartite intersection graph between `U` and `V`
of closed 1D intervals admits a 3-hop spanner with at most `3 * (|U| + |V|)` edges. -/
theorem exists_threeHopSpanner_intervals_1d {U V : Type*}
    (loU hiU : U → ℝ) (loV hiV : V → ℝ)
    (hU : ∀ u, loU u ≤ hiU u) (hV : ∀ v, loV v ≤ hiV v) (S : Finset U) (T : Finset V) :
    ∃ H : SimpleGraph (U ⊕ V),
      IsHopSpanner
        (bipartiteGraph fun u v ↦ u ∈ S ∧ v ∈ T ∧ max (loU u) (loV v) ≤ min (hiU u) (hiV v))
        3 H ∧
      H.edgeSet.ncard ≤ 3 * (S.card + T.card) := by
  obtain ⟨H₁, hH₁_span, hH₁_card, _⟩ :=
    exists_threeHopSpanner_point_interval_1d loU loV hiV S T
  obtain ⟨H₂', hH₂'_span, hH₂'_card, _⟩ :=
    exists_threeHopSpanner_point_interval_1d loV loU hiU T S
  -- Swap sides of H₂' from V ⊕ U to U ⊕ V
  let eSwap : (V ⊕ U) ≃ (U ⊕ V) := Equiv.sumComm V U
  let G₂ : SimpleGraph (U ⊕ V) :=
    bipartiteGraph fun u v ↦ u ∈ S ∧ v ∈ T ∧ loU u ≤ loV v ∧ loV v ≤ hiU u
  have hG₂iso : (bipartiteGraph fun v u ↦ v ∈ T ∧ u ∈ S ∧ loU u ≤ loV v ∧ loV v ≤ hiU u) ≃g G₂ :=
    { toEquiv := eSwap
      map_rel_iff' := by
        rintro (v | u) (v' | u') <;> simp [eSwap, G₂] <;> tauto }
  obtain ⟨H₂, hH₂_span, hH₂_card⟩ := isHopSpanner_map_iso hG₂iso hH₂'_span
  let G : SimpleGraph (U ⊕ V) :=
    bipartiteGraph fun u v ↦ u ∈ S ∧ v ∈ T ∧ max (loU u) (loV v) ≤ min (hiU u) (hiV v)
  let G₁ : SimpleGraph (U ⊕ V) :=
    bipartiteGraph fun u v ↦ u ∈ S ∧ v ∈ T ∧ loV v ≤ loU u ∧ loU u ≤ hiV v
  have hle1 : G₁ ≤ G := by
    rintro (u | v) (u' | v') h
    · exact h.elim
    · exact ⟨h.1, h.2.1, max_le (le_min (hU u) h.2.2.2) (le_min (h.2.2.1.trans (hU u)) (hV v'))⟩
    · exact ⟨h.1, h.2.1, max_le (le_min (hU u') h.2.2.2) (le_min (h.2.2.1.trans (hU u')) (hV v))⟩
    · exact h.elim
  have hle2 : G₂ ≤ G := by
    rintro (u | v) (u' | v') h
    · exact h.elim
    · exact ⟨h.1, h.2.1, max_le (le_min (hU u) (h.2.2.1.trans (hV v'))) (le_min h.2.2.2 (hV v'))⟩
    · exact ⟨h.1, h.2.1, max_le (le_min (hU u') (h.2.2.1.trans (hV v))) (le_min h.2.2.2 (hV v))⟩
    · exact h.elim
  have hcov : G ≤ G₁ ⊔ G₂ := by
    rintro (u | v) (u' | v') h
    · exact h.elim
    · rcases le_total (loV v') (loU u) with hle | hle
      · exact Or.inl ⟨h.1, h.2.1, hle, le_trans (le_max_left _ _) (h.2.2.trans (min_le_right _ _))⟩
      · exact Or.inr ⟨h.1, h.2.1, hle, le_trans (le_max_right _ _) (h.2.2.trans (min_le_left _ _))⟩
    · rcases le_total (loV v) (loU u') with hle | hle
      · exact Or.inl ⟨h.1, h.2.1, hle, le_trans (le_max_left _ _) (h.2.2.trans (min_le_right _ _))⟩
      · exact Or.inr ⟨h.1, h.2.1, hle, le_trans (le_max_right _ _) (h.2.2.trans (min_le_left _ _))⟩
    · exact h.elim
  refine ⟨H₁ ⊔ H₂, isHopSpanner_sup_of_le hcov hle1 hle2 hH₁_span hH₂_span, ?_⟩
  calc (H₁ ⊔ H₂).edgeSet.ncard
      ≤ H₁.edgeSet.ncard + H₂.edgeSet.ncard := edgeSet_ncard_sup_le _ _
    _ = H₁.edgeSet.ncard + H₂'.edgeSet.ncard := by rw [hH₂_card]
    _ ≤ (2 * S.card + T.card) + (2 * T.card + S.card) := Nat.add_le_add hH₁_card hH₂'_card
    _ = 3 * (S.card + T.card) := by ring

/-! ### 2. Real-Valued Median & Slab Decomposition Infrastructure -/

/-- Every nonempty `Finset α` equipped with `f : α → ℝ` has a median value `m : ℝ` such that
at most `E.card / 2` elements satisfy `f e < m` and at most `E.card / 2` satisfy `m < f e`. -/
lemma exists_median_finset {α : Type*} (E : Finset α) (hE : E.Nonempty)
    (f : α → ℝ) :
    ∃ m : ℝ, (∃ e ∈ E, f e = m) ∧
      (E.filter fun e ↦ f e < m).card ≤ E.card / 2 ∧
      (E.filter fun e ↦ m < f e).card ≤ E.card / 2 := by
  classical
  -- Consider values v ∈ E.image f with (E.filter (f < v)).card ≤ E.card / 2; take the maximum!
  let vals : Finset ℝ := E.image f
  have hvals : vals.Nonempty := hE.image f
  let good : Finset ℝ := vals.filter fun v ↦ (E.filter fun e ↦ f e < v).card ≤ E.card / 2
  have hgood_nonempty : good.Nonempty := by
    obtain ⟨v₀, hv₀, hv₀_min⟩ := Finset.exists_min_image vals id hvals
    refine ⟨v₀, Finset.mem_filter.mpr ⟨hv₀, ?_⟩⟩
    have hemp : E.filter (fun e ↦ f e < v₀) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he hlt
      exact not_lt_of_ge (hv₀_min (f e) (Finset.mem_image_of_mem f he)) hlt
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨m, hm_good, hm_max⟩ := Finset.exists_max_image good id hgood_nonempty
  have hm_vals : m ∈ vals := (Finset.mem_filter.mp hm_good).1
  have hm_lt : (E.filter fun e ↦ f e < m).card ≤ E.card / 2 := (Finset.mem_filter.mp hm_good).2
  refine ⟨m, Finset.mem_image.mp hm_vals, hm_lt, ?_⟩
  let vals_gt : Finset ℝ := vals.filter fun v ↦ m < v
  by_cases hgt : vals_gt.Nonempty
  · obtain ⟨m', hm'_gt, hm'_min⟩ := Finset.exists_min_image vals_gt id hgt
    have hm'_vals : m' ∈ vals := (Finset.mem_filter.mp hm'_gt).1
    have hlt_mm' : m < m' := (Finset.mem_filter.mp hm'_gt).2
    have hm'_not_good : m' ∉ good := fun h ↦ not_lt_of_ge (hm_max m' h) hlt_mm'
    have hcard_gt : E.card / 2 < (E.filter fun e ↦ f e < m').card := by
      by_contra hle; push Not at hle
      exact hm'_not_good (Finset.mem_filter.mpr ⟨hm'_vals, hle⟩)
    -- Every e ∈ E with f e < m' actually has f e ≤ m, so disjoint from {e | m < f e}!
    have hsub : E.filter (fun e ↦ f e < m') ⊆ E.filter (fun e ↦ f e ≤ m) := by
      intro e he
      have heE := (Finset.mem_filter.mp he).1
      have hlt := (Finset.mem_filter.mp he).2
      refine Finset.mem_filter.mpr ⟨heE, ?_⟩
      by_contra hgt_e; push Not at hgt_e
      have hmem_gt : f e ∈ vals_gt :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f heE, hgt_e⟩
      exact not_lt_of_ge (hm'_min (f e) hmem_gt) hlt
    have hdisj : Disjoint (E.filter fun e ↦ f e ≤ m) (E.filter fun e ↦ m < f e) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hsum : (E.filter fun e ↦ f e ≤ m).card + (E.filter fun e ↦ m < f e).card ≤ E.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    have hle_card := Finset.card_le_card hsub
    omega
  · have hemp : E.filter (fun e ↦ m < f e) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he hlt
      exact hgt ⟨f e, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f he, hlt⟩⟩
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

/-- Elementary binomial inequality powering the slab recurrence:
`a ^ (k + 1) + (a + 1) ^ k ≤ (a + 1) ^ (k + 1)`. -/
lemma pow_add_succ_pow_le (a k : ℕ) :
    a ^ (k + 1) + (a + 1) ^ k ≤ (a + 1) ^ (k + 1) := by
  calc a ^ (k + 1) + (a + 1) ^ k
      = a * a ^ k + (a + 1) ^ k := by ring
    _ ≤ a * (a + 1) ^ k + (a + 1) ^ k :=
        Nat.add_le_add_right (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.le_succ a) k)) _
    _ = (a + 1) * (a + 1) ^ k := by ring
    _ = (a + 1) ^ (k + 1) := by ring

/-- Dropping the last coordinate of an `AxisAlignedBox (d + 1)` to obtain an `AxisAlignedBox d`. -/
@[expose] def dropLastBox {d : ℕ} (b : AxisAlignedBox (d + 1)) : AxisAlignedBox d where
  lo i := b.lo i.castSucc
  hi i := b.hi i.castSucc
  le i := b.le i.castSucc

lemma nonempty_inter_succ_iff {d : ℕ} (b₁ b₂ : AxisAlignedBox (d + 1)) :
    (b₁.toSet ∩ b₂.toSet).Nonempty ↔
      ((dropLastBox b₁).toSet ∩ (dropLastBox b₂).toSet).Nonempty ∧
      max (b₁.lo (Fin.last d)) (b₂.lo (Fin.last d)) ≤
        min (b₁.hi (Fin.last d)) (b₂.hi (Fin.last d)) := by
  rw [AxisAlignedBox.nonempty_inter_iff, AxisAlignedBox.nonempty_inter_iff]
  constructor
  · intro h
    exact ⟨fun i ↦ h i.castSucc, h (Fin.last d)⟩
  · rintro ⟨hinit, hlast⟩ i
    cases i using Fin.lastCases with
    | last => exact hlast
    | cast j => exact hinit j

/-- Key geometric fact for slab decomposition: if two closed intervals `[lo₁, hi₁]` and
`[lo₂, hi₂]` are both `short` in `(a, b)` (each has an endpoint strictly inside `(a, b)`) and
intersect, then either both contain `m ∈ (a, b)`, or they intersect strictly inside `(a, m)`, or
they intersect strictly inside `(m, b)` — and whenever they intersect strictly inside `(a, m)`,
each is either `short` or `long` in `(a, m)` (and not both `long`). -/
lemma slab_interval_cases {a b m lo₁ hi₁ lo₂ hi₂ : ℝ}
    (hle₁ : lo₁ ≤ hi₁) (hle₂ : lo₂ ≤ hi₂)
    (hshort₁ : (a < lo₁ ∧ lo₁ < b) ∨ (a < hi₁ ∧ hi₁ < b))
    (hshort₂ : (a < lo₂ ∧ lo₂ < b) ∨ (a < hi₂ ∧ hi₂ < b))
    (hinter : max lo₁ lo₂ ≤ min hi₁ hi₂) :
    (lo₁ ≤ m ∧ m ≤ hi₁ ∧ lo₂ ≤ m ∧ m ≤ hi₂) ∨
    (((a < lo₁ ∧ lo₁ < m) ∨ (a < hi₁ ∧ hi₁ < m)) ∧
      ((a < lo₂ ∧ lo₂ < m) ∨ (a < hi₂ ∧ hi₂ < m))) ∨
    (((a < lo₁ ∧ lo₁ < m) ∨ (a < hi₁ ∧ hi₁ < m)) ∧ (lo₂ ≤ a ∧ m ≤ hi₂)) ∨
    ((lo₁ ≤ a ∧ m ≤ hi₁) ∧ ((a < lo₂ ∧ lo₂ < m) ∨ (a < hi₂ ∧ hi₂ < m))) ∨
    (((m < lo₁ ∧ lo₁ < b) ∨ (m < hi₁ ∧ hi₁ < b)) ∧
      ((m < lo₂ ∧ lo₂ < b) ∨ (m < hi₂ ∧ hi₂ < b))) ∨
    (((m < lo₁ ∧ lo₁ < b) ∨ (m < hi₁ ∧ hi₁ < b)) ∧ (lo₂ ≤ m ∧ b ≤ hi₂)) ∨
    ((lo₁ ≤ m ∧ b ≤ hi₁) ∧ ((m < lo₂ ∧ lo₂ < b) ∨ (m < hi₂ ∧ hi₂ < b))) := by
  have h1 : lo₁ ≤ hi₂ := le_trans (le_max_left _ _) (hinter.trans (min_le_right _ _))
  have h2 : lo₂ ≤ hi₁ := le_trans (le_max_right _ _) (hinter.trans (min_le_left _ _))
  have ha_hi1 : a < hi₁ := by rcases hshort₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hlo1_b : lo₁ < b := by rcases hshort₁ with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  have ha_hi2 : a < hi₂ := by rcases hshort₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hlo2_b : lo₂ < b := by rcases hshort₂ with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  by_cases hm : lo₁ ≤ m ∧ m ≤ hi₁ ∧ lo₂ ≤ m ∧ m ≤ hi₂
  · exact Or.inl hm
  · -- Not both containing m: either hi₁ < m or hi₂ < m (left of m), or m < lo₁ or m < lo₂ (right)
    by_cases hleft : max lo₁ lo₂ < m
    · -- Intersection starts strictly left of m, so both meet (a, m) (lo < m and a < hi)!
      have hlo1_m : lo₁ < m := lt_of_le_of_lt (le_max_left _ _) hleft
      have hlo2_m : lo₂ < m := lt_of_le_of_lt (le_max_right _ _) hleft
      have h1_sl : ((a < lo₁ ∧ lo₁ < m) ∨ (a < hi₁ ∧ hi₁ < m)) ∨ (lo₁ ≤ a ∧ m ≤ hi₁) := by
        by_cases h : a < lo₁
        · exact Or.inl (Or.inl ⟨h, hlo1_m⟩)
        · by_cases h' : hi₁ < m
          · exact Or.inl (Or.inr ⟨ha_hi1, h'⟩)
          · push Not at h h'; exact Or.inr ⟨h, h'⟩
      have h2_sl : ((a < lo₂ ∧ lo₂ < m) ∨ (a < hi₂ ∧ hi₂ < m)) ∨ (lo₂ ≤ a ∧ m ≤ hi₂) := by
        by_cases h : a < lo₂
        · exact Or.inl (Or.inl ⟨h, hlo2_m⟩)
        · by_cases h' : hi₂ < m
          · exact Or.inl (Or.inr ⟨ha_hi2, h'⟩)
          · push Not at h h'; exact Or.inr ⟨h, h'⟩
      rcases h1_sl with h1s | h1l <;> rcases h2_sl with h2s | h2l
      · exact Or.inr (Or.inl ⟨h1s, h2s⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1s, h2l⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1l, h2s⟩)))
      · exfalso; exact hm ⟨hlo1_m.le, h1l.2, hlo2_m.le, h2l.2⟩
    · -- m ≤ max lo₁ lo₂ ≤ min hi₁ hi₂, so m < min hi₁ hi₂ OR max = min = m (which gives hm!)
      push Not at hleft
      have hright : m < min hi₁ hi₂ := by
        by_contra hle; push Not at hle
        have hlo1_m : lo₁ ≤ m := le_trans (le_max_left _ _) (hinter.trans hle)
        have hlo2_m : lo₂ ≤ m := le_trans (le_max_right _ _) (hinter.trans hle)
        have hm_hi1 : m ≤ hi₁ := le_trans hleft (hinter.trans (min_le_left _ _))
        have hm_hi2 : m ≤ hi₂ := le_trans hleft (hinter.trans (min_le_right _ _))
        exact hm ⟨hlo1_m, hm_hi1, hlo2_m, hm_hi2⟩
      have hm_hi1 : m < hi₁ := lt_of_lt_of_le hright (min_le_left _ _)
      have hm_hi2 : m < hi₂ := lt_of_lt_of_le hright (min_le_right _ _)
      have h1_sr : ((m < lo₁ ∧ lo₁ < b) ∨ (m < hi₁ ∧ hi₁ < b)) ∨ (lo₁ ≤ m ∧ b ≤ hi₁) := by
        by_cases h : m < lo₁
        · exact Or.inl (Or.inl ⟨h, hlo1_b⟩)
        · by_cases h' : hi₁ < b
          · exact Or.inl (Or.inr ⟨hm_hi1, h'⟩)
          · push Not at h h'; exact Or.inr ⟨h, h'⟩
      have h2_sr : ((m < lo₂ ∧ lo₂ < b) ∨ (m < hi₂ ∧ hi₂ < b)) ∨ (lo₂ ≤ m ∧ b ≤ hi₂) := by
        by_cases h : m < lo₂
        · exact Or.inl (Or.inl ⟨h, hlo2_b⟩)
        · by_cases h' : hi₂ < b
          · exact Or.inl (Or.inr ⟨hm_hi2, h'⟩)
          · push Not at h h'; exact Or.inr ⟨h, h'⟩
      rcases h1_sr with h1s | h1l <;> rcases h2_sr with h2s | h2l
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1s, h2s⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1s, h2l⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1l, h2s⟩)))))
      · exfalso; exact hm ⟨h1l.1, hm_hi1.le, h2l.1, hm_hi2.le⟩

/-! ### 3. Section 4 Theorem: `O_d(n (log n)^{d-1})` 3-Hop Spanners for Boxes -/

/-- Endpoint count strictly inside `(a, b)` along the last axis for two finsets of boxes. -/
@[expose] noncomputable def slabEndpointCount {U V : Type*} {d : ℕ}
    (B₁ : U → AxisAlignedBox (d + 1)) (B₂ : V → AxisAlignedBox (d + 1))
    (S : Finset U) (T : Finset V) (a b : ℝ) : ℕ := by
  classical
  exact
    (S.filter fun u ↦ a < (B₁ u).lo (Fin.last d) ∧ (B₁ u).lo (Fin.last d) < b).card +
    (S.filter fun u ↦ a < (B₁ u).hi (Fin.last d) ∧ (B₁ u).hi (Fin.last d) < b).card +
    (T.filter fun v ↦ a < (B₂ v).lo (Fin.last d) ∧ (B₂ v).lo (Fin.last d) < b).card +
    (T.filter fun v ↦ a < (B₂ v).hi (Fin.last d) ∧ (B₂ v).hi (Fin.last d) < b).card

lemma slabEndpointCount_eq_sum_card {U V : Type*} {d : ℕ}
    (B₁ : U → AxisAlignedBox (d + 1)) (B₂ : V → AxisAlignedBox (d + 1))
    (S : Finset U) (T : Finset V) (a b : ℝ)
    [DecidablePred fun u ↦ a < (B₁ u).lo (Fin.last d) ∧ (B₁ u).lo (Fin.last d) < b]
    [DecidablePred fun u ↦ a < (B₁ u).hi (Fin.last d) ∧ (B₁ u).hi (Fin.last d) < b]
    [DecidablePred fun v ↦ a < (B₂ v).lo (Fin.last d) ∧ (B₂ v).lo (Fin.last d) < b]
    [DecidablePred fun v ↦ a < (B₂ v).hi (Fin.last d) ∧ (B₂ v).hi (Fin.last d) < b] :
    slabEndpointCount B₁ B₂ S T a b =
      (S.filter fun u ↦ a < (B₁ u).lo (Fin.last d) ∧ (B₁ u).lo (Fin.last d) < b).card +
      (S.filter fun u ↦ a < (B₁ u).hi (Fin.last d) ∧ (B₁ u).hi (Fin.last d) < b).card +
      (T.filter fun v ↦ a < (B₂ v).lo (Fin.last d) ∧ (B₂ v).lo (Fin.last d) < b).card +
      (T.filter fun v ↦ a < (B₂ v).hi (Fin.last d) ∧ (B₂ v).hi (Fin.last d) < b).card := by
  unfold slabEndpointCount
  congr 1
  · congr 1
    · congr 1
      · exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
      · exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
    · exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  · exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Helper: `Nat.log 2 (k / 2) + 1 ≤ Nat.log 2 k` for `2 ≤ k`, and
`Nat.log 2 (2 * k) = Nat.log 2 k + 1` for `1 ≤ k`. -/
lemma nat_log_two_div_two_add_one {k : ℕ} (hk : 2 ≤ k) :
    Nat.log 2 (k / 2) + 1 ≤ Nat.log 2 k := by
  rw [Nat.log_of_one_lt_of_le (by norm_num) hk]

lemma nat_log_two_two_mul {k : ℕ} (hk : 1 ≤ k) :
    Nat.log 2 (2 * k) = Nat.log 2 k + 1 := by
  rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega : 2 ≤ 2 * k),
    Nat.mul_div_cancel_left k (by norm_num)]

/-- Helper: extracting real open slab bounds `(a, b)` strictly containing all endpoints of `S` and
`T` along coordinate `Fin.last d`. -/
lemma exists_enclosing_slab {U V : Type*} {d : ℕ}
    (B₁ : U → AxisAlignedBox (d + 1)) (B₂ : V → AxisAlignedBox (d + 1))
    (S : Finset U) (T : Finset V) :
    ∃ a b : ℝ,
      (∀ u ∈ S, a < (B₁ u).lo (Fin.last d) ∧ (B₁ u).hi (Fin.last d) < b) ∧
      (∀ v ∈ T, a < (B₂ v).lo (Fin.last d) ∧ (B₂ v).hi (Fin.last d) < b) := by
  classical
  let vals : Finset ℝ :=
    (S.image fun u ↦ (B₁ u).lo (Fin.last d)) ∪
    (S.image fun u ↦ (B₁ u).hi (Fin.last d)) ∪
    (T.image fun v ↦ (B₂ v).lo (Fin.last d)) ∪
    (T.image fun v ↦ (B₂ v).hi (Fin.last d))
  by_cases hv : vals.Nonempty
  · obtain ⟨loMin, _, hmin⟩ := Finset.exists_min_image vals id hv
    obtain ⟨hiMax, _, hmax⟩ := Finset.exists_max_image vals id hv
    refine ⟨loMin - 1, hiMax + 1, fun u hu ↦ ⟨?_, ?_⟩, fun v hv' ↦ ⟨?_, ?_⟩⟩
    · have := hmin ((B₁ u).lo (Fin.last d))
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ hu))))
      dsimp at this; linarith
    · have := hmax ((B₁ u).hi (Fin.last d))
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hu))))
      dsimp at this; linarith
    · have := hmin ((B₂ v).lo (Fin.last d))
        (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hv')))
      dsimp at this; linarith
    · have := hmax ((B₂ v).hi (Fin.last d))
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv'))
      dsimp at this; linarith
  · refine ⟨0, 1, fun u hu ↦ ?_, fun v hv' ↦ ?_⟩
    · exfalso; exact hv ⟨(B₁ u).lo (Fin.last d),
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ hu)))⟩
    · exfalso; exact hv ⟨(B₂ v).lo (Fin.last d),
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv'))⟩

end Papers.arxiv_2504_05861
