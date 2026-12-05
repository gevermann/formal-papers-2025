module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Chandra
   Chekuri, Shubhang Kulkarni, "Hypergraph Splitting-Off via Element-Connectivity Preserving
   Reductions", arXiv:2508.18637, https://arxiv.org/abs/2508.18637. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18637.SplittingOffStage

import Mathlib.Tactic.Linarith

/-!
# Main Theorem: Hypergraph Splitting-Off (Lemma 2.2 and Theorem 1.3)

This module completes the proof of Section 2 of Chandrasekaran–Chekuri–Kulkarni
(`arXiv:2508.18637`):
- **Lemma 2.2 (`lem:h-splitting-off`)**: `st.Hstar` is a complete `h`-splitting-off at `s` from `H`.
- **Theorem 1.3 (`thm:complete-splitting-off`)**: every finite hypergraph `H = (V + s, E)` with
  no cardinality-1 hyperedges admits a complete `h`-splitting-off `H*` at `s` preserving
  `λ_{H*}(u, v) = λ_H(u, v)` for all distinct `u, v ∈ V`.

## Main results

- `Papers.arxiv_2508_18637.SplittingOffStageG3.isCompleteHSplittingOff_Hstar`: Lemma 2.2.
- `Papers.arxiv_2508_18637.exists_complete_h_splitting_off`: Theorem 1.3.

## References

- K. Bérczi, K. Chandrasekaran, T. Király, S. Kulkarni, *Splitting-off in hypergraphs*, 2023.
- K. Chandrasekaran, C. Chekuri, S. Kulkarni, *Hypergraph Splitting-Off via
  Element-Connectivity Preserving Reductions*, arXiv:2508.18637 (2025), Lemma 2.2, Theorem 1.3.
-/

public section

namespace Papers.arxiv_2508_18637

open Finset SimpleGraph

universe u v

section MainProof

variable {V : Type u} {E : Type v}

namespace SplittingOffStageG3

variable [DecidableEq V] {H : MultiHypergraph V E} {s : V} (st : SplittingOffStageG3 H s)

/-- Helper: trimming a finite set `T ⊆ H₀.cutEdges {s}` of hyperedges one by one. -/
private lemma reflTransGen_trim_finset [DecidableEq E] (H₀ : MultiHypergraph V E)
    (T : Finset E) (hT : ∀ e ∈ T, e ∈ H₀.cutEdges {s}) :
    let H₁ : MultiHypergraph V E :=
      { verts := H₀.verts
        edges := H₀.edges
        inc := fun g ↦ if g ∈ T then (H₀.inc g).erase s else H₀.inc g
        inc_subset_verts := fun g hg ↦ by
          split_ifs
          · exact (Finset.erase_subset s _).trans (H₀.inc_subset_verts hg)
          · exact H₀.inc_subset_verts hg
        inc_eq_empty_of_notMem := fun g hg ↦ by
          split_ifs
          · rw [H₀.inc_eq_empty_of_notMem hg, Finset.erase_empty]
          · exact H₀.inc_eq_empty_of_notMem hg }
    Relation.ReflTransGen (HSplittingOffStep s) H₀ H₁ := by
  induction T using Finset.induction_on generalizing H₀ with
  | empty =>
    have heq : H₀ =
        { verts := H₀.verts, edges := H₀.edges,
          inc := fun g ↦ if g ∈ (∅ : Finset E) then (H₀.inc g).erase s else H₀.inc g,
          inc_subset_verts := fun g hg ↦ by simp [H₀.inc_subset_verts hg],
          inc_eq_empty_of_notMem := fun g hg ↦ by simp [H₀.inc_eq_empty_of_notMem hg] } := by
      refine MultiHypergraph.ext rfl rfl ?_; ext g v; simp
    exact heq ▸ Relation.ReflTransGen.refl
  | @insert e T henotT ih =>
    intro H₁
    have hstep : HSplittingOffStep s H₀ (trimHyperedge H₀ s e) :=
      Or.inr ⟨e, hT e (Finset.mem_insert_self e T), rfl⟩
    have hT' : ∀ g ∈ T, g ∈ (trimHyperedge H₀ s e).cutEdges {s} := by
      intro g hgT
      have hge : g ≠ e := fun h ↦ henotT (h ▸ hgT)
      have hcut := hT g (Finset.mem_insert_of_mem hgT)
      rw [MultiHypergraph.mem_cutEdges_iff] at hcut ⊢
      have hinc : (trimHyperedge H₀ s e).inc g = H₀.inc g :=
        trimHyperedge_inc_of_ne H₀ s hge
      simpa [trimHyperedge_edges, hinc] using hcut
    have hrest := ih (trimHyperedge H₀ s e) hT'
    have heq : H₁ =
        { verts := (trimHyperedge H₀ s e).verts
          edges := (trimHyperedge H₀ s e).edges
          inc := fun g ↦ if g ∈ T then ((trimHyperedge H₀ s e).inc g).erase s
            else (trimHyperedge H₀ s e).inc g
          inc_subset_verts := fun g hg ↦ by
            split_ifs
            · exact (Finset.erase_subset s _).trans ((trimHyperedge H₀ s e).inc_subset_verts hg)
            · exact (trimHyperedge H₀ s e).inc_subset_verts hg
          inc_eq_empty_of_notMem := fun g hg ↦ by
            split_ifs
            · rw [(trimHyperedge H₀ s e).inc_eq_empty_of_notMem hg, Finset.erase_empty]
            · exact (trimHyperedge H₀ s e).inc_eq_empty_of_notMem hg } := by
      refine MultiHypergraph.ext (by simp [H₁]) (by simp [H₁]) ?_
      ext g v
      by_cases hge : g = e
      · subst hge
        simp [H₁, henotT, trimHyperedge_inc_self]
      · by_cases hgT : g ∈ T <;>
          simp [H₁, hge, hgT, trimHyperedge_inc_of_ne H₀ s hge]
    rw [heq]
    exact Relation.ReflTransGen.head hstep hrest

/-- Helper: merging a pairwise almost-disjoint group `G_a` into representative `r ∈ G_a` and then
trimming `s` from `r`. -/
private lemma reflTransGen_merge_and_trim_group [DecidableEq E] (H₀ : MultiHypergraph V E)
    (r : E) (G_rest : Finset E) (hrnot : r ∉ G_rest)
    (hr_cut : r ∈ H₀.cutEdges {s})
    (hG_cut : ∀ e ∈ G_rest, e ∈ H₀.cutEdges {s})
    (hdisj_r : ∀ e ∈ G_rest, H₀.inc r ∩ H₀.inc e = {s})
    (hdisj_pair : ∀ e₁ ∈ G_rest, ∀ e₂ ∈ G_rest, e₁ ≠ e₂ → H₀.inc e₁ ∩ H₀.inc e₂ = {s}) :
    let H_final : MultiHypergraph V E :=
      { verts := H₀.verts
        edges := H₀.edges \ G_rest
        inc := fun g ↦
          if g ∈ G_rest then ∅
          else if g = r then ((insert r G_rest).biUnion H₀.inc).erase s
          else H₀.inc g
        inc_subset_verts := fun g hg ↦ by
          rcases Finset.mem_sdiff.1 hg with ⟨hgH, hgnot⟩
          simp only [hgnot, ↓reduceIte]
          split_ifs with hgr
          · refine (Finset.erase_subset s _).trans (Finset.biUnion_subset.2 fun e he ↦ ?_)
            rcases Finset.mem_insert.1 he with rfl | heG
            · exact H₀.inc_subset_verts (H₀.cutEdges_subset_edges {s} hr_cut)
            · exact H₀.inc_subset_verts (H₀.cutEdges_subset_edges {s} (hG_cut e heG))
          · exact H₀.inc_subset_verts hgH
        inc_eq_empty_of_notMem := fun g hg ↦ by
          by_cases hgG : g ∈ G_rest
          · simp [hgG]
          · have hgnotH : g ∉ H₀.edges := fun h ↦ hg (Finset.mem_sdiff.2 ⟨h, hgG⟩)
            have hgr : g ≠ r := fun h ↦ hgnotH (h ▸ H₀.cutEdges_subset_edges {s} hr_cut)
            simp [hgG, hgr, H₀.inc_eq_empty_of_notMem hgnotH] }
    Relation.ReflTransGen (HSplittingOffStep s) H₀ H_final := by
  induction G_rest using Finset.induction_on generalizing H₀ with
  | empty =>
    intro H_final
    have hstep : HSplittingOffStep s H₀ (trimHyperedge H₀ s r) := Or.inr ⟨r, hr_cut, rfl⟩
    have heq : H_final = trimHyperedge H₀ s r := by
      refine MultiHypergraph.ext (by simp [H_final]) (by simp [H_final]) ?_
      ext g v
      by_cases hgr : g = r
      · subst hgr
        simp [H_final, trimHyperedge_inc_self]
      · simp [H_final, hgr, trimHyperedge_inc_of_ne H₀ s hgr]
    rw [heq]
    exact Relation.ReflTransGen.single hstep
  | @insert e G' henotG' ih =>
    intro H_final
    have hre : r ≠ e := fun h ↦ hrnot (h ▸ Finset.mem_insert_self e G')
    have hrnot' : r ∉ G' := fun h ↦ hrnot (Finset.mem_insert_of_mem h)
    have he_cut : e ∈ H₀.cutEdges {s} := hG_cut e (Finset.mem_insert_self e G')
    have hre_inter : H₀.inc r ∩ H₀.inc e = {s} := hdisj_r e (Finset.mem_insert_self e G')
    have hmerge : HSplittingOffStep s H₀ (mergeAlmostDisjoint H₀ r e) := by
      refine Or.inl ⟨r, e, hre, hr_cut, he_cut, fun v ↦ ?_, rfl⟩
      rw [← Finset.mem_inter, hre_inter, Finset.mem_singleton]
    let H₁ := mergeAlmostDisjoint H₀ r e
    have hrH₀ : r ∈ H₀.edges := H₀.cutEdges_subset_edges {s} hr_cut
    have hH1_edges : H₁.edges = H₀.edges.erase e :=
      mergeAlmostDisjoint_edges H₀ r e
    have hH1_inc_r : H₁.inc r = H₀.inc r ∪ H₀.inc e :=
      mergeAlmostDisjoint_inc_left H₀ hre hrH₀
    have hH1_inc_other : ∀ g : E, g ≠ r → g ≠ e → H₁.inc g = H₀.inc g := fun g hgr hge ↦
      mergeAlmostDisjoint_inc_of_ne H₀ hgr hge
    have hr_cut1 : r ∈ H₁.cutEdges {s} := by
      rw [MultiHypergraph.mem_cutEdges_iff] at hr_cut ⊢
      rcases hr_cut with ⟨hrH, ⟨u, hur, huS⟩, ⟨v, hvr, hvS⟩⟩
      refine ⟨by rw [hH1_edges]; exact Finset.mem_erase.2 ⟨hre, hrH⟩,
        ⟨u, hH1_inc_r ▸ Finset.mem_union_left _ hur, huS⟩,
        ⟨v, hH1_inc_r ▸ Finset.mem_union_left _ hvr, hvS⟩⟩
    have hG'_cut1 : ∀ g ∈ G', g ∈ H₁.cutEdges {s} := by
      intro g hg
      have hgr : g ≠ r := fun h ↦ hrnot' (h ▸ hg)
      have hge : g ≠ e := fun h ↦ henotG' (h ▸ hg)
      have hc := hG_cut g (Finset.mem_insert_of_mem hg)
      rw [MultiHypergraph.mem_cutEdges_iff] at hc ⊢
      rw [hH1_edges, Finset.mem_erase, hH1_inc_other g hgr hge]
      exact ⟨⟨hge, hc.1⟩, hc.2⟩
    have hdisj_r1 : ∀ g ∈ G', H₁.inc r ∩ H₁.inc g = {s} := by
      intro g hg
      have hgr : g ≠ r := fun h ↦ hrnot' (h ▸ hg)
      have hge : g ≠ e := fun h ↦ henotG' (h ▸ hg)
      rw [hH1_inc_r, hH1_inc_other g hgr hge, Finset.union_inter_distrib_right,
        hdisj_r g (Finset.mem_insert_of_mem hg),
        hdisj_pair e (Finset.mem_insert_self e G') g (Finset.mem_insert_of_mem hg) hge.symm,
        Finset.union_idempotent]
    have hdisj_pair1 : ∀ e₁ ∈ G', ∀ e₂ ∈ G', e₁ ≠ e₂ → H₁.inc e₁ ∩ H₁.inc e₂ = {s} := by
      intro e₁ he₁ e₂ he₂ h12
      rw [hH1_inc_other e₁ (fun h ↦ hrnot' (h ▸ he₁)) (fun h ↦ henotG' (h ▸ he₁)),
        hH1_inc_other e₂ (fun h ↦ hrnot' (h ▸ he₂)) (fun h ↦ henotG' (h ▸ he₂))]
      exact hdisj_pair e₁ (Finset.mem_insert_of_mem he₁) e₂ (Finset.mem_insert_of_mem he₂) h12
    have hrest := ih H₁ hrnot' hr_cut1 hG'_cut1 hdisj_r1 hdisj_pair1
    have heq : H_final =
        { verts := H₁.verts
          edges := H₁.edges \ G'
          inc := fun g ↦
            if g ∈ G' then ∅
            else if g = r then ((insert r G').biUnion H₁.inc).erase s
            else H₁.inc g
          inc_subset_verts := fun g hg ↦ by
            rcases Finset.mem_sdiff.1 hg with ⟨hgH, hgnot⟩
            simp only [hgnot, ↓reduceIte]
            split_ifs with hgr
            · refine (Finset.erase_subset s _).trans (Finset.biUnion_subset.2 fun g' hg' ↦ ?_)
              rcases Finset.mem_insert.1 hg' with rfl | hg'G
              · exact H₁.inc_subset_verts (H₁.cutEdges_subset_edges {s} hr_cut1)
              · exact H₁.inc_subset_verts (H₁.cutEdges_subset_edges {s} (hG'_cut1 g' hg'G))
            · exact H₁.inc_subset_verts hgH
          inc_eq_empty_of_notMem := fun g hg ↦ by
            by_cases hgG : g ∈ G'
            · simp [hgG]
            · have hgnotH : g ∉ H₁.edges := fun h ↦ hg (Finset.mem_sdiff.2 ⟨h, hgG⟩)
              have hgr : g ≠ r := fun h ↦ hgnotH (h ▸ H₁.cutEdges_subset_edges {s} hr_cut1)
              simp [hgG, hgr, H₁.inc_eq_empty_of_notMem hgnotH] } := by
      refine MultiHypergraph.ext (by simp [H_final, H₁]) ?_ ?_
      · ext g
        simp only [H_final, hH1_edges, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        tauto
      · ext g v
        by_cases hgG' : g ∈ G'
        · simp [H_final, hgG']
        · by_cases hge : g = e
          · subst hge
            simp [H_final, H₁, henotG', hre.symm, mergeAlmostDisjoint_inc_right]
          · by_cases hgr : g = r
            · have hbi :
                  (insert r G').biUnion H₁.inc = (insert r (insert e G')).biUnion H₀.inc := by
                ext x
                simp only [Finset.mem_biUnion, Finset.mem_insert]
                constructor
                · rintro ⟨g', hg'r | hg', hxg'⟩
                  · rw [hg'r, hH1_inc_r, Finset.mem_union] at hxg'
                    rcases hxg' with h1 | h2
                    · exact ⟨r, Or.inl rfl, h1⟩
                    · exact ⟨e, Or.inr (Or.inl rfl), h2⟩
                  · rw [hH1_inc_other g' (fun h ↦ hrnot' (h ▸ hg')) (fun h ↦ henotG' (h ▸ hg'))]
                      at hxg'
                    exact ⟨g', Or.inr (Or.inr hg'), hxg'⟩
                · rintro ⟨g', hg'r | hg'e | hg', hxg'⟩
                  · rw [hg'r] at hxg'
                    exact ⟨r, Or.inl rfl, hH1_inc_r ▸ Finset.mem_union_left _ hxg'⟩
                  · rw [hg'e] at hxg'
                    exact ⟨r, Or.inl rfl, hH1_inc_r ▸ Finset.mem_union_right _ hxg'⟩
                  · exact ⟨g', Or.inr hg',
                      (hH1_inc_other g' (fun h ↦ hrnot' (h ▸ hg'))
                        (fun h ↦ henotG' (h ▸ hg'))).symm ▸ hxg'⟩
              simp [H_final, hgr, hre, hrnot', hbi]
            · simp [H_final, hgG', hge, hgr, hH1_inc_other g hgr hge]
    rw [heq]
    exact Relation.ReflTransGen.head hmerge hrest

/-- **Lemma 2.2 (`lem:h-splitting-off`, `main.tex:466-499`)**:
Assuming `H` has no hyperedges of cardinality `≤ 1` (`∀ e ∈ H.edges, 2 ≤ #(H.inc e)`), the
constructed hypergraph `H*` is a complete `h`-splitting-off at `s` from `H`. -/
theorem isCompleteHSplittingOff_Hstar (hcard : ∀ e ∈ H.edges, 2 ≤ #(H.inc e)) :
    IsCompleteHSplittingOff H s st.Hstar := by
  classical
  refine ⟨st.Hstar_degree_s_eq_zero, ?_⟩
  -- Every hyperedge incident to `s` in `H` belongs to `H.cutEdges {s}` (since `#(H.inc e) ≥ 2`).
  have hEs_cut : ∀ e ∈ H.incEdges s, e ∈ H.cutEdges {s} := by
    intro e he
    rcases MultiHypergraph.mem_incEdges_iff.1 he with ⟨heH, hsinc⟩
    have hc := hcard e heH
    have hex : ∃ w ∈ H.inc e, w ≠ s := by
      have hpos : 0 < #((H.inc e).erase s) := by
        rw [Finset.card_erase_of_mem hsinc]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.1 hpos
      exact ⟨w, (Finset.mem_erase.1 hw).2, (Finset.mem_erase.1 hw).1⟩
    obtain ⟨w, hwe, hws⟩ := hex
    exact MultiHypergraph.mem_cutEdges_iff.2
      ⟨heH, ⟨s, hsinc, Finset.mem_singleton_self s⟩, ⟨w, hwe, by simp [hws]⟩⟩
  -- Phase 1: trim all hyperedges in `F₀ = H.incEdges s \ K`.
  have hF0_cut : ∀ e ∈ st.F0, e ∈ H.cutEdges {s} := fun e he ↦
    hEs_cut e (st.mem_F0_iff.1 he).1
  let H_after_F0 : MultiHypergraph V E :=
    { verts := H.verts
      edges := H.edges
      inc := fun g ↦ if g ∈ st.F0 then (H.inc g).erase s else H.inc g
      inc_subset_verts := fun g hg ↦ by
        split_ifs
        · exact (Finset.erase_subset s _).trans (H.inc_subset_verts hg)
        · exact H.inc_subset_verts hg
      inc_eq_empty_of_notMem := fun g hg ↦ by
        split_ifs
        · rw [H.inc_eq_empty_of_notMem hg, Finset.erase_empty]
        · exact H.inc_eq_empty_of_notMem hg }
  have hphase1 : Relation.ReflTransGen (HSplittingOffStep s) H H_after_F0 :=
    reflTransGen_trim_finset H st.F0 hF0_cut
  -- Phase 2: inductively process active `a ∈ S₂` (those with `(Fa a).Nonempty`), merging and
  -- trimming each group `Fa a` into `rep a` (by Claim 2.1, pairs in `Fa a` are almost-disjoint).
  let activeS2 : Finset st.S₂ := Finset.univ.filter fun a ↦ (st.Fa a).Nonempty
  let stageH (A : Finset st.S₂) : MultiHypergraph V E :=
    { verts := H.verts
      edges := H.edges \ (A.biUnion fun a ↦
        if ha : (st.Fa a).Nonempty then (st.Fa a).erase (st.rep a ha) else ∅)
      inc := fun g ↦
        if h : ∃ a ∈ A, ∃ ha : (st.Fa a).Nonempty, st.rep a ha = g then
          ((st.Fa h.choose).biUnion H.inc).erase s
        else if ∃ a ∈ A, ∃ ha : (st.Fa a).Nonempty, g ∈ (st.Fa a).erase (st.rep a ha) then
          ∅
        else if g ∈ st.F0 then
          (H.inc g).erase s
        else
          H.inc g
      inc_subset_verts := fun g hg ↦ by
        split_ifs with h1 h2 h3
        · refine (Finset.erase_subset s _).trans (Finset.biUnion_subset.2 fun e he ↦ ?_)
          exact H.inc_subset_verts
            (MultiHypergraph.mem_incEdges_iff.1 (st.K_subset (st.mem_Fa_iff.1 he).1)).1
        · exact Finset.empty_subset _
        · exact (Finset.erase_subset s _).trans (H.inc_subset_verts (Finset.mem_sdiff.1 hg).1)
        · exact H.inc_subset_verts (Finset.mem_sdiff.1 hg).1
      inc_eq_empty_of_notMem := fun g hg ↦ by
        split_ifs with h1 h2 h3
        · exfalso
          obtain ⟨a, haA, ha, rfl⟩ := h1
          apply hg
          refine Finset.mem_sdiff.2 ⟨(MultiHypergraph.mem_incEdges_iff.1
            (st.K_subset (st.mem_Fa_iff.1 (st.rep_mem_Fa ha)).1)).1, fun hm ↦ ?_⟩
          obtain ⟨b, hbA, hbg⟩ := Finset.mem_biUnion.1 hm
          split_ifs at hbg with hb
          · rcases Finset.mem_erase.1 hbg with ⟨hne, hmemFb⟩
            have hab : a = b := by
              have h1' := st.mem_Fa_iff.1 (st.rep_mem_Fa ha)
              have h2' := st.mem_Fa_iff.1 hmemFb
              exact h1'.2.choose_spec.symm.trans h2'.2.choose_spec
            subst hab; exact hne rfl
          · exact Finset.notMem_empty _ hbg
        · rfl
        · exfalso
          apply hg
          refine Finset.mem_sdiff.2 ⟨(MultiHypergraph.mem_incEdges_iff.1 (st.mem_F0_iff.1 h3).1).1,
            fun hm ↦ ?_⟩
          obtain ⟨b, _, hbg⟩ := Finset.mem_biUnion.1 hm
          split_ifs at hbg with hb
          · exact (st.mem_F0_iff.1 h3).2 (st.mem_Fa_iff.1 (Finset.mem_erase.1 hbg).2).1
          · exact Finset.notMem_empty _ hbg
        · by_cases hgH : g ∈ H.edges
          · exfalso
            apply hg
            refine Finset.mem_sdiff.2 ⟨hgH, fun hm ↦ ?_⟩
            obtain ⟨b, hbA, hbg⟩ := Finset.mem_biUnion.1 hm
            split_ifs at hbg with hb
            · exact h2 ⟨b, hbA, hb, hbg⟩
            · exact Finset.notMem_empty _ hbg
          · exact H.inc_eq_empty_of_notMem hgH }
  have hphase2 : ∀ A : Finset st.S₂, A ⊆ activeS2 →
      Relation.ReflTransGen (HSplittingOffStep s) H_after_F0 (stageH A) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      have heq : stageH ∅ = H_after_F0 := by
        refine MultiHypergraph.ext rfl (by simp [stageH, H_after_F0]) ?_
        ext g v; simp [stageH, H_after_F0]
      rw [heq]
    | @insert a A hanotA ih =>
      intro hAsub
      have ha_ne : (st.Fa a).Nonempty :=
        (Finset.mem_filter.1 (hAsub (Finset.mem_insert_self a A))).2
      have hAsub' : A ⊆ activeS2 := (Finset.subset_insert a A).trans hAsub
      have hprev := ih hAsub'
      -- Every `e ∈ Fa a` is untouched in `stageH A`!
      have hFa_untouched : ∀ e ∈ st.Fa a, e ∈ (stageH A).edges ∧ (stageH A).inc e = H.inc e := by
        intro e heFa
        have heK : e ∈ st.K := (st.mem_Fa_iff.1 heFa).1
        have heEs : e ∈ H.incEdges s := st.K_subset heK
        have heH : e ∈ H.edges := (MultiHypergraph.mem_incEdges_iff.1 heEs).1
        have henotF0 : e ∉ st.F0 := fun h ↦ (st.mem_F0_iff.1 h).2 heK
        have hnot_in_A : ∀ b ∈ A, e ∉ st.Fa b := fun b hbA hFb ↦ by
          have hab : a = b := by
            have h1 := st.mem_Fa_iff.1 heFa
            have h2 := st.mem_Fa_iff.1 hFb
            exact h1.2.choose_spec.symm.trans h2.2.choose_spec
          exact hanotA (hab ▸ hbA)
        constructor
        · refine Finset.mem_sdiff.2 ⟨heH, fun hm ↦ ?_⟩
          obtain ⟨b, hbA, hbe⟩ := Finset.mem_biUnion.1 hm
          split_ifs at hbe with hb
          · exact hnot_in_A b hbA (Finset.mem_erase.1 hbe).2
          · exact Finset.notMem_empty _ hbe
        · simp only [stageH]
          have h1 : ¬ ∃ b ∈ A, ∃ hb : (st.Fa b).Nonempty, st.rep b hb = e := by
            rintro ⟨b, hbA, hb, rfl⟩; exact hnot_in_A b hbA (st.rep_mem_Fa hb)
          have h2 : ¬ ∃ b ∈ A, ∃ hb : (st.Fa b).Nonempty, e ∈ (st.Fa b).erase (st.rep b hb) := by
            rintro ⟨b, hbA, hb, heFb⟩; exact hnot_in_A b hbA (Finset.mem_erase.1 heFb).2
          simp only [h1, h2, henotF0, ↓reduceDIte, ↓reduceIte]
      let r := st.rep a ha_ne
      let G_rest := (st.Fa a).erase r
      have hr_cut : r ∈ (stageH A).cutEdges {s} := by
        have hcut := hEs_cut r (st.K_subset (st.mem_Fa_iff.1 (st.rep_mem_Fa ha_ne)).1)
        have hunt := hFa_untouched r (st.rep_mem_Fa ha_ne)
        rw [MultiHypergraph.mem_cutEdges_iff] at hcut ⊢
        exact ⟨hunt.1, hunt.2.symm ▸ hcut.2⟩
      have hG_cut : ∀ e ∈ G_rest, e ∈ (stageH A).cutEdges {s} := by
        intro e he
        have heFa : e ∈ st.Fa a := (Finset.mem_erase.1 he).2
        have hcut := hEs_cut e (st.K_subset (st.mem_Fa_iff.1 heFa).1)
        have hunt := hFa_untouched e heFa
        rw [MultiHypergraph.mem_cutEdges_iff] at hcut ⊢
        exact ⟨hunt.1, hunt.2.symm ▸ hcut.2⟩
      have hdisj_r : ∀ e ∈ G_rest, (stageH A).inc r ∩ (stageH A).inc e = {s} := by
        intro e he
        rcases Finset.mem_erase.1 he with ⟨hne, heFa⟩
        rw [(hFa_untouched r (st.rep_mem_Fa ha_ne)).2, (hFa_untouched e heFa).2]
        exact st.near_disjoint_of_adj_in_G3 (st.rep_mem_Fa ha_ne) heFa hne.symm
      have hdisj_pair : ∀ e₁ ∈ G_rest, ∀ e₂ ∈ G_rest, e₁ ≠ e₂ →
          (stageH A).inc e₁ ∩ (stageH A).inc e₂ = {s} := by
        intro e₁ he₁ e₂ he₂ h12
        have h1Fa := (Finset.mem_erase.1 he₁).2
        have h2Fa := (Finset.mem_erase.1 he₂).2
        rw [(hFa_untouched e₁ h1Fa).2, (hFa_untouched e₂ h2Fa).2]
        exact st.near_disjoint_of_adj_in_G3 h1Fa h2Fa h12
      have hstep := reflTransGen_merge_and_trim_group (stageH A) r G_rest
        (Finset.notMem_erase r _) hr_cut hG_cut hdisj_r hdisj_pair
      -- Show the output of `reflTransGen_merge_and_trim_group` equals `stageH (insert a A)`.
      have heq_next : stageH (insert a A) =
          { verts := (stageH A).verts
            edges := (stageH A).edges \ G_rest
            inc := fun g ↦
              if g ∈ G_rest then ∅
              else if g = r then ((insert r G_rest).biUnion (stageH A).inc).erase s
              else (stageH A).inc g
            inc_subset_verts := fun g hg ↦ by
              rcases Finset.mem_sdiff.1 hg with ⟨hgH, hgnot⟩
              simp only [hgnot, ↓reduceIte]
              split_ifs with hgr
              · refine (Finset.erase_subset s _).trans (Finset.biUnion_subset.2 fun e he ↦ ?_)
                rcases Finset.mem_insert.1 he with rfl | heG
                · exact (stageH A).inc_subset_verts ((stageH A).cutEdges_subset_edges {s} hr_cut)
                · exact (stageH A).inc_subset_verts
                    ((stageH A).cutEdges_subset_edges {s} (hG_cut e heG))
              · exact (stageH A).inc_subset_verts hgH
            inc_eq_empty_of_notMem := fun g hg ↦ by
              by_cases hgG : g ∈ G_rest
              · simp [hgG]
              · have hgnotH : g ∉ (stageH A).edges := fun h ↦ hg (Finset.mem_sdiff.2 ⟨h, hgG⟩)
                have hgr : g ≠ r := fun h ↦
                  hgnotH (h ▸ (stageH A).cutEdges_subset_edges {s} hr_cut)
                simp [hgG, hgr, (stageH A).inc_eq_empty_of_notMem hgnotH] } := by
        refine MultiHypergraph.ext rfl ?_ ?_
        · ext g
          simp only [stageH, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert,
            G_rest, r]
          constructor
          · rintro ⟨hgH, hnot⟩
            refine ⟨⟨hgH, fun ⟨b, hbA, hbg⟩ ↦ hnot ⟨b, Or.inr hbA, hbg⟩⟩,
              fun hga ↦ hnot ⟨a, Or.inl rfl, by simp [ha_ne, hga]⟩⟩
          · rintro ⟨⟨hgH, hnotA⟩, hnota⟩
            refine ⟨hgH, ?_⟩
            rintro ⟨b, rfl | hbA, hbg⟩
            · simp only [ha_ne, ↓reduceDIte] at hbg; exact hnota hbg
            · exact hnotA ⟨b, hbA, hbg⟩
        · ext g v
          have hbi_eq : (insert r G_rest).biUnion (stageH A).inc = (st.Fa a).biUnion H.inc := by
            have hins : insert r G_rest = st.Fa a := Finset.insert_erase (st.rep_mem_Fa ha_ne)
            rw [hins]
            exact Finset.biUnion_congr rfl fun e he ↦ (hFa_untouched e he).2
          by_cases hgG : g ∈ G_rest
          · have hnot1 : ¬ ∃ b ∈ insert a A, ∃ hb : (st.Fa b).Nonempty, st.rep b hb = g := by
              rintro ⟨b, hb, hb_ne, rfl⟩
              rcases Finset.mem_erase.1 hgG with ⟨hne, hFb⟩
              have hab : a = b := by
                have h1 := st.mem_Fa_iff.1 hFb
                have h2 := st.mem_Fa_iff.1 (st.rep_mem_Fa hb_ne)
                exact h1.2.choose_spec.symm.trans h2.2.choose_spec
              subst hab; exact hne rfl
            have h2 : ∃ b ∈ insert a A, ∃ hb : (st.Fa b).Nonempty,
                g ∈ (st.Fa b).erase (st.rep b hb) := ⟨a, Finset.mem_insert_self a A, ha_ne, hgG⟩
            simp only [stageH, hgG, hnot1, h2, ↓reduceDIte, ↓reduceIte]
          · by_cases hgr : g = r
            · subst hgr
              have h1 : ∃ b ∈ insert a A, ∃ hb : (st.Fa b).Nonempty, st.rep b hb = r :=
                ⟨a, Finset.mem_insert_self a A, ha_ne, rfl⟩
              have hch : h1.choose = a :=
                st.rep_injective h1.choose_spec.2.choose ha_ne h1.choose_spec.2.choose_spec
              simp only [stageH, hgG, h1, hch, hbi_eq, ↓reduceDIte, ↓reduceIte]
            · -- `g ∉ Fa a`, so membership in `insert a A` matches membership in `A`.
              have hgnotFa : g ∉ st.Fa a := fun h ↦ hgG (Finset.mem_erase.2 ⟨hgr, h⟩)
              have h1_iff : (∃ b ∈ insert a A, ∃ hb : (st.Fa b).Nonempty, st.rep b hb = g) ↔
                  (∃ b ∈ A, ∃ hb : (st.Fa b).Nonempty, st.rep b hb = g) := by
                constructor
                · rintro ⟨b, hb, hbn, hbg⟩
                  rcases Finset.mem_insert.1 hb with rfl | hbA
                  · exact (hgr hbg.symm).elim
                  · exact ⟨b, hbA, hbn, hbg⟩
                · rintro ⟨b, hbA, hbn, hbg⟩
                  exact ⟨b, Finset.mem_insert_of_mem hbA, hbn, hbg⟩
              have h2_iff : (∃ b ∈ insert a A, ∃ hb : (st.Fa b).Nonempty,
                    g ∈ (st.Fa b).erase (st.rep b hb)) ↔
                  (∃ b ∈ A, ∃ hb : (st.Fa b).Nonempty, g ∈ (st.Fa b).erase (st.rep b hb)) := by
                constructor
                · rintro ⟨b, hb, hbn, hbg⟩
                  rcases Finset.mem_insert.1 hb with rfl | hbA
                  · exact (hgG hbg).elim
                  · exact ⟨b, hbA, hbn, hbg⟩
                · rintro ⟨b, hbA, hbn, hbg⟩
                  exact ⟨b, Finset.mem_insert_of_mem hbA, hbn, hbg⟩
              by_cases h1 : ∃ b ∈ A, ∃ hb : (st.Fa b).Nonempty, st.rep b hb = g
              · have h1' : ∃ b ∈ insert a A, ∃ hb : (st.Fa b).Nonempty, st.rep b hb = g :=
                  h1_iff.2 h1
                have hch : h1'.choose = h1.choose :=
                  st.rep_injective h1'.choose_spec.2.choose h1.choose_spec.2.choose
                    (h1'.choose_spec.2.choose_spec.trans h1.choose_spec.2.choose_spec.symm)
                simp only [stageH, hgG, hgr, h1, h1', hch, ↓reduceDIte, ↓reduceIte]
              · have h1' : ¬ ∃ b ∈ insert a A, ∃ hb : (st.Fa b).Nonempty, st.rep b hb = g :=
                  fun h ↦ h1 (h1_iff.1 h)
                by_cases h2 : ∃ b ∈ A, ∃ hb : (st.Fa b).Nonempty, g ∈ (st.Fa b).erase (st.rep b hb)
                · have h2' := h2_iff.2 h2
                  simp only [stageH, hgG, hgr, h1, h1', h2, h2', ↓reduceDIte, ↓reduceIte]
                · have h2' : ¬ ∃ b ∈ insert a A, ∃ hb : (st.Fa b).Nonempty,
                      g ∈ (st.Fa b).erase (st.rep b hb) := fun h ↦ h2 (h2_iff.1 h)
                  simp only [stageH, hgG, hgr, h1, h1', h2, h2', ↓reduceDIte, ↓reduceIte]
      rw [heq_next]
      exact hprev.trans hstep
  -- Finally, check `stageH activeS2 = st.Hstar`!
  have hfinal_eq : stageH activeS2 = st.Hstar := by
    refine MultiHypergraph.ext st.Hstar_verts.symm ?_ ?_
    · ext e
      rw [st.mem_Hstar_edges_iff]
      simp only [stageH, Finset.mem_sdiff, Finset.mem_biUnion, activeS2,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨heH, hnot⟩
        by_cases heK : e ∈ st.K
        · right
          let a := st.φ ⟨e, st.K_subset heK⟩
          have ha : (st.Fa a).Nonempty := ⟨e, st.mem_Fa_iff.2 ⟨heK, st.K_subset heK, rfl⟩⟩
          refine ⟨a, ha, ?_⟩
          by_contra hne
          exact hnot ⟨a, ha, by
            simp only [ha, ↓reduceDIte, Finset.mem_erase]
            exact ⟨Ne.symm hne, st.mem_Fa_iff.2 ⟨heK, st.K_subset heK, rfl⟩⟩⟩
        · exact Or.inl ⟨heH, heK⟩
      · rintro (⟨heH, heK⟩ | ⟨a, ha, rfl⟩)
        · refine ⟨heH, fun ⟨b, hb, hbe⟩ ↦ ?_⟩
          simp only [hb, ↓reduceDIte] at hbe
          exact heK (st.mem_Fa_iff.1 (Finset.mem_erase.1 hbe).2).1
        · refine ⟨(MultiHypergraph.mem_incEdges_iff.1
            (st.K_subset (st.mem_Fa_iff.1 (st.rep_mem_Fa ha)).1)).1, fun ⟨b, hb, hbe⟩ ↦ ?_⟩
          simp only [hb, ↓reduceDIte] at hbe
          rcases Finset.mem_erase.1 hbe with ⟨hne, hmem⟩
          have hab : a = b := by
            have h1 := st.mem_Fa_iff.1 (st.rep_mem_Fa ha)
            have h2 := st.mem_Fa_iff.1 hmem
            exact h1.2.choose_spec.symm.trans h2.2.choose_spec
          subst hab; exact hne rfl
    · funext e
      simp only [stageH, activeS2, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1_iff : (∃ a : st.S₂, (st.Fa a).Nonempty ∧ ∃ ha : (st.Fa a).Nonempty, st.rep a ha = e) ↔
          (∃ a : st.S₂, ∃ ha : (st.Fa a).Nonempty, st.rep a ha = e) :=
        ⟨fun ⟨a, _, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, ha, h⟩⟩
      by_cases h1 : ∃ a : st.S₂, ∃ ha : (st.Fa a).Nonempty, st.rep a ha = e
      · have h1' := h1_iff.2 h1
        rcases h1 with ⟨a, ha, rfl⟩
        have hch : h1'.choose = a :=
          st.rep_injective h1'.choose_spec.2.choose ha h1'.choose_spec.2.choose_spec
        simp only [h1', ↓reduceDIte, hch, st.Hstar_inc_rep ha]
      · have h1' : ¬ ∃ a : st.S₂, (st.Fa a).Nonempty ∧ ∃ ha : (st.Fa a).Nonempty, st.rep a ha = e :=
          fun h ↦ h1 (h1_iff.1 h)
        by_cases heK : e ∈ st.K
        · have h2 : ∃ a : st.S₂, (st.Fa a).Nonempty ∧ ∃ ha : (st.Fa a).Nonempty,
              e ∈ (st.Fa a).erase (st.rep a ha) := by
            let a := st.φ ⟨e, st.K_subset heK⟩
            have ha : (st.Fa a).Nonempty := ⟨e, st.mem_Fa_iff.2 ⟨heK, st.K_subset heK, rfl⟩⟩
            have hne : e ≠ st.rep a ha := fun heq ↦ h1 ⟨a, ha, heq.symm⟩
            exact ⟨a, ha, ha, Finset.mem_erase.2 ⟨hne, st.mem_Fa_iff.2 ⟨heK, st.K_subset heK, rfl⟩⟩⟩
          have henotStar : e ∉ st.Hstar.edges := by
            rw [st.mem_Hstar_edges_iff]; push Not
            exact ⟨fun _ ↦ heK, fun a ha h ↦ h1 ⟨a, ha, h⟩⟩
          simp only [h1', h2, ↓reduceDIte, ↓reduceIte, st.Hstar.inc_eq_empty_of_notMem henotStar]
        · have h2 : ¬ ∃ a : st.S₂, (st.Fa a).Nonempty ∧ ∃ ha : (st.Fa a).Nonempty,
              e ∈ (st.Fa a).erase (st.rep a ha) := by
            rintro ⟨a, _, _, heFa⟩
            exact heK (st.mem_Fa_iff.1 (Finset.mem_erase.1 heFa).2).1
          by_cases heH : e ∈ H.edges
          · rw [st.Hstar_inc_not_mem_K heH heK]
            by_cases hsinc : s ∈ H.inc e
            · have heF0 : e ∈ st.F0 :=
                st.mem_F0_iff.2 ⟨MultiHypergraph.mem_incEdges_iff.2 ⟨heH, hsinc⟩, heK⟩
              simp only [h1', h2, heF0, ↓reduceDIte, ↓reduceIte]
            · have henotF0 : e ∉ st.F0 := fun h ↦
                hsinc (MultiHypergraph.mem_incEdges_iff.1 (st.mem_F0_iff.1 h).1).2
              simp only [h1', h2, henotF0, ↓reduceDIte, ↓reduceIte,
                Finset.erase_eq_of_notMem hsinc]
          · have henotF0 : e ∉ st.F0 := fun h ↦
              heH (MultiHypergraph.mem_incEdges_iff.1 (st.mem_F0_iff.1 h).1).1
            have henotStar : e ∉ st.Hstar.edges := by
              rw [st.mem_Hstar_edges_iff]; push Not
              exact ⟨fun h ↦ False.elim (heH h), fun a ha h ↦ h1 ⟨a, ha, h⟩⟩
            simp only [h1', h2, henotF0, ↓reduceDIte, ↓reduceIte,
              H.inc_eq_empty_of_notMem heH, st.Hstar.inc_eq_empty_of_notMem henotStar]
  rw [← hfinal_eq]
  exact hphase1.trans (hphase2 activeS2 Finset.Subset.rfl)

end SplittingOffStageG3

/-- **Theorem 1.3 (`thm:complete-splitting-off`, Bérczi–Chandrasekaran–Király–Kulkarni 2023;
alternative proof by Chandrasekaran–Chekuri–Kulkarni 2025).**
Given a finite hypergraph `H = (V + s, E)` with no hyperedges of cardinality `≤ 1`, there exists
a hypergraph `H*` that is a complete `h`-splitting-off at `s` from `H` such that
`λ_{H*}(u, v) = λ_H(u, v)` for every distinct `u, v ∈ V`. -/
theorem exists_complete_h_splitting_off (H : MultiHypergraph V E)
    (s : V) (hcard : ∀ e ∈ H.edges, 2 ≤ #(H.inc e)) :
    ∃ Hstar : MultiHypergraph V E,
      IsCompleteHSplittingOff H s Hstar ∧
        ∀ u ∈ H.verts, ∀ v ∈ H.verts, u ≠ s → v ≠ s → u ≠ v →
          hyperedgeConn Hstar u v = hyperedgeConn H u v := by
  classical
  obtain ⟨st⟩ := exists_splittingOffStageG3 H s
  refine ⟨st.Hstar, st.isCompleteHSplittingOff_Hstar hcard, fun u hu v hv hus hvs huv ↦ ?_⟩
  exact st.preserve_connectivity
    ⟨u, Finset.mem_erase.2 ⟨hus, hu⟩⟩ ⟨v, Finset.mem_erase.2 ⟨hvs, hv⟩⟩ huv

end MainProof

end Papers.arxiv_2508_18637
