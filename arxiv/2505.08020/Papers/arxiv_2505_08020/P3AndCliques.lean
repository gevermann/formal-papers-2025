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

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2505_08020.KeyLemma

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Three-Vertex Paths and Cliques in List Colouring Reconfiguration (`P3-lem` and `clique-lem`)

Formalizes Lemmas `P3-lem` and `clique-lem` from Section 4.1 of `arXiv:2505.08020`:
- `pathGraph_three_exists_seq`, `pathGraph_three_equiv` (`P3-lem`): any two unfrozen
  `+1`-list colourings on `pathGraph 3` are connected by a recolouring sequence of length at
  most `12`.
- `clique_frozen_of_union_card_eq` (`clique-lem`, part 1): on `(⊤ : SimpleGraph V)` with a
  `+1`-list assignment `L`, if `|⋃ v, L v| = |V|`, then all lists are identical and every
  proper `L`-colouring is frozen.
- `clique_exists_seq_of_union_card_gt`, `clique_dist_le_of_union_card_gt` (`clique-lem`, part 2):
  if `|V| ≥ 2` and `|⋃ v, L v| > |V|`, any two proper `L`-colourings are connected in at most
  `3 * |V| / 2 + 2` steps.

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`):
- Lemma `\label{P3-lem}` (lines 1041-1053): `pathGraph_three_exists_seq`,
  `pathGraph_three_equiv`.
- Lemma `\label{clique-lem}` (lines 1124-1167): `clique_frozen_of_union_card_eq`,
  `clique_exists_seq_of_union_card_gt`, `clique_dist_le_of_union_card_gt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

section SharedHelpers

variable {V α : Type*}

private lemma append_length_sub_one {X : Type*} {s₁ s₂ : List X}
    (h₁ : s₁ ≠ []) (h₂ : s₂ ≠ []) :
    (s₁ ++ s₂.tail).length - 1 = (s₁.length - 1) + (s₂.length - 1) := by
  have hp₁ : 0 < s₁.length := List.length_pos_of_ne_nil h₁
  have hp₂ : 0 < s₂.length := List.length_pos_of_ne_nil h₂
  simp only [List.length_append, List.length_tail]
  omega

private lemma recolor_step_from_unfrozen {G : SimpleGraph V}
    {L : V → Finset α} {a : G.Coloring α} (ha : a.RespectsList L) (u : V)
    (hu : IsVertexUnfrozen G L a u) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧
      c u ≠ a u ∧
      (∀ z : V, z ≠ u → c z = a z) ∧
      seq.length = 2 := by
  obtain ⟨col, hcolL, hcolne, hcolnbr⟩ := hu
  let c := a.recolorVertex u col hcolnbr
  exact ⟨c, [a, c], IsListRecoloringSeqFrom.of_recolorVertex ha u col hcolnbr hcolL,
    by simpa [c] using hcolne, fun z hz ↦ a.recolorVertex_of_ne u col hcolnbr hz, rfl⟩

private lemma recolor_step_to_target {G : SimpleGraph V}
    {L : V → Finset α} {a : G.Coloring α} (ha : a.RespectsList L) (u : V) (col : α)
    (hcolL : col ∈ L u) (hnbr : ∀ z : V, G.Adj u z → a z ≠ col) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧
      c u = col ∧
      (∀ z : V, z ≠ u → c z = a z) ∧
      seq.length - 1 ≤ 1 := by
  classical
  by_cases hau : a u = col
  · exact ⟨a, [a], IsListRecoloringSeqFrom.refl ha, hau, fun _ _ ↦ rfl, by simp⟩
  · let c := a.recolorVertex u col hnbr
    exact ⟨c, [a, c], IsListRecoloringSeqFrom.of_recolorVertex ha u col hnbr hcolL,
      by simp [c], fun z hz ↦ a.recolorVertex_of_ne u col hnbr hz, by simp⟩

private lemma exists_mem_notMem_finset {S T : Finset α} (h : T.card < S.card) :
    ∃ x ∈ S, x ∉ T := by
  classical
  by_contra hno
  push Not at hno
  exact absurd (Finset.card_le_card (Finset.subset_iff.mpr hno)) (by omega)

end SharedHelpers

section P3Lemma

variable {α : Type*}

private def revColoring {n : ℕ} (c : (pathGraph n).Coloring α) : (pathGraph n).Coloring α :=
  Coloring.mk (fun k ↦ c (TauCeti.pathGraphRevIso n k)) fun {_ _} huv ↦
    c.valid ((TauCeti.pathGraphRevIso n).map_adj_iff.mpr huv)

private lemma revColoring_apply {n : ℕ} (c : (pathGraph n).Coloring α) (k : Fin n) :
    revColoring c k = c (TauCeti.pathGraphRevIso n k) := rfl

private lemma revColoring_revColoring {n : ℕ} (c : (pathGraph n).Coloring α) :
    revColoring (revColoring c) = c := by
  ext k
  simp only [revColoring_apply, TauCeti.pathGraphRevIso_apply, Fin.rev_rev]

private lemma revColoring_respectsList {n : ℕ} {L : Fin n → Finset α}
    {c : (pathGraph n).Coloring α}
    (hc : c.RespectsList (fun k ↦ L (TauCeti.pathGraphRevIso n k))) :
    (revColoring c).RespectsList L := fun k ↦ by
  have hk := hc (TauCeti.pathGraphRevIso n k)
  simpa only [revColoring_apply, TauCeti.pathGraphRevIso_apply, Fin.rev_rev] using hk

private lemma revColoring_seq {n : ℕ} {L : Fin n → Finset α}
    {a b : (pathGraph n).Coloring α} {seq : List ((pathGraph n).Coloring α)}
    (hseq : IsListRecoloringSeqFrom (fun k ↦ L (TauCeti.pathGraphRevIso n k))
      (revColoring a) (revColoring b) seq) :
    IsListRecoloringSeqFrom L a b (seq.map revColoring) := by
  let φ := TauCeti.pathGraphRevIso n
  refine ⟨⟨?_, ?_, ?_⟩, fun d hd ↦ ?_⟩
  · rw [isRecoloringSeq_iff, List.isChain_map]
    exact hseq.1.1.imp fun c₁ c₂ ⟨v, hv⟩ ↦ ⟨φ v, fun w hw ↦ by
      have hne : φ w ≠ v := fun h ↦ hw (by
        have := congrArg φ h
        simpa only [φ, TauCeti.pathGraphRevIso_apply, Fin.rev_rev] using this)
      exact hv (φ w) hne⟩
  · rw [List.head?_map, hseq.1.2.1]; exact congrArg some (revColoring_revColoring a)
  · rw [List.getLast?_map, hseq.1.2.2]; exact congrArg some (revColoring_revColoring b)
  · obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hd
    exact revColoring_respectsList (hseq.2 c hc_mem)

private lemma p3_adj_zero {z : Fin 3} : (pathGraph 3).Adj 0 z ↔ z = 1 := by
  fin_cases z <;> simp [pathGraph_adj]

private lemma p3_adj_one {z : Fin 3} : (pathGraph 3).Adj 1 z ↔ z = 0 ∨ z = 2 := by
  fin_cases z <;> simp [pathGraph_adj]

private lemma p3_adj_two {z : Fin 3} : (pathGraph 3).Adj 2 z ↔ z = 1 := by
  fin_cases z <;> simp [pathGraph_adj]

private lemma p3_deg_zero : (pathGraph 3).degree 0 = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h : (pathGraph 3).neighborFinset 0 = {1} := by
    ext z; simp [mem_neighborFinset, p3_adj_zero]
  rw [h, Finset.card_singleton]

private lemma p3_deg_one : (pathGraph 3).degree 1 = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h : (pathGraph 3).neighborFinset 1 = {0, 2} := by
    ext z; simp [mem_neighborFinset, p3_adj_one]
  rw [h, Finset.card_pair (by decide)]

private lemma p3_deg_two : (pathGraph 3).degree 2 = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h : (pathGraph 3).neighborFinset 2 = {1} := by
    ext z; simp [mem_neighborFinset, p3_adj_two]
  rw [h, Finset.card_singleton]

private lemma p3_not_subset_left {L : Fin 3 → Finset α}
    (hL1 : 3 ≤ (L 1).card) {x : α} (hx0 : x ∈ L 0) (hx1 : x ∉ L 1)
    {a b : (pathGraph 3).Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L) :
    ∃ seq : List ((pathGraph 3).Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 5 := by
  classical
  have h1_free : ∀ d : (pathGraph 3).Coloring α, d 0 = x → ∀ col ∈ L 1,
      d 2 ≠ col → ∀ z : Fin 3, (pathGraph 3).Adj 1 z → d z ≠ col := by
    intro d hd0 col hcol h2 z h1z heq
    rcases p3_adj_one.mp h1z with rfl | rfl
    · exact hx1 (hd0 ▸ heq ▸ hcol)
    · exact h2 heq
  obtain ⟨c₁, s₁, hs₁, hc₁0, _, hl₁⟩ :=
    recolor_step_to_target ha 0 x hx0 fun z h0z heq ↦ by
      rw [p3_adj_zero.mp h0z] at heq; exact hx1 (heq ▸ ha 1)
  have hc₁L := hs₁.2 c₁ (List.mem_of_getLast? hs₁.1.2.2)
  have hc_mid : ∃ (c₃ : (pathGraph 3).Coloring α) (s₂₃ : List ((pathGraph 3).Coloring α)),
      IsListRecoloringSeqFrom L c₁ c₃ s₂₃ ∧
      c₃ 0 = x ∧ c₃ 1 = b 1 ∧ c₃ 2 = b 2 ∧ s₂₃.length - 1 ≤ 3 := by
    by_cases hc2 : c₁ 2 = b 1
    · obtain ⟨y, hyL, hy_not⟩ :=
        exists_mem_notMem_finset (S := L 1) (T := {b 1, b 2}) (Finset.card_le_two.trans_lt hL1)
      have hyb1 : y ≠ b 1 := fun h ↦ hy_not (h ▸ Finset.mem_insert_self _ _)
      have hyb2 : y ≠ b 2 :=
        fun h ↦ hy_not (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
      obtain ⟨d₁, sd₁, hsd₁, hd₁1, hd₁_o, hld₁⟩ :=
        recolor_step_to_target hc₁L 1 y hyL (h1_free c₁ hc₁0 y hyL (hc2 ▸ hyb1.symm))
      have hd₁L := hsd₁.2 d₁ (List.mem_of_getLast? hsd₁.1.2.2)
      obtain ⟨d₂, sd₂, hsd₂, hd₂2, hd₂_o, hld₂⟩ :=
        recolor_step_to_target hd₁L 2 (b 2) (hb 2) fun z h2z heq ↦ by
          rw [p3_adj_two.mp h2z, hd₁1] at heq; exact hyb2 heq
      have hd₂L := hsd₂.2 d₂ (List.mem_of_getLast? hsd₂.1.2.2)
      have hd₂0 : d₂ 0 = x := by rw [hd₂_o 0 (by decide), hd₁_o 0 (by decide), hc₁0]
      obtain ⟨d₃, sd₃, hsd₃, hd₃1, hd₃_o, hld₃⟩ :=
        recolor_step_to_target hd₂L 1 (b 1) (hb 1)
          (h1_free d₂ hd₂0 (b 1) (hb 1) fun h ↦ b.valid (p3_adj_two.mpr rfl) (hd₂2.symm.trans h))
      refine ⟨d₃, (sd₁ ++ sd₂.tail) ++ sd₃.tail,
        (hsd₁.append hsd₂).append hsd₃, ?_, hd₃1, ?_, ?_⟩
      · rw [hd₃_o 0 (by decide), hd₂0]
      · rw [hd₃_o 2 (by decide), hd₂2]
      · rw [append_length_sub_one (hsd₁.append hsd₂).1.ne_nil hsd₃.1.ne_nil,
          append_length_sub_one hsd₁.1.ne_nil hsd₂.1.ne_nil]; omega
    · obtain ⟨d₁, sd₁, hsd₁, hd₁1, hd₁_o, hld₁⟩ :=
        recolor_step_to_target hc₁L 1 (b 1) (hb 1) (h1_free c₁ hc₁0 (b 1) (hb 1) hc2)
      have hd₁L := hsd₁.2 d₁ (List.mem_of_getLast? hsd₁.1.2.2)
      obtain ⟨d₂, sd₂, hsd₂, hd₂2, hd₂_o, hld₂⟩ :=
        recolor_step_to_target hd₁L 2 (b 2) (hb 2) fun z h2z heq ↦ by
          rw [p3_adj_two.mp h2z, hd₁1] at heq; exact b.valid (p3_adj_two.mpr rfl) heq.symm
      refine ⟨d₂, sd₁ ++ sd₂.tail, hsd₁.append hsd₂, ?_, ?_, hd₂2, ?_⟩
      · rw [hd₂_o 0 (by decide), hd₁_o 0 (by decide), hc₁0]
      · rw [hd₂_o 1 (by decide), hd₁1]
      · rw [append_length_sub_one hsd₁.1.ne_nil hsd₂.1.ne_nil]; omega
  obtain ⟨c₃, s₂₃, hs₂₃, _, hc₃1, hc₃2, hl₂₃⟩ := hc_mid
  have hc₃L := hs₂₃.2 c₃ (List.mem_of_getLast? hs₂₃.1.2.2)
  obtain ⟨c₄, s₄, hs₄, hc₄0, hc₄_o, hl₄⟩ :=
    recolor_step_to_target hc₃L 0 (b 0) (hb 0) fun z h0z heq ↦ by
      rw [p3_adj_zero.mp h0z, hc₃1] at heq; exact b.valid (p3_adj_zero.mpr rfl) heq.symm
  have hc₄_eq : c₄ = b := by
    ext k; fin_cases k
    · exact hc₄0
    · simpa [hc₄_o 1 (by decide)] using hc₃1
    · simpa [hc₄_o 2 (by decide)] using hc₃2
  rw [hc₄_eq] at hs₄
  refine ⟨(s₁ ++ s₂₃.tail) ++ s₄.tail, (hs₁.append hs₂₃).append hs₄, ?_⟩
  rw [append_length_sub_one (hs₁.append hs₂₃).1.ne_nil hs₄.1.ne_nil,
    append_length_sub_one hs₁.1.ne_nil hs₂₃.1.ne_nil]; omega

private lemma p3_to_anchor_of_mid_ne {L : Fin 3 → Finset α}
    {x z : α} (hx0 : x ∈ L 0) (hx2 : x ∈ L 2) (hz1 : z ∈ L 1) (hxz : x ≠ z)
    {c t : (pathGraph 3).Coloring α} (hc : c.RespectsList L)
    (ht0 : t 0 = x) (ht1 : t 1 = z) (ht2 : t 2 = x) (hc1 : c 1 ≠ x) :
    ∃ seq : List ((pathGraph 3).Coloring α),
      IsListRecoloringSeqFrom L c t seq ∧ seq.length - 1 ≤ 3 := by
  obtain ⟨c₁, s₁, hs₁, hc₁0, hc₁_o, hl₁⟩ :=
    recolor_step_to_target hc 0 x hx0 fun u h0u heq ↦ by
      rw [p3_adj_zero.mp h0u] at heq; exact hc1 heq
  have hc₁L := hs₁.2 c₁ (List.mem_of_getLast? hs₁.1.2.2)
  have hc₁1 : c₁ 1 ≠ x := by rw [hc₁_o 1 (by decide)]; exact hc1
  obtain ⟨c₂, s₂, hs₂, hc₂2, hc₂_o, hl₂⟩ :=
    recolor_step_to_target hc₁L 2 x hx2 fun u h2u heq ↦ by
      rw [p3_adj_two.mp h2u] at heq; exact hc₁1 heq
  have hc₂L := hs₂.2 c₂ (List.mem_of_getLast? hs₂.1.2.2)
  have hc₂0 : c₂ 0 = x := by rw [hc₂_o 0 (by decide), hc₁0]
  obtain ⟨c₃, s₃, hs₃, hc₃1, hc₃_o, hl₃⟩ :=
    recolor_step_to_target hc₂L 1 z hz1 fun u h1u heq ↦ by
      rcases p3_adj_one.mp h1u with rfl | rfl
      · exact hxz (hc₂0.symm.trans heq)
      · exact hxz (hc₂2.symm.trans heq)
  have hc₃_eq : c₃ = t := by
    ext k; fin_cases k
    · simpa [hc₃_o 0 (by decide), hc₂0] using ht0.symm
    · simpa [hc₃1] using ht1.symm
    · simpa [hc₃_o 2 (by decide), hc₂2] using ht2.symm
  rw [hc₃_eq] at hs₃
  refine ⟨(s₁ ++ s₂.tail) ++ s₃.tail, (hs₁.append hs₂).append hs₃, ?_⟩
  rw [append_length_sub_one (hs₁.append hs₂).1.ne_nil hs₃.1.ne_nil,
    append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil]; omega

private lemma p3_to_anchor {L : Fin 3 → Finset α}
    (hL1 : 3 ≤ (L 1).card) (h01 : L 0 ⊆ L 1) (h21 : L 2 ⊆ L 1)
    {x z : α} (hx0 : x ∈ L 0) (hx2 : x ∈ L 2) (hz1 : z ∈ L 1) (hxz : x ≠ z)
    {c t : (pathGraph 3).Coloring α} (hc : c.RespectsList L)
    (huc : IsColoringUnfrozen (pathGraph 3) L c)
    (ht0 : t 0 = x) (ht1 : t 1 = z) (ht2 : t 2 = x) :
    ∃ seq : List ((pathGraph 3).Coloring α),
      IsListRecoloringSeqFrom L c t seq ∧ seq.length - 1 ≤ 5 := by
  classical
  by_cases hc1 : c 1 ≠ x
  · obtain ⟨seq, hseq, hlen⟩ := p3_to_anchor_of_mid_ne hx0 hx2 hz1 hxz hc ht0 ht1 ht2 hc1
    exact ⟨seq, hseq, hlen.trans (by omega)⟩
  · push Not at hc1
    by_cases h1_unf : IsVertexUnfrozen (pathGraph 3) L c 1
    · obtain ⟨c₁, s₁, hs₁, hc₁1, _, hl₁⟩ := recolor_step_from_unfrozen hc 1 h1_unf
      have hc₁L := hs₁.2 c₁ (List.mem_of_getLast? hs₁.1.2.2)
      obtain ⟨s₂, hs₂, hl₂⟩ :=
        p3_to_anchor_of_mid_ne hx0 hx2 hz1 hxz hc₁L ht0 ht1 ht2 (hc1 ▸ hc₁1)
      refine ⟨s₁ ++ s₂.tail, hs₁.append hs₂, ?_⟩
      rw [append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil]; omega
    · obtain ⟨v, hv⟩ := huc
      have hfrozen1 : ∀ y ∈ L 1, y ≠ x → y = c 0 ∨ y = c 2 := fun y hyL hyx ↦ by
        by_contra hno; push Not at hno
        exact h1_unf ⟨y, hyL, hc1 ▸ hyx, fun u h1u ↦
          (p3_adj_one.mp h1u).elim
            (fun h heq ↦ hno.1 (h ▸ heq).symm)
            (fun h heq ↦ hno.2 (h ▸ heq).symm)⟩
      fin_cases v
      · obtain ⟨c₁, s₁, hs₁, hc₁0, hc₁_o, hl₁⟩ := recolor_step_from_unfrozen hc 0 hv
        have hc₁L := hs₁.2 c₁ (List.mem_of_getLast? hs₁.1.2.2)
        have hc₁0_eq : c₁ 0 = c 2 := by
          have hne_x : c₁ 0 ≠ x := by
            rw [← hc1, ← hc₁_o 1 (by decide)]; exact c₁.valid (p3_adj_zero.mpr rfl)
          exact (hfrozen1 (c₁ 0) (h01 (hc₁L 0)) hne_x).resolve_left hc₁0
        obtain ⟨w, hwL, hw_not⟩ :=
          exists_mem_notMem_finset (S := L 1) (T := {x, c 2}) (Finset.card_le_two.trans_lt hL1)
        have hwx : w ≠ x := fun h ↦ hw_not (h ▸ Finset.mem_insert_self _ _)
        have hwc2 : w ≠ c 2 :=
          fun h ↦ hw_not (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
        obtain ⟨c₂, s₂, hs₂, hc₂1, _, hl₂⟩ :=
          recolor_step_to_target hc₁L 1 w hwL fun u h1u heq ↦
            (p3_adj_one.mp h1u).elim (fun h ↦ hwc2 (hc₁0_eq ▸ h ▸ heq.symm))
              (fun h ↦ hwc2 ((hc₁_o 2 (by decide)) ▸ h ▸ heq.symm))
        have hc₂L := hs₂.2 c₂ (List.mem_of_getLast? hs₂.1.2.2)
        obtain ⟨s₃, hs₃, hl₃⟩ :=
          p3_to_anchor_of_mid_ne hx0 hx2 hz1 hxz hc₂L ht0 ht1 ht2 (hc₂1 ▸ hwx)
        refine ⟨(s₁ ++ s₂.tail) ++ s₃.tail, (hs₁.append hs₂).append hs₃, ?_⟩
        rw [append_length_sub_one (hs₁.append hs₂).1.ne_nil hs₃.1.ne_nil,
          append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil]; omega
      · exact absurd hv h1_unf
      · obtain ⟨c₁, s₁, hs₁, hc₁2, hc₁_o, hl₁⟩ := recolor_step_from_unfrozen hc 2 hv
        have hc₁L := hs₁.2 c₁ (List.mem_of_getLast? hs₁.1.2.2)
        have hc₁2_eq : c₁ 2 = c 0 := by
          have hne_x : c₁ 2 ≠ x := by
            rw [← hc1, ← hc₁_o 1 (by decide)]; exact c₁.valid (p3_adj_two.mpr rfl)
          exact (hfrozen1 (c₁ 2) (h21 (hc₁L 2)) hne_x).resolve_right hc₁2
        obtain ⟨w, hwL, hw_not⟩ :=
          exists_mem_notMem_finset (S := L 1) (T := {x, c 0}) (Finset.card_le_two.trans_lt hL1)
        have hwx : w ≠ x := fun h ↦ hw_not (h ▸ Finset.mem_insert_self _ _)
        have hwc0 : w ≠ c 0 :=
          fun h ↦ hw_not (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
        obtain ⟨c₂, s₂, hs₂, hc₂1, _, hl₂⟩ :=
          recolor_step_to_target hc₁L 1 w hwL fun u h1u heq ↦
            (p3_adj_one.mp h1u).elim (fun h ↦ hwc0 ((hc₁_o 0 (by decide)) ▸ h ▸ heq.symm))
              (fun h ↦ hwc0 (hc₁2_eq ▸ h ▸ heq.symm))
        have hc₂L := hs₂.2 c₂ (List.mem_of_getLast? hs₂.1.2.2)
        obtain ⟨s₃, hs₃, hl₃⟩ :=
          p3_to_anchor_of_mid_ne hx0 hx2 hz1 hxz hc₂L ht0 ht1 ht2 (hc₂1 ▸ hwx)
        refine ⟨(s₁ ++ s₂.tail) ++ s₃.tail, (hs₁.append hs₂).append hs₃, ?_⟩
        rw [append_length_sub_one (hs₁.append hs₂).1.ne_nil hs₃.1.ne_nil,
          append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil]; omega

/-- Lemma `P3-lem`: if `L` is a `+1`-list assignment for `pathGraph 3`, any two unfrozen
`L`-colourings are connected by an `L`-recolouring sequence of length at most `12`. -/
theorem pathGraph_three_exists_seq {L : Fin 3 → Finset α}
    (hplus : IsPlusList (pathGraph 3) L 1)
    {a b : (pathGraph 3).Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen (pathGraph 3) L a) (hub : IsColoringUnfrozen (pathGraph 3) L b) :
    ∃ seq : List ((pathGraph 3).Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 12 := by
  classical
  have hL1 : 3 ≤ (L 1).card := by
    have := hplus 1
    rw [isPlusListAt_iff, p3_deg_one] at this; exact this
  by_cases h01 : L 0 ⊆ L 1
  · by_cases h21 : L 2 ⊆ L 1
    · by_cases hL1_gt : 4 ≤ (L 1).card
      · have hT1 : ({a 0, a 2, b 0} : Finset α).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
        obtain ⟨c₁, h1L, h1_not⟩ :=
          exists_mem_notMem_finset (S := L 1) (T := {a 0, a 2, b 0}) (by omega)
        have hc₁_a0 : c₁ ≠ a 0 := fun h ↦ h1_not (h ▸ Finset.mem_insert_self _ _)
        have hc₁_a2 : c₁ ≠ a 2 :=
          fun h ↦ h1_not (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hc₁_b0 : c₁ ≠ b 0 := fun h ↦
          h1_not (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h)))
        obtain ⟨d₁, s₁, hs₁, hd₁1, _, hl₁⟩ :=
          recolor_step_to_target ha 1 c₁ h1L fun u h1u heq ↦
            (p3_adj_one.mp h1u).elim
              (fun h ↦ hc₁_a0 (h ▸ heq.symm)) (fun h ↦ hc₁_a2 (h ▸ heq.symm))
        have hd₁L := hs₁.2 d₁ (List.mem_of_getLast? hs₁.1.2.2)
        obtain ⟨d₂, s₂, hs₂, hd₂0, _, hl₂⟩ :=
          recolor_step_to_target hd₁L 0 (b 0) (hb 0) fun u h0u heq ↦ by
            rw [p3_adj_zero.mp h0u, hd₁1] at heq; exact hc₁_b0 heq
        have hd₂L := hs₂.2 d₂ (List.mem_of_getLast? hs₂.1.2.2)
        have hT2 : ({b 0, d₂ 2, b 2} : Finset α).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
        obtain ⟨c₂, h2L, h2_not⟩ :=
          exists_mem_notMem_finset (S := L 1) (T := {b 0, d₂ 2, b 2}) (by omega)
        have hc₂_b0 : c₂ ≠ b 0 := fun h ↦ h2_not (h ▸ Finset.mem_insert_self _ _)
        have hc₂_d2 : c₂ ≠ d₂ 2 :=
          fun h ↦ h2_not (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hc₂_b2 : c₂ ≠ b 2 := fun h ↦
          h2_not (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h)))
        obtain ⟨d₃, s₃, hs₃, hd₃1, hd₃_o, hl₃⟩ :=
          recolor_step_to_target hd₂L 1 c₂ h2L fun u h1u heq ↦
            (p3_adj_one.mp h1u).elim (fun h ↦ hc₂_b0 (hd₂0 ▸ h ▸ heq.symm))
              (fun h ↦ hc₂_d2 (h ▸ heq.symm))
        have hd₃L := hs₃.2 d₃ (List.mem_of_getLast? hs₃.1.2.2)
        obtain ⟨d₄, s₄, hs₄, hd₄2, hd₄_o, hl₄⟩ :=
          recolor_step_to_target hd₃L 2 (b 2) (hb 2) fun u h2u heq ↦ by
            rw [p3_adj_two.mp h2u, hd₃1] at heq; exact hc₂_b2 heq
        have hd₄L := hs₄.2 d₄ (List.mem_of_getLast? hs₄.1.2.2)
        have hd₄0 : d₄ 0 = b 0 := by rw [hd₄_o 0 (by decide), hd₃_o 0 (by decide), hd₂0]
        obtain ⟨d₅, s₅, hs₅, hd₅1, hd₅_o, hl₅⟩ :=
          recolor_step_to_target hd₄L 1 (b 1) (hb 1) fun u h1u heq ↦
            (p3_adj_one.mp h1u).elim (fun h ↦ b.valid (p3_adj_zero.mpr rfl) (hd₄0 ▸ h ▸ heq))
              (fun h ↦ b.valid (p3_adj_two.mpr rfl) (hd₄2 ▸ h ▸ heq))
        have hd₅_eq : d₅ = b := by
          ext k; fin_cases k
          · simpa [hd₅_o 0 (by decide)] using hd₄0
          · exact hd₅1
          · simpa [hd₅_o 2 (by decide)] using hd₄2
        rw [hd₅_eq] at hs₅
        refine ⟨(((s₁ ++ s₂.tail) ++ s₃.tail) ++ s₄.tail) ++ s₅.tail,
          (((hs₁.append hs₂).append hs₃).append hs₄).append hs₅, ?_⟩
        rw [append_length_sub_one (((hs₁.append hs₂).append hs₃).append hs₄).1.ne_nil
            hs₅.1.ne_nil,
          append_length_sub_one ((hs₁.append hs₂).append hs₃).1.ne_nil hs₄.1.ne_nil,
          append_length_sub_one (hs₁.append hs₂).1.ne_nil hs₃.1.ne_nil,
          append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil]; omega
      · have hL0 : 2 ≤ (L 0).card := by
          have := hplus 0; rw [isPlusListAt_iff, p3_deg_zero] at this; exact this
        have hL2 : 2 ≤ (L 2).card := by
          have := hplus 2; rw [isPlusListAt_iff, p3_deg_two] at this; exact this
        have hunion : (L 0 ∪ L 2).card ≤ 3 :=
          (Finset.card_le_card (Finset.union_subset h01 h21)).trans (by omega)
        have hinter : 0 < (L 0 ∩ L 2).card := by
          have := Finset.card_union_add_card_inter (L 0) (L 2); omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hinter
        obtain ⟨hx0, hx2⟩ := Finset.mem_inter.mp hx
        obtain ⟨z, hz1, hzx⟩ := exists_mem_notMem_finset (S := L 1) (T := {x}) (by simp; omega)
        have hzx' : x ≠ z := fun h ↦ hzx (Finset.mem_singleton.mpr h.symm)
        let t : (pathGraph 3).Coloring α :=
          Coloring.mk (fun k ↦ if k = 1 then z else x) fun {u v} huv ↦ by
            fin_cases u <;> fin_cases v <;> simp [pathGraph_adj] at huv
            all_goals first | exact hzx'.symm | exact hzx'
        obtain ⟨s₁, hs₁, hl₁⟩ :=
          p3_to_anchor hL1 h01 h21 hx0 hx2 hz1 hzx' ha hua (t := t) rfl rfl rfl
        obtain ⟨s₂, hs₂, hl₂⟩ :=
          p3_to_anchor hL1 h01 h21 hx0 hx2 hz1 hzx' hb hub (t := t) rfl rfl rfl
        refine ⟨s₁ ++ s₂.reverse.tail, hs₁.append hs₂.reverse, ?_⟩
        rw [append_length_sub_one hs₁.1.ne_nil hs₂.reverse.1.ne_nil, List.length_reverse]; omega
    · obtain ⟨x, hx2, hx1⟩ := Finset.not_subset.mp h21
      let φ := TauCeti.pathGraphRevIso 3
      let L' : Fin 3 → Finset α := fun k ↦ L (φ k)
      have hL1' : 3 ≤ (L' 1).card := by
        simpa [L', φ, TauCeti.pathGraphRevIso_apply] using hL1
      have hx0' : x ∈ L' 0 := by simpa [L', φ, TauCeti.pathGraphRevIso_apply] using hx2
      have hx1' : x ∉ L' 1 := by simpa [L', φ, TauCeti.pathGraphRevIso_apply] using hx1
      have ha' : (revColoring a).RespectsList L' := fun k ↦ ha (φ k)
      have hb' : (revColoring b).RespectsList L' := fun k ↦ hb (φ k)
      obtain ⟨seq', hseq', hlen'⟩ := p3_not_subset_left hL1' hx0' hx1' ha' hb'
      refine ⟨seq'.map revColoring, revColoring_seq hseq', ?_⟩
      rw [List.length_map]; omega
  · obtain ⟨x, hx0, hx1⟩ := Finset.not_subset.mp h01
    obtain ⟨seq, hseq, hlen⟩ := p3_not_subset_left hL1 hx0 hx1 ha hb
    exact ⟨seq, hseq, hlen.trans (by omega)⟩

/-- Equivalence form of Lemma `P3-lem`: under the hypotheses of `pathGraph_three_exists_seq`,
`ListRecoloringEquiv (pathGraph 3) L a b` holds. -/
theorem pathGraph_three_equiv {L : Fin 3 → Finset α}
    (hplus : IsPlusList (pathGraph 3) L 1)
    {a b : (pathGraph 3).Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen (pathGraph 3) L a) (hub : IsColoringUnfrozen (pathGraph 3) L b) :
    ListRecoloringEquiv (pathGraph 3) L a b :=
  let ⟨_, hseq, _⟩ := pathGraph_three_exists_seq hplus ha hb hua hub
  hseq.equiv

end P3Lemma

section CliqueLemma

variable {U V α : Type*}

private lemma top_degree_eq [Fintype V] [DecidableEq V] (v : V) :
    (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
    ext u; simp [ne_comm]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma clique_coloring_inj {H : SimpleGraph U}
    (hclique : ∀ u v : U, u ≠ v → H.Adj u v) (c : H.Coloring α) : Function.Injective c := by
  intro u v heq; by_contra hne; exact c.valid (hclique u v hne) heq

private def mismatch [Fintype U] [DecidableEq α] {H : SimpleGraph U} (a b : H.Coloring α) :
    Finset U :=
  Finset.univ.filter fun v ↦ a v ≠ b v

private lemma mem_mismatch [Fintype U] [DecidableEq α] {H : SimpleGraph U} {a b : H.Coloring α}
    {v : U} : v ∈ mismatch a b ↔ a v ≠ b v := by
  simp [mismatch]

private lemma clique_phase1_sinks [Fintype U] [DecidableEq α] {H : SimpleGraph U}
    {L : U → Finset α} {b : H.Coloring α} (hb : b.RespectsList L) :
    ∀ (k : ℕ) (a : H.Coloring α), a.RespectsList L → (mismatch a b).card ≤ k →
      ∃ (c : H.Coloring α) (seq : List (H.Coloring α)),
        IsListRecoloringSeqFrom L a c seq ∧
        (∀ v : U, c v ≠ b v → b v ∈ Finset.univ.image c) ∧
        (∀ v : U, c v = a v ∨ c v = b v) ∧
        seq.length - 1 + (mismatch c b).card ≤ (mismatch a b).card
  | 0, a, ha, hk => ⟨a, [a], IsListRecoloringSeqFrom.refl ha,
      fun v hv ↦ absurd (Finset.card_pos.mpr ⟨v, mem_mismatch.mpr hv⟩) (by omega),
      fun _ ↦ Or.inl rfl, by simp⟩
  | k + 1, a, ha, hk => by
    classical
    by_cases hsink : ∃ v : U, a v ≠ b v ∧ b v ∉ Finset.univ.image a
    · obtain ⟨v, hne, hnot⟩ := hsink
      obtain ⟨a', s₁, hs₁, ha'v, ha'_o, hl₁⟩ := recolor_step_to_target ha v (b v) (hb v)
        fun z _ heq ↦ hnot (Finset.mem_image.mpr ⟨z, Finset.mem_univ z, heq⟩)
      have ha'L := hs₁.2 a' (List.mem_of_getLast? hs₁.1.2.2)
      have hm_sub : mismatch a' b = (mismatch a b).erase v := by
        ext z; simp only [mem_mismatch, Finset.mem_erase]
        by_cases hzv : z = v
        · subst hzv; simp [ha'v]
        · simp [ha'_o z hzv, hzv]
      have hm_card : (mismatch a' b).card + 1 = (mismatch a b).card := by
        rw [hm_sub, Finset.card_erase_of_mem (mem_mismatch.mpr hne)]
        have := Finset.card_pos.mpr ⟨v, mem_mismatch.mpr hne⟩; omega
      obtain ⟨c, s₂, hs₂, hnosink, hstay, hl₂⟩ := clique_phase1_sinks hb k a' ha'L (by omega)
      refine ⟨c, s₁ ++ s₂.tail, hs₁.append hs₂, hnosink, fun z ↦ ?_, ?_⟩
      · rcases hstay z with hz | hz
        · by_cases hzv : z = v
          · exact Or.inr (hz.trans (hzv ▸ ha'v))
          · exact Or.inl (hz.trans (ha'_o z hzv))
        · exact Or.inr hz
      · rw [append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil]; omega
    · push Not at hsink
      exact ⟨a, [a], IsListRecoloringSeqFrom.refl ha, hsink, fun _ ↦ Or.inl rfl, by simp⟩

private lemma clique_no_sinks_image_eq [Fintype U] [DecidableEq α]
    {H : SimpleGraph U} (hclique : ∀ u v : U, u ≠ v → H.Adj u v)
    {c b : H.Coloring α} (hnosink : ∀ v : U, c v ≠ b v → b v ∈ Finset.univ.image c) :
    Finset.univ.image c = Finset.univ.image b ∧
      (mismatch c b).image b = (mismatch c b).image c := by
  have hcb : Finset.univ.image b ⊆ Finset.univ.image c := fun x hx ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    by_cases hcu : c u = b u
    · exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hcu⟩
    · exact hnosink u hcu
  have h1 := Finset.eq_of_subset_of_card_le hcb (by
    rw [Finset.card_image_of_injective _ (clique_coloring_inj hclique c),
      Finset.card_image_of_injective _ (clique_coloring_inj hclique b)])
  have hmb : (mismatch c b).image b ⊆ (mismatch c b).image c := fun x hx ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, _, hcw⟩ := Finset.mem_image.mp (hnosink u (mem_mismatch.mp hu))
    refine Finset.mem_image.mpr ⟨w, mem_mismatch.mpr fun hwb ↦ ?_, hcw⟩
    have hwu : w = u := clique_coloring_inj hclique b (hwb.symm.trans hcw)
    exact (mem_mismatch.mp hu) (hwu ▸ hwb)
  have h2 := Finset.eq_of_subset_of_card_le hmb (by
    rw [Finset.card_image_of_injective _ (clique_coloring_inj hclique c),
      Finset.card_image_of_injective _ (clique_coloring_inj hclique b)])
  exact ⟨h1.symm, h2⟩

private lemma clique_phase2_good [Fintype U] [DecidableEq α]
    {H : SimpleGraph U} (hclique : ∀ u v : U, u ≠ v → H.Adj u v)
    {L : U → Finset α} {b : H.Coloring α} (hb : b.RespectsList L)
    (k : ℕ) (a : H.Coloring α) (ha : a.RespectsList L) (hk : (mismatch a b).card ≤ k) :
    ∃ (c : H.Coloring α) (seq : List (H.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧
      (∀ v : U, c v ≠ b v → b v ∈ Finset.univ.image c) ∧
      (∀ v : U, c v ≠ b v → L v ⊆ Finset.univ.image c) ∧
      (∀ v : U, a v = b v → c v = b v) ∧
      seq.length - 1 + (mismatch c b).card + (mismatch c b).card / 2 ≤
        (mismatch a b).card + (mismatch a b).card / 2 := by
  classical
  obtain ⟨a₁, s₁, hs₁, hns₁, hst₁, hl₁⟩ := clique_phase1_sinks hb (mismatch a b).card a ha le_rfl
  have ha₁L := hs₁.2 a₁ (List.mem_of_getLast? hs₁.1.2.2)
  have hfix₁ : ∀ v : U, a v = b v → a₁ v = b v := fun v hv ↦
    (hst₁ v).elim (fun h ↦ h.trans hv) id
  by_cases hgood : ∃ v : U, a₁ v ≠ b v ∧ ¬ L v ⊆ Finset.univ.image a₁
  · obtain ⟨v, hv_ne, hnsub⟩ := hgood
    obtain ⟨col, hcolL, hcol_not⟩ := Finset.not_subset.mp hnsub
    obtain ⟨a₂, s₂, hs₂, ha₂v, ha₂_o, hl₂⟩ := recolor_step_to_target ha₁L v col hcolL
      fun z _ heq ↦ hcol_not (Finset.mem_image.mpr ⟨z, Finset.mem_univ z, heq⟩)
    have ha₂L := hs₂.2 a₂ (List.mem_of_getLast? hs₂.1.2.2)
    obtain ⟨a₃, s₃, hs₃, hns₃, hst₃, hl₃⟩ :=
      clique_phase1_sinks hb (mismatch a₂ b).card a₂ ha₂L le_rfl
    have ha₃L := hs₃.2 a₃ (List.mem_of_getLast? hs₃.1.2.2)
    obtain ⟨him₁, himM₁⟩ := clique_no_sinks_image_eq hclique hns₁
    have hvu_mem : a₁ v ∈ (mismatch a₁ b).image b :=
      himM₁ ▸ Finset.mem_image.mpr ⟨v, mem_mismatch.mpr hv_ne, rfl⟩
    obtain ⟨u, huM, hbu⟩ := Finset.mem_image.mp hvu_mem
    have hu_ne : a₁ u ≠ b u := mem_mismatch.mp huM
    have huv : u ≠ v := fun h ↦ hv_ne (hbu.symm.trans (congrArg b h))
    have hu_fixed : u ∉ mismatch a₃ b := fun hu3 ↦ by
      obtain ⟨z, _, hcz⟩ := Finset.mem_image.mp (hns₃ u (mem_mismatch.mp hu3))
      rcases hst₃ z with hz2 | hzb
      · have hzv : z ≠ v := fun h ↦ by
          have hcol_eq : col = a₁ v := by
            calc col = a₂ v := ha₂v.symm
              _ = a₂ z := congrArg a₂ h.symm
              _ = a₃ z := hz2.symm
              _ = b u := hcz
              _ = a₁ v := hbu
          exact hcol_not (hcol_eq ▸ Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
        have hzv' : z = v := clique_coloring_inj hclique a₁
          ((ha₂_o z hzv).symm.trans (hz2.symm.trans (hcz.trans hbu)))
        exact hzv hzv'
      · have hzu : z = u := clique_coloring_inj hclique b (hzb.symm.trans hcz)
        exact (mem_mismatch.mp hu3) (hzu ▸ hzb)
    have hv_fixed : v ∉ mismatch a₃ b := fun hv3 ↦ by
      have hv3_eq : a₃ v = col := (hst₃ v).resolve_right (mem_mismatch.mp hv3) |>.trans ha₂v
      obtain ⟨him₃, _⟩ := clique_no_sinks_image_eq hclique hns₃
      have hmem : col ∈ Finset.univ.image a₁ := him₁ ▸ him₃.symm ▸ hv3_eq ▸
        Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
      exact hcol_not hmem
    have hm3_sub : mismatch a₃ b ⊆ ((mismatch a₁ b).erase u).erase v := fun z hz3 ↦ by
      rw [Finset.mem_erase, Finset.mem_erase, mem_mismatch]
      refine ⟨fun h ↦ hv_fixed (h ▸ hz3), fun h ↦ hu_fixed (h ▸ hz3), fun ha1z ↦ ?_⟩
      have hzv : z ≠ v := fun h ↦ hv_fixed (h ▸ hz3)
      have ha2z : a₂ z = b z := (ha₂_o z hzv).trans ha1z
      exact (mem_mismatch.mp hz3) ((hst₃ z).elim (fun h ↦ h.trans ha2z) id)
    have hm3_le : (mismatch a₃ b).card + 2 ≤ (mismatch a₁ b).card := by
      have hle := Finset.card_le_card hm3_sub
      have hv_in : v ∈ (mismatch a₁ b).erase u :=
        Finset.mem_erase.mpr ⟨huv.symm, mem_mismatch.mpr hv_ne⟩
      rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem huM] at hle
      have hge2 : 2 ≤ (mismatch a₁ b).card := by
        have := Finset.card_pos.mpr ⟨v, hv_in⟩
        rw [Finset.card_erase_of_mem huM] at this; omega
      omega
    have hk_pos : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by omega⟩
    obtain ⟨k₀, rfl⟩ := hk_pos
    obtain ⟨c, s₄, hs₄, hns₄, hnb₄, hfix₄, hl₄⟩ :=
      clique_phase2_good hclique hb k₀ a₃ ha₃L (by omega)
    have hm2_bound :
        s₂.length - 1 + (s₃.length - 1) + (mismatch a₃ b).card ≤ (mismatch a₁ b).card + 1 := by
      by_cases hcb : col = b v
      · have hm2_sub : mismatch a₂ b ⊆ (mismatch a₁ b).erase v := fun z hz ↦ by
          have hzv : z ≠ v := fun h ↦ (mem_mismatch.mp hz) (h ▸ ha₂v.trans hcb)
          exact Finset.mem_erase.mpr
            ⟨hzv, mem_mismatch.mpr ((ha₂_o z hzv) ▸ mem_mismatch.mp hz)⟩
        have hle2 := Finset.card_le_card hm2_sub
        rw [Finset.card_erase_of_mem (mem_mismatch.mpr hv_ne)] at hle2
        have hpos1 := Finset.card_pos.mpr ⟨v, mem_mismatch.mpr hv_ne⟩
        omega
      · have hm2_eq : mismatch a₂ b = mismatch a₁ b := by
          ext z; simp only [mem_mismatch]
          by_cases hzv : z = v
          · subst hzv; simp [ha₂v, hcb, hv_ne]
          · simp [ha₂_o z hzv]
        have hcard2 : (mismatch a₂ b).card = (mismatch a₁ b).card := congrArg Finset.card hm2_eq
        omega
    refine ⟨c, ((s₁ ++ s₂.tail) ++ s₃.tail) ++ s₄.tail,
      ((hs₁.append hs₂).append hs₃).append hs₄, hns₄, hnb₄, fun z hz ↦ ?_, ?_⟩
    · have hz1 : a₁ z = b z := hfix₁ z hz
      have hzv : z ≠ v := fun h ↦ hv_ne (h ▸ hz1)
      have hz2 : a₂ z = b z := (ha₂_o z hzv).trans hz1
      exact hfix₄ z ((hst₃ z).elim (fun h ↦ h.trans hz2) id)
    · rw [append_length_sub_one ((hs₁.append hs₂).append hs₃).1.ne_nil hs₄.1.ne_nil,
        append_length_sub_one (hs₁.append hs₂).1.ne_nil hs₃.1.ne_nil,
        append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil]
      omega
  · push Not at hgood
    refine ⟨a₁, s₁, hs₁, hns₁, hgood, hfix₁, ?_⟩
    have hm1_le : (mismatch a₁ b).card ≤ (mismatch a b).card := by omega
    omega
termination_by k

/-- First part of Lemma `clique-lem`: if `L` is a `+1`-list assignment for `(⊤ : SimpleGraph V)`
with `|⋃ v, L v| = |V|`, then all lists are identical and every proper `L`-colouring is frozen. -/
theorem clique_frozen_of_union_card_eq [Fintype V] [DecidableEq V] [DecidableEq α]
    {L : V → Finset α} (hplus : IsPlusList (⊤ : SimpleGraph V) L 1)
    (hcard : (Finset.univ.biUnion L).card = Fintype.card V) :
    (∀ u v : V, L u = L v) ∧
    ∀ a : (⊤ : SimpleGraph V).Coloring α, a.RespectsList L →
      IsColoringFrozen (⊤ : SimpleGraph V) L a := by
  have hall : ∀ v : V, L v = Finset.univ.biUnion L := fun v ↦ by
    have hge : Fintype.card V ≤ (L v).card := by
      have hp := hplus v; rw [isPlusListAt_iff, top_degree_eq v] at hp
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩; omega
    exact Finset.eq_of_subset_of_card_le
      (Finset.subset_biUnion_of_mem L (Finset.mem_univ v)) (by omega)
  refine ⟨fun u v ↦ (hall u).trans (hall v).symm, fun a ha ↦ ?_⟩
  rw [isColoringFrozen_iff]
  have himg : Finset.univ.image a = Finset.univ.biUnion L :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun v _ ↦
        Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, ha v⟩)
      (by
        rw [Finset.card_image_of_injective _ (clique_coloring_inj (fun _ _ h ↦ h) a),
          Finset.card_univ, hcard])
  intro v c hcL hcne
  have hmem : c ∈ Finset.univ.image a := himg ▸ (hall v ▸ hcL)
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hmem
  exact ⟨u, fun h ↦ hcne (h ▸ rfl), rfl⟩

/-- Second part of Lemma `clique-lem`: if `|V| ≥ 2`, `L` is a `+1`-list assignment for
`(⊤ : SimpleGraph V)`, and `|⋃ v, L v| > |V|`, any two proper `L`-colourings are connected by an
`L`-recolouring sequence of length at most `3 * |V| / 2 + 2`. -/
theorem clique_exists_seq_of_union_card_gt [Fintype V] [DecidableEq V] [DecidableEq α]
    (hn : 2 ≤ Fintype.card V) {L : V → Finset α}
    (hplus : IsPlusList (⊤ : SimpleGraph V) L 1)
    (hcard : Fintype.card V < (Finset.univ.biUnion L).card)
    {a b : (⊤ : SimpleGraph V).Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L) :
    ∃ seq : List ((⊤ : SimpleGraph V).Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 3 * Fintype.card V / 2 + 2 := by
  have htop_clique : ∀ u v : V, u ≠ v → (⊤ : SimpleGraph V).Adj u v := fun _ _ h ↦ h
  have hm_ab : (mismatch a b).card ≤ Fintype.card V := Finset.card_le_univ _
  obtain ⟨c, seq₁, hseq₁, hns₁, hnb₁, _, hl₁⟩ :=
    clique_phase2_good htop_clique hb (Fintype.card V) a ha hm_ab
  have hcL := hseq₁.2 c (List.mem_of_getLast? hseq₁.1.2.2)
  have hm_le : (mismatch c b).card ≤ Fintype.card V := Finset.card_le_univ _
  by_cases hm_empty : mismatch c b = ∅
  · have hm0 : (mismatch c b).card = 0 := by rw [hm_empty, Finset.card_empty]
    have hcb : c = b := by
      ext v; by_contra hne
      exact Finset.notMem_empty v (hm_empty ▸ mem_mismatch.mpr hne)
    rw [hcb] at hseq₁
    exact ⟨seq₁, hseq₁, by omega⟩
  · have hm_ne : (mismatch c b).Nonempty := Finset.nonempty_iff_ne_empty.mpr hm_empty
    have himc_card : (Finset.univ.image c).card = Fintype.card V :=
      Finset.card_image_of_injective _ (clique_coloring_inj htop_clique c)
    have hL_eq : ∀ v ∈ mismatch c b, L v = Finset.univ.image c := fun v hv ↦ by
      have hp := hplus v; rw [isPlusListAt_iff, top_degree_eq v] at hp
      exact Finset.eq_of_subset_of_card_le (hnb₁ v (mem_mismatch.mp hv)) (by omega)
    obtain ⟨col, hcol_u, hcol_not⟩ := exists_mem_notMem_finset
      (S := Finset.univ.biUnion L) (T := Finset.univ.image c) (by omega)
    obtain ⟨w, _, hcolLw⟩ := Finset.mem_biUnion.mp hcol_u
    have hw_not_m : w ∉ mismatch c b := fun h ↦ hcol_not (hL_eq w h ▸ hcolLw)
    have hcw_eq : c w = b w := by_contra fun h ↦ hw_not_m (mem_mismatch.mpr h)
    obtain ⟨c', seq₂, hseq₂, hc'w, hc'_o, hl₂⟩ := recolor_step_to_target hcL w col hcolLw
      fun z _ heq ↦ hcol_not (Finset.mem_image.mpr ⟨z, Finset.mem_univ z, heq⟩)
    have hc'L := hseq₂.2 c' (List.mem_of_getLast? hseq₂.1.2.2)
    let W : Set V := ({w}ᶜ : Set V)
    have hW_clique : ∀ u v : W, u ≠ v → ((⊤ : SimpleGraph V).induce W).Adj u v :=
      fun _ _ h heq ↦ h (Subtype.ext heq)
    obtain ⟨him_cb, _⟩ := clique_no_sinks_image_eq htop_clique hns₁
    have hbW : (b.induce W).RespectsList (listRestrict (⊤ : SimpleGraph V) L c' W) := fun u ↦ by
      rw [mem_listRestrict_iff]
      refine ⟨hb u.1, fun z _ hzW ↦ ?_⟩
      have hzw : z = w := by_contra fun h ↦ hzW h
      rw [hzw, hc'w]
      exact fun h ↦
        hcol_not (him_cb ▸ h ▸ Finset.mem_image.mpr ⟨u.1, Finset.mem_univ u.1, rfl⟩)
    have hc'W := induce_respectsList_listRestrict hc'L W
    obtain ⟨d, seqW, hseqW, hnsW, hnbW, hfixW, hlW⟩ :=
      clique_phase2_good hW_clique hbW (mismatch (c'.induce W) (b.induce W)).card (c'.induce W)
        hc'W le_rfl
    have hd_eq : d = b.induce W := by
      ext ⟨u, huW⟩
      by_contra hud
      have hu_m : u ∈ mismatch c b := mem_mismatch.mpr fun hcu ↦
        hud (hfixW ⟨u, huW⟩ ((hc'_o u huW).trans hcu))
      have hbw_in : b w ∈ listRestrict (⊤ : SimpleGraph V) L c' W ⟨u, huW⟩ := by
        rw [mem_listRestrict_iff]
        refine ⟨hL_eq u hu_m ▸ hcw_eq ▸ Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩,
          fun z _ hzW ↦ ?_⟩
        have hzw : z = w := by_contra fun h ↦ hzW h
        rw [hzw, hc'w]
        exact fun h ↦
          hcol_not (h ▸ hcw_eq ▸ Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩)
      have hbw_img : b w ∈ Finset.univ.image d := hnbW ⟨u, huW⟩ hud hbw_in
      obtain ⟨him_d, _⟩ := clique_no_sinks_image_eq hW_clique hnsW
      obtain ⟨z, _, hbz⟩ := Finset.mem_image.mp (him_d ▸ hbw_img)
      have hzw : z.1 = w := clique_coloring_inj htop_clique b hbz
      exact z.2 hzw
    rw [hd_eq] at hseqW hlW
    have hmW_zero : (mismatch (b.induce W) (b.induce W)).card = 0 :=
      Finset.card_eq_zero.mpr
        (Finset.eq_empty_of_forall_notMem fun x hx ↦ (mem_mismatch.mp hx) rfl)
    obtain ⟨hbW', seq₃, hseq₃, hl₃, hout₃⟩ := lift_listRecoloringSeq_of_induce hc'L hseqW
    let b' := overrideColoring c' W (b.induce W) hbW'
    have hb'L := hseq₃.2 b' (List.mem_of_getLast? hseq₃.1.2.2)
    obtain ⟨b'', seq₄, hseq₄, hb''w, hb''_o, hl₄⟩ :=
      recolor_step_to_target hb'L w (b w) (hb w) fun z hwz heq ↦ by
        have hzW : z ∈ W := hwz.symm
        have h1 : b' z = b z := overrideColoring_apply_mem c' (b.induce W) hbW' hzW
        rw [h1] at heq; exact hwz (clique_coloring_inj htop_clique b heq.symm)
    have hb''_eq : b'' = b := by
      ext z
      by_cases hzw : z = w
      · exact hzw ▸ hb''w
      · rw [hb''_o z hzw]
        exact (overrideColoring_apply_mem c' (b.induce W) hbW' hzw).symm ▸ rfl
    rw [hb''_eq] at hseq₄
    have hmW_le : (mismatch (c'.induce W) (b.induce W)).card ≤ (mismatch c b).card := by
      have hsub :
          (mismatch (c'.induce W) (b.induce W)).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
            mismatch c b := fun z hz ↦ by
        obtain ⟨⟨z', hzW⟩, hm, rfl⟩ := Finset.mem_map.mp hz
        have hm' : (c'.induce W) ⟨z', hzW⟩ ≠ (b.induce W) ⟨z', hzW⟩ := mem_mismatch.mp hm
        change c' z' ≠ b z' at hm'
        exact mem_mismatch.mpr ((hc'_o z' hzW) ▸ hm')
      simpa using Finset.card_le_card hsub
    refine ⟨((seq₁ ++ seq₂.tail) ++ seq₃.tail) ++ seq₄.tail,
      ((hseq₁.append hseq₂).append hseq₃).append hseq₄, ?_⟩
    rw [append_length_sub_one ((hseq₁.append hseq₂).append hseq₃).1.ne_nil hseq₄.1.ne_nil,
      append_length_sub_one (hseq₁.append hseq₂).1.ne_nil hseq₃.1.ne_nil,
      append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil]
    omega

/-- Distance bound form of Lemma `clique-lem`: under the hypotheses of
`clique_exists_seq_of_union_card_gt`, the reconfiguration distance between `a` and `b` is at most
`3 * |V| / 2 + 2`. -/
theorem clique_dist_le_of_union_card_gt [Fintype V] [DecidableEq V] [DecidableEq α]
    (hn : 2 ≤ Fintype.card V) {L : V → Finset α}
    (hplus : IsPlusList (⊤ : SimpleGraph V) L 1)
    (hcard : Fintype.card V < (Finset.univ.biUnion L).card)
    {a b : (⊤ : SimpleGraph V).Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L) :
    (listRecoloringGraph (⊤ : SimpleGraph V) L).dist ⟨a, ha⟩ ⟨b, hb⟩ ≤
      3 * Fintype.card V / 2 + 2 :=
  let ⟨_, hseq, hlen⟩ := clique_exists_seq_of_union_card_gt hn hplus hcard ha hb
  (hseq.dist_le ha hb).trans hlen

end CliqueLemma

end Papers.arxiv_2505_08020
