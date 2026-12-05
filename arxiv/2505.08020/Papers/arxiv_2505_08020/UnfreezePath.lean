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

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2505_08020.Defs

import Mathlib.Data.Finset.Card

/-!
# Pushing Unfrozenness and Recolouring to a Unique Bad Neighbour

Proves the two building-block lemmas of Section 2 of `arXiv:2505.08020`:
- `unfreeze_along_path` (`lem:unfreezeOneVertex_listsize_deg+2`): pushing unfrozenness along a
  shortest path in at most `dist v w` steps, preserving unfrozenness at `v` when `v` has a
  `+2`-list (`isVertexUnfrozen_of_plusTwo_recolored`).
- `recolouringToUniqueBadNeighbour` (`lem:recolouringToUniqueBadNeighbour`): recolouring a vertex
  `w` to `b w` or leaving a single frozen bad neighbour in at most `deg(w) + 2` steps.

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`):
- Lemma `\label{lem:unfreezeOneVertex_listsize_deg+2}` (lines 391-407): `unfreeze_along_path`,
  `isVertexUnfrozen_of_plusTwo_recolored`.
- Lemma `\label{lem:recolouringToUniqueBadNeighbour}` (lines 409-428):
  `recolouringToUniqueBadNeighbour`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

section HelperLemmas

variable {V α : Type*}

/-- Any frozen vertex `w` with `+1`-list has `a v ∈ L w` and no other neighbour coloured `a v`. -/
lemma mem_list_and_unique_of_frozen_adj [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} {v w : V} (hw1 : IsPlusListAt G L 1 w) {a : G.Coloring α}
    (hvw : G.Adj v w) (hwf : ¬ IsVertexUnfrozen G L a w) :
    a v ∈ L w ∧ ∀ u : V, G.Adj w u → u ≠ v → a u ≠ a v := by
  classical
  have hv_mem : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).mpr hvw.symm
  have hdeg_pos : 1 ≤ G.degree w := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, hv_mem⟩
  have hLw : G.degree w + 1 ≤ (L w).card := hw1
  refine ⟨?_, ?_⟩
  · by_contra hnot
    have hsub : L w ⊆ insert (a w) (((G.neighborFinset w).erase v).image a) := by
      intro c hcL
      by_cases hcw : c = a w
      · exact hcw ▸ Finset.mem_insert_self _ _
      · have hex : ∃ u, G.Adj w u ∧ a u = c := by
          by_contra hno
          push Not at hno
          exact hwf ⟨c, hcL, hcw, hno⟩
        obtain ⟨u, hwu, hcu⟩ := hex
        have huv : u ≠ v := fun huv' ↦ hnot (by rw [← huv', hcu]; exact hcL)
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨u, Finset.mem_erase.mpr ⟨huv, (G.mem_neighborFinset w u).mpr hwu⟩, hcu⟩)
    have hcard_le : (insert (a w) (((G.neighborFinset w).erase v).image a)).card ≤ G.degree w := by
      calc (insert (a w) (((G.neighborFinset w).erase v).image a)).card
          ≤ (((G.neighborFinset w).erase v).image a).card + 1 := Finset.card_insert_le _ _
        _ ≤ ((G.neighborFinset w).erase v).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = (G.degree w - 1) + 1 := by
          rw [Finset.card_erase_of_mem hv_mem, G.card_neighborFinset_eq_degree]
        _ = G.degree w := Nat.sub_add_cancel hdeg_pos
    have hle := (Finset.card_le_card hsub).trans hcard_le
    omega
  · intro u hwu huv hequ
    have hu_mem : u ∈ G.neighborFinset w := (G.mem_neighborFinset w u).mpr hwu
    have hsub : L w ⊆ insert (a w) (((G.neighborFinset w).erase u).image a) := by
      intro c hcL
      by_cases hcw : c = a w
      · exact hcw ▸ Finset.mem_insert_self _ _
      · have hex : ∃ z, G.Adj w z ∧ a z = c := by
          by_contra hno
          push Not at hno
          exact hwf ⟨c, hcL, hcw, hno⟩
        obtain ⟨z, hwz, hcz⟩ := hex
        by_cases hzu : z = u
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨v, Finset.mem_erase.mpr ⟨huv.symm, hv_mem⟩, (hzu ▸ hcz).symm.trans hequ |>.symm⟩)
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨z, Finset.mem_erase.mpr ⟨hzu, (G.mem_neighborFinset w z).mpr hwz⟩, hcz⟩)
    have hcard_le : (insert (a w) (((G.neighborFinset w).erase u).image a)).card ≤ G.degree w := by
      calc (insert (a w) (((G.neighborFinset w).erase u).image a)).card
          ≤ (((G.neighborFinset w).erase u).image a).card + 1 := Finset.card_insert_le _ _
        _ ≤ ((G.neighborFinset w).erase u).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = (G.degree w - 1) + 1 := by
          rw [Finset.card_erase_of_mem hu_mem, G.card_neighborFinset_eq_degree]
        _ = G.degree w := Nat.sub_add_cancel hdeg_pos
    have hle := (Finset.card_le_card hsub).trans hcard_le
    omega

/-- If `w` has a `+1`-list and is frozen under `a`, then any neighbour `v` of `w` uses a colour
`a v ∈ L w` not shared by any other neighbour of `w`, so recolouring `v` unfreezes `w`. -/
lemma isVertexUnfrozen_of_recolor_neighbor [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} {v w : V} (hw1 : IsPlusListAt G L 1 w) {a a' : G.Coloring α}
    (hvw : G.Adj v w) (hwf : ¬ IsVertexUnfrozen G L a w)
    (hne : a' v ≠ a v) (heq : ∀ u : V, u ≠ v → a' u = a u) :
    IsVertexUnfrozen G L a' w := by
  obtain ⟨haw_mem, huniq⟩ := mem_list_and_unique_of_frozen_adj hw1 hvw hwf
  have hwa : a v ≠ a w := a.valid hvw
  have hne_w : w ≠ v := hvw.ne.symm
  refine ⟨a v, haw_mem, by rw [heq w hne_w]; exact hwa, fun u hwu ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact hne
  · rw [heq u huv]; exact huniq u hwu huv

/-- If a vertex `w` with a `+1`-list has two distinct neighbours of the same colour, `w` is
unfrozen. -/
lemma isVertexUnfrozen_of_exists_ne_adj_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} {w : V} (hw1 : IsPlusListAt G L 1 w) (a : G.Coloring α)
    {u₁ u₂ : V} (hne : u₁ ≠ u₂) (hu₁ : G.Adj w u₁) (hu₂ : G.Adj w u₂) (heq : a u₁ = a u₂) :
    IsVertexUnfrozen G L a w := by
  classical
  have himg_lt : (insert (a w) ((G.neighborFinset w).image a)).card ≤ G.degree w := by
    have hu₁_mem : u₁ ∈ G.neighborFinset w := (G.mem_neighborFinset w u₁).mpr hu₁
    have hu₂_mem : u₂ ∈ G.neighborFinset w := (G.mem_neighborFinset w u₂).mpr hu₂
    have hdeg_pos : 1 ≤ G.degree w := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u₁, hu₁_mem⟩
    have himg_eq : (G.neighborFinset w).image a = ((G.neighborFinset w).erase u₁).image a := by
      ext c
      simp only [Finset.mem_image, Finset.mem_erase]
      refine ⟨fun ⟨z, hz, hzc⟩ ↦ ?_, fun ⟨z, ⟨_, hz⟩, hzc⟩ ↦ ⟨z, hz, hzc⟩⟩
      by_cases hzu : z = u₁
      · exact ⟨u₂, ⟨hne.symm, hu₂_mem⟩, heq.symm.trans (hzu ▸ hzc)⟩
      · exact ⟨z, ⟨hzu, hz⟩, hzc⟩
    calc (insert (a w) ((G.neighborFinset w).image a)).card
        ≤ ((G.neighborFinset w).image a).card + 1 := Finset.card_insert_le _ _
      _ = (((G.neighborFinset w).erase u₁).image a).card + 1 := by rw [himg_eq]
      _ ≤ ((G.neighborFinset w).erase u₁).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = (G.degree w - 1) + 1 := by
        rw [Finset.card_erase_of_mem hu₁_mem, G.card_neighborFinset_eq_degree]
      _ = G.degree w := Nat.sub_add_cancel hdeg_pos
  have hLw : G.degree w + 1 ≤ (L w).card := hw1
  have hlt : (L w ∩ insert (a w) ((G.neighborFinset w).image a)).card < (L w).card := by
    have h1 := Finset.card_le_card
      (Finset.inter_subset_right (s₁ := L w) (s₂ := insert (a w) ((G.neighborFinset w).image a)))
    omega
  obtain ⟨c, hcL, hcn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Finset.card_lt_card (Finset.inter_subset_left.ssubset_of_ne fun h ↦ by
      rw [h] at hlt; exact lt_irrefl _ hlt))
  have hc_not : c ∉ insert (a w) ((G.neighborFinset w).image a) :=
    fun h ↦ hcn (Finset.mem_inter.mpr ⟨hcL, h⟩)
  refine ⟨c, hcL, fun h ↦ hc_not (h ▸ Finset.mem_insert_self _ _), fun u hwu hcu ↦ ?_⟩
  exact hc_not (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨u, (G.mem_neighborFinset w u).mpr hwu, hcu⟩))

end HelperLemmas

section UnfreezeAlongPath

variable {V α : Type*}

private lemma unfreeze_path_aux [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1) (n : ℕ) :
    ∀ {s t : V} (P : G.Walk s t), P.length = n → P.IsPath →
      ∀ {a : G.Coloring α}, a.RespectsList L → IsVertexUnfrozen G L a s →
        ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
          IsListRecoloringSeqFrom L a c seq ∧
          IsVertexUnfrozen G L c t ∧
          (∀ d ∈ seq, ∀ x : V, (x ∉ P.support ∨ x = t) → d x = a x) ∧
          seq.length - 1 ≤ n := by
  induction n with
  | zero =>
    intro s t P hlen _ a ha hs
    cases P with
    | nil =>
      exact ⟨a, [a], IsListRecoloringSeqFrom.refl ha, hs, fun d hd _ _ ↦ by
        rw [List.mem_singleton.mp hd], by simp⟩
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro s t P hlen hP a ha hs
    cases P with
    | nil => simp at hlen
    | cons hsv' q =>
      rename_i v'
      have hq_len : q.length = m := by simpa [Walk.length_cons] using hlen
      have hq_path : q.IsPath := hP.of_cons
      have hs_not_q : s ∉ q.support := by
        have hnd := hP.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hst : s ≠ t := fun h ↦ hs_not_q (h ▸ q.end_mem_support)
      by_cases hv' : IsVertexUnfrozen G L a v'
      · obtain ⟨c, seq, hseq, hct, hsupp, hlen'⟩ := ih q hq_len hq_path ha hv'
        refine ⟨c, seq, hseq, hct, fun d hd x hx ↦ ?_, hlen'.trans (by omega)⟩
        refine hsupp d hd x ?_
        rcases hx with hnot | rfl
        · exact Or.inl fun hmem ↦ hnot (List.mem_cons_of_mem s hmem)
        · exact Or.inr rfl
      · obtain ⟨col, hcolL, hcolne, hcolnbr⟩ := hs
        let a' := a.recolorVertex s col hcolnbr
        have ha' : a'.RespectsList L := fun x ↦ by
          classical
          by_cases hx : x = s
          · subst hx; simpa [a'] using hcolL
          · rw [a.recolorVertex_of_ne s col hcolnbr hx]; exact ha x
        have hv'_unf : IsVertexUnfrozen G L a' v' :=
          isVertexUnfrozen_of_recolor_neighbor (hplus v') hsv' hv'
            (by simpa [a'] using hcolne) (fun x hx ↦ a.recolorVertex_of_ne s col hcolnbr hx)
        obtain ⟨c, seq, hseq, hct, hsupp, hlen'⟩ := ih q hq_len hq_path ha' hv'_unf
        let step := IsListRecoloringSeqFrom.of_recolorVertex ha s col hcolnbr hcolL
        refine ⟨c, [a, a'] ++ seq.tail, step.append hseq, hct, fun d hd x hx ↦ ?_, ?_⟩
        · have hdx : d x = a' x := by
            rcases List.mem_append.mp hd with hd1 | hd2
            · rcases List.mem_cons.mp hd1 with hda | hd1'
              · rw [hda]
                rcases hx with hnot | rfl
                · exact (a.recolorVertex_of_ne s col hcolnbr fun h ↦
                    hnot (by subst h; exact List.mem_cons_self)).symm
                · exact (a.recolorVertex_of_ne s col hcolnbr hst.symm).symm
              · rw [List.mem_singleton.mp hd1']
            · refine hsupp d (List.mem_of_mem_tail hd2) x ?_
              rcases hx with hnot | rfl
              · exact Or.inl fun hmem ↦ hnot (List.mem_cons_of_mem s hmem)
              · exact Or.inr rfl
          rw [hdx]
          rcases hx with hnot | rfl
          · exact a.recolorVertex_of_ne s col hcolnbr fun h ↦
              hnot (by subst h; exact List.mem_cons_self)
          · exact a.recolorVertex_of_ne s col hcolnbr hst.symm
        · have hne_seq : seq ≠ [] := hseq.1.ne_nil
          have hpos : 0 < seq.length := List.length_pos_of_ne_nil hne_seq
          have hlen_app : ([a, a'] ++ seq.tail).length = 1 + seq.length := by
            simp [List.length_tail]; omega
          omega

/-- Lemma `lem:unfreezeOneVertex_listsize_deg+2`: pushing unfrozenness along a shortest `v, w`-path
`P` in at most `G.dist v w` recolouring steps touching only `V(P) \ {w}`. -/
theorem unfreeze_along_path [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1) {a : G.Coloring α} (ha : a.RespectsList L)
    {v w : V} (P : G.Walk v w) (hP : P.length = G.dist v w)
    (hv : IsVertexUnfrozen G L a v) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧
      IsVertexUnfrozen G L c w ∧
      (∀ d ∈ seq, ∀ u : V, (u ∉ P.support ∨ u = w) → d u = a u) ∧
      seq.length - 1 ≤ G.dist v w := by
  obtain ⟨c, seq, hseq, hcw, hsupp, hlen⟩ :=
    unfreeze_path_aux hplus P.length P rfl (P.isPath_of_length_eq_dist hP) ha hv
  exact ⟨c, seq, hseq, hcw, hsupp, hlen.trans hP.le⟩

/-- Moreover clause of Lemma `lem:unfreezeOneVertex_listsize_deg+2`: if `v` has a `+2`-list, then
`v` remains unfrozen under the resulting colouring `c`. -/
theorem isVertexUnfrozen_of_plusTwo_recolored [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (c : G.Coloring α) {v : V} (hv2 : IsPlusListAt G L 2 v) :
    IsVertexUnfrozen G L c v :=
  isVertexUnfrozen_of_plusTwo c hv2

end UnfreezeAlongPath

section UniqueBadNeighbour

variable {V α : Type*}

private lemma recolor_indep_subset_step {G : SimpleGraph V}
    {L : V → Finset α} {b_col : α} :
    ∀ (n : ℕ) (S : Finset V) (_ : S.card = n) {a : G.Coloring α} (_ : a.RespectsList L)
      (_ : ∀ u ∈ S, IsVertexUnfrozen G L a u ∧ a u = b_col),
      ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
        IsListRecoloringSeqFrom L a c seq ∧
        (∀ u ∈ S, c u ≠ b_col) ∧
        (∀ d ∈ seq, ∀ u : V, u ∉ S → d u = a u) ∧
        seq.length - 1 ≤ S.card
  | 0, S, hcard, a, ha, _ => by
    rw [Finset.card_eq_zero] at hcard; subst hcard
    exact ⟨a, [a], IsListRecoloringSeqFrom.refl ha, fun _ h ↦ by simp at h,
      fun d hd _ _ ↦ by rw [List.mem_singleton.mp hd], by simp⟩
  | m + 1, S, hcard, a, ha, hS => by
    classical
    obtain ⟨u, huS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨⟨col, hcolL, hcolne, hcolnbr⟩, hucol⟩ := hS u huS
    let a' := a.recolorVertex u col hcolnbr
    have ha' : a'.RespectsList L := fun z ↦ by
      by_cases hz : z = u
      · subst hz; simpa [a'] using hcolL
      · rw [a.recolorVertex_of_ne u col hcolnbr hz]; exact ha z
    let S' := S.erase u
    have hS'card : S'.card = m := by rw [Finset.card_erase_of_mem huS, hcard]; omega
    have hS' : ∀ v ∈ S', IsVertexUnfrozen G L a' v ∧ a' v = b_col := fun v hv ↦ by
      obtain ⟨hvu, hvS⟩ := Finset.mem_erase.mp (by simpa [S'] using hv)
      obtain ⟨⟨colv, hcolvL, hcolvne, hcolvnbr⟩, hvcol⟩ := hS v hvS
      have hnadj : ¬ G.Adj v u := fun hadj ↦ a.valid hadj (hvcol.trans hucol.symm)
      refine ⟨⟨colv, hcolvL, ?_, fun z hvz ↦ ?_⟩, ?_⟩
      · simpa [a', a.recolorVertex_of_ne u col hcolnbr hvu] using hcolvne
      · have hzu : z ≠ u := fun h ↦ hnadj (h ▸ hvz)
        rw [a.recolorVertex_of_ne u col hcolnbr hzu]
        exact hcolvnbr z hvz
      · rw [a.recolorVertex_of_ne u col hcolnbr hvu]; exact hvcol
    obtain ⟨c, seq, hseq, hcne, hsupp, hlen⟩ :=
      recolor_indep_subset_step m S' hS'card ha' hS'
    let step := IsListRecoloringSeqFrom.of_recolorVertex ha u col hcolnbr hcolL
    have hu_not_S' : u ∉ S' := Finset.notMem_erase u S
    refine ⟨c, [a, a'] ++ seq.tail, step.append hseq, fun v hvS ↦ ?_, fun d hd z hz ↦ ?_, ?_⟩
    · by_cases hvu : v = u
      · subst hvu
        rw [hsupp c (List.mem_of_getLast? hseq.1.2.2) v hu_not_S']
        simpa [a', hucol] using hcolne
      · exact hcne v (Finset.mem_erase.mpr ⟨hvu, hvS⟩)
    · have hz' : z ≠ u := fun h ↦ hz (h ▸ huS)
      have hzS' : z ∉ S' := fun h ↦ hz (Finset.erase_subset u S h)
      rcases List.mem_append.mp hd with hd1 | hd2
      · rcases List.mem_cons.mp hd1 with rfl | hd1'
        · rfl
        · rw [List.mem_singleton.mp hd1', a.recolorVertex_of_ne u col hcolnbr hz']
      · rw [hsupp d (List.mem_of_mem_tail hd2) z hzS', a.recolorVertex_of_ne u col hcolnbr hz']
    · have hne_seq : seq ≠ [] := hseq.1.ne_nil
      have hpos : 0 < seq.length := List.length_pos_of_ne_nil hne_seq
      have hlen_app : ([a, a'] ++ seq.tail).length = 1 + seq.length := by
        simp [List.length_tail]; omega
      omega

private lemma recolor_frozen_bad_step {G : SimpleGraph V}
    {L : V → Finset α} {w : V} {col_w b_col : α} (hw_ne : col_w ≠ b_col) :
    ∀ (n : ℕ) (S : Finset V) (_ : S.card = n) {a : G.Coloring α} (_ : a.RespectsList L)
      (_ : ∀ u ∈ S, G.Adj w u ∧ a u = b_col ∧ col_w ∈ L u ∧
        ∀ z : V, G.Adj u z → z ≠ w → a z ≠ col_w)
      (_ : a w ≠ col_w),
      ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
        IsListRecoloringSeqFrom L a c seq ∧
        (∀ u ∈ S, c u ≠ b_col) ∧
        (∀ d ∈ seq, ∀ u : V, u ∉ S → d u = a u) ∧
        seq.length - 1 ≤ S.card
  | 0, S, hcard, a, ha, _, _ => by
    rw [Finset.card_eq_zero] at hcard; subst hcard
    exact ⟨a, [a], IsListRecoloringSeqFrom.refl ha, fun _ h ↦ by simp at h,
      fun d hd _ _ ↦ by rw [List.mem_singleton.mp hd], by simp⟩
  | m + 1, S, hcard, a, ha, hS, haw => by
    classical
    obtain ⟨u, huS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨hwu, hucol, hcolL, hunbr⟩ := hS u huS
    have hnbr : ∀ z : V, G.Adj u z → a z ≠ col_w := fun z huz ↦ by
      by_cases hzw : z = w
      · subst hzw; exact haw
      · exact hunbr z huz hzw
    let a' := a.recolorVertex u col_w hnbr
    have ha' : a'.RespectsList L := fun z ↦ by
      by_cases hz : z = u
      · subst hz; simpa [a'] using hcolL
      · rw [a.recolorVertex_of_ne u col_w hnbr hz]; exact ha z
    let S' := S.erase u
    have hS'card : S'.card = m := by rw [Finset.card_erase_of_mem huS, hcard]; omega
    have hS' : ∀ v ∈ S', G.Adj w v ∧ a' v = b_col ∧ col_w ∈ L v ∧
        ∀ z : V, G.Adj v z → z ≠ w → a' z ≠ col_w := fun v hv ↦ by
      obtain ⟨hvu, hvS⟩ := Finset.mem_erase.mp (by simpa [S'] using hv)
      obtain ⟨hwv, hvcol, hvL, hvnbr⟩ := hS v hvS
      have hnadj : ¬ G.Adj v u := fun hadj ↦ a.valid hadj (hvcol.trans hucol.symm)
      refine ⟨hwv, ?_, hvL, fun z hvz hzw ↦ ?_⟩
      · rw [a.recolorVertex_of_ne u col_w hnbr hvu]; exact hvcol
      · have hzu : z ≠ u := fun h ↦ hnadj (h ▸ hvz)
        rw [a.recolorVertex_of_ne u col_w hnbr hzu]; exact hvnbr z hvz hzw
    have ha'w : a' w ≠ col_w := by
      rw [a.recolorVertex_of_ne u col_w hnbr hwu.ne]; exact haw
    obtain ⟨c, seq, hseq, hcne, hsupp, hlen⟩ :=
      recolor_frozen_bad_step hw_ne m S' hS'card ha' hS' ha'w
    let step := IsListRecoloringSeqFrom.of_recolorVertex ha u col_w hnbr hcolL
    have hu_not_S' : u ∉ S' := Finset.notMem_erase u S
    refine ⟨c, [a, a'] ++ seq.tail, step.append hseq, fun v hvS ↦ ?_, fun d hd z hz ↦ ?_, ?_⟩
    · by_cases hvu : v = u
      · subst hvu
        rw [hsupp c (List.mem_of_getLast? hseq.1.2.2) v hu_not_S']
        simpa [a'] using hw_ne
      · exact hcne v (Finset.mem_erase.mpr ⟨hvu, hvS⟩)
    · have hz' : z ≠ u := fun h ↦ hz (h ▸ huS)
      have hzS' : z ∉ S' := fun h ↦ hz (Finset.erase_subset u S h)
      rcases List.mem_append.mp hd with hd1 | hd2
      · rcases List.mem_cons.mp hd1 with rfl | hd1'
        · rfl
        · rw [List.mem_singleton.mp hd1', a.recolorVertex_of_ne u col_w hnbr hz']
      · rw [hsupp d (List.mem_of_mem_tail hd2) z hzS', a.recolorVertex_of_ne u col_w hnbr hz']
    · have hne_seq : seq ≠ [] := hseq.1.ne_nil
      have hpos : 0 < seq.length := List.length_pos_of_ne_nil hne_seq
      have hlen_app : ([a, a'] ++ seq.tail).length = 1 + seq.length := by
        simp [List.length_tail]; omega
      omega

/-- Lemma `lem:recolouringToUniqueBadNeighbour`: for any vertex `w`, we can recolour `a` to `c`
in at most `deg(w) + 2` steps (touching only `{w} ∪ (N(w) ∩ a⁻¹(b w))`, with equality only if
`c w = b w`) such that either `c w = b w` or `w` has a unique neighbour `x` coloured `b w` and
both `w` and `x` are frozen under `c`. -/
theorem recolouringToUniqueBadNeighbour [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1) {a b : G.Coloring α}
    (ha : a.RespectsList L) (hb : b.RespectsList L) (w : V) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧
      (c w = b w ∨ ∃ x : V, G.Adj w x ∧ c x = b w ∧
        ¬ IsVertexUnfrozen G L c w ∧ ¬ IsVertexUnfrozen G L c x ∧
        ∀ y : V, G.Adj w y → c y = b w → y = x) ∧
      (∀ d ∈ seq, ∀ u : V, u ≠ w → ¬ (G.Adj w u ∧ a u = b w) → d u = a u) ∧
      seq.length - 1 ≤ G.degree w + 2 ∧
      (seq.length - 1 = G.degree w + 2 → c w = b w) ∧
      (c w ≠ b w → seq.length ≤ G.degree w) := by
  classical
  by_cases haw : a w = b w
  · refine ⟨a, [a], IsListRecoloringSeqFrom.refl ha, Or.inl haw, fun d hd _ _ _ ↦ ?_,
      by simp, fun h ↦ absurd h (by simp), fun h ↦ absurd haw h⟩
    rw [List.mem_singleton.mp hd]
  · let bad : Finset V := (G.neighborFinset w).filter fun u ↦ a u = b w
    let B₁ : Finset V := bad.filter fun u ↦ IsVertexUnfrozen G L a u
    let B₂ : Finset V := bad.filter fun u ↦ ¬ IsVertexUnfrozen G L a u
    have hB₁_sub : B₁ ⊆ bad := Finset.filter_subset _ _
    have hB₂_sub : B₂ ⊆ bad := Finset.filter_subset _ _
    have hbad_sub : bad ⊆ G.neighborFinset w := Finset.filter_subset _ _
    have hB₁_prop : ∀ u ∈ B₁, IsVertexUnfrozen G L a u ∧ a u = b w := fun u hu ↦
      ⟨(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp (hB₁_sub hu)).2⟩
    obtain ⟨c₁, seq₁, hseq₁, hc₁_ne, hsupp₁, hlen₁⟩ :=
      recolor_indep_subset_step B₁.card B₁ rfl ha hB₁_prop
    have hc₁L : c₁.RespectsList L := hseq₁.2 c₁ (List.mem_of_getLast? hseq₁.1.2.2)
    have hw_not_bad : w ∉ bad := fun h ↦ G.loopless.irrefl w
      ((G.mem_neighborFinset w w).mp (hbad_sub h))
    have hw_not_B₁ : w ∉ B₁ := fun h ↦ hw_not_bad (hB₁_sub h)
    have hc₁w : c₁ w = a w := hsupp₁ c₁ (List.mem_of_getLast? hseq₁.1.2.2) w hw_not_B₁
    have hc₁_B₂ : ∀ x ∈ B₂, c₁ x = b w ∧ ¬ IsVertexUnfrozen G L c₁ x ∧
        G.Adj w x ∧ a x = b w := fun x hx ↦ by
      have hx_bad := hB₂_sub hx
      have hx_not_B₁ : x ∉ B₁ := fun h ↦ (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp h).2
      have hcx : c₁ x = a x := hsupp₁ c₁ (List.mem_of_getLast? hseq₁.1.2.2) x hx_not_B₁
      have hax : a x = b w := (Finset.mem_filter.mp hx_bad).2
      have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (hbad_sub hx_bad)
      have hn_unf : ¬ IsVertexUnfrozen G L c₁ x := by
        intro hunf
        apply (Finset.mem_filter.mp hx).2
        obtain ⟨col, hcolL, hcolne, hcolnbr⟩ := hunf
        refine ⟨col, hcolL, hcx ▸ hcolne, fun z hxz ↦ ?_⟩
        have hz_not_B₁ : z ∉ B₁ := fun hz ↦ by
          have hz_col : a z = b w := (hB₁_prop z hz).2
          exact a.valid hxz (hax.trans hz_col.symm)
        rw [← hsupp₁ c₁ (List.mem_of_getLast? hseq₁.1.2.2) z hz_not_B₁]
        exact hcolnbr z hxz
      exact ⟨hcx.trans hax, hn_unf, hwx, hax⟩
    have hc₁_nbr_bad : ∀ u : V, G.Adj w u → c₁ u = b w → u ∈ B₂ := fun u hwu hcu ↦ by
      by_cases huB₁ : u ∈ B₁
      · exact absurd hcu (hc₁_ne u huB₁)
      · have hceq := hsupp₁ c₁ (List.mem_of_getLast? hseq₁.1.2.2) u huB₁
        have hau : a u = b w := hceq.symm.trans hcu
        have hubad : u ∈ bad := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset w u).mpr hwu, hau⟩
        exact Finset.mem_filter.mpr ⟨hubad, fun hunf ↦
          huB₁ (Finset.mem_filter.mpr ⟨hubad, hunf⟩)⟩
    have hB₁_disj_B₂ : Disjoint B₁ B₂ :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hsum_deg : B₁.card + B₂.card ≤ G.degree w := by
      rw [← Finset.card_union_of_disjoint hB₁_disj_B₂, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card (Finset.union_subset (hB₁_sub.trans hbad_sub)
        (hB₂_sub.trans hbad_sub))
    have hsupp_seq₁ : ∀ d ∈ seq₁, ∀ u : V, u ≠ w → ¬ (G.Adj w u ∧ a u = b w) → d u = a u := by
      intro d hd u _ hnot
      refine hsupp₁ d hd u fun huB₁ ↦ hnot ?_
      exact ⟨(G.mem_neighborFinset w u).mp (hbad_sub (hB₁_sub huB₁)), (hB₁_prop u huB₁).2⟩
    by_cases hB₂_empty : B₂ = ∅
    · have hw_free : ∀ u : V, G.Adj w u → c₁ u ≠ b w := fun u hwu hcu ↦ by
        have hmem := hc₁_nbr_bad u hwu hcu
        rw [hB₂_empty] at hmem; simp at hmem
      let c := c₁.recolorVertex w (b w) hw_free
      let step := IsListRecoloringSeqFrom.of_recolorVertex hc₁L w (b w) hw_free (hb w)
      refine ⟨c, seq₁ ++ [c₁, c].tail, hseq₁.append step, Or.inl (by simp [c]),
        fun d hd u huw hnot ↦ ?_, ?_, fun _ ↦ by simp [c], fun h ↦ absurd (by simp [c]) h⟩
      · rcases List.mem_append.mp hd with hd1 | hd2
        · exact hsupp_seq₁ d hd1 u huw hnot
        · have hd2' : d = c := by simpa using hd2
          rw [hd2', c₁.recolorVertex_of_ne w (b w) hw_free huw]
          exact hsupp_seq₁ c₁ (List.mem_of_getLast? hseq₁.1.2.2) u huw hnot
      · have hlen_app : (seq₁ ++ [c₁, c].tail).length = seq₁.length + 1 := by simp
        have hne1 : seq₁ ≠ [] := hseq₁.1.ne_nil
        have hpos1 : 0 < seq₁.length := List.length_pos_of_ne_nil hne1
        have hdeg1 : B₁.card ≤ G.degree w := by omega
        rw [hlen_app]; omega
    · have hB₂_ne : B₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB₂_empty
      by_cases hw_unf : IsVertexUnfrozen G L c₁ w
      · obtain ⟨col, hcolL, hcolne, hcolnbr⟩ := hw_unf
        let c₂ := c₁.recolorVertex w col hcolnbr
        have hc₂L : c₂.RespectsList L := fun z ↦ by
          by_cases hz : z = w
          · subst hz; simpa [c₂] using hcolL
          · rw [c₁.recolorVertex_of_ne w col hcolnbr hz]; exact hc₁L z
        have hB₂_prep : ∀ x ∈ B₂, G.Adj w x ∧ c₂ x = b w ∧ c₁ w ∈ L x ∧
            ∀ z : V, G.Adj x z → z ≠ w → c₂ z ≠ c₁ w := fun x hx ↦ by
          obtain ⟨hcx, hxf, hwx, _⟩ := hc₁_B₂ x hx
          have hxw : x ≠ w := hwx.ne'
          obtain ⟨hmemL, huniq⟩ := mem_list_and_unique_of_frozen_adj (hplus x) hwx hxf
          refine ⟨hwx, by rw [c₁.recolorVertex_of_ne w col hcolnbr hxw]; exact hcx, hmemL,
            fun z hxz hzw ↦ ?_⟩
          rw [c₁.recolorVertex_of_ne w col hcolnbr hzw]
          exact huniq z hxz hzw
        have hc₂w_ne : c₂ w ≠ c₁ w := by simpa [c₂] using hcolne
        obtain ⟨c₃, seq₃, hseq₃, hc₃_ne, hsupp₃, hlen₃⟩ :=
          recolor_frozen_bad_step (hc₁w ▸ haw) B₂.card B₂ rfl hc₂L hB₂_prep hc₂w_ne
        have hc₃L : c₃.RespectsList L := hseq₃.2 c₃ (List.mem_of_getLast? hseq₃.1.2.2)
        have hstep₂ : IsListRecoloringSeqFrom L c₁ c₂ [c₁, c₂] :=
          IsListRecoloringSeqFrom.of_recolorVertex hc₁L w col hcolnbr hcolL
        have hc₃_free : ∀ u : V, G.Adj w u → c₃ u ≠ b w := fun u hwu hcu ↦ by
          by_cases huB₂ : u ∈ B₂
          · exact hc₃_ne u huB₂ hcu
          · have hu_eq : c₃ u = c₁ u := by
              rw [hsupp₃ c₃ (List.mem_of_getLast? hseq₃.1.2.2) u huB₂]
              exact c₁.recolorVertex_of_ne w col hcolnbr hwu.ne'
            exact huB₂ (hc₁_nbr_bad u hwu (hu_eq ▸ hcu))
        let c := c₃.recolorVertex w (b w) hc₃_free
        have hstep₄ := IsListRecoloringSeqFrom.of_recolorVertex hc₃L w (b w) hc₃_free (hb w)
        let seq := ((seq₁ ++ [c₁, c₂].tail) ++ seq₃.tail) ++ [c₃, c].tail
        have hseq_all : IsListRecoloringSeqFrom L a c seq :=
          ((hseq₁.append hstep₂).append hseq₃).append hstep₄
        refine ⟨c, seq, hseq_all, Or.inl (by simp [c]), fun d hd u huw hnot ↦ ?_, ?_,
          fun _ ↦ by simp [c], fun h ↦ absurd (by simp [c]) h⟩
        · have hu_not_B₂ : u ∉ B₂ := fun huB₂ ↦ hnot ⟨(hc₁_B₂ u huB₂).2.2.1, (hc₁_B₂ u huB₂).2.2.2⟩
          rcases List.mem_append.mp hd with hd123 | hd4
          · rcases List.mem_append.mp hd123 with hd12 | hd3
            · rcases List.mem_append.mp hd12 with hd1 | hd2
              · exact hsupp_seq₁ d hd1 u huw hnot
              · have hd2' : d = c₂ := by simpa using hd2
                rw [hd2', c₁.recolorVertex_of_ne w col hcolnbr huw]
                exact hsupp_seq₁ c₁ (List.mem_of_getLast? hseq₁.1.2.2) u huw hnot
            · rw [hsupp₃ d (List.mem_of_mem_tail hd3) u hu_not_B₂,
                c₁.recolorVertex_of_ne w col hcolnbr huw]
              exact hsupp_seq₁ c₁ (List.mem_of_getLast? hseq₁.1.2.2) u huw hnot
          · have hd4' : d = c := by simpa using hd4
            rw [hd4', c₃.recolorVertex_of_ne w (b w) hc₃_free huw,
              hsupp₃ c₃ (List.mem_of_getLast? hseq₃.1.2.2) u hu_not_B₂,
              c₁.recolorVertex_of_ne w col hcolnbr huw]
            exact hsupp_seq₁ c₁ (List.mem_of_getLast? hseq₁.1.2.2) u huw hnot
        · have hne1 : seq₁ ≠ [] := hseq₁.1.ne_nil
          have hne3 : seq₃ ≠ [] := hseq₃.1.ne_nil
          have hpos1 : 0 < seq₁.length := List.length_pos_of_ne_nil hne1
          have hpos3 : 0 < seq₃.length := List.length_pos_of_ne_nil hne3
          have hlen_seq : seq.length = seq₁.length + seq₃.length + 1 := by
            simp [seq, List.length_tail]; omega
          omega
      · have hB₂_card_le : B₂.card ≤ 1 := by
          by_contra hgt
          obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < B₂.card)
          have h1 := hc₁_B₂ x₁ hx₁
          have h2 := hc₁_B₂ x₂ hx₂
          exact hw_unf (isVertexUnfrozen_of_exists_ne_adj_eq (hplus w) c₁ hne
            h1.2.2.1 h2.2.2.1 (h1.1.trans h2.1.symm))
        have hB₂_card : B₂.card = 1 :=
          Nat.le_antisymm hB₂_card_le (Finset.card_pos.mpr hB₂_ne)
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hB₂_card
        have hx : x ∈ B₂ := hx_eq ▸ Finset.mem_singleton_self x
        obtain ⟨hcx, hxf, hwx, _⟩ := hc₁_B₂ x hx
        have hpos1 : 0 < seq₁.length := List.length_pos_of_ne_nil hseq₁.1.ne_nil
        refine ⟨c₁, seq₁, hseq₁, Or.inr ⟨x, hwx, hcx, hw_unf, hxf, fun y hwy hcy ↦ ?_⟩,
          hsupp_seq₁, by omega, fun h ↦ by omega, fun _ ↦ by omega⟩
        have hyB₂ := hc₁_nbr_bad y hwy hcy
        rw [hx_eq, Finset.mem_singleton] at hyB₂
        exact hyB₂

end UniqueBadNeighbour

end Papers.arxiv_2505_08020
