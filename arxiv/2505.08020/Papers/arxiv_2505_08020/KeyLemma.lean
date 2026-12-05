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
public import Papers.arxiv_2505_08020.UnfreezePath

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card

/-!
# The Key Lemma and Target-Fixing Observation

Proves Lemma `fix-leaf-lem`, the Key Lemma (precise version), and Observation
`move-unfrozen-obs` of `arXiv:2505.08020`:
- `fixLeaf` (`fix-leaf-lem`): recolouring a vertex `w` to `b w` using a `+2`-list vertex `v` in
  at most `deg(w) + 2 + 2 * P.length` steps touching only `V(P) ∪ (N(w) ∩ a⁻¹(b w))`.
- `keyLemma_exists_seq`, `keyLemma_connected`, `keyLemma_diam_le` (Key Lemma, precise version):
  connectedness and diameter at most `(3 * n^2 + 5 * n) / 2` of `listRecoloringGraph G L`.
- `exists_unfrozen_at_of_isColoringUnfrozen` and `listRecoloringEquiv_of_fixed_unfrozen`
  (`move-unfrozen-obs`): reducing `ListRecoloringEquiv` between unfrozen colourings to
  colourings unfrozen at prescribed vertices.

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`):
- Lemma `\label{fix-leaf-lem}` (lines 443-476): `fixLeaf`.
- Key Lemma, precise version Corollary (lines 340-343, 478-497):
  `keyLemma_exists_seq`, `keyLemma_connected`, `keyLemma_diam_le`.
- Observation `\label{move-unfrozen-obs}` (lines 547-561):
  `exists_unfrozen_at_of_isColoringUnfrozen`, `listRecoloringEquiv_of_fixed_unfrozen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

section FixLeaf

variable {V α : Type*}

private lemma no_adj_end_of_mem_dropLast_ne {G : SimpleGraph V} {v w u : V}
    {P : G.Walk v w} (hP : P.length = G.dist v w) (hnotnil : ¬ P.Nil)
    (hu : u ∈ P.dropLast.support) (hune : u ≠ P.penultimate) : ¬ G.Adj w u := by
  classical
  intro hwu
  have hdrop_len : P.dropLast.length = G.dist v P.penultimate :=
    SimpleGraph.length_eq_dist_of_subwalk hP (P.isSubwalk_take (P.length - 1))
  let hsub := P.dropLast.takeUntil u hu
  have hlt : hsub.length < P.dropLast.length :=
    Walk.length_takeUntil_lt_length hu hune
  have hstep : G.dist v w ≤ (hsub.concat hwu.symm).length := SimpleGraph.dist_le _
  rw [Walk.length_concat] at hstep
  rw [Walk.length_dropLast] at hlt
  have hpos : 0 < P.length := Walk.not_nil_iff_lt_length.mp hnotnil
  omega

private lemma prefix_takeUntil_shortest [DecidableEq V] {G : SimpleGraph V} {v w u : V}
    {P : G.Walk v w} (hP : P.length = G.dist v w) (hnotnil : ¬ P.Nil)
    (hu : u ∈ P.dropLast.support) :
    (P.dropLast.takeUntil u hu).length = G.dist v u ∧
    (P.dropLast.takeUntil u hu).length ≤ P.length - 1 ∧
    ∀ z ∈ (P.dropLast.takeUntil u hu).support,
      z ≠ u → z ≠ w ∧ ¬ G.Adj w z := by
  have hsub_walk : (P.dropLast.takeUntil u hu).IsSubwalk P :=
    (Walk.isSubwalk_takeUntil P.dropLast hu).trans (P.isSubwalk_take (P.length - 1))
  have hdist : (P.dropLast.takeUntil u hu).length = G.dist v u :=
    SimpleGraph.length_eq_dist_of_subwalk hP hsub_walk
  have hle1 : (P.dropLast.takeUntil u hu).length ≤ P.dropLast.length :=
    Walk.length_takeUntil_le_length P.dropLast hu
  rw [Walk.length_dropLast] at hle1
  refine ⟨hdist, hle1, fun z hz hzu ↦ ?_⟩
  have hz_drop : z ∈ P.dropLast.support :=
    Walk.support_takeUntil_subset_support P.dropLast hu hz
  have hpath : P.IsPath := P.isPath_of_length_eq_dist hP
  have hzw : z ≠ w := by
    intro hzw_eq
    subst hzw_eq
    have hmem_conc := P.support_dropLast_concat hnotnil
    have hnd := hpath.support_nodup
    rw [← hmem_conc, List.nodup_append] at hnd
    exact hnd.2.2 z hz_drop z (List.mem_singleton_self z) rfl
  have hlt_z : ((P.dropLast.takeUntil u hu).takeUntil z hz).length <
      (P.dropLast.takeUntil u hu).length :=
    Walk.length_takeUntil_lt_length hz hzu
  have hsub_z : ((P.dropLast.takeUntil u hu).takeUntil z hz).IsSubwalk P :=
    (Walk.isSubwalk_takeUntil _ hz).trans hsub_walk
  have hlen_z : ((P.dropLast.takeUntil u hu).takeUntil z hz).length = G.dist v z :=
    SimpleGraph.length_eq_dist_of_subwalk hP hsub_z
  have hnot_adj : ¬ G.Adj w z := by
    intro hwz
    have hle_w : G.dist v w ≤
        (((P.dropLast.takeUntil u hu).takeUntil z hz).concat hwz.symm).length :=
      SimpleGraph.dist_le _
    rw [Walk.length_concat] at hle_w
    omega
  exact ⟨hzw, hnot_adj⟩

private lemma recolor_step_from_unfrozen {G : SimpleGraph V}
    {L : V → Finset α} {a : G.Coloring α} (ha : a.RespectsList L) (u : V)
    (hu : IsVertexUnfrozen G L a u) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧
      c u ≠ a u ∧
      (∀ z : V, z ≠ u → c z = a z) ∧
      (∀ d ∈ seq, ∀ z : V, z ≠ u → d z = a z) ∧
      seq.length = 2 := by
  obtain ⟨col, hcolL, hcolne, hcolnbr⟩ := hu
  let c := a.recolorVertex u col hcolnbr
  have hstep := IsListRecoloringSeqFrom.of_recolorVertex ha u col hcolnbr hcolL
  refine ⟨c, [a, c], hstep, by simpa [c] using hcolne,
    fun z hz ↦ a.recolorVertex_of_ne u col hcolnbr hz, fun d hd z hz ↦ ?_, rfl⟩
  rcases List.mem_cons.mp hd with rfl | hd'
  · rfl
  · rw [List.mem_singleton.mp hd', a.recolorVertex_of_ne u col hcolnbr hz]

private lemma append_length_sub_one {X : Type*} {s₁ s₂ : List X}
    (h₁ : s₁ ≠ []) (h₂ : s₂ ≠ []) :
    (s₁ ++ s₂.tail).length - 1 = (s₁.length - 1) + (s₂.length - 1) := by
  have hp₁ : 0 < s₁.length := List.length_pos_of_ne_nil h₁
  have hp₂ : 0 < s₂.length := List.length_pos_of_ne_nil h₂
  simp only [List.length_append, List.length_tail]
  omega

private lemma mem_append_tail_elim {X : Type*} {x : X} {s₁ s₂ : List X}
    (h : x ∈ s₁ ++ s₂.tail) : x ∈ s₁ ∨ x ∈ s₂ :=
  (List.mem_append.mp h).imp_right List.mem_of_mem_tail

/-- Lemma `fix-leaf-lem`: given a `+1`-list `L` with `+2`-list at `v`, any proper `L`-colouring
`a` can be recoloured along a shortest `v, w`-path `P` to colour `w` with `b w` in at most
`deg(w) + 2 + 2 * P.length` steps (hence `≤ deg(w) + 2 + 2 * |V(P)|`), keeping `v` unfrozen
and recolouring only vertices in `V(P) ∪ (N(w) ∩ a⁻¹(b w))`. -/
theorem fixLeaf [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1) {v : V} (hv2 : IsPlusListAt G L 2 v)
    {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    {w : V} (P : G.Walk v w) (hP : P.length = G.dist v w) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧
      c w = b w ∧
      IsVertexUnfrozen G L c v ∧
      (∀ d ∈ seq, ∀ u : V, u ∉ P.support → ¬ (G.Adj w u ∧ a u = b w) → d u = a u) ∧
      seq.length - 1 ≤ G.degree w + 2 + 2 * P.length := by
  classical
  obtain ⟨c₁, seq₁, hseq₁, hres₁, hsupp₁, hlen₁, _, hne_len₁⟩ :=
    recolouringToUniqueBadNeighbour hplus ha hb w
  have hc₁L : c₁.RespectsList L := hseq₁.2 c₁ (List.mem_of_getLast? hseq₁.1.2.2)
  rcases hres₁ with hc₁w | ⟨x, hwx, hc₁x, hwf, hxf, huniq⟩
  · refine ⟨c₁, seq₁, hseq₁, hc₁w, isVertexUnfrozen_of_plusTwo c₁ hv2, fun d hd u huP hnot ↦ ?_,
      by omega⟩
    have huw : u ≠ w := fun h ↦ huP (h ▸ P.end_mem_support)
    exact hsupp₁ d hd u huw hnot
  · have hx_bad : G.Adj w x ∧ a x = b w := ⟨hwx, by
      by_contra hne
      have heq := hsupp₁ c₁ (List.mem_of_getLast? hseq₁.1.2.2) x hwx.ne' fun h ↦ hne h.2
      exact hne (heq.symm.trans hc₁x)⟩
    have hc₁w_ne : c₁ w ≠ b w := fun h ↦ c₁.valid hwx (h.trans hc₁x.symm)
    have hlen₁_strict : seq₁.length ≤ G.degree w := hne_len₁ hc₁w_ne
    have hdegw_pos : 1 ≤ G.degree w :=
      Nat.lt_of_lt_of_le (List.length_pos_of_ne_nil hseq₁.1.ne_nil) hlen₁_strict
    have hvw : v ≠ w := fun h ↦ hwf (h ▸ isVertexUnfrozen_of_plusTwo c₁ hv2)
    have hnotnil : ¬ P.Nil := fun hn ↦ hvw hn.eq
    have hp_pos : 1 ≤ P.length := Walk.not_nil_iff_lt_length.mp hnotnil
    let P₀ := P.dropLast
    have hP₀_len : P₀.length = G.dist v P.penultimate :=
      SimpleGraph.length_eq_dist_of_subwalk hP (P.isSubwalk_take (P.length - 1))
    have hP₀_len_eq : P₀.length = P.length - 1 := P.length_dropLast
    have hP₀_supp : ∀ z, z ∈ P₀.support → z ∈ P.support := fun z hz ↦ by
      rw [← P.support_dropLast_concat hnotnil]
      exact List.mem_append_left _ hz
    have hsupp_seq₁ : ∀ d ∈ seq₁, ∀ z : V,
        z ∉ P.support → ¬ (G.Adj w z ∧ a z = b w) → d z = a z := fun d hd z hzP hnot ↦
      hsupp₁ d hd z (fun h ↦ hzP (h ▸ P.end_mem_support)) hnot
    have hc₁_eq_of_notMem : ∀ z : V, z ∉ P.support → ¬ (G.Adj w z ∧ a z = b w) →
        c₁ z = a z :=
      hsupp_seq₁ c₁ (List.mem_of_getLast? hseq₁.1.2.2)
    have hc₁_nbr_ne : ∀ z : V, G.Adj w z → z ≠ x → c₁ z ≠ b w := fun z hwz hzx hcz ↦
      hzx (huniq z hwz hcz)
    by_cases hx_supp : x ∈ P₀.support
    · obtain ⟨hPx_dist, hPx_le, hPx_noadj⟩ :=
        prefix_takeUntil_shortest hP hnotnil hx_supp
      let Px := P₀.takeUntil x hx_supp
      obtain ⟨c₂, seq₂, hseq₂, hc₂x, hsupp₂, hlen₂⟩ :=
        unfreeze_along_path hplus hc₁L Px hPx_dist (isVertexUnfrozen_of_plusTwo c₁ hv2)
      have hc₂L : c₂.RespectsList L := hseq₂.2 c₂ (List.mem_of_getLast? hseq₂.1.2.2)
      have hc₂x_col : c₂ x = b w := by
        rw [hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) x (Or.inr rfl), hc₁x]
      have hc₂_nbr : ∀ z : V, G.Adj w z → z ≠ x → c₂ z ≠ b w := fun z hwz hzx ↦ by
        have hzPx : z ∉ Px.support := fun h ↦ hPx_noadj z h hzx |>.2 hwz
        rw [hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hzPx)]
        exact hc₁_nbr_ne z hwz hzx
      obtain ⟨c₃, seq₃, hseq₃, hc₃x_ne, hc₃_of_ne, hsupp₃, hlen₃⟩ :=
        recolor_step_from_unfrozen hc₂L x hc₂x
      have hc₃L : c₃.RespectsList L := hseq₃.2 c₃ (List.mem_of_getLast? hseq₃.1.2.2)
      have hw_free : ∀ z : V, G.Adj w z → c₃ z ≠ b w := fun z hwz ↦ by
        by_cases hzx : z = x
        · subst hzx; exact hc₂x_col ▸ hc₃x_ne
        · rw [hc₃_of_ne z hzx]; exact hc₂_nbr z hwz hzx
      let c := c₃.recolorVertex w (b w) hw_free
      let seq₄ := [c₃, c]
      have hseq₄ := IsListRecoloringSeqFrom.of_recolorVertex hc₃L w (b w) hw_free (hb w)
      let seq := ((seq₁ ++ seq₂.tail) ++ seq₃.tail) ++ seq₄.tail
      refine ⟨c, seq, ((hseq₁.append hseq₂).append hseq₃).append hseq₄, by simp [c],
        isVertexUnfrozen_of_plusTwo c hv2, fun d hd z hzP hnot ↦ ?_, ?_⟩
      · have hzx : z ≠ x := fun h ↦ hnot (h ▸ hx_bad)
        have hzw : z ≠ w := fun h ↦ hzP (h ▸ P.end_mem_support)
        have hzPx : z ∉ Px.support := fun h ↦
          hzP (hP₀_supp z (Walk.support_takeUntil_subset_support P₀ hx_supp h))
        rcases List.mem_append.mp hd with hd123 | hd4
        · rcases mem_append_tail_elim hd123 with hd12 | hd3
          · rcases mem_append_tail_elim hd12 with hd1 | hd2
            · exact hsupp_seq₁ d hd1 z hzP hnot
            · rw [hsupp₂ d hd2 z (Or.inl hzPx)]; exact hc₁_eq_of_notMem z hzP hnot
          · rw [hsupp₃ d hd3 z hzx, hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hzPx)]
            exact hc₁_eq_of_notMem z hzP hnot
        · have hdc : d = c := List.mem_singleton.mp hd4
          rw [hdc, c₃.recolorVertex_of_ne w (b w) hw_free hzw, hc₃_of_ne z hzx,
            hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hzPx)]
          exact hc₁_eq_of_notMem z hzP hnot
      · have hs12 := (hseq₁.append hseq₂).1.ne_nil
        have hs123 := ((hseq₁.append hseq₂).append hseq₃).1.ne_nil
        rw [append_length_sub_one hs123 hseq₄.1.ne_nil,
          append_length_sub_one hs12 hseq₃.1.ne_nil,
          append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil]
        simp only [List.length_cons, List.length_nil] at *
        omega
    · by_cases hex : ∃ u ∈ P₀.support, G.Adj x u
      · obtain ⟨u, hu_supp, hxu⟩ := hex
        obtain ⟨hPu_dist, hPu_le, hPu_noadj⟩ :=
          prefix_takeUntil_shortest hP hnotnil hu_supp
        let Pu := P₀.takeUntil u hu_supp
        have hxu_ne : x ≠ u := fun h ↦ hx_supp (h ▸ hu_supp)
        obtain ⟨c₂, seq₂, hseq₂, hc₂u, hsupp₂, hlen₂⟩ :=
          unfreeze_along_path hplus hc₁L Pu hPu_dist (isVertexUnfrozen_of_plusTwo c₁ hv2)
        have hc₂L : c₂.RespectsList L := hseq₂.2 c₂ (List.mem_of_getLast? hseq₂.1.2.2)
        have hx_not_Pu : x ∉ Pu.support := fun h ↦
          hx_supp (Walk.support_takeUntil_subset_support P₀ hu_supp h)
        have hc₂x_col : c₂ x = b w := by
          rw [hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) x (Or.inl hx_not_Pu), hc₁x]
        have hc₂_nbr : ∀ z : V, G.Adj w z → z ≠ x → c₂ z ≠ b w := fun z hwz hzx ↦ by
          by_cases hzu : z = u
          · rw [hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inr hzu)]
            exact hc₁_nbr_ne z hwz hzx
          · have hzPu : z ∉ Pu.support := fun h ↦ hPu_noadj z h hzu |>.2 hwz
            rw [hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hzPu)]
            exact hc₁_nbr_ne z hwz hzx
        by_cases hxf₂ : IsVertexUnfrozen G L c₂ x
        · obtain ⟨c₃, seq₃, hseq₃, hc₃x_ne, hc₃_of_ne, hsupp₃, hlen₃⟩ :=
            recolor_step_from_unfrozen hc₂L x hxf₂
          have hc₃L : c₃.RespectsList L := hseq₃.2 c₃ (List.mem_of_getLast? hseq₃.1.2.2)
          have hw_free : ∀ z : V, G.Adj w z → c₃ z ≠ b w := fun z hwz ↦ by
            by_cases hzx : z = x
            · subst hzx; exact hc₂x_col ▸ hc₃x_ne
            · rw [hc₃_of_ne z hzx]; exact hc₂_nbr z hwz hzx
          let c := c₃.recolorVertex w (b w) hw_free
          let seq₄ := [c₃, c]
          have hseq₄ := IsListRecoloringSeqFrom.of_recolorVertex hc₃L w (b w) hw_free (hb w)
          let seq := ((seq₁ ++ seq₂.tail) ++ seq₃.tail) ++ seq₄.tail
          refine ⟨c, seq, ((hseq₁.append hseq₂).append hseq₃).append hseq₄, by simp [c],
            isVertexUnfrozen_of_plusTwo c hv2, fun d hd z hzP hnot ↦ ?_, ?_⟩
          · have hzx : z ≠ x := fun h ↦ hnot (h ▸ hx_bad)
            have hzw : z ≠ w := fun h ↦ hzP (h ▸ P.end_mem_support)
            have hzPu : z ∉ Pu.support := fun h ↦
              hzP (hP₀_supp z (Walk.support_takeUntil_subset_support P₀ hu_supp h))
            rcases List.mem_append.mp hd with hd123 | hd4
            · rcases mem_append_tail_elim hd123 with hd12 | hd3
              · rcases mem_append_tail_elim hd12 with hd1 | hd2
                · exact hsupp_seq₁ d hd1 z hzP hnot
                · rw [hsupp₂ d hd2 z (Or.inl hzPu)]; exact hc₁_eq_of_notMem z hzP hnot
              · rw [hsupp₃ d hd3 z hzx,
                  hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hzPu)]
                exact hc₁_eq_of_notMem z hzP hnot
            · have hdc : d = c := List.mem_singleton.mp hd4
              rw [hdc, c₃.recolorVertex_of_ne w (b w) hw_free hzw, hc₃_of_ne z hzx,
                hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hzPu)]
              exact hc₁_eq_of_notMem z hzP hnot
          · have hs12 := (hseq₁.append hseq₂).1.ne_nil
            have hs123 := ((hseq₁.append hseq₂).append hseq₃).1.ne_nil
            rw [append_length_sub_one hs123 hseq₄.1.ne_nil,
              append_length_sub_one hs12 hseq₃.1.ne_nil,
              append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil]
            simp only [List.length_cons, List.length_nil] at *
            omega
        · obtain ⟨c₃, seq₃, hseq₃, hc₃u_ne, hc₃_of_ne, hsupp₃, hlen₃⟩ :=
            recolor_step_from_unfrozen hc₂L u hc₂u
          have hc₃L : c₃.RespectsList L := hseq₃.2 c₃ (List.mem_of_getLast? hseq₃.1.2.2)
          have hxf₃ : IsVertexUnfrozen G L c₃ x :=
            isVertexUnfrozen_of_recolor_neighbor (hplus x) hxu.symm hxf₂ hc₃u_ne hc₃_of_ne
          have hc₃x_col : c₃ x = b w := by
            rw [hc₃_of_ne x hxu_ne]; exact hc₂x_col
          have hc₃u_ne_bw : c₃ u ≠ b w := fun heq ↦
            c₃.valid hxu.symm (heq.trans hc₃x_col.symm)
          obtain ⟨c₄, seq₄, hseq₄, hc₄x_ne, hc₄_of_ne, hsupp₄, hlen₄⟩ :=
            recolor_step_from_unfrozen hc₃L x hxf₃
          have hc₄L : c₄.RespectsList L := hseq₄.2 c₄ (List.mem_of_getLast? hseq₄.1.2.2)
          have hw_free : ∀ z : V, G.Adj w z → c₄ z ≠ b w := fun z hwz ↦ by
            by_cases hzx : z = x
            · subst hzx; exact hc₃x_col ▸ hc₄x_ne
            · rw [hc₄_of_ne z hzx]
              by_cases hzu : z = u
              · subst hzu; exact hc₃u_ne_bw
              · rw [hc₃_of_ne z hzu]; exact hc₂_nbr z hwz hzx
          let c := c₄.recolorVertex w (b w) hw_free
          let seq₅ := [c₄, c]
          have hseq₅ := IsListRecoloringSeqFrom.of_recolorVertex hc₄L w (b w) hw_free (hb w)
          let seq := (((seq₁ ++ seq₂.tail) ++ seq₃.tail) ++ seq₄.tail) ++ seq₅.tail
          refine ⟨c, seq, (((hseq₁.append hseq₂).append hseq₃).append hseq₄).append hseq₅,
            by simp [c], isVertexUnfrozen_of_plusTwo c hv2, fun d hd z hzP hnot ↦ ?_, ?_⟩
          · have hzx : z ≠ x := fun h ↦ hnot (h ▸ hx_bad)
            have hzw : z ≠ w := fun h ↦ hzP (h ▸ P.end_mem_support)
            have hzu : z ≠ u := fun h ↦ hzP (hP₀_supp z (h ▸ hu_supp))
            have hzPu : z ∉ Pu.support := fun h ↦
              hzP (hP₀_supp z (Walk.support_takeUntil_subset_support P₀ hu_supp h))
            rcases List.mem_append.mp hd with hd1234 | hd5
            · rcases mem_append_tail_elim hd1234 with hd123 | hd4
              · rcases mem_append_tail_elim hd123 with hd12 | hd3
                · rcases mem_append_tail_elim hd12 with hd1 | hd2
                  · exact hsupp_seq₁ d hd1 z hzP hnot
                  · rw [hsupp₂ d hd2 z (Or.inl hzPu)]; exact hc₁_eq_of_notMem z hzP hnot
                · rw [hsupp₃ d hd3 z hzu,
                    hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hzPu)]
                  exact hc₁_eq_of_notMem z hzP hnot
              · rw [hsupp₄ d hd4 z hzx, hc₃_of_ne z hzu,
                  hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hzPu)]
                exact hc₁_eq_of_notMem z hzP hnot
            · have hdc : d = c := List.mem_singleton.mp hd5
              rw [hdc, c₄.recolorVertex_of_ne w (b w) hw_free hzw, hc₄_of_ne z hzx,
                hc₃_of_ne z hzu,
                hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hzPu)]
              exact hc₁_eq_of_notMem z hzP hnot
          · have hs12 := (hseq₁.append hseq₂).1.ne_nil
            have hs123 := ((hseq₁.append hseq₂).append hseq₃).1.ne_nil
            have hs1234 := (((hseq₁.append hseq₂).append hseq₃).append hseq₄).1.ne_nil
            rw [append_length_sub_one hs1234 hseq₅.1.ne_nil,
              append_length_sub_one hs123 hseq₄.1.ne_nil,
              append_length_sub_one hs12 hseq₃.1.ne_nil,
              append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil]
            simp only [List.length_cons, List.length_nil] at *
            omega
      · push Not at hex
        have hx_not_P : x ∉ P.support := by
          rw [← P.support_dropLast_concat hnotnil, List.mem_append, List.mem_singleton]
          exact fun h ↦ h.elim hx_supp (fun hxw ↦ hwx.ne' hxw)
        obtain ⟨c₂, seq₂, hseq₂, hc₂w, hsupp₂, hlen₂⟩ :=
          unfreeze_along_path hplus hc₁L P hP (isVertexUnfrozen_of_plusTwo c₁ hv2)
        have hc₂L : c₂.RespectsList L := hseq₂.2 c₂ (List.mem_of_getLast? hseq₂.1.2.2)
        have hc₂_on_x : c₂ x = b w := by
          rw [hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) x (Or.inl hx_not_P), hc₁x]
        have hc₂_on_xnbr : ∀ z : V, G.Adj x z → c₂ z = c₁ z := fun z hxz ↦ by
          refine hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z ?_
          by_cases hzw : z = w
          · exact Or.inr hzw
          · refine Or.inl fun hzP ↦ ?_
            rw [← P.support_dropLast_concat hnotnil, List.mem_append, List.mem_singleton] at hzP
            rcases hzP with hz₀ | rfl
            · exact hex z hz₀ hxz
            · exact hzw rfl
        have hxf₂ : ¬ IsVertexUnfrozen G L c₂ x := by
          intro ⟨col, hcolL, hcolne, hcolnbr⟩
          apply hxf
          refine ⟨col, hcolL, ?_, fun z hxz ↦ ?_⟩
          · rw [hc₁x, ← hc₂_on_x]; exact hcolne
          · rw [← hc₂_on_xnbr z hxz]; exact hcolnbr z hxz
        obtain ⟨c₃, seq₃, hseq₃, hc₃w_ne, hc₃_of_ne, hsupp₃, hlen₃⟩ :=
          recolor_step_from_unfrozen hc₂L w hc₂w
        have hc₃L : c₃.RespectsList L := hseq₃.2 c₃ (List.mem_of_getLast? hseq₃.1.2.2)
        have hxf₃ : IsVertexUnfrozen G L c₃ x :=
          isVertexUnfrozen_of_recolor_neighbor (hplus x) hwx hxf₂ hc₃w_ne hc₃_of_ne
        have hc₃x_col : c₃ x = b w := by
          rw [hc₃_of_ne x hwx.ne']; exact hc₂_on_x
        obtain ⟨c₄, seq₄, hseq₄, hc₄x_ne, hc₄_of_ne, hsupp₄, hlen₄⟩ :=
          recolor_step_from_unfrozen hc₃L x hxf₃
        have hc₄L : c₄.RespectsList L := hseq₄.2 c₄ (List.mem_of_getLast? hseq₄.1.2.2)
        have hc₄_nbr_ne : ∀ z : V, G.Adj w z → z ≠ P.penultimate → c₄ z ≠ b w := by
          intro z hwz hzpen
          by_cases hzx : z = x
          · subst hzx; exact hc₃x_col ▸ hc₄x_ne
          · have hz_not_P₀ : z ∉ P₀.support := fun h ↦
              no_adj_end_of_mem_dropLast_ne hP hnotnil h hzpen hwz
            have hz_not_P : z ∉ P.support := by
              rw [← P.support_dropLast_concat hnotnil, List.mem_append, List.mem_singleton]
              exact fun h ↦ h.elim hz_not_P₀ (fun hzw ↦ hwz.ne hzw.symm)
            rw [hc₄_of_ne z hzx, hc₃_of_ne z hwz.ne',
              hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hz_not_P)]
            exact hc₁_nbr_ne z hwz hzx
        by_cases hc₄_pen : c₄ P.penultimate = b w
        · by_cases hpen_unf : IsVertexUnfrozen G L c₄ P.penultimate
          · obtain ⟨c₅, seq₅, hseq₅, hc₅_ne, hc₅_of_ne, hsupp₅, hlen₅⟩ :=
              recolor_step_from_unfrozen hc₄L P.penultimate hpen_unf
            have hc₅L : c₅.RespectsList L := hseq₅.2 c₅ (List.mem_of_getLast? hseq₅.1.2.2)
            have hw_free : ∀ z : V, G.Adj w z → c₅ z ≠ b w := fun z hwz ↦ by
              by_cases hzpen : z = P.penultimate
              · subst hzpen; exact hc₄_pen ▸ hc₅_ne
              · rw [hc₅_of_ne z hzpen]; exact hc₄_nbr_ne z hwz hzpen
            let c := c₅.recolorVertex w (b w) hw_free
            let seq₆ := [c₅, c]
            have hseq₆ := IsListRecoloringSeqFrom.of_recolorVertex hc₅L w (b w) hw_free (hb w)
            let seq := ((((seq₁ ++ seq₂.tail) ++ seq₃.tail) ++ seq₄.tail) ++ seq₅.tail) ++
              seq₆.tail
            refine ⟨c, seq,
              ((((hseq₁.append hseq₂).append hseq₃).append hseq₄).append hseq₅).append hseq₆,
              by simp [c], isVertexUnfrozen_of_plusTwo c hv2, fun d hd z hzP hnot ↦ ?_, ?_⟩
            · have hzx : z ≠ x := fun h ↦ hnot (h ▸ hx_bad)
              have hzw : z ≠ w := fun h ↦ hzP (h ▸ P.end_mem_support)
              have hzpen : z ≠ P.penultimate := fun h ↦
                hzP (hP₀_supp z (h ▸ P₀.end_mem_support))
              rcases List.mem_append.mp hd with hd12345 | hd6
              · rcases mem_append_tail_elim hd12345 with hd1234 | hd5
                · rcases mem_append_tail_elim hd1234 with hd123 | hd4
                  · rcases mem_append_tail_elim hd123 with hd12 | hd3
                    · rcases mem_append_tail_elim hd12 with hd1 | hd2
                      · exact hsupp_seq₁ d hd1 z hzP hnot
                      · rw [hsupp₂ d hd2 z (Or.inl hzP)]; exact hc₁_eq_of_notMem z hzP hnot
                    · rw [hsupp₃ d hd3 z hzw,
                        hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hzP)]
                      exact hc₁_eq_of_notMem z hzP hnot
                  · rw [hsupp₄ d hd4 z hzx, hc₃_of_ne z hzw,
                      hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hzP)]
                    exact hc₁_eq_of_notMem z hzP hnot
                · rw [hsupp₅ d hd5 z hzpen, hc₄_of_ne z hzx, hc₃_of_ne z hzw,
                    hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hzP)]
                  exact hc₁_eq_of_notMem z hzP hnot
              · have hdc : d = c := List.mem_singleton.mp hd6
                rw [hdc, c₅.recolorVertex_of_ne w (b w) hw_free hzw, hc₅_of_ne z hzpen,
                  hc₄_of_ne z hzx, hc₃_of_ne z hzw,
                  hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hzP)]
                exact hc₁_eq_of_notMem z hzP hnot
            · have hs12 := (hseq₁.append hseq₂).1.ne_nil
              have hs123 := ((hseq₁.append hseq₂).append hseq₃).1.ne_nil
              have hs1234 := (((hseq₁.append hseq₂).append hseq₃).append hseq₄).1.ne_nil
              have hs12345 :=
                ((((hseq₁.append hseq₂).append hseq₃).append hseq₄).append hseq₅).1.ne_nil
              rw [append_length_sub_one hs12345 hseq₆.1.ne_nil,
                append_length_sub_one hs1234 hseq₅.1.ne_nil,
                append_length_sub_one hs123 hseq₄.1.ne_nil,
                append_length_sub_one hs12 hseq₃.1.ne_nil,
                append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil]
              simp only [List.length_cons, List.length_nil] at *
              omega
          · obtain ⟨c₅, seq₅, hseq₅, hc₅_unf, hsupp₅, hlen₅⟩ :=
              unfreeze_along_path hplus hc₄L P₀ hP₀_len (isVertexUnfrozen_of_plusTwo c₄ hv2)
            have hc₅L : c₅.RespectsList L := hseq₅.2 c₅ (List.mem_of_getLast? hseq₅.1.2.2)
            have hc₅_pen_col : c₅ P.penultimate = b w := by
              rw [hsupp₅ c₅ (List.mem_of_getLast? hseq₅.1.2.2) P.penultimate (Or.inr rfl), hc₄_pen]
            have hc₅_nbr_ne : ∀ z : V, G.Adj w z → z ≠ P.penultimate → c₅ z ≠ b w := by
              intro z hwz hzpen
              have hz_not_P₀ : z ∉ P₀.support := fun h ↦
                no_adj_end_of_mem_dropLast_ne hP hnotnil h hzpen hwz
              rw [hsupp₅ c₅ (List.mem_of_getLast? hseq₅.1.2.2) z (Or.inl hz_not_P₀)]
              exact hc₄_nbr_ne z hwz hzpen
            obtain ⟨c₆, seq₆, hseq₆, hc₆_ne, hc₆_of_ne, hsupp₆, hlen₆⟩ :=
              recolor_step_from_unfrozen hc₅L P.penultimate hc₅_unf
            have hc₆L : c₆.RespectsList L := hseq₆.2 c₆ (List.mem_of_getLast? hseq₆.1.2.2)
            have hw_free : ∀ z : V, G.Adj w z → c₆ z ≠ b w := fun z hwz ↦ by
              by_cases hzpen : z = P.penultimate
              · subst hzpen; exact hc₅_pen_col ▸ hc₆_ne
              · rw [hc₆_of_ne z hzpen]; exact hc₅_nbr_ne z hwz hzpen
            let c := c₆.recolorVertex w (b w) hw_free
            let seq₇ := [c₆, c]
            have hseq₇ := IsListRecoloringSeqFrom.of_recolorVertex hc₆L w (b w) hw_free (hb w)
            let seq := (((((seq₁ ++ seq₂.tail) ++ seq₃.tail) ++ seq₄.tail) ++ seq₅.tail) ++
              seq₆.tail) ++ seq₇.tail
            refine ⟨c, seq,
              (((((hseq₁.append hseq₂).append hseq₃).append hseq₄).append hseq₅).append
                hseq₆).append hseq₇,
              by simp [c], isVertexUnfrozen_of_plusTwo c hv2, fun d hd z hzP hnot ↦ ?_, ?_⟩
            · have hzx : z ≠ x := fun h ↦ hnot (h ▸ hx_bad)
              have hzw : z ≠ w := fun h ↦ hzP (h ▸ P.end_mem_support)
              have hzP₀ : z ∉ P₀.support := fun h ↦ hzP (hP₀_supp z h)
              rcases List.mem_append.mp hd with hd123456 | hd7
              · rcases mem_append_tail_elim hd123456 with hd12345 | hd6
                · rcases mem_append_tail_elim hd12345 with hd1234 | hd5
                  · rcases mem_append_tail_elim hd1234 with hd123 | hd4
                    · rcases mem_append_tail_elim hd123 with hd12 | hd3
                      · rcases mem_append_tail_elim hd12 with hd1 | hd2
                        · exact hsupp_seq₁ d hd1 z hzP hnot
                        · rw [hsupp₂ d hd2 z (Or.inl hzP)]; exact hc₁_eq_of_notMem z hzP hnot
                      · rw [hsupp₃ d hd3 z hzw,
                          hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hzP)]
                        exact hc₁_eq_of_notMem z hzP hnot
                    · rw [hsupp₄ d hd4 z hzx, hc₃_of_ne z hzw,
                        hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hzP)]
                      exact hc₁_eq_of_notMem z hzP hnot
                  · rw [hsupp₅ d hd5 z (Or.inl hzP₀), hc₄_of_ne z hzx, hc₃_of_ne z hzw,
                      hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hzP)]
                    exact hc₁_eq_of_notMem z hzP hnot
                · have hzpen : z ≠ P.penultimate := fun h ↦ hzP₀ (h ▸ P₀.end_mem_support)
                  rw [hsupp₆ d hd6 z hzpen,
                    hsupp₅ c₅ (List.mem_of_getLast? hseq₅.1.2.2) z (Or.inl hzP₀),
                    hc₄_of_ne z hzx, hc₃_of_ne z hzw,
                    hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hzP)]
                  exact hc₁_eq_of_notMem z hzP hnot
              · have hdc : d = c := List.mem_singleton.mp hd7
                have hzpen : z ≠ P.penultimate := fun h ↦ hzP₀ (h ▸ P₀.end_mem_support)
                rw [hdc, c₆.recolorVertex_of_ne w (b w) hw_free hzw, hc₆_of_ne z hzpen,
                  hsupp₅ c₅ (List.mem_of_getLast? hseq₅.1.2.2) z (Or.inl hzP₀),
                  hc₄_of_ne z hzx, hc₃_of_ne z hzw,
                  hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hzP)]
                exact hc₁_eq_of_notMem z hzP hnot
            · have hs12 := (hseq₁.append hseq₂).1.ne_nil
              have hs123 := ((hseq₁.append hseq₂).append hseq₃).1.ne_nil
              have hs1234 := (((hseq₁.append hseq₂).append hseq₃).append hseq₄).1.ne_nil
              have hs12345 :=
                ((((hseq₁.append hseq₂).append hseq₃).append hseq₄).append hseq₅).1.ne_nil
              have hs123456 :=
                (((((hseq₁.append hseq₂).append hseq₃).append hseq₄).append hseq₅).append
                  hseq₆).1.ne_nil
              rw [append_length_sub_one hs123456 hseq₇.1.ne_nil,
                append_length_sub_one hs12345 hseq₆.1.ne_nil,
                append_length_sub_one hs1234 hseq₅.1.ne_nil,
                append_length_sub_one hs123 hseq₄.1.ne_nil,
                append_length_sub_one hs12 hseq₃.1.ne_nil,
                append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil]
              simp only [List.length_cons, List.length_nil] at *
              omega
        · have hw_free : ∀ z : V, G.Adj w z → c₄ z ≠ b w := fun z hwz ↦ by
            by_cases hzpen : z = P.penultimate
            · subst hzpen; exact hc₄_pen
            · exact hc₄_nbr_ne z hwz hzpen
          let c := c₄.recolorVertex w (b w) hw_free
          let seq₅ := [c₄, c]
          have hseq₅ := IsListRecoloringSeqFrom.of_recolorVertex hc₄L w (b w) hw_free (hb w)
          let seq := (((seq₁ ++ seq₂.tail) ++ seq₃.tail) ++ seq₄.tail) ++ seq₅.tail
          refine ⟨c, seq, (((hseq₁.append hseq₂).append hseq₃).append hseq₄).append hseq₅,
            by simp [c], isVertexUnfrozen_of_plusTwo c hv2, fun d hd z hzP hnot ↦ ?_, ?_⟩
          · have hzx : z ≠ x := fun h ↦ hnot (h ▸ hx_bad)
            have hzw : z ≠ w := fun h ↦ hzP (h ▸ P.end_mem_support)
            rcases List.mem_append.mp hd with hd1234 | hd5
            · rcases mem_append_tail_elim hd1234 with hd123 | hd4
              · rcases mem_append_tail_elim hd123 with hd12 | hd3
                · rcases mem_append_tail_elim hd12 with hd1 | hd2
                  · exact hsupp_seq₁ d hd1 z hzP hnot
                  · rw [hsupp₂ d hd2 z (Or.inl hzP)]; exact hc₁_eq_of_notMem z hzP hnot
                · rw [hsupp₃ d hd3 z hzw,
                    hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hzP)]
                  exact hc₁_eq_of_notMem z hzP hnot
              · rw [hsupp₄ d hd4 z hzx, hc₃_of_ne z hzw,
                  hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hzP)]
                exact hc₁_eq_of_notMem z hzP hnot
            · have hdc : d = c := List.mem_singleton.mp hd5
              rw [hdc, c₄.recolorVertex_of_ne w (b w) hw_free hzw, hc₄_of_ne z hzx,
                hc₃_of_ne z hzw, hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl hzP)]
              exact hc₁_eq_of_notMem z hzP hnot
          · have hs12 := (hseq₁.append hseq₂).1.ne_nil
            have hs123 := ((hseq₁.append hseq₂).append hseq₃).1.ne_nil
            have hs1234 := (((hseq₁.append hseq₂).append hseq₃).append hseq₄).1.ne_nil
            rw [append_length_sub_one hs1234 hseq₅.1.ne_nil,
              append_length_sub_one hs123 hseq₄.1.ne_nil,
              append_length_sub_one hs12 hseq₃.1.ne_nil,
              append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil]
            simp only [List.length_cons, List.length_nil] at *
            omega

end FixLeaf

section KeyLemmaMain

variable {V α : Type*}

private noncomputable def edgesOn [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ S

private lemma edgesOn_empty [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgesOn G ∅ = ∅ := by
  classical
  refine Finset.filter_eq_empty_iff.mpr fun e _ he ↦ ?_
  rcases e with ⟨u, v⟩
  exact Finset.notMem_empty u (he u (Sym2.mem_mk_left u v))

private lemma edgesOn_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgesOn G Finset.univ = G.edgeFinset := by
  classical
  ext e
  simp [edgesOn]

private lemma card_edgesOn_eq_erase_add_degree [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {w : V} (hw : w ∈ S)
    [DecidableRel (G.induce (S : Set V)).Adj] :
    (edgesOn G S).card =
      (edgesOn G (S.erase w)).card + (G.induce (S : Set V)).degree ⟨w, hw⟩ := by
  classical
  let inc : Finset (Sym2 V) := ((G.neighborFinset w).filter (· ∈ S)).image fun u ↦ s(w, u)
  have hdisj : Disjoint (edgesOn G (S.erase w)) inc := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he2
    simp only [edgesOn, Finset.mem_filter] at he1
    exact (Finset.mem_erase.mp (he1.2 w (Sym2.mem_mk_left w u))).1 rfl
  have hunion : edgesOn G (S.erase w) ∪ inc = edgesOn G S := by
    ext e
    rcases e with ⟨u, v⟩
    simp only [edgesOn, inc, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      mem_edgeFinset, mem_neighborFinset, Sym2.mem_iff]
    constructor
    · rintro (⟨huv, hsub⟩ | ⟨z, ⟨hwz, hzS⟩, heq⟩)
      · exact ⟨huv, fun x hx ↦ Finset.erase_subset w S (hsub x hx)⟩
      · rcases Sym2.eq_iff.mp heq with ⟨hwu, hzv⟩ | ⟨hwv, hzu⟩
        · exact ⟨hwu ▸ hzv ▸ hwz,
            fun x hx ↦ hx.elim (fun h ↦ h ▸ hwu ▸ hw) (fun h ↦ h ▸ hzv ▸ hzS)⟩
        · exact ⟨(hwv ▸ hzu ▸ hwz).symm,
            fun x hx ↦ hx.elim (fun h ↦ h ▸ hzu ▸ hzS) (fun h ↦ h ▸ hwv ▸ hw)⟩
    · rintro ⟨huv, hsub⟩
      by_cases hwu : w = u
      · subst hwu
        exact Or.inr ⟨v, ⟨huv, hsub v (Or.inr rfl)⟩, rfl⟩
      · by_cases hwv : w = v
        · subst hwv
          exact Or.inr ⟨u, ⟨huv.symm, hsub u (Or.inl rfl)⟩, Sym2.eq_swap⟩
        · refine Or.inl ⟨huv, fun x hx ↦ Finset.mem_erase.mpr ⟨?_, hsub x hx⟩⟩
          rcases hx with rfl | rfl <;> exact Ne.symm ‹_›
  have hinc_card : inc.card = (G.induce (S : Set V)).degree ⟨w, hw⟩ := by
    rw [← (G.induce (S : Set V)).card_neighborFinset_eq_degree]
    have himg : inc.card = ((G.neighborFinset w).filter (· ∈ S)).card := by
      refine Finset.card_image_of_injOn fun x hx y hy heq ↦ ?_
      have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (Finset.mem_filter.mp hx).1
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, hxy⟩ | ⟨_, hxw_eq⟩
      · exact hxy
      · exact absurd hxw_eq.symm hwx.ne
    rw [himg]
    let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    rw [← Finset.card_map emb]
    congr 1
    ext z
    simp only [Finset.mem_map, mem_neighborFinset, Finset.mem_filter, emb,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hwz, hzS⟩
      exact ⟨⟨z, hzS⟩, hwz, rfl⟩
    · rintro ⟨⟨a, haS⟩, hwa, rfl⟩
      exact ⟨hwa, haS⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hinc_card]

private lemma keyLemma_ind [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    {v₀ : V} (hv₀ : IsPlusListAt G L 2 v₀) {b : G.Coloring α} (hb : b.RespectsList L) :
    ∀ (k : ℕ) (S : Finset V), S.card = k →
      (S.Nonempty → v₀ ∈ S) →
      (∀ u ∈ S, ∀ x : V, G.dist v₀ x < G.dist v₀ u → x ∈ S) →
      ∀ (a : G.Coloring α), a.RespectsList L → (∀ z ∉ S, a z = b z) →
      ∃ seq : List (G.Coloring α),
        IsListRecoloringSeqFrom L a b seq ∧
        seq.length - 1 ≤ (edgesOn G S).card + 2 * S.card + S.card * (S.card - 1) := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hcard _ _ a ha hagree
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    have hab : a = b := by
      ext z; exact hagree z (by simp)
    subst hab
    exact ⟨[a], IsListRecoloringSeqFrom.refl ha, by simp [edgesOn_empty]⟩
  | succ m ih =>
    intro S hcard hvS_ne hdown a ha hagree
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hvS : v₀ ∈ S := hvS_ne hS_ne
    obtain ⟨w, hwS, hwmax⟩ := Finset.exists_max_image S (G.dist v₀) hS_ne
    obtain ⟨P, hP⟩ := hconn.exists_walk_length_eq_dist v₀ w
    have hP_in_S : ∀ z ∈ P.support, z ∈ S := by
      intro z hz
      by_cases hzw : z = w
      · exact hzw ▸ hwS
      · let hsub := P.takeUntil z hz
        have hlt : hsub.length < P.length := Walk.length_takeUntil_lt_length hz hzw
        have hle_dist : G.dist v₀ z ≤ hsub.length := SimpleGraph.dist_le hsub
        exact hdown w hwS z (lt_of_le_of_lt hle_dist (hP ▸ hlt))
    let PS : (G.induce (S : Set V)).Walk ⟨v₀, hvS⟩ ⟨w, hwS⟩ := P.induce (S : Set V) hP_in_S
    have hPS_len : PS.length = (G.induce (S : Set V)).dist ⟨v₀, hvS⟩ ⟨w, hwS⟩ := by
      have h1 : (G.induce (S : Set V)).dist ⟨v₀, hvS⟩ ⟨w, hwS⟩ ≤ PS.length :=
        SimpleGraph.dist_le PS
      have h2 : G.dist v₀ w ≤ (G.induce (S : Set V)).dist ⟨v₀, hvS⟩ ⟨w, hwS⟩ :=
        (Embedding.induce (S : Set V)).toHom.dist_le PS.reachable
      have h3 : PS.length = P.length := by
        calc PS.length = (Walk.map (Embedding.induce (S : Set V)).toHom PS).length :=
            (Walk.length_map _ _).symm
          _ = P.length := congrArg Walk.length (Walk.map_induce P hP_in_S)
      omega
    have hPS_len_le : PS.length ≤ m := by
      have hpath : PS.IsPath := PS.isPath_of_length_eq_dist hPS_len
      have hsupp_len := hpath.support_nodup.length_le_card
      rw [Walk.length_support] at hsupp_len
      change PS.length + 1 ≤ Fintype.card (S : Set V) at hsupp_len
      simp only [Finset.coe_sort_coe, Fintype.card_coe] at hsupp_len
      omega
    have hplus_S : IsPlusList (G.induce (S : Set V)) (listRestrict G L a (S : Set V)) 1 :=
      fun u ↦ isPlusListAt_listRestrict a (S : Set V) (hplus u.1)
    have hv₀_S : IsPlusListAt (G.induce (S : Set V)) (listRestrict G L a (S : Set V)) 2
        ⟨v₀, hvS⟩ :=
      isPlusListAt_listRestrict a (S : Set V) hv₀
    have ha_S : (a.induce (S : Set V)).RespectsList (listRestrict G L a (S : Set V)) :=
      induce_respectsList_listRestrict ha (S : Set V)
    have hb_S : (b.induce (S : Set V)).RespectsList (listRestrict G L a (S : Set V)) := fun u ↦ by
      rw [mem_listRestrict_iff]
      refine ⟨hb u.1, fun z huz hzS ↦ ?_⟩
      rw [hagree z hzS]
      exact (b.valid huz).symm
    obtain ⟨cS, seqS, hseqS, hcSw, _, _, hlenS⟩ :=
      fixLeaf hplus_S hv₀_S ha_S hb_S PS hPS_len
    obtain ⟨hcS_L, seq₁, hseq₁, hlen₁, hout₁⟩ :=
      lift_listRecoloringSeq_of_induce ha hseqS
    let c := overrideColoring a (S : Set V) cS hcS_L
    have hcL : c.RespectsList L := overrideColoring_respectsList ha cS hcS_L
    let S' := S.erase w
    have hS'_card : S'.card = m := by rw [Finset.card_erase_of_mem hwS, hcard]; omega
    have hvS'_ne : S'.Nonempty → v₀ ∈ S' := fun ⟨u, hu⟩ ↦ by
      have huS := Finset.erase_subset w S hu
      have hu_ne : u ≠ w := (Finset.mem_erase.mp hu).1
      by_cases huv : v₀ = u
      · exact huv ▸ hu
      · have hdist_pos : 0 < G.dist v₀ u := hconn.pos_dist_of_ne huv
        have hw_pos : 0 < G.dist v₀ w := lt_of_lt_of_le hdist_pos (hwmax u huS)
        have hvw : v₀ ≠ w := fun h ↦ by simp [h] at hw_pos
        exact Finset.mem_erase.mpr ⟨hvw, hvS⟩
    have hdown' : ∀ u ∈ S', ∀ x : V, G.dist v₀ x < G.dist v₀ u → x ∈ S' := fun u hu x hlt ↦ by
      have huS := Finset.erase_subset w S hu
      have hxS := hdown u huS x hlt
      have hxw : x ≠ w := fun h ↦ by
        have hle := hwmax u huS
        rw [← h] at hle
        omega
      exact Finset.mem_erase.mpr ⟨hxw, hxS⟩
    have hc_agree : ∀ z ∉ S', c z = b z := fun z hz ↦ by
      by_cases hzw : z = w
      · subst hzw
        change overrideColoring a (S : Set V) cS hcS_L z = b z
        rw [overrideColoring_apply_mem a cS hcS_L hwS, hcSw]
        rfl
      · have hzS : z ∉ S := fun h ↦ hz (Finset.mem_erase.mpr ⟨hzw, h⟩)
        change overrideColoring a (S : Set V) cS hcS_L z = b z
        rw [overrideColoring_apply_notMem a cS hcS_L hzS]
        exact hagree z hzS
    obtain ⟨seq₂, hseq₂, hlen₂⟩ := ih S' hS'_card hvS'_ne hdown' c hcL hc_agree
    have hcard_edges := card_edgesOn_eq_erase_add_degree G hwS
    refine ⟨seq₁ ++ seq₂.tail, hseq₁.append hseq₂, ?_⟩
    rw [hS'_card] at hlen₂
    dsimp only [S'] at hlen₂
    rw [append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil, hlen₁, hcard_edges, hcard]
    simp only [Nat.add_sub_cancel]
    have hmul : 2 * m + m * (m - 1) = (m + 1) * m := by
      cases m with
      | zero => simp
      | succ k => simp [Nat.mul_add, Nat.add_mul]; ring
    omega

/-- Key Lemma (precise version, sequence form): if `G` is connected, `L` is a `+1`-list
assignment with a `+2`-list at some `v₀`, and `a, b` are proper `L`-colourings, then there is an
`L`-recolouring sequence from `a` to `b` of length at most `(3n^2 + 5n) / 2` where
`n = Fintype.card V`. -/
theorem keyLemma_exists_seq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    (hv₀ : ∃ v₀ : V, IsPlusListAt G L 2 v₀) {a b : G.Coloring α}
    (ha : a.RespectsList L) (hb : b.RespectsList L) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧
      seq.length - 1 ≤ (3 * Fintype.card V ^ 2 + 5 * Fintype.card V) / 2 := by
  classical
  obtain ⟨v₀, hv₀_plus⟩ := hv₀
  obtain ⟨seq, hseq, hlen⟩ := keyLemma_ind hconn hplus hv₀_plus hb (Fintype.card V)
    Finset.univ (Finset.card_univ) (fun _ ↦ Finset.mem_univ v₀)
    (fun _ _ x _ ↦ Finset.mem_univ x) a ha (fun z hz ↦ (hz (Finset.mem_univ z)).elim)
  rw [edgesOn_univ, Finset.card_univ] at hlen
  have hedges : G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) / 2 := by
    have h1 := G.card_edgeFinset_le_card_choose_two
    rw [Nat.choose_two_right] at h1
    exact h1
  set n := Fintype.card V
  have hmul : n * (n - 1) / 2 + 2 * n + n * (n - 1) ≤ (3 * n ^ 2 + 5 * n) / 2 := by
    have hle1 : n * (n - 1) ≤ n ^ 2 := by
      calc n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
        _ = n ^ 2 := (sq n).symm
    have hbound : n * (n - 1) + 4 * n + 2 * (n * (n - 1)) ≤ 3 * n ^ 2 + 5 * n := by omega
    omega
  exact ⟨seq, hseq, hlen.trans (by omega)⟩

/-- Key Lemma (connectedness): under the hypotheses of `keyLemma_exists_seq`,
`listRecoloringGraph G L` is connected. -/
theorem keyLemma_connected [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    (hv₀ : ∃ v₀ : V, IsPlusListAt G L 2 v₀) :
    (listRecoloringGraph G L).Connected := by
  have hex : Nonempty {c : G.Coloring α // c.RespectsList L} := by
    obtain ⟨v₀, hv₀_plus⟩ := hv₀
    have h0 : IsPlusList G L 0 := fun v ↦ by
      have h1 := hplus v; rw [isPlusListAt_iff] at h1 ⊢; omega
    have h1 : IsPlusListAt G L 1 v₀ := by
      rw [isPlusListAt_iff] at hv₀_plus ⊢; omega
    obtain ⟨c, hc⟩ := exists_respectsList_of_plusZero_of_exists_plusOne hconn h0 ⟨v₀, h1⟩
    exact ⟨⟨c, hc⟩⟩
  refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, nonempty := hex }
  obtain ⟨seq, hseq, _⟩ := keyLemma_exists_seq hconn hplus hv₀ ha hb
  obtain ⟨ha', hb', ⟨w⟩⟩ := hseq.equiv
  exact ⟨w⟩

/-- Key Lemma (precise version, diameter bound): under the hypotheses of `keyLemma_exists_seq`,
`listRecoloringGraph G L` has diameter at most `(3n^2 + 5n) / 2`. -/
theorem keyLemma_diam_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    (hv₀ : ∃ v₀ : V, IsPlusListAt G L 2 v₀) :
    (listRecoloringGraph G L).diam ≤ (3 * Fintype.card V ^ 2 + 5 * Fintype.card V) / 2 := by
  have hediam : (listRecoloringGraph G L).ediam ≤
      ((3 * Fintype.card V ^ 2 + 5 * Fintype.card V) / 2 : ℕ) := by
    refine ediam_le_of_edist_le fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_
    obtain ⟨seq, hseq, hlen⟩ := keyLemma_exists_seq hconn hplus hv₀ ha hb
    obtain ⟨_, _, w, hw⟩ := hseq.exists_walk
    exact (edist_le w).trans (Nat.cast_le.mpr (hw.trans hlen))
  exact ENat.toNat_le_of_le_natCast hediam

end KeyLemmaMain

section MoveUnfrozen

variable {V α : Type*}

/-- Quantitative form of Observation `move-unfrozen-obs`: any unfrozen `L`-colouring `a` can be
recoloured in at most `|V| - 1` steps to an `L`-colouring `a'` in which a prescribed vertex `v` is
unfrozen. -/
theorem exists_unfrozen_at_of_isColoringUnfrozen [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    {a : G.Coloring α} (ha : a.RespectsList L) (hunf : IsColoringUnfrozen G L a) (v : V) :
    ∃ (a' : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a a' seq ∧
      IsVertexUnfrozen G L a' v ∧
      seq.length - 1 ≤ Fintype.card V - 1 := by
  obtain ⟨z, hz⟩ := hunf
  obtain ⟨P, hP⟩ := hconn.exists_walk_length_eq_dist z v
  obtain ⟨c, seq, hseq, hcv, _, hlen⟩ := unfreeze_along_path hplus ha P hP hz
  have hpath := P.isPath_of_length_eq_dist hP
  have hsupp := hpath.support_nodup.length_le_card
  rw [Walk.length_support] at hsupp
  exact ⟨c, seq, hseq, hcv, hlen.trans (by rw [← hP]; omega)⟩

/-- Observation `move-unfrozen-obs`: to prove `ListRecoloringEquiv G L a b` for all unfrozen
proper `L`-colourings `a, b`, it suffices to prove it when a prescribed vertex `v` is unfrozen
under `a'` and a prescribed vertex `w` is unfrozen under `b'`. -/
theorem listRecoloringEquiv_of_fixed_unfrozen [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    (v w : V)
    (hstep : ∀ a' b' : G.Coloring α, a'.RespectsList L → b'.RespectsList L →
      IsVertexUnfrozen G L a' v → IsVertexUnfrozen G L b' w → ListRecoloringEquiv G L a' b')
    {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen G L a) (hub : IsColoringUnfrozen G L b) :
    ListRecoloringEquiv G L a b := by
  obtain ⟨a', seq₁, hseq₁, hva', _⟩ :=
    exists_unfrozen_at_of_isColoringUnfrozen hconn hplus ha hua v
  obtain ⟨b', seq₂, hseq₂, hwb', _⟩ :=
    exists_unfrozen_at_of_isColoringUnfrozen hconn hplus hb hub w
  have ha'L : a'.RespectsList L := hseq₁.2 a' (List.mem_of_getLast? hseq₁.1.2.2)
  have hb'L : b'.RespectsList L := hseq₂.2 b' (List.mem_of_getLast? hseq₂.1.2.2)
  exact hseq₁.equiv.trans ((hstep a' b' ha'L hb'L hva' hwb').trans hseq₂.equiv.symm)

end MoveUnfrozen

end Papers.arxiv_2505_08020
