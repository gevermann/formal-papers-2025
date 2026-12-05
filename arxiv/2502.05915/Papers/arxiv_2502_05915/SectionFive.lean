module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikuya Hamai, Hiroto Fujimaru, Shunsuke
   Inenaga, "Constant sensitivity on the CDAWGs", arXiv:2502.05915,
   https://arxiv.org/abs/2502.05915. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05915.Periodicity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Section 5: Upper Bound for Total Out-Degrees on $\mathsf{N}_2 \cup \mathsf{Q}$

This module formalizes Section 5 of Rikuya Hamai, Hiroto Fujimaru, and Shunsuke Inenaga,
*Constant sensitivity on the CDAWGs* (`arXiv:2502.05915`, `main.tex`), using the left-cut
boundary `E.leftCut` so that every associated prefix $P_{x_G}$ lies cleanly in `E.left`
(hence in `E.src`) across all three edit operations (including the empty string
$\varepsilon \in \mathsf{Q}_1$).

## Main definitions

* `leftCutOccL`, `leftCutOccR`, `leftCutPrefixL`, `leftCutPrefixR`: extremal left-cut crossing
  occurrences and their prefixes up to `E.leftCut`.
* `assocL`, `assocR`, `mapH`, `mapI`: the association rules and partial maps
  $H(x) = \mathsf{rexp}_T(P_{x_L})$ and $I(x) = \mathsf{rexp}_T(P_{x_R})$
  (Definition~\ref{def:H_x_I_x}).

## Main results

* `lemma_exist2`: every $x \in \mathsf{N}_2 \cup \mathsf{Q}_1$ occurs in $T$ (`lem:exist2`).
* `lemma_sp124`, `lemma_sp35`: distinctness obstructions for $P_{x_L}$ and $P_{x_R}$
  (`lem:sp124`, `lem:sp35`).
* `lemma_H_mem`, `lemma_I_mem`: defined values of $H(x)$ and $I(x)$ lie in $\mathsf{M}(T)$
  (`lem:H_x_I_x`).
* `lemma_HI_pairwise_ne`: all defined values among $H(x), I(x), H(y), I(y)$ for
  $x, y \in \mathsf{N}_2 \cup \mathsf{Q}_1$ are pairwise distinct (`lem:H_xH_y`).
* `lemma_dt2`: $\sum_{x \in \mathsf{N}_2 \cup \mathsf{Q}} \mathsf{d}_{T'}(x)
  \le 3\mathsf{e}(T) + 2$ (`lem:dt2`).
-/

public section

namespace Papers.arxiv_2502_05915

variable {α : Type*} [DecidableEq α]

/-! ### Lemma 7 (`lem:exist2`) and left-cut crossing prefixes -/

theorem isLeftMaximal_src_of_mem_n2UnionQ1 {E : SingleEdit α} {x : List α}
    (hx : x ∈ newN2 E ∪ existingQ1 E) : IsLeftMaximal E.src x := by
  rcases Finset.mem_union.mp hx with h2 | hq1
  · exact (mem_newN2.mp h2).2
  · exact (mem_existingMaxRepeats.mp (mem_existingQ1.mp hq1).1).2.1.isLeftMaximal

/-- **Lemma 7 (`lem:exist2`)**: Every $x \in \mathsf{N}_2 \cup \mathsf{Q}_1$ occurs as a
substring of $T$. -/
theorem lemma_exist2 {E : SingleEdit α} {x : List α} (hx : x ∈ newN2 E ∪ existingQ1 E) :
    x <:+: E.src :=
  (isLeftMaximal_src_of_mem_n2UnionQ1 hx).isInfix

theorem isMaximalSubstring_tgt_of_mem_n2UnionQ1 {E : SingleEdit α} {x : List α}
    (hx : x ∈ newN2 E ∪ existingQ1 E) : IsMaximalSubstring E.tgt x := by
  rcases Finset.mem_union.mp hx with h2 | hq1
  · exact (mem_newMaxRepeats.mp (mem_newN2.mp h2).1).1
  · exact (mem_existingMaxRepeats.mp (mem_existingQ1.mp hq1).1).1

theorem leftCutOccs_nonempty_of_mem_n2UnionQ1 {E : SingleEdit α} {x : List α}
    (hx : x ∈ newN2 E ∪ existingQ1 E) : (leftCutOccs E x).Nonempty := by
  rcases Finset.mem_union.mp hx with h2 | hq1
  · exact leftCutOccs_nonempty_of_isRightMaximal_diff
      (mem_newMaxRepeats.mp (mem_newN2.mp h2).1).1.isRightMaximal
      (not_isRightMaximal_of_mem_newN2 h2)
  · exact leftCutOccs_nonempty_of_outDeg_lt (mem_existingQ1.mp hq1).2

/-- Leftmost left-cut crossing occurrence of `x` in `E.tgt` (or `0` if none exists). -/
def leftCutOccL (E : SingleEdit α) (x : List α) : ℕ :=
  if h : (leftCutOccs E x).Nonempty then (leftCutOccs E x).min' h else 0

/-- Rightmost left-cut crossing occurrence of `x` in `E.tgt` (or `0` if none exists). -/
def leftCutOccR (E : SingleEdit α) (x : List α) : ℕ :=
  if h : (leftCutOccs E x).Nonempty then (leftCutOccs E x).max' h else 0

/-- Prefix $P_{x_L}$ of the leftmost left-cut crossing occurrence of `x` up to `E.leftCut`. -/
def leftCutPrefixL (E : SingleEdit α) (x : List α) : List α :=
  E.tgt.extract (leftCutOccL E x) E.leftCut

/-- Prefix $P_{x_R}$ of the rightmost left-cut crossing occurrence of `x` up to `E.leftCut`. -/
def leftCutPrefixR (E : SingleEdit α) (x : List α) : List α :=
  E.tgt.extract (leftCutOccR E x) E.leftCut

theorem leftCutOccL_mem {E : SingleEdit α} {x : List α} (h : (leftCutOccs E x).Nonempty) :
    leftCutOccL E x ∈ leftCutOccs E x := by
  simp only [leftCutOccL, h, ↓reduceDIte]
  exact Finset.min'_mem _ h

theorem leftCutOccR_mem {E : SingleEdit α} {x : List α} (h : (leftCutOccs E x).Nonempty) :
    leftCutOccR E x ∈ leftCutOccs E x := by
  simp only [leftCutOccR, h, ↓reduceDIte]
  exact Finset.max'_mem _ h

theorem leftCutOccL_eq_min' {E : SingleEdit α} {x : List α} (h : (leftCutOccs E x).Nonempty) :
    leftCutOccL E x = (leftCutOccs E x).min' h := by
  simp [leftCutOccL, h]

theorem leftCutOccR_eq_max' {E : SingleEdit α} {x : List α} (h : (leftCutOccs E x).Nonempty) :
    leftCutOccR E x = (leftCutOccs E x).max' h := by
  simp [leftCutOccR, h]

private theorem leftCutPrefix_props {E : SingleEdit α} {x : List α} {l : ℕ}
    (hl : l ∈ leftCutOccs E x) :
    let P := E.tgt.extract l E.leftCut
    P <+: x ∧ P <:+ E.left ∧ P <:+: E.src ∧ P.length = E.leftCut - l := by
  obtain ⟨hocc, hle_l, hge_l⟩ := mem_leftCutOccs.mp hl
  have hle_t := occPositions_le hocc
  have heq := occPositions_eq_extract hocc
  have hsplit : E.tgt.extract l E.leftCut ++ E.tgt.extract E.leftCut (l + x.length) = x := by
    rw [List.extract_append_extract E.tgt hle_l hge_l, heq]
  have hsuf : E.tgt.extract l E.leftCut <:+ E.left := by
    rw [E.extract_le_leftCut_eq_left le_rfl, List.extract_eq_take_drop,
      show E.leftCut - l = (E.left.drop l).length by
        rw [E.leftCut_eq, List.length_drop],
      List.take_length]
    exact List.drop_suffix l E.left
  have hlen : (E.tgt.extract l E.leftCut).length = E.leftCut - l := by
    have hlt_l := E.leftCut_le_tgt_length
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]
    omega
  exact ⟨⟨_, hsplit⟩, hsuf, hsuf.isInfix.trans E.left_isPrefix_src.isInfix, hlen⟩

private theorem start_eq_of_leftCutPrefix_eq {E : SingleEdit α} {x y : List α} {lx ly : ℕ}
    (hlx : lx ∈ leftCutOccs E x) (hly : ly ∈ leftCutOccs E y)
    (heq : E.tgt.extract lx E.leftCut = E.tgt.extract ly E.leftCut) :
    lx = ly := by
  have hx := (leftCutPrefix_props hlx).2.2.2
  have hy := (leftCutPrefix_props hly).2.2.2
  have hle_x := (mem_leftCutOccs.mp hlx).2.1
  have hle_y := (mem_leftCutOccs.mp hly).2.1
  have hlen_eq := congrArg List.length heq
  omega

private theorem concat_isPrefix_of_start_eq_lt {T' x y : List α} {lx ly : ℕ}
    (hlx : lx ∈ occPositions T' x) (hly : ly ∈ occPositions T' y)
    (hstart : lx = ly) (hlt : x.length < y.length) :
    lx + x.length < T'.length ∧
      x ++ [T'[lx + x.length]'(by have := occPositions_le hly; omega)] <+: y := by
  have hle_y := occPositions_le hly
  have hlt_t : lx + x.length < T'.length := by omega
  refine ⟨hlt_t, ?_⟩
  have hsplit : T'.extract lx (lx + x.length + 1) ++
      T'.extract (lx + x.length + 1) (ly + y.length) = y := by
    rw [List.extract_append_extract T' (a := lx) (b := lx + x.length + 1)
      (c := ly + y.length) (by omega) (by omega), hstart, occPositions_eq_extract hly]
  have hcat : T'.extract lx (lx + x.length + 1) = x ++ [T'[lx + x.length]'hlt_t] := by
    rw [← List.extract_append_extract T' (a := lx) (b := lx + x.length)
      (c := lx + x.length + 1) (by omega) (by omega), occPositions_eq_extract hlx,
      List.extract_eq_singleton (List.getElem?_eq_getElem hlt_t)]
  rw [hcat] at hsplit
  exact ⟨_, hsplit⟩

/-! ### Lemmas 8 and 9 (`lem:sp124`, `lem:sp35`) -/

/-- **Lemma 8 (`lem:sp124`)**: For $x \in \mathsf{N}_2 \cup \mathsf{Q}_1$ of left-cut Type (i),
(ii), or (iv), no longer $y \in \mathsf{N}_2 \cup \mathsf{Q}_1$ shares its left-cut prefix with
either $P_{x_L}$ or $P_{x_R}$. -/
theorem lemma_sp124 {E : SingleEdit α} {x : List α} (hx : x ∈ newN2 E ∪ existingQ1 E)
    (htype : classifyCrossingType E.tgt x (leftCutOccs E x) = .type1 ∨
      classifyCrossingType E.tgt x (leftCutOccs E x) = .type2 ∨
      classifyCrossingType E.tgt x (leftCutOccs E x) = .type4) :
    ¬ ∃ y ∈ newN2 E ∪ existingQ1 E, x.length < y.length ∧
      ((leftCutPrefixL E x = leftCutPrefixL E y ∨ leftCutPrefixL E x = leftCutPrefixR E y) ∨
       (leftCutPrefixR E x = leftCutPrefixL E y ∨ leftCutPrefixR E x = leftCutPrefixR E y)) := by
  rintro ⟨y, hy, hlen_lt, hpref_eq⟩
  have hx_ne := leftCutOccs_nonempty_of_mem_n2UnionQ1 hx
  have hy_ne := leftCutOccs_nonempty_of_mem_n2UnionQ1 hy
  obtain ⟨lx, hlx_mem, ly, hly_mem, hpref⟩ :
      ∃ lx ∈ leftCutOccs E x, ∃ ly ∈ leftCutOccs E y,
        E.tgt.extract lx E.leftCut = E.tgt.extract ly E.leftCut := by
    rcases hpref_eq with (h | h) | (h | h)
    · exact ⟨leftCutOccL E x, leftCutOccL_mem hx_ne, leftCutOccL E y, leftCutOccL_mem hy_ne, h⟩
    · exact ⟨leftCutOccL E x, leftCutOccL_mem hx_ne, leftCutOccR E y, leftCutOccR_mem hy_ne, h⟩
    · exact ⟨leftCutOccR E x, leftCutOccR_mem hx_ne, leftCutOccL E y, leftCutOccL_mem hy_ne, h⟩
    · exact ⟨leftCutOccR E x, leftCutOccR_mem hx_ne, leftCutOccR E y, leftCutOccR_mem hy_ne, h⟩
  have hstart := start_eq_of_leftCutPrefix_eq hlx_mem hly_mem hpref
  have ⟨hlx_lt, hxb_pref⟩ := concat_isPrefix_of_start_eq_lt
    (mem_leftCutOccs.mp hlx_mem).1 (mem_leftCutOccs.mp hly_mem).1 hstart hlen_lt
  set b := E.tgt[lx + x.length]'hlx_lt
  have hxb_src : x ++ [b] <:+: E.src := hxb_pref.isInfix.trans (lemma_exist2 hy)
  -- Every left-cut crossing occurrence of x ends before E.tgt.length and is followed by b
  have hall_b : ∀ l ∈ leftCutOccs E x,
      l + x.length < E.tgt.length ∧ E.tgt[l + x.length]? = some b := by
    rcases classifyCrossingType_type124_iff.mp htype with h1 | hnot_rm
    · have hcard1 : (leftCutOccs E x).card = 1 := by
        have := Finset.card_pos.mpr hx_ne; omega
      obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard1
      intro l hl
      have hl_eq : l = lx := by
        have h1' : l = m := Finset.mem_singleton.mp (hm ▸ hl)
        have h2' : lx = m := Finset.mem_singleton.mp (hm ▸ hlx_mem)
        exact h1'.trans h2'.symm
      subst hl_eq
      exact ⟨hlx_lt, List.getElem?_eq_getElem hlx_lt⟩
    · have ⟨_, hall⟩ := all_right_ext_eq_of_not_isRightMaxOn hx_ne
        (fun l hl ↦ (mem_leftCutOccs.mp hl).1) hnot_rm
      have ⟨_, h_lx⟩ := hall lx hlx_mem
      rw [List.getElem?_eq_getElem hlx_lt] at h_lx
      intro l hl
      obtain ⟨hlt_l, heq_l⟩ := hall l hl
      exact ⟨hlt_l, heq_l.trans h_lx.symm⟩
  rcases Finset.mem_union.mp hx with h2 | hq1
  · -- x ∈ N2: derive x ∈ RightM(T) for contradiction
    have hM_tgt := (mem_newMaxRepeats.mp (mem_newN2.mp h2).1).1
    apply not_isRightMaximal_of_mem_newN2 h2
    refine ⟨lemma_exist2 hx, ?_⟩
    rcases hM_tgt.2.2 with hsuf | hcard
    · left
      obtain ⟨hlen, hl⟩ := suffix_mem_occPositions_iff.mpr hsuf
      have hnlc : E.tgt.length - x.length ∉ leftCutOccs E x := fun hlc ↦ by
        have := (hall_b _ hlc).1; omega
      exact (rightExt_src_of_not_leftCut hl hnlc).2.1 (by omega)
    · right
      obtain ⟨d, hd_mem, hdb⟩ :=
        Finset.exists_mem_ne (by omega : 1 < (rightExtFinset E.tgt x).card) b
      obtain ⟨ld, hld⟩ := isInfix_iff_occPositions_nonempty.mp (mem_rightExtFinset.mp hd_mem)
      obtain ⟨hwd, hgd⟩ := occPositions_concat.mp hld
      have hnlc : ld ∉ leftCutOccs E x := fun hlc ↦ by
        have heq := (hall_b ld hlc).2
        rw [hgd] at heq
        exact hdb (Option.some.inj heq)
      have hxd_src : x ++ [d] <:+: E.src :=
        (rightExt_src_of_not_leftCut hwd hnlc).2.2 d hgd
      exact Finset.one_lt_card.mpr ⟨b, mem_rightExtFinset.mpr hxb_src,
        d, mem_rightExtFinset.mpr hxd_src, hdb.symm⟩
  · -- x ∈ Q1: show rightExtFinset E.tgt x ⊆ rightExtFinset E.src x for contradiction
    have hlt_deg := (mem_existingQ1.mp hq1).2
    have hsub : rightExtFinset E.tgt x ⊆ rightExtFinset E.src x := by
      intro c hc
      by_cases hcs : c ∈ rightExtFinset E.src x
      · exact hcs
      · have hlc := rightExt_sdiff_subset_leftCut E x (Finset.mem_sdiff.mpr ⟨hc, hcs⟩)
        obtain ⟨l, hl, hget⟩ := mem_rightExtsOf.mp hlc
        have hcb : c = b := Option.some.inj (hget.symm.trans (hall_b l hl).2)
        subst hcb
        exact mem_rightExtFinset.mpr hxb_src
    have hle : outDeg E.tgt x ≤ outDeg E.src x := by
      rw [outDeg_eq_card, outDeg_eq_card]
      exact Finset.card_le_card hsub
    omega

/-- **Lemma 9 (`lem:sp35`)**: For $x \in \mathsf{N}_2 \cup \mathsf{Q}_1$ of left-cut Type (iii)
or (v), there do not exist longer $y, z \in \mathsf{N}_2 \cup \mathsf{Q}_1$ matching $P_{x_L}$
and $P_{x_R}$ simultaneously. -/
theorem lemma_sp35 {E : SingleEdit α} {x : List α} (hx : x ∈ newN2 E ∪ existingQ1 E)
    (htype : classifyCrossingType E.tgt x (leftCutOccs E x) = .type3 ∨
      classifyCrossingType E.tgt x (leftCutOccs E x) = .type5) :
    ¬ ((∃ y ∈ newN2 E ∪ existingQ1 E, x.length < y.length ∧
          (leftCutPrefixL E x = leftCutPrefixL E y ∨
            leftCutPrefixL E x = leftCutPrefixR E y)) ∧
       (∃ z ∈ newN2 E ∪ existingQ1 E, x.length < z.length ∧
          (leftCutPrefixR E x = leftCutPrefixL E z ∨
            leftCutPrefixR E x = leftCutPrefixR E z))) := by
  rintro ⟨⟨y, hy, hlen_y, hpref_y⟩, ⟨z, hz, hlen_z, hpref_z⟩⟩
  have hx_ne := leftCutOccs_nonempty_of_mem_n2UnionQ1 hx
  have hy_ne := leftCutOccs_nonempty_of_mem_n2UnionQ1 hy
  have hz_ne := leftCutOccs_nonempty_of_mem_n2UnionQ1 hz
  have hxL_mem := leftCutOccL_mem hx_ne
  have hxR_mem := leftCutOccR_mem hx_ne
  obtain ⟨ly, hly_mem, hpy⟩ : ∃ ly ∈ leftCutOccs E y,
      E.tgt.extract (leftCutOccL E x) E.leftCut = E.tgt.extract ly E.leftCut := by
    rcases hpref_y with h | h
    · exact ⟨leftCutOccL E y, leftCutOccL_mem hy_ne, h⟩
    · exact ⟨leftCutOccR E y, leftCutOccR_mem hy_ne, h⟩
  obtain ⟨lz, hlz_mem, hpz⟩ : ∃ lz ∈ leftCutOccs E z,
      E.tgt.extract (leftCutOccR E x) E.leftCut = E.tgt.extract lz E.leftCut := by
    rcases hpref_z with h | h
    · exact ⟨leftCutOccL E z, leftCutOccL_mem hz_ne, h⟩
    · exact ⟨leftCutOccR E z, leftCutOccR_mem hz_ne, h⟩
  have hstart_y := start_eq_of_leftCutPrefix_eq hxL_mem hly_mem hpy
  have hstart_z := start_eq_of_leftCutPrefix_eq hxR_mem hlz_mem hpz
  have ⟨hxL_lt, hxb_pref⟩ := concat_isPrefix_of_start_eq_lt
    (mem_leftCutOccs.mp hxL_mem).1 (mem_leftCutOccs.mp hly_mem).1 hstart_y hlen_y
  have ⟨hxR_lt, hxd_pref⟩ := concat_isPrefix_of_start_eq_lt
    (mem_leftCutOccs.mp hxR_mem).1 (mem_leftCutOccs.mp hlz_mem).1 hstart_z hlen_z
  set b := E.tgt[leftCutOccL E x + x.length]'hxL_lt
  set d := E.tgt[leftCutOccR E x + x.length]'hxR_lt
  have hxb_src : x ++ [b] <:+: E.src := hxb_pref.isInfix.trans (lemma_exist2 hy)
  have hxd_src : x ++ [d] <:+: E.src := hxd_pref.isInfix.trans (lemma_exist2 hz)
  rcases Finset.mem_union.mp hx with h2 | hq1
  · -- x ∈ N2: since isRightMaxOn holds and xR + |x| < |T'|, b ≠ d gives x ∈ RightM(T)
    have hrm := (classifyCrossingType_type35_iff.mp htype).2
    have hne_opt := right_ext_ne_of_isRightMaxOn_lt hx_ne
      (fun l hl ↦ (mem_leftCutOccs.mp hl).1)
      (fun l₁ h1 l₂ h2 ↦ leftCutOccs_diam E x h1 h2)
      hrm (by rwa [← leftCutOccR_eq_max' hx_ne])
    rw [← leftCutOccL_eq_min' hx_ne, ← leftCutOccR_eq_max' hx_ne,
      List.getElem?_eq_getElem hxL_lt, List.getElem?_eq_getElem hxR_lt] at hne_opt
    have hbd : b ≠ d := fun heq ↦ hne_opt (congrArg some heq)
    apply not_isRightMaximal_of_mem_newN2 h2
    exact ⟨lemma_exist2 hx, Or.inr (Finset.one_lt_card.mpr
      ⟨b, mem_rightExtFinset.mpr hxb_src, d, mem_rightExtFinset.mpr hxd_src, hbd⟩)⟩
  · -- x ∈ Q1: all left-cut right-extensions are b or d, both already in E.src!
    have hlt_deg := (mem_existingQ1.mp hq1).2
    have hsub : rightExtFinset E.tgt x ⊆ rightExtFinset E.src x := by
      intro c hc
      by_cases hcs : c ∈ rightExtFinset E.src x
      · exact hcs
      · have hlc := rightExt_sdiff_subset_leftCut E x (Finset.mem_sdiff.mpr ⟨hc, hcs⟩)
        have hpair := rightExtsOf_subset_endpoints hx_ne
          (fun l hl ↦ (mem_leftCutOccs.mp hl).1)
          (fun l₁ h1 l₂ h2 ↦ leftCutOccs_diam E x h1 h2) c hlc
        rw [← leftCutOccL_eq_min' hx_ne, ← leftCutOccR_eq_max' hx_ne,
          List.getElem?_eq_getElem hxL_lt, List.getElem?_eq_getElem hxR_lt] at hpair
        rcases hpair with hcb | hcd
        · rw [← Option.some.inj hcb]; exact mem_rightExtFinset.mpr hxb_src
        · rw [← Option.some.inj hcd]; exact mem_rightExtFinset.mpr hxd_src
    have hle : outDeg E.tgt x ≤ outDeg E.src x := by
      rw [outDeg_eq_card, outDeg_eq_card]
      exact Finset.card_le_card hsub
    omega

/-! ### Definition 6 (`def:H_x_I_x`) and Lemmas 10–12 (`lem:H_x_I_x`, `lem:H_xH_y`, `lem:dt2`) -/

/-- Whether a longer string in $\mathsf{N}_2 \cup \mathsf{Q}_1$ matches $P_{x_L}$. -/
def hasLongerMatchingPrefixL (E : SingleEdit α) (x : List α) : Bool :=
  decide (∃ y ∈ newN2 E ∪ existingQ1 E, x.length < y.length ∧
    (leftCutPrefixL E x = leftCutPrefixL E y ∨ leftCutPrefixL E x = leftCutPrefixR E y))

/-- Whether a longer string in $\mathsf{N}_2 \cup \mathsf{Q}_1$ matches $P_{x_R}$. -/
def hasLongerMatchingPrefixR (E : SingleEdit α) (x : List α) : Bool :=
  decide (∃ y ∈ newN2 E ∪ existingQ1 E, x.length < y.length ∧
    (leftCutPrefixR E x = leftCutPrefixL E y ∨ leftCutPrefixR E x = leftCutPrefixR E y))

/-- Whether $x \in \mathsf{N}_2 \cup \mathsf{Q}_1$ is associated with $P_{x_L}$ (so $H(x)$ is
defined). -/
def assocL (E : SingleEdit α) (x : List α) : Bool :=
  match classifyCrossingType E.tgt x (leftCutOccs E x) with
  | .type3 | .type5 =>
    if hasLongerMatchingPrefixR E x then true else !hasLongerMatchingPrefixL E x
  | _ => true

/-- Whether $x \in \mathsf{N}_2 \cup \mathsf{Q}_1$ is associated with $P_{x_R}$ (so $I(x)$ is
defined). Undefined when there is only one crossing occurrence (Type (i)). -/
def assocR (E : SingleEdit α) (x : List α) : Bool :=
  match classifyCrossingType E.tgt x (leftCutOccs E x) with
  | .type1 => false
  | .type3 | .type5 => !hasLongerMatchingPrefixR E x
  | _ => true

/-- **Definition 6 (`def:H_x_I_x`)**: $H(x) = \mathsf{rexp}_T(P_{x_L})$ when $x$ is associated
with $P_{x_L}$, and `none` otherwise. -/
noncomputable def mapH (E : SingleEdit α) (x : List α) : Option (List α) :=
  if assocL E x then some (rexp E.src (leftCutPrefixL E x)) else none

/-- **Definition 6 (`def:H_x_I_x`)**: $I(x) = \mathsf{rexp}_T(P_{x_R})$ when $x$ is associated
with $P_{x_R}$, and `none` otherwise. -/
noncomputable def mapI (E : SingleEdit α) (x : List α) : Option (List α) :=
  if assocR E x then some (rexp E.src (leftCutPrefixR E x)) else none

/-- **Lemma 10 (`lem:H_x_I_x`, part H)**: For any $x \in \mathsf{N}_2 \cup \mathsf{Q}_1$,
if $H(x)$ is defined then $H(x) \in \mathsf{M}(T)$. -/
theorem lemma_H_mem {E : SingleEdit α} {x u : List α} (hx : x ∈ newN2 E ∪ existingQ1 E)
    (hH : mapH E x = some u) : u ∈ maxSubstrFinset E.src := by
  unfold mapH at hH
  split_ifs at hH with ha
  · injection hH with hu
    subst hu
    rw [mem_maxSubstrFinset]
    have hP_pref :=
      (leftCutPrefix_props (leftCutOccL_mem (leftCutOccs_nonempty_of_mem_n2UnionQ1 hx))).1
    exact isMaximalSubstring_rexp
      (isLeftMaximal_of_prefix_of_isLeftMaximal hP_pref (isLeftMaximal_src_of_mem_n2UnionQ1 hx))

/-- **Lemma 10 (`lem:H_x_I_x`, part I)**: For any $x \in \mathsf{N}_2 \cup \mathsf{Q}_1$,
if $I(x)$ is defined then $I(x) \in \mathsf{M}(T)$. -/
theorem lemma_I_mem {E : SingleEdit α} {x v : List α} (hx : x ∈ newN2 E ∪ existingQ1 E)
    (hI : mapI E x = some v) : v ∈ maxSubstrFinset E.src := by
  unfold mapI at hI
  split_ifs at hI with ha
  · injection hI with hv
    subst hv
    rw [mem_maxSubstrFinset]
    have hP_pref :=
      (leftCutPrefix_props (leftCutOccR_mem (leftCutOccs_nonempty_of_mem_n2UnionQ1 hx))).1
    exact isMaximalSubstring_rexp
      (isLeftMaximal_of_prefix_of_isLeftMaximal hP_pref (isLeftMaximal_src_of_mem_n2UnionQ1 hx))

/-- Tagged prefix map for unified distinctness proof (`false` = $H$, `true` = $I$). -/
private def taggedPrefix (E : SingleEdit α) (p : List α × Bool) : List α :=
  if p.2 then leftCutPrefixR E p.1 else leftCutPrefixL E p.1

private def taggedAssoc (E : SingleEdit α) (p : List α × Bool) : Bool :=
  if p.2 then assocR E p.1 else assocL E p.1

private theorem taggedPrefix_occ_mem {E : SingleEdit α} {p : List α × Bool}
    (hp : p.1 ∈ newN2 E ∪ existingQ1 E) :
    (if p.2 then leftCutOccR E p.1 else leftCutOccL E p.1) ∈ leftCutOccs E p.1 := by
  have hne := leftCutOccs_nonempty_of_mem_n2UnionQ1 hp
  cases p.2 <;> simp [leftCutOccL_mem hne, leftCutOccR_mem hne]

private theorem taggedPrefix_inj {E : SingleEdit α} {p q : List α × Bool}
    (hp : p.1 ∈ newN2 E ∪ existingQ1 E) (hq : q.1 ∈ newN2 E ∪ existingQ1 E)
    (hpa : taggedAssoc E p = true) (hqa : taggedAssoc E q = true) (hne : p ≠ q) :
    taggedPrefix E p ≠ taggedPrefix E q := by
  intro heq
  rcases p with ⟨x, bx⟩
  rcases q with ⟨y, by_⟩
  have hne_x := leftCutOccs_nonempty_of_mem_n2UnionQ1 hp
  have hne_y := leftCutOccs_nonempty_of_mem_n2UnionQ1 hq
  -- First handle x = y (so bx ≠ by_, hence one is L and one is R, and card ≥ 2!)
  by_cases hxy : x = y
  · subst hxy
    have hbne : bx ≠ by_ := fun h ↦ hne (by simp [h])
    have hassocR : assocR E x = true := by
      cases bx <;> cases by_
      · exact absurd rfl hbne
      · simpa [taggedAssoc] using hqa
      · simpa [taggedAssoc] using hpa
      · exact absurd rfl hbne
    have hnot1 : classifyCrossingType E.tgt x (leftCutOccs E x) ≠ .type1 := by
      intro h1; simp [assocR, h1] at hassocR
    have hcard2 : 2 ≤ (leftCutOccs E x).card := by
      have := classifyCrossingType_eq_type1_iff (T' := E.tgt) (x := x) (S := leftCutOccs E x)
      by_contra hlt; exact hnot1 (this.mpr (by omega))
    have hLR_eq : leftCutPrefixL E x = leftCutPrefixR E x := by
      cases bx <;> cases by_
      · exact absurd rfl hbne
      · simpa [taggedPrefix] using heq
      · simpa [taggedPrefix] using heq.symm
      · exact absurd rfl hbne
    have hstart :=
      start_eq_of_leftCutPrefix_eq (leftCutOccL_mem hne_x) (leftCutOccR_mem hne_x) hLR_eq
    have hmin_eq_max : (leftCutOccs E x).min' hne_x = (leftCutOccs E x).max' hne_x := by
      rwa [← leftCutOccL_eq_min' hne_x, ← leftCutOccR_eq_max' hne_x]
    have hcard1 : (leftCutOccs E x).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      have ha1 := Finset.min'_le _ a ha
      have ha2 := Finset.le_max' _ a ha
      have hb1 := Finset.min'_le _ b hb
      have hb2 := Finset.le_max' _ b hb
      omega
    omega
  -- Now x ≠ y
  have hocc_x : (if bx then leftCutOccR E x else leftCutOccL E x) ∈ leftCutOccs E x :=
    taggedPrefix_occ_mem (p := (x, bx)) hp
  have hocc_y : (if by_ then leftCutOccR E y else leftCutOccL E y) ∈ leftCutOccs E y :=
    taggedPrefix_occ_mem (p := (y, by_)) hq
  have heq_ext : E.tgt.extract (if bx then leftCutOccR E x else leftCutOccL E x) E.leftCut =
      E.tgt.extract (if by_ then leftCutOccR E y else leftCutOccL E y) E.leftCut := by
    cases bx <;> cases by_ <;> simpa [taggedPrefix, leftCutPrefixL, leftCutPrefixR] using heq
  have hstart := start_eq_of_leftCutPrefix_eq hocc_x hocc_y heq_ext
  by_cases hlen : x.length = y.length
  · have hx_eq := occPositions_eq_extract (mem_leftCutOccs.mp hocc_x).1
    have hy_eq := occPositions_eq_extract (mem_leftCutOccs.mp hocc_y).1
    exact hxy (by rw [← hx_eq, ← hy_eq, hstart, hlen])
  · have haux : ∀ {u v : List α} {bu bv : Bool},
        u ∈ newN2 E ∪ existingQ1 E → v ∈ newN2 E ∪ existingQ1 E →
        taggedAssoc E (u, bu) = true → u.length < v.length →
        taggedPrefix E (u, bu) = taggedPrefix E (v, bv) → False := by
      intro u v bu bv hu hv hua huv heq'
      have hmatch : taggedPrefix E (u, bu) = leftCutPrefixL E v ∨
          taggedPrefix E (u, bu) = leftCutPrefixR E v := by
        cases bv <;> simp [taggedPrefix] at heq' ⊢ <;> simp [heq']
      cases htp : classifyCrossingType E.tgt u (leftCutOccs E u) with
      | type1 | type2 | type4 =>
        have hdisj :
            (leftCutPrefixL E u = leftCutPrefixL E v ∨
              leftCutPrefixL E u = leftCutPrefixR E v) ∨
            (leftCutPrefixR E u = leftCutPrefixL E v ∨
              leftCutPrefixR E u = leftCutPrefixR E v) := by
          cases bu <;> simp [taggedPrefix] at hmatch <;> tauto
        exact lemma_sp124 hu (by simp [htp]) ⟨v, hv, huv, hdisj⟩
      | type3 | type5 =>
        cases bu with
        | true =>
          simp only [taggedPrefix, ↓reduceIte] at hmatch
          have htrue : hasLongerMatchingPrefixR E u = true := by
            simp only [hasLongerMatchingPrefixR, decide_eq_true_eq]
            exact ⟨v, hv, huv, hmatch⟩
          simp [taggedAssoc, assocR, htp, htrue] at hua
        | false =>
          simp only [taggedAssoc, assocL, htp] at hua
          simp only [taggedPrefix, Bool.false_eq_true, ↓reduceIte] at hmatch
          have htrueL : hasLongerMatchingPrefixL E u = true := by
            simp only [hasLongerMatchingPrefixL, decide_eq_true_eq]
            exact ⟨v, hv, huv, hmatch⟩
          by_cases hR : hasLongerMatchingPrefixR E u = true
          · have hR_ex : ∃ w ∈ newN2 E ∪ existingQ1 E, u.length < w.length ∧
                (leftCutPrefixR E u = leftCutPrefixL E w ∨
                  leftCutPrefixR E u = leftCutPrefixR E w) := by
              simpa [hasLongerMatchingPrefixR] using hR
            exact lemma_sp35 hu (by simp [htp]) ⟨⟨v, hv, huv, hmatch⟩, hR_ex⟩
          · simp [hR, htrueL] at hua
    rcases Nat.lt_or_gt_of_ne hlen with hlt | hgt
    · exact haux hp hq hpa hlt heq
    · exact haux hq hp hqa hgt heq.symm

private theorem rexp_taggedPrefix_inj {E : SingleEdit α} {p q : List α × Bool}
    (hp : p.1 ∈ newN2 E ∪ existingQ1 E) (hq : q.1 ∈ newN2 E ∪ existingQ1 E)
    (hpa : taggedAssoc E p = true) (hqa : taggedAssoc E q = true) (hne : p ≠ q) :
    rexp E.src (taggedPrefix E p) ≠ rexp E.src (taggedPrefix E q) := by
  intro heq
  have hP_ne := taggedPrefix_inj hp hq hpa hqa hne
  have hocc_p := taggedPrefix_occ_mem hp
  have hocc_q := taggedPrefix_occ_mem hq
  have hPp_props := leftCutPrefix_props hocc_p
  have hPq_props := leftCutPrefix_props hocc_q
  have hPp_suf : taggedPrefix E p <:+ E.left := by
    cases hb : p.2 <;> simp only [taggedPrefix, hb] at hPp_props ⊢ <;> exact hPp_props.2.1
  have hPq_suf : taggedPrefix E q <:+ E.left := by
    cases hb : q.2 <;> simp only [taggedPrefix, hb] at hPq_props ⊢ <;> exact hPq_props.2.1
  have hlen_ne : (taggedPrefix E p).length ≠ (taggedPrefix E q).length := by
    intro hlen
    rcases hPp_suf with ⟨sp, hsp⟩
    rcases hPq_suf with ⟨sq, hsq⟩
    have h1 : taggedPrefix E p = E.left.drop (E.left.length - (taggedPrefix E p).length) := by
      have : E.left.length - (taggedPrefix E p).length = sp.length := by
        rw [← hsp, List.length_append]; omega
      rw [this, ← hsp, List.drop_left]
    have h2 : taggedPrefix E q = E.left.drop (E.left.length - (taggedPrefix E q).length) := by
      have : E.left.length - (taggedPrefix E q).length = sq.length := by
        rw [← hsq, List.length_append]; omega
      rw [this, ← hsq, List.drop_left]
    exact hP_ne (by rw [h1, h2, hlen])
  have haux : ∀ {a b : List α × Bool},
      a.1 ∈ newN2 E ∪ existingQ1 E → b.1 ∈ newN2 E ∪ existingQ1 E →
      (taggedPrefix E a).length < (taggedPrefix E b).length →
      rexp E.src (taggedPrefix E a) = rexp E.src (taggedPrefix E b) → False := by
    intro a b ha hb hlt heq'
    set Pa := taggedPrefix E a
    set Pb := taggedPrefix E b
    have ha_props := leftCutPrefix_props (taggedPrefix_occ_mem ha)
    have hb_props := leftCutPrefix_props (taggedPrefix_occ_mem hb)
    have hPa_sufL : Pa <:+ E.left := by
      cases h : a.2 <;> simp only [Pa, taggedPrefix, h] at ha_props ⊢ <;> exact ha_props.2.1
    have hPb_sufL : Pb <:+ E.left := by
      cases h : b.2 <;> simp only [Pb, taggedPrefix, h] at hb_props ⊢ <;> exact hb_props.2.1
    have hPa_inf : Pa <:+: E.src := hPa_sufL.isInfix.trans E.left_isPrefix_src.isInfix
    have hPb_inf : Pb <:+: E.src := hPb_sufL.isInfix.trans E.left_isPrefix_src.isInfix
    have hPa_suf_Pb : Pa <:+ Pb := by
      rcases hPa_sufL with ⟨sa, hsa⟩
      rcases hPb_sufL with ⟨sb, hsb⟩
      have h1 : Pa = E.left.drop (E.left.length - Pa.length) := by
        have : E.left.length - Pa.length = sa.length := by rw [← hsa, List.length_append]; omega
        rw [this, ← hsa, List.drop_left]
      have h2 : Pb = E.left.drop (E.left.length - Pb.length) := by
        have : E.left.length - Pb.length = sb.length := by rw [← hsb, List.length_append]; omega
        rw [this, ← hsb, List.drop_left]
      have hlen_le : Pb.length ≤ E.left.length := by rw [← hsb, List.length_append]; omega
      rw [h1, h2]
      have : E.left.drop (E.left.length - Pa.length) =
          (E.left.drop (E.left.length - Pb.length)).drop (Pb.length - Pa.length) := by
        rw [List.drop_drop]
        congr 1; omega
      rw [this]
      exact List.drop_suffix _ _
    obtain ⟨A, hA⟩ := isPrefix_rexp hPa_inf
    obtain ⟨B, hB⟩ := isPrefix_rexp hPb_inf
    have hAB_eq : Pa ++ A = Pb ++ B := by rw [hA, hB]; exact heq'
    have hB_lt_A : B.length < A.length := by
      have := congrArg List.length hAB_eq
      simp only [List.length_append] at this
      omega
    have hPbB_rm : IsRightMaximal E.src (Pb ++ B) := by
      rw [hB]; exact rexp_isRightMaximal hPb_inf
    have hPaB_suf : Pa ++ B <:+ Pb ++ B := by
      rcases hPa_suf_Pb with ⟨w, hw⟩
      exact ⟨w, by rw [← hw, List.append_assoc]⟩
    have hPaB_rm : IsRightMaximal E.src (Pa ++ B) :=
      isRightMaximal_of_suffix_of_isRightMaximal hPaB_suf hPbB_rm
    have hmin := (rexp_isPrefix_of_isRightMaximal hPaB_rm).length_le
    rw [← hA] at hmin
    simp only [List.length_append] at hmin
    omega
  rcases Nat.lt_or_gt_of_ne hlen_ne with hlt | hgt
  · exact haux hp hq hlt heq
  · exact haux hq hp hgt heq.symm

/-- **Lemma 11 (`lem:H_xH_y`, intra-string)**: For any $x \in \mathsf{N}_2 \cup \mathsf{Q}_1$,
if both $H(x)$ and $I(x)$ are defined then $H(x) \ne I(x)$. -/
theorem lemma_H_ne_I {E : SingleEdit α} {x u v : List α} (hx : x ∈ newN2 E ∪ existingQ1 E)
    (hH : mapH E x = some u) (hI : mapI E x = some v) : u ≠ v := by
  unfold mapH at hH; unfold mapI at hI
  split_ifs at hH with haL
  split_ifs at hI with haR
  injection hH with hu; injection hI with hv
  subst hu; subst hv
  exact rexp_taggedPrefix_inj (p := (x, false)) (q := (x, true)) hx hx haL haR (by simp)

/-- **Lemma 11 (`lem:H_xH_y`)**: For distinct $x, y \in \mathsf{N}_2 \cup \mathsf{Q}_1$, all
defined values among $H(x), I(x), H(y), I(y)$ are pairwise distinct. -/
theorem lemma_HI_pairwise_ne {E : SingleEdit α} {x y : List α}
    (hx : x ∈ newN2 E ∪ existingQ1 E) (hy : y ∈ newN2 E ∪ existingQ1 E) (hne : x ≠ y) :
    (∀ u v, mapH E x = some u → mapH E y = some v → u ≠ v) ∧
    (∀ u v, mapH E x = some u → mapI E y = some v → u ≠ v) ∧
    (∀ u v, mapI E x = some u → mapH E y = some v → u ≠ v) ∧
    (∀ u v, mapI E x = some u → mapI E y = some v → u ≠ v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v h1 h2
    unfold mapH at h1 h2; split_ifs at h1 with a1; split_ifs at h2 with a2
    injection h1 with hu; injection h2 with hv; subst hu; subst hv
    exact rexp_taggedPrefix_inj (p := (x, false)) (q := (y, false)) hx hy a1 a2 (by simp [hne])
  · intro u v h1 h2
    unfold mapH at h1; unfold mapI at h2; split_ifs at h1 with a1; split_ifs at h2 with a2
    injection h1 with hu; injection h2 with hv; subst hu; subst hv
    exact rexp_taggedPrefix_inj (p := (x, false)) (q := (y, true)) hx hy a1 a2 (by simp [hne])
  · intro u v h1 h2
    unfold mapI at h1; unfold mapH at h2; split_ifs at h1 with a1; split_ifs at h2 with a2
    injection h1 with hu; injection h2 with hv; subst hu; subst hv
    exact rexp_taggedPrefix_inj (p := (x, true)) (q := (y, false)) hx hy a1 a2 (by simp [hne])
  · intro u v h1 h2
    unfold mapI at h1 h2; split_ifs at h1 with a1; split_ifs at h2 with a2
    injection h1 with hu; injection h2 with hv; subst hu; subst hv
    exact rexp_taggedPrefix_inj (p := (x, true)) (q := (y, true)) hx hy a1 a2 (by simp [hne])

private theorem new_rightExt_card_le_one_of_not_both {E : SingleEdit α} {x : List α}
    (hx : x ∈ newN2 E ∪ existingQ1 E) (hnot : ¬ (assocL E x = true ∧ assocR E x = true)) :
    (rightExtFinset E.tgt x \ rightExtFinset E.src x).card ≤ 1 := by
  have hne := leftCutOccs_nonempty_of_mem_n2UnionQ1 hx
  have hdiff_sub := rightExt_sdiff_subset_leftCut E x
  -- Either Type (i) (card ≤ 1) or Type (iii)/(v) with a dropped side whose right-ext is in E.src!
  by_cases h1 : (leftCutOccs E x).card ≤ 1
  · exact (Finset.card_le_card hdiff_sub).trans (rightExtsOf_card_le_one_of_card_le_one h1)
  · have htp : classifyCrossingType E.tgt x (leftCutOccs E x) = .type3 ∨
        classifyCrossingType E.tgt x (leftCutOccs E x) = .type5 := by
      cases hc : classifyCrossingType E.tgt x (leftCutOccs E x) with
      | type1 => exact absurd (classifyCrossingType_eq_type1_iff.mp hc) h1
      | type2 => exfalso; exact hnot ⟨by simp [assocL, hc], by simp [assocR, hc]⟩
      | type4 => exfalso; exact hnot ⟨by simp [assocL, hc], by simp [assocR, hc]⟩
      | type3 => exact Or.inl rfl
      | type5 => exact Or.inr rfl
    -- Helper: if one of the two endpoint right-extensions already lies in rightExtFinset E.src x,
    -- then the difference has cardinality ≤ 1!
    have hdrop : ∀ {l_drop : ℕ},
        (l_drop = leftCutOccL E x ∨ l_drop = leftCutOccR E x) →
        (∃ a, E.tgt[l_drop + x.length]? = some a ∧ a ∈ rightExtFinset E.src x) →
        (rightExtFinset E.tgt x \ rightExtFinset E.src x).card ≤ 1 := by
      rintro l_drop hlr ⟨a, hget_a, ha_src⟩
      set l_keep := if l_drop = leftCutOccL E x then leftCutOccR E x else leftCutOccL E x
      let sKeep : Finset α := match E.tgt[l_keep + x.length]? with | some c => {c} | none => ∅
      have hsub_keep : rightExtFinset E.tgt x \ rightExtFinset E.src x ⊆ sKeep := by
        intro c hc
        have hnot_src : c ∉ rightExtFinset E.src x := (Finset.mem_sdiff.mp hc).2
        have hlc := hdiff_sub hc
        have hpair := rightExtsOf_subset_endpoints hne
          (fun l hl ↦ (mem_leftCutOccs.mp hl).1)
          (fun l₁ h1 l₂ h2 ↦ leftCutOccs_diam E x h1 h2) c hlc
        rw [← leftCutOccL_eq_min' hne, ← leftCutOccR_eq_max' hne] at hpair
        rcases hlr with rfl | rfl
        · rcases hpair with hL | hR
          · exfalso
            have hca : c = a := Option.some.inj (hL.symm.trans hget_a)
            exact hnot_src (hca ▸ ha_src)
          · simp [sKeep, l_keep, hR]
        · rcases hpair with hL | hR
          · by_cases hsame : leftCutOccR E x = leftCutOccL E x
            · exfalso
              rw [← hsame] at hL
              have hca : c = a := Option.some.inj (hL.symm.trans hget_a)
              exact hnot_src (hca ▸ ha_src)
            · simp [sKeep, l_keep, hsame, hL]
          · exfalso
            have hca : c = a := Option.some.inj (hR.symm.trans hget_a)
            exact hnot_src (hca ▸ ha_src)
      have hcard_k : sKeep.card ≤ 1 := by
        dsimp only [sKeep]; cases E.tgt[l_keep + x.length]? <;> simp
      exact (Finset.card_le_card hsub_keep).trans hcard_k
    by_cases hR : hasLongerMatchingPrefixR E x = true
    · obtain ⟨y, hy, hlen_y, hpref_y⟩ : ∃ y ∈ newN2 E ∪ existingQ1 E, x.length < y.length ∧
          (leftCutPrefixR E x = leftCutPrefixL E y ∨ leftCutPrefixR E x = leftCutPrefixR E y) := by
        simpa [hasLongerMatchingPrefixR] using hR
      have hy_ne := leftCutOccs_nonempty_of_mem_n2UnionQ1 hy
      obtain ⟨ly, hly_mem, hpy⟩ : ∃ ly ∈ leftCutOccs E y,
          E.tgt.extract (leftCutOccR E x) E.leftCut = E.tgt.extract ly E.leftCut := by
        rcases hpref_y with h | h
        · exact ⟨leftCutOccL E y, leftCutOccL_mem hy_ne, h⟩
        · exact ⟨leftCutOccR E y, leftCutOccR_mem hy_ne, h⟩
      have hstart := start_eq_of_leftCutPrefix_eq (leftCutOccR_mem hne) hly_mem hpy
      have ⟨hlt, hpref⟩ := concat_isPrefix_of_start_eq_lt
        (mem_leftCutOccs.mp (leftCutOccR_mem hne)).1 (mem_leftCutOccs.mp hly_mem).1 hstart hlen_y
      exact hdrop (Or.inr rfl) ⟨_, List.getElem?_eq_getElem hlt,
        mem_rightExtFinset.mpr (hpref.isInfix.trans (lemma_exist2 hy))⟩
    · have hL : hasLongerMatchingPrefixL E x = true := by
        by_contra hnotL
        have hRf : hasLongerMatchingPrefixR E x = false := Bool.eq_false_iff.mpr hR
        have hLf : hasLongerMatchingPrefixL E x = false := Bool.eq_false_iff.mpr hnotL
        apply hnot
        rcases htp with h | h <;> simp [assocL, assocR, h, hRf, hLf]
      obtain ⟨y, hy, hlen_y, hpref_y⟩ : ∃ y ∈ newN2 E ∪ existingQ1 E, x.length < y.length ∧
          (leftCutPrefixL E x = leftCutPrefixL E y ∨ leftCutPrefixL E x = leftCutPrefixR E y) := by
        simpa [hasLongerMatchingPrefixL] using hL
      have hy_ne := leftCutOccs_nonempty_of_mem_n2UnionQ1 hy
      obtain ⟨ly, hly_mem, hpy⟩ : ∃ ly ∈ leftCutOccs E y,
          E.tgt.extract (leftCutOccL E x) E.leftCut = E.tgt.extract ly E.leftCut := by
        rcases hpref_y with h | h
        · exact ⟨leftCutOccL E y, leftCutOccL_mem hy_ne, h⟩
        · exact ⟨leftCutOccR E y, leftCutOccR_mem hy_ne, h⟩
      have hstart := start_eq_of_leftCutPrefix_eq (leftCutOccL_mem hne) hly_mem hpy
      have ⟨hlt, hpref⟩ := concat_isPrefix_of_start_eq_lt
        (mem_leftCutOccs.mp (leftCutOccL_mem hne)).1 (mem_leftCutOccs.mp hly_mem).1 hstart hlen_y
      exact hdrop (Or.inl rfl) ⟨_, List.getElem?_eq_getElem hlt,
        mem_rightExtFinset.mpr (hpref.isInfix.trans (lemma_exist2 hy))⟩

/-- **Lemma 12 (`lem:dt2`)**: $\sum_{x \in \mathsf{N}_2 \cup \mathsf{Q}}
\mathsf{d}_{T'}(x) \le 3\mathsf{e}(T) + 2$. -/
theorem lemma_dt2 (E : SingleEdit α) :
    ∑ x ∈ newN2 E ∪ existingMaxRepeats E, outDeg E.tgt x ≤ 3 * cdawgSize E.src + 2 := by
  set S2 := newN2 E ∪ existingQ1 E
  -- Helper weight of H(x) and I(x)
  let wOpt : Option (List α) → ℕ := fun o ↦ match o with | some u => outDeg E.src u | none => 0
  let hasT : List α → Prop := fun x ↦ mapH E x = some E.src ∨ mapI E x = some E.src
  classical
  -- Step 1: Pointwise Table 1 inequalities for x ∈ N2 and x ∈ Q1
  have htable_N2 : ∀ x ∈ newN2 E,
      outDeg E.tgt x ≤
        2 * (wOpt (mapH E x) + wOpt (mapI E x)) + (if hasT x then 2 else 0) := by
    intro x hx2
    have hx : x ∈ S2 := Finset.mem_union_left _ hx2
    have hd_src_le1 : outDeg E.src x ≤ 1 := by
      rw [outDeg_eq_card]
      by_contra hgt
      exact not_isRightMaximal_of_mem_newN2 hx2 ⟨lemma_exist2 hx, Or.inr (by omega)⟩
    have hd_diff_le : outDeg E.tgt x ≤
        outDeg E.src x + (rightExtFinset E.tgt x \ rightExtFinset E.src x).card := by
      rw [outDeg_eq_card, outDeg_eq_card]
      have hsub : rightExtFinset E.tgt x ⊆
          rightExtFinset E.src x ∪ (rightExtFinset E.tgt x \ rightExtFinset E.src x) := by
        intro c hc
        by_cases hs : c ∈ rightExtFinset E.src x
        · exact Finset.mem_union_left _ hs
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hc, hs⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hne_both_none : assocL E x = true ∨ assocR E x = true := by
      cases htp : classifyCrossingType E.tgt x (leftCutOccs E x) <;>
        simp [assocL, assocR, htp]
      · by_cases hR : hasLongerMatchingPrefixR E x = true <;> simp [hR]
      · by_cases hR : hasLongerMatchingPrefixR E x = true <;> simp [hR]
    by_cases hboth : assocL E x = true ∧ assocR E x = true
    · obtain ⟨hL, hR⟩ := hboth
      set u := rexp E.src (leftCutPrefixL E x)
      set v := rexp E.src (leftCutPrefixR E x)
      have hH : mapH E x = some u := by simp [mapH, hL, u]
      have hI : mapI E x = some v := by simp [mapI, hR, v]
      have huM := mem_maxSubstrFinset.mp (lemma_H_mem hx hH)
      have hvM := mem_maxSubstrFinset.mp (lemma_I_mem hx hI)
      have huv : u ≠ v := lemma_H_ne_I hx hH hI
      have hdt3 : outDeg E.tgt x ≤ 3 := by
        have := outDeg_tgt_le_add_two E x; omega
      split_ifs with hT
      · rw [hH, hI]
        dsimp only [wOpt]
        rcases hT with hHT | hIT
        · rw [hH, Option.some.injEq] at hHT
          have hv_ne : v ≠ E.src := fun hvT ↦ huv (hHT.trans hvT.symm)
          have h1 := one_le_outDeg_of_isMaximalSubstring_ne hvM hv_ne
          omega
        · rw [hI, Option.some.injEq] at hIT
          have hu_ne : u ≠ E.src := fun huT ↦ huv (huT.trans hIT.symm)
          have h1 := one_le_outDeg_of_isMaximalSubstring_ne huM hu_ne
          omega
      · rw [hH, hI]
        dsimp only [wOpt]
        have hu_ne : u ≠ E.src := fun huT ↦ hT (Or.inl (by rw [hH, huT]))
        have hv_ne : v ≠ E.src := fun hvT ↦ hT (Or.inr (by rw [hI, hvT]))
        have h1 := one_le_outDeg_of_isMaximalSubstring_ne huM hu_ne
        have h2 := one_le_outDeg_of_isMaximalSubstring_ne hvM hv_ne
        omega
    · have hdiff1 := new_rightExt_card_le_one_of_not_both hx hboth
      have hdt2 : outDeg E.tgt x ≤ 2 := by omega
      rcases hne_both_none with hL | hR
      · have hnotR : assocR E x = false := by
          cases h : assocR E x
          · rfl
          · exact absurd ⟨hL, h⟩ hboth
        set u := rexp E.src (leftCutPrefixL E x)
        have hH : mapH E x = some u := by simp [mapH, hL, u]
        have hI : mapI E x = none := by simp [mapI, hnotR]
        have huM := mem_maxSubstrFinset.mp (lemma_H_mem hx hH)
        split_ifs with hT
        · rw [hH, hI]; dsimp only [wOpt]; omega
        · rw [hH, hI]; dsimp only [wOpt]
          have hu_ne : u ≠ E.src := fun huT ↦ hT (Or.inl (by rw [hH, huT]))
          have h1 := one_le_outDeg_of_isMaximalSubstring_ne huM hu_ne
          omega
      · have hnotL : assocL E x = false := by
          cases h : assocL E x
          · rfl
          · exact absurd ⟨h, hR⟩ hboth
        set v := rexp E.src (leftCutPrefixR E x)
        have hH : mapH E x = none := by simp [mapH, hnotL]
        have hI : mapI E x = some v := by simp [mapI, hR, v]
        have hvM := mem_maxSubstrFinset.mp (lemma_I_mem hx hI)
        split_ifs with hT
        · rw [hH, hI]; dsimp only [wOpt]; omega
        · rw [hH, hI]; dsimp only [wOpt]
          have hv_ne : v ≠ E.src := fun hvT ↦ hT (Or.inr (by rw [hI, hvT]))
          have h1 := one_le_outDeg_of_isMaximalSubstring_ne hvM hv_ne
          omega
  have htable_Q1 : ∀ x ∈ existingQ1 E,
      outDeg E.tgt x - outDeg E.src x ≤
        (wOpt (mapH E x) + wOpt (mapI E x)) + (if hasT x then 1 else 0) := by
    intro x hxq1
    have hx : x ∈ S2 := Finset.mem_union_right _ hxq1
    have hd_diff_le : outDeg E.tgt x - outDeg E.src x ≤
        (rightExtFinset E.tgt x \ rightExtFinset E.src x).card := by
      rw [outDeg_eq_card, outDeg_eq_card]
      have hsub : rightExtFinset E.tgt x ⊆
          rightExtFinset E.src x ∪ (rightExtFinset E.tgt x \ rightExtFinset E.src x) := by
        intro c hc
        by_cases hs : c ∈ rightExtFinset E.src x
        · exact Finset.mem_union_left _ hs
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hc, hs⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have hne_both_none : assocL E x = true ∨ assocR E x = true := by
      cases htp : classifyCrossingType E.tgt x (leftCutOccs E x) <;>
        simp [assocL, assocR, htp]
      · by_cases hR : hasLongerMatchingPrefixR E x = true <;> simp [hR]
      · by_cases hR : hasLongerMatchingPrefixR E x = true <;> simp [hR]
    by_cases hboth : assocL E x = true ∧ assocR E x = true
    · obtain ⟨hL, hR⟩ := hboth
      set u := rexp E.src (leftCutPrefixL E x)
      set v := rexp E.src (leftCutPrefixR E x)
      have hH : mapH E x = some u := by simp [mapH, hL, u]
      have hI : mapI E x = some v := by simp [mapI, hR, v]
      have huM := mem_maxSubstrFinset.mp (lemma_H_mem hx hH)
      have hvM := mem_maxSubstrFinset.mp (lemma_I_mem hx hI)
      have huv : u ≠ v := lemma_H_ne_I hx hH hI
      have hdt2 : outDeg E.tgt x - outDeg E.src x ≤ 2 := by
        have := outDeg_tgt_le_add_two E x; omega
      split_ifs with hT
      · rw [hH, hI]
        dsimp only [wOpt]
        rcases hT with hHT | hIT
        · rw [hH, Option.some.injEq] at hHT
          have hv_ne : v ≠ E.src := fun hvT ↦ huv (hHT.trans hvT.symm)
          have h1 := one_le_outDeg_of_isMaximalSubstring_ne hvM hv_ne
          omega
        · rw [hI, Option.some.injEq] at hIT
          have hu_ne : u ≠ E.src := fun huT ↦ huv (huT.trans hIT.symm)
          have h1 := one_le_outDeg_of_isMaximalSubstring_ne huM hu_ne
          omega
      · rw [hH, hI]
        dsimp only [wOpt]
        have hu_ne : u ≠ E.src := fun huT ↦ hT (Or.inl (by rw [hH, huT]))
        have hv_ne : v ≠ E.src := fun hvT ↦ hT (Or.inr (by rw [hI, hvT]))
        have h1 := one_le_outDeg_of_isMaximalSubstring_ne huM hu_ne
        have h2 := one_le_outDeg_of_isMaximalSubstring_ne hvM hv_ne
        omega
    · have hdiff1 := new_rightExt_card_le_one_of_not_both hx hboth
      have hdt1 : outDeg E.tgt x - outDeg E.src x ≤ 1 := by omega
      rcases hne_both_none with hL | hR
      · have hnotR : assocR E x = false := by
          cases h : assocR E x
          · rfl
          · exact absurd ⟨hL, h⟩ hboth
        set u := rexp E.src (leftCutPrefixL E x)
        have hH : mapH E x = some u := by simp [mapH, hL, u]
        have hI : mapI E x = none := by simp [mapI, hnotR]
        have huM := mem_maxSubstrFinset.mp (lemma_H_mem hx hH)
        split_ifs with hT
        · rw [hH, hI]; dsimp only [wOpt]; omega
        · rw [hH, hI]; dsimp only [wOpt]
          have hu_ne : u ≠ E.src := fun huT ↦ hT (Or.inl (by rw [hH, huT]))
          have h1 := one_le_outDeg_of_isMaximalSubstring_ne huM hu_ne
          omega
      · have hnotL : assocL E x = false := by
          cases h : assocL E x
          · rfl
          · exact absurd ⟨h, hR⟩ hboth
        set v := rexp E.src (leftCutPrefixR E x)
        have hH : mapH E x = none := by simp [mapH, hnotL]
        have hI : mapI E x = some v := by simp [mapI, hR, v]
        have hvM := mem_maxSubstrFinset.mp (lemma_I_mem hx hI)
        split_ifs with hT
        · rw [hH, hI]; dsimp only [wOpt]; omega
        · rw [hH, hI]; dsimp only [wOpt]
          have hv_ne : v ≠ E.src := fun hvT ↦ hT (Or.inr (by rw [hI, hvT]))
          have h1 := one_le_outDeg_of_isMaximalSubstring_ne hvM hv_ne
          omega
  -- Step 2: Sum of wOpt(H(x)) + wOpt(I(x)) over S2 = N2 ∪ Q1 is ≤ cdawgSize E.src
  set pairs := (S2 ×ˢ ({false, true} : Finset Bool)).filter fun p ↦ taggedAssoc E p = true
  have hinj_pairs : Set.InjOn (fun p ↦ rexp E.src (taggedPrefix E p))
      (pairs : Set (List α × Bool)) := by
    intro p hp q hq heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
    by_contra hne
    exact rexp_taggedPrefix_inj hp.1.1 hq.1.1 hp.2 hq.2 hne heq
  have himg_sub : pairs.image (fun p ↦ rexp E.src (taggedPrefix E p)) ⊆ maxSubstrFinset E.src := by
    intro u hu
    obtain ⟨⟨x, b⟩, hp, rfl⟩ := Finset.mem_image.mp hu
    rw [Finset.mem_filter, Finset.mem_product] at hp
    cases b with
    | false =>
      have hH : mapH E x = some (rexp E.src (leftCutPrefixL E x)) := by
        simp [mapH, show assocL E x = true from hp.2]
      exact lemma_H_mem hp.1.1 hH
    | true =>
      have hI : mapI E x = some (rexp E.src (leftCutPrefixR E x)) := by
        simp [mapI, show assocR E x = true from hp.2]
      exact lemma_I_mem hp.1.1 hI
  have hsum_pairs_eq : ∑ p ∈ pairs, outDeg E.src (rexp E.src (taggedPrefix E p)) =
      ∑ x ∈ S2, (wOpt (mapH E x) + wOpt (mapI E x)) := by
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_pair (by decide : false ≠ true)]
    unfold mapH mapI taggedAssoc taggedPrefix
    dsimp only [wOpt]
    cases assocL E x <;> cases assocR E x <;> simp
  have hsum_HI_le : ∑ x ∈ S2, (wOpt (mapH E x) + wOpt (mapI E x)) ≤ cdawgSize E.src := by
    rw [cdawgSize_eq_sum, ← hsum_pairs_eq, ← Finset.sum_image (f := outDeg E.src)
      (fun p hp q hq h ↦ hinj_pairs hp hq h)]
    exact Finset.sum_le_sum_of_subset (f := outDeg E.src) himg_sub
  -- Step 3: At most one x ∈ S2 satisfies hasT x
  have hhasT_card : (S2.filter hasT).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    by_contra hne
    have hdis := lemma_HI_pairwise_ne hx.1 hy.1 hne
    rcases hx.2 with hxH | hxI <;> rcases hy.2 with hyH | hyI
    · exact hdis.1 _ _ hxH hyH rfl
    · exact hdis.2.1 _ _ hxH hyI rfl
    · exact hdis.2.2.1 _ _ hxI hyH rfl
    · exact hdis.2.2.2 _ _ hxI hyI rfl
  -- Step 4: Combine N2 and Q1 sums (disjoint!)
  have hdisj_N2_Q : Disjoint (newN2 E) (existingMaxRepeats E) := by
    rw [Finset.disjoint_left]
    intro x h2 hq
    exact (mem_newMaxRepeats.mp (mem_newN2.mp h2).1).2.1 (mem_existingMaxRepeats.mp hq).2.1
  have hdisj_N2_Q1 : Disjoint (newN2 E) (existingQ1 E) :=
    hdisj_N2_Q.mono_right (fun _ hx ↦ (mem_existingQ1.mp hx).1)
  have hcomb : ∑ x ∈ newN2 E, outDeg E.tgt x +
      ∑ x ∈ existingQ1 E, (outDeg E.tgt x - outDeg E.src x) ≤ 2 * cdawgSize E.src + 2 := by
    have h1 : ∑ x ∈ newN2 E, outDeg E.tgt x ≤
        ∑ x ∈ newN2 E, (2 * (wOpt (mapH E x) + wOpt (mapI E x)) + (if hasT x then 2 else 0)) :=
      Finset.sum_le_sum htable_N2
    have h2 : ∑ x ∈ existingQ1 E, (outDeg E.tgt x - outDeg E.src x) ≤
        ∑ x ∈ existingQ1 E,
          (2 * (wOpt (mapH E x) + wOpt (mapI E x)) + (if hasT x then 2 else 0)) := by
      apply Finset.sum_le_sum
      intro x hx
      have ht := htable_Q1 x hx
      split_ifs at ht ⊢ <;> omega
    have h3 : ∑ x ∈ newN2 E, outDeg E.tgt x +
        ∑ x ∈ existingQ1 E, (outDeg E.tgt x - outDeg E.src x) ≤
        ∑ x ∈ S2, (2 * (wOpt (mapH E x) + wOpt (mapI E x)) + (if hasT x then 2 else 0)) := by
      rw [Finset.sum_union hdisj_N2_Q1]
      omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h3
    have hbon : ∑ x ∈ S2, (if hasT x then 2 else 0) ≤ 2 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, Nat.add_zero, Finset.sum_const, Nat.nsmul_eq_mul]
      have hcard : (S2.filter fun x ↦ hasT x).card ≤ 1 := by convert hhasT_card
      omega
    omega
  -- Step 5: Split Q = Q1 ⊔ Q2 and wrap up
  have hQ_part : existingMaxRepeats E = existingQ1 E ∪ existingQ2 E := by
    ext x
    simp only [Finset.mem_union, mem_existingQ1, mem_existingQ2]
    constructor
    · intro hx; by_cases h : outDeg E.src x < outDeg E.tgt x
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj_Q1_Q2 : Disjoint (existingQ1 E) (existingQ2 E) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have := (mem_existingQ1.mp h1).2
    have := (mem_existingQ2.mp h2).2
    omega
  have hQ2_le : ∑ x ∈ existingQ2 E, outDeg E.tgt x ≤ ∑ x ∈ existingQ2 E, outDeg E.src x :=
    Finset.sum_le_sum fun x hx ↦ (mem_existingQ2.mp hx).2
  have hQ1_eq : ∑ x ∈ existingQ1 E, outDeg E.tgt x =
      ∑ x ∈ existingQ1 E, (outDeg E.tgt x - outDeg E.src x) +
      ∑ x ∈ existingQ1 E, outDeg E.src x := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have := (mem_existingQ1.mp hx).2
    omega
  have hQ_src_le : ∑ x ∈ existingMaxRepeats E, outDeg E.src x ≤ cdawgSize E.src := by
    rw [cdawgSize_eq_sum]
    apply Finset.sum_le_sum_of_subset (f := outDeg E.src)
    intro x hx
    exact mem_maxSubstrFinset.mpr (mem_existingMaxRepeats.mp hx).2.1
  rw [Finset.sum_union hdisj_N2_Q, hQ_part, Finset.sum_union hdisj_Q1_Q2, hQ1_eq]
  rw [hQ_part, Finset.sum_union hdisj_Q1_Q2] at hQ_src_le
  omega

end Papers.arxiv_2502_05915
