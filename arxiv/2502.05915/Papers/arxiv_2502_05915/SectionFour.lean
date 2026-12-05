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
# Section 4: Upper Bound for Total Out-Degrees on $\mathsf{N}_1 \cup \mathsf{N}_{3\mathrm{A}}$

This module formalizes Section 4 of Rikuya Hamai, Hiroto Fujimaru, and Shunsuke Inenaga,
*Constant sensitivity on the CDAWGs* (`arXiv:2502.05915`, `main.tex`), using the right-cut
boundary `E.rightCut` so that every associated suffix $S_{x_G}$ lies cleanly in `E.right`
(hence in `E.src`) across all three edit operations (insertion, deletion, substitution).

## Main definitions

* `rightCutOccL`, `rightCutOccR`, `rightCutSuffixL`, `rightCutSuffixR`: extremal right-cut
  crossing occurrences and their suffixes past `E.rightCut`.
* `chosenSuffixU`, `mapU`: the associated suffix $S_{x_G}$ and maximal substring
  $U(x) = \mathsf{lexp}_T(S_{x_G})$ (Definition~\ref{def:U_x}).

## Main results

* `lemma_exist1`: every $x \in \mathsf{N}_1 \cup \mathsf{N}_{3\mathrm{A}}$ occurs in $T$
  (`lem:exist1`).
* `lemma_sp123`, `lemma_sp45`: distinctness obstructions for $S_{x_L}$ and $S_{x_R}$
  (`lem:sp123`, `lem:sp45`).
* `lemma_U_mem`, `lemma_U_inj`: $U$ maps $\mathsf{N}_1 \cup \mathsf{N}_{3\mathrm{A}}$ injectively
  into $\mathsf{M}(T)$ (`lem:U_x`, `lem:U_xU_y`).
* `lemma_dt1`: $\sum_{x \in \mathsf{N}_1 \cup \mathsf{N}_{3\mathrm{A}}} \mathsf{d}_{T'}(x)
  \le 3\mathsf{e}(T) + 2$ (`lem:dt1`).
-/

public section

namespace Papers.arxiv_2502_05915

variable {α : Type*} [DecidableEq α]

/-! ### Lemma 1 (`lem:exist1`) and right-cut crossing suffixes -/

/-- **Lemma 1 (`lem:exist1`)**: Every $x \in \mathsf{N}_1 \cup \mathsf{N}_{3\mathrm{A}}$ occurs
as a substring of $T$. -/
theorem lemma_exist1 {E : SingleEdit α} {x : List α} (hx : x ∈ newN1 E ∪ newN3A E) :
    x <:+: E.src := by
  rcases Finset.mem_union.mp hx with h1 | h3a
  · exact (mem_newN1.mp h1).2.isInfix
  · obtain ⟨h3, hnot3b⟩ := mem_newN3A.mp h3a
    have hN := (mem_newN3.mp h3).1
    obtain ⟨hM_tgt, _, hne_tgt⟩ := mem_newMaxRepeats.mp hN
    by_cases htype5 : classifyCrossingType E.tgt x (paperCrossOccs E x) = .type5
    · have hnot_sub : ¬ rightExtFinset E.tgt x ⊆ rightExtsOf E.tgt x (paperCrossOccs E x) :=
        fun hsub ↦ hnot3b (mem_newN3B.mpr ⟨h3, htype5, hsub⟩)
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨b, hb_in, hb_not⟩ := hnot_sub
      obtain ⟨l, hl⟩ := isInfix_iff_occPositions_nonempty.mp (mem_rightExtFinset.mp hb_in)
      obtain ⟨hwl, hget⟩ := occPositions_concat.mp hl
      have hnc : l ∉ paperCrossOccs E x := fun hc ↦
        hb_not (mem_rightExtsOf.mpr ⟨l, hc, hget⟩)
      exact isInfix_src_of_not_paperCross hwl hnc
    · have hnot_all : ¬ occPositions E.tgt x ⊆ paperCrossOccs E x := by
        intro hall
        have heq_set : paperCrossOccs E x = occPositions E.tgt x :=
          Finset.Subset.antisymm (fun l hl ↦ (mem_paperCrossOccs.mp hl).1) hall
        have hcard2 : 2 ≤ (paperCrossOccs E x).card := by
          rw [heq_set]
          exact two_le_occPositions_card_of_isMaximalSubstring_ne hM_tgt hne_tgt
        have hLM : isLeftMaxOn E.tgt (paperCrossOccs E x) := by
          rw [heq_set]
          rcases hM_tgt.1.2 with hpref | hcard
          · exact Or.inl (zero_mem_occPositions_iff.mpr hpref)
          · right
            have hsub_l : leftExtFinset E.tgt x ⊆ leftExtsOf E.tgt (occPositions E.tgt x) := by
              intro a ha
              obtain ⟨l, hl⟩ := isInfix_iff_occPositions_nonempty.mp (mem_leftExtFinset.mp ha)
              obtain ⟨_, hget, hwl⟩ := occPositions_cons.mp hl
              exact mem_leftExtsOf.mpr ⟨l + 1, hwl, Nat.succ_pos l, by simpa using hget⟩
            exact hcard.trans (Finset.card_le_card hsub_l)
        have hRM : isRightMaxOn E.tgt x (paperCrossOccs E x) := by
          rw [heq_set]
          rcases hM_tgt.2.2 with hsuf | hcard
          · obtain ⟨hlen, hl⟩ := suffix_mem_occPositions_iff.mpr hsuf
            exact Or.inl ⟨E.tgt.length - x.length, hl, by omega⟩
          · right
            have hsub_r : rightExtFinset E.tgt x ⊆ rightExtsOf E.tgt x (occPositions E.tgt x) := by
              intro a ha
              obtain ⟨l, hl⟩ := isInfix_iff_occPositions_nonempty.mp (mem_rightExtFinset.mp ha)
              obtain ⟨hwl, hget⟩ := occPositions_concat.mp hl
              exact mem_rightExtsOf.mpr ⟨l, hwl, hget⟩
            exact hcard.trans (Finset.card_le_card hsub_r)
        exact htype5 (classifyCrossingType_eq_type5_iff.mpr ⟨hcard2, hLM, hRM⟩)
      rw [Finset.not_subset] at hnot_all
      obtain ⟨l, hl, hnc⟩ := hnot_all
      exact isInfix_src_of_not_paperCross hl hnc

theorem not_isLeftMaximal_of_mem_n1UnionN3A {E : SingleEdit α} {x : List α}
    (hx : x ∈ newN1 E ∪ newN3A E) : ¬ IsLeftMaximal E.src x := by
  rcases Finset.mem_union.mp hx with h1 | h3a
  · exact not_isLeftMaximal_of_mem_newN1 h1
  · exact (mem_newN3.mp (mem_newN3A.mp h3a).1).2.2

theorem isMaximalSubstring_tgt_of_mem_n1UnionN3A {E : SingleEdit α} {x : List α}
    (hx : x ∈ newN1 E ∪ newN3A E) : IsMaximalSubstring E.tgt x := by
  rcases Finset.mem_union.mp hx with h1 | h3a
  · exact (mem_newMaxRepeats.mp (mem_newN1.mp h1).1).1
  · exact (mem_newMaxRepeats.mp (mem_newN3.mp (mem_newN3A.mp h3a).1).1).1

theorem rightCutOccs_nonempty_of_mem_n1UnionN3A {E : SingleEdit α} {x : List α}
    (hx : x ∈ newN1 E ∪ newN3A E) : (rightCutOccs E x).Nonempty :=
  rightCutOccs_nonempty_of_isLeftMaximal_diff
    (isMaximalSubstring_tgt_of_mem_n1UnionN3A hx).isLeftMaximal
    (not_isLeftMaximal_of_mem_n1UnionN3A hx)

/-- Leftmost right-cut crossing occurrence of `x` in `E.tgt` (or `0` if none exists). -/
def rightCutOccL (E : SingleEdit α) (x : List α) : ℕ :=
  if h : (rightCutOccs E x).Nonempty then (rightCutOccs E x).min' h else 0

/-- Rightmost right-cut crossing occurrence of `x` in `E.tgt` (or `0` if none exists). -/
def rightCutOccR (E : SingleEdit α) (x : List α) : ℕ :=
  if h : (rightCutOccs E x).Nonempty then (rightCutOccs E x).max' h else 0

/-- Suffix $S_{x_L}$ of the leftmost right-cut crossing occurrence of `x` past `E.rightCut`. -/
def rightCutSuffixL (E : SingleEdit α) (x : List α) : List α :=
  E.tgt.extract E.rightCut (rightCutOccL E x + x.length)

/-- Suffix $S_{x_R}$ of the rightmost right-cut crossing occurrence of `x` past `E.rightCut`. -/
def rightCutSuffixR (E : SingleEdit α) (x : List α) : List α :=
  E.tgt.extract E.rightCut (rightCutOccR E x + x.length)

theorem rightCutOccL_mem {E : SingleEdit α} {x : List α} (h : (rightCutOccs E x).Nonempty) :
    rightCutOccL E x ∈ rightCutOccs E x := by
  simp only [rightCutOccL, h, ↓reduceDIte]
  exact Finset.min'_mem _ h

theorem rightCutOccR_mem {E : SingleEdit α} {x : List α} (h : (rightCutOccs E x).Nonempty) :
    rightCutOccR E x ∈ rightCutOccs E x := by
  simp only [rightCutOccR, h, ↓reduceDIte]
  exact Finset.max'_mem _ h

theorem rightCutOccL_eq_min' {E : SingleEdit α} {x : List α} (h : (rightCutOccs E x).Nonempty) :
    rightCutOccL E x = (rightCutOccs E x).min' h := by
  simp [rightCutOccL, h]

theorem rightCutOccR_eq_max' {E : SingleEdit α} {x : List α} (h : (rightCutOccs E x).Nonempty) :
    rightCutOccR E x = (rightCutOccs E x).max' h := by
  simp [rightCutOccR, h]

private theorem rightCutSuffix_props {E : SingleEdit α} {x : List α} {l : ℕ}
    (hl : l ∈ rightCutOccs E x) :
    let S := E.tgt.extract E.rightCut (l + x.length)
    S <:+ x ∧ S <+: E.right ∧ S <:+: E.src ∧ S.length = l + x.length - E.rightCut := by
  obtain ⟨hocc, hle_r, hge_r⟩ := mem_rightCutOccs.mp hl
  have hle_t := occPositions_le hocc
  have heq := occPositions_eq_extract hocc
  have hsplit : E.tgt.extract l E.rightCut ++ E.tgt.extract E.rightCut (l + x.length) = x := by
    rw [List.extract_append_extract E.tgt hle_r hge_r, heq]
  have hpref : E.tgt.extract E.rightCut (l + x.length) <+: E.right := by
    rw [E.extract_ge_rightCut_eq_right le_rfl, Nat.sub_self, List.extract_eq_take_drop,
      List.drop_zero, Nat.sub_zero]
    exact List.take_prefix _ E.right
  have hlen : (E.tgt.extract E.rightCut (l + x.length)).length = l + x.length - E.rightCut := by
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]
    omega
  exact ⟨⟨_, hsplit⟩, hpref, hpref.isInfix.trans E.right_isSuffix_src.isInfix, hlen⟩

private theorem end_eq_of_rightCutSuffix_eq {E : SingleEdit α} {x y : List α} {lx ly : ℕ}
    (hlx : lx ∈ rightCutOccs E x) (hly : ly ∈ rightCutOccs E y)
    (heq : E.tgt.extract E.rightCut (lx + x.length) = E.tgt.extract E.rightCut (ly + y.length)) :
    lx + x.length = ly + y.length := by
  have hx := (rightCutSuffix_props hlx).2.2.2
  have hy := (rightCutSuffix_props hly).2.2.2
  have hge_x := (mem_rightCutOccs.mp hlx).2.2
  have hge_y := (mem_rightCutOccs.mp hly).2.2
  have hlen_eq := congrArg List.length heq
  omega

private theorem cons_isSuffix_of_end_eq_lt {T' x y : List α} {lx ly : ℕ}
    (hlx : lx ∈ occPositions T' x) (hly : ly ∈ occPositions T' y)
    (hend : lx + x.length = ly + y.length) (hlt : x.length < y.length) :
    0 < lx ∧ T'[lx - 1]'(by have := occPositions_le hlx; omega) :: x <:+ y := by
  have hle_x := occPositions_le hlx
  have hpos : 0 < lx := by omega
  refine ⟨hpos, ?_⟩
  have hsplit : T'.extract ly (lx - 1) ++ T'.extract (lx - 1) (lx + x.length) = y := by
    rw [List.extract_append_extract T' (by omega) (by omega), hend, occPositions_eq_extract hly]
  have hcons : T'.extract (lx - 1) (lx + x.length) =
      T'[lx - 1]'(by omega) :: x := by
    have h1 : T'.extract (lx - 1) lx ++ T'.extract lx (lx + x.length) =
        T'.extract (lx - 1) (lx + x.length) :=
      List.extract_append_extract T' (by omega) (by omega)
    rw [← h1, occPositions_eq_extract hlx]
    have hsing : T'.extract (lx - 1) lx = [T'[lx - 1]'(by omega)] := by
      have := List.extract_eq_singleton (l := T') (a := lx - 1)
        (List.getElem?_eq_getElem (by omega))
      rwa [Nat.sub_add_cancel hpos] at this
    rw [hsing, List.singleton_append]
  rw [hcons] at hsplit
  exact ⟨_, hsplit⟩

/-! ### Lemmas 2 and 3 (`lem:sp123`, `lem:sp45`) -/

/-- **Lemma 2 (`lem:sp123`)**: For $x \in \mathsf{N}_1 \cup \mathsf{N}_{3\mathrm{A}}$ of right-cut
Type (i), (ii), or (iii), no longer $y \in \mathsf{N}_1 \cup \mathsf{N}_{3\mathrm{A}}$ shares
its right-cut suffix with $S_{x_L}$. -/
theorem lemma_sp123 {E : SingleEdit α} {x : List α} (hx : x ∈ newN1 E ∪ newN3A E)
    (htype : classifyCrossingType E.tgt x (rightCutOccs E x) = .type1 ∨
      classifyCrossingType E.tgt x (rightCutOccs E x) = .type2 ∨
      classifyCrossingType E.tgt x (rightCutOccs E x) = .type3) :
    ¬ ∃ y ∈ newN1 E ∪ newN3A E, x.length < y.length ∧
      (rightCutSuffixL E x = rightCutSuffixL E y ∨
        rightCutSuffixL E x = rightCutSuffixR E y) := by
  rintro ⟨y, hy, hlen_lt, hsuf_eq⟩
  have hx_ne := rightCutOccs_nonempty_of_mem_n1UnionN3A hx
  have hy_ne := rightCutOccs_nonempty_of_mem_n1UnionN3A hy
  have hxL_mem := rightCutOccL_mem hx_ne
  obtain ⟨ly, hly_mem, hsuf⟩ : ∃ ly ∈ rightCutOccs E y,
      E.tgt.extract E.rightCut (rightCutOccL E x + x.length) =
        E.tgt.extract E.rightCut (ly + y.length) := by
    rcases hsuf_eq with hL | hR
    · exact ⟨rightCutOccL E y, rightCutOccL_mem hy_ne, hL⟩
    · exact ⟨rightCutOccR E y, rightCutOccR_mem hy_ne, hR⟩
  have hend := end_eq_of_rightCutSuffix_eq hxL_mem hly_mem hsuf
  have ⟨hxL_pos, hax_suf⟩ := cons_isSuffix_of_end_eq_lt
    (mem_rightCutOccs.mp hxL_mem).1 (mem_rightCutOccs.mp hly_mem).1 hend hlen_lt
  have hxL_le := occPositions_le (mem_rightCutOccs.mp hxL_mem).1
  set a := E.tgt[rightCutOccL E x - 1]'(by omega)
  have hax_src : a :: x <:+: E.src := hax_suf.isInfix.trans (lemma_exist1 hy)
  -- Every right-cut crossing occurrence of x is preceded by a (and none is at 0)
  have hall_a : ∀ l ∈ rightCutOccs E x, 0 < l ∧ E.tgt[l - 1]? = some a := by
    rcases classifyCrossingType_type123_iff.mp htype with h1 | hnot_lm
    · have hcard1 : (rightCutOccs E x).card = 1 := by
        have := Finset.card_pos.mpr hx_ne; omega
      obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard1
      intro l hl
      have hl_eq : l = rightCutOccL E x := by
        have h1' : l = m := Finset.mem_singleton.mp (hm ▸ hl)
        have h2' : rightCutOccL E x = m := Finset.mem_singleton.mp (hm ▸ hxL_mem)
        exact h1'.trans h2'.symm
      subst hl_eq
      exact ⟨hxL_pos, List.getElem?_eq_getElem (by omega)⟩
    · have ⟨_, hall⟩ := all_left_ext_eq_of_not_isLeftMaxOn hx_ne
        (fun l hl ↦ (mem_rightCutOccs.mp hl).1) hnot_lm
      intro l hl
      obtain ⟨hpos, heq⟩ := hall l hl
      rw [← rightCutOccL_eq_min' hx_ne] at heq
      rw [List.getElem?_eq_getElem (by omega : rightCutOccL E x - 1 < E.tgt.length)] at heq
      exact ⟨hpos, heq⟩
  -- Since x ∈ LeftM(T'), x has either a prefix occ or a left-ext b ≠ a, which must be non-crossing
  have hM_tgt := isMaximalSubstring_tgt_of_mem_n1UnionN3A hx
  apply not_isLeftMaximal_of_mem_n1UnionN3A hx
  refine ⟨lemma_exist1 hx, ?_⟩
  rcases hM_tgt.1.2 with hpref | hcard
  · left
    have h0 := zero_mem_occPositions_iff.mpr hpref
    have h0_nc : 0 ∉ rightCutOccs E x := fun h0c ↦ by
      have := (hall_a 0 h0c).1; omega
    exact (leftExt_src_of_not_rightCut h0 h0_nc).2.1 rfl
  · right
    obtain ⟨b, hb_mem, hba⟩ := Finset.exists_mem_ne (by omega : 1 < (leftExtFinset E.tgt x).card) a
    obtain ⟨lb, hlb⟩ := isInfix_iff_occPositions_nonempty.mp (mem_leftExtFinset.mp hb_mem)
    obtain ⟨_, hgb, hwb⟩ := occPositions_cons.mp hlb
    have hnc : lb + 1 ∉ rightCutOccs E x := by
      intro hc
      have heq := (hall_a (lb + 1) hc).2
      simp only [Nat.add_sub_cancel] at heq
      rw [hgb] at heq
      exact hba (Option.some.inj heq)
    have hbx_src : b :: x <:+: E.src :=
      (leftExt_src_of_not_rightCut hwb hnc).2.2 b (Nat.succ_pos lb) (by simpa using hgb)
    exact Finset.one_lt_card.mpr ⟨a, mem_leftExtFinset.mpr hax_src,
      b, mem_leftExtFinset.mpr hbx_src, hba.symm⟩

/-- **Lemma 3 (`lem:sp45`)**: For $x \in \mathsf{N}_1 \cup \mathsf{N}_{3\mathrm{A}}$ of right-cut
Type (iv) or (v), there do not exist longer $y, z \in \mathsf{N}_1 \cup \mathsf{N}_{3\mathrm{A}}$
matching $S_{x_L}$ and $S_{x_R}$ simultaneously. -/
theorem lemma_sp45 {E : SingleEdit α} {x : List α} (hx : x ∈ newN1 E ∪ newN3A E)
    (htype : classifyCrossingType E.tgt x (rightCutOccs E x) = .type4 ∨
      classifyCrossingType E.tgt x (rightCutOccs E x) = .type5) :
    ¬ ((∃ y ∈ newN1 E ∪ newN3A E, x.length < y.length ∧
          (rightCutSuffixL E x = rightCutSuffixL E y ∨
            rightCutSuffixL E x = rightCutSuffixR E y)) ∧
       (∃ z ∈ newN1 E ∪ newN3A E, x.length < z.length ∧
          (rightCutSuffixR E x = rightCutSuffixL E z ∨
            rightCutSuffixR E x = rightCutSuffixR E z))) := by
  rintro ⟨⟨y, hy, hlen_y, hsuf_y⟩, ⟨z, hz, hlen_z, hsuf_z⟩⟩
  have hx_ne := rightCutOccs_nonempty_of_mem_n1UnionN3A hx
  have hy_ne := rightCutOccs_nonempty_of_mem_n1UnionN3A hy
  have hz_ne := rightCutOccs_nonempty_of_mem_n1UnionN3A hz
  have hxL_mem := rightCutOccL_mem hx_ne
  have hxR_mem := rightCutOccR_mem hx_ne
  obtain ⟨ly, hly_mem, hsy⟩ : ∃ ly ∈ rightCutOccs E y,
      E.tgt.extract E.rightCut (rightCutOccL E x + x.length) =
        E.tgt.extract E.rightCut (ly + y.length) := by
    rcases hsuf_y with h | h
    · exact ⟨rightCutOccL E y, rightCutOccL_mem hy_ne, h⟩
    · exact ⟨rightCutOccR E y, rightCutOccR_mem hy_ne, h⟩
  obtain ⟨lz, hlz_mem, hsz⟩ : ∃ lz ∈ rightCutOccs E z,
      E.tgt.extract E.rightCut (rightCutOccR E x + x.length) =
        E.tgt.extract E.rightCut (lz + z.length) := by
    rcases hsuf_z with h | h
    · exact ⟨rightCutOccL E z, rightCutOccL_mem hz_ne, h⟩
    · exact ⟨rightCutOccR E z, rightCutOccR_mem hz_ne, h⟩
  have hend_y := end_eq_of_rightCutSuffix_eq hxL_mem hly_mem hsy
  have hend_z := end_eq_of_rightCutSuffix_eq hxR_mem hlz_mem hsz
  have ⟨hxL_pos, hax_suf⟩ := cons_isSuffix_of_end_eq_lt
    (mem_rightCutOccs.mp hxL_mem).1 (mem_rightCutOccs.mp hly_mem).1 hend_y hlen_y
  have ⟨hxR_pos, hcx_suf⟩ := cons_isSuffix_of_end_eq_lt
    (mem_rightCutOccs.mp hxR_mem).1 (mem_rightCutOccs.mp hlz_mem).1 hend_z hlen_z
  have hxL_le := occPositions_le (mem_rightCutOccs.mp hxL_mem).1
  have hxR_le := occPositions_le (mem_rightCutOccs.mp hxR_mem).1
  set a := E.tgt[rightCutOccL E x - 1]'(by omega)
  set c := E.tgt[rightCutOccR E x - 1]'(by omega)
  have hax_src : a :: x <:+: E.src := hax_suf.isInfix.trans (lemma_exist1 hy)
  have hcx_src : c :: x <:+: E.src := hcx_suf.isInfix.trans (lemma_exist1 hz)
  -- Since x is Type (iv) or (v), isLeftMaxOn holds; since 0 < xL, a ≠ c!
  have hlm : isLeftMaxOn E.tgt (rightCutOccs E x) :=
    (classifyCrossingType_type45_iff.mp htype).2
  have hne_opt := left_ext_ne_of_isLeftMaxOn_pos hx_ne
    (fun l hl ↦ (mem_rightCutOccs.mp hl).1)
    (fun l₁ h1 l₂ h2 ↦ rightCutOccs_diam E x h1 h2)
    hlm (by rwa [← rightCutOccL_eq_min' hx_ne])
  rw [← rightCutOccL_eq_min' hx_ne, ← rightCutOccR_eq_max' hx_ne,
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hne_opt
  have hac : a ≠ c := fun heq ↦ hne_opt (congrArg some heq)
  apply not_isLeftMaximal_of_mem_n1UnionN3A hx
  refine ⟨lemma_exist1 hx, Or.inr ?_⟩
  exact Finset.one_lt_card.mpr ⟨a, mem_leftExtFinset.mpr hax_src,
    c, mem_leftExtFinset.mpr hcx_src, hac⟩

/-! ### Definition 5 (`def:U_x`) and Lemmas 4–6 (`lem:U_x`, `lem:U_xU_y`, `lem:dt1`) -/

/-- Whether a longer string in $\mathsf{N}_1 \cup \mathsf{N}_{3\mathrm{A}}$ matches the left
right-cut suffix $S_{x_L}$. -/
def hasLongerMatchingSuffixL (E : SingleEdit α) (x : List α) : Bool :=
  decide (∃ y ∈ newN1 E ∪ newN3A E, x.length < y.length ∧
    (rightCutSuffixL E x = rightCutSuffixL E y ∨
      rightCutSuffixL E x = rightCutSuffixR E y))

/-- The associated right-cut crossing occurrence $x_G$ ($G \in \{L, R\}$) for
$x \in \mathsf{N}_1 \cup \mathsf{N}_{3\mathrm{A}}$. -/
def chosenOccU (E : SingleEdit α) (x : List α) : ℕ :=
  match classifyCrossingType E.tgt x (rightCutOccs E x) with
  | .type4 | .type5 =>
    if hasLongerMatchingSuffixL E x then rightCutOccR E x else rightCutOccL E x
  | _ => rightCutOccL E x

/-- The associated right-cut suffix $S_{x_G}$ for
$x \in \mathsf{N}_1 \cup \mathsf{N}_{3\mathrm{A}}$. -/
def chosenSuffixU (E : SingleEdit α) (x : List α) : List α :=
  E.tgt.extract E.rightCut (chosenOccU E x + x.length)

/-- **Definition 5 (`def:U_x`)**: $U(x) = \mathsf{lexp}_T(S_{x_G})$ for
$x \in \mathsf{N}_1 \cup \mathsf{N}_{3\mathrm{A}}$. -/
noncomputable def mapU (E : SingleEdit α) (x : List α) : List α :=
  lexp E.src (chosenSuffixU E x)

theorem chosenOccU_mem {E : SingleEdit α} {x : List α} (hx : x ∈ newN1 E ∪ newN3A E) :
    chosenOccU E x ∈ rightCutOccs E x := by
  have hne := rightCutOccs_nonempty_of_mem_n1UnionN3A hx
  unfold chosenOccU
  cases classifyCrossingType E.tgt x (rightCutOccs E x) <;>
    simp only [rightCutOccL_mem hne]
  · split_ifs <;> simp [rightCutOccL_mem hne, rightCutOccR_mem hne]
  · split_ifs <;> simp [rightCutOccL_mem hne, rightCutOccR_mem hne]

private theorem chosenSuffixU_eq_L_or_R (E : SingleEdit α) (x : List α) :
    chosenSuffixU E x = rightCutSuffixL E x ∨ chosenSuffixU E x = rightCutSuffixR E x := by
  unfold chosenSuffixU chosenOccU rightCutSuffixL rightCutSuffixR
  cases classifyCrossingType E.tgt x (rightCutOccs E x) <;> simp only [true_or]
  · split_ifs <;> simp
  · split_ifs <;> simp

private theorem chosenSuffixU_inj {E : SingleEdit α} {x y : List α}
    (hx : x ∈ newN1 E ∪ newN3A E) (hy : y ∈ newN1 E ∪ newN3A E) (hne : x ≠ y) :
    chosenSuffixU E x ≠ chosenSuffixU E y := by
  intro heq
  have hx_mem := chosenOccU_mem hx
  have hy_mem := chosenOccU_mem hy
  have hend := end_eq_of_rightCutSuffix_eq hx_mem hy_mem heq
  by_cases hlen : x.length = y.length
  · have hocc_x := (mem_rightCutOccs.mp hx_mem).1
    have hocc_y := (mem_rightCutOccs.mp hy_mem).1
    have hstart : chosenOccU E x = chosenOccU E y := by omega
    have hxy : x = y := by
      rw [← occPositions_eq_extract hocc_x, ← occPositions_eq_extract hocc_y, hstart, hlen]
    exact hne hxy
  · have hlt_or : x.length < y.length ∨ y.length < x.length := by omega
    have haux : ∀ {u v : List α}, u ∈ newN1 E ∪ newN3A E → v ∈ newN1 E ∪ newN3A E →
        u.length < v.length → chosenSuffixU E u = chosenSuffixU E v → False := by
      intro u v hu hv huv heq'
      have hv_lr := chosenSuffixU_eq_L_or_R E v
      have hmatch_u : chosenSuffixU E u = rightCutSuffixL E v ∨
          chosenSuffixU E u = rightCutSuffixR E v := by
        rcases hv_lr with h | h <;> rw [heq', h] <;> simp
      cases htp : classifyCrossingType E.tgt u (rightCutOccs E u) with
      | type1 | type2 | type3 =>
        have hch : chosenSuffixU E u = rightCutSuffixL E u := by
          simp [chosenSuffixU, chosenOccU, htp, rightCutSuffixL]
        rw [hch] at hmatch_u
        exact lemma_sp123 hu (by simp [htp]) ⟨v, hv, huv, hmatch_u⟩
      | type4 | type5 =>
        by_cases hlong : hasLongerMatchingSuffixL E u = true
        · have hch : chosenSuffixU E u = rightCutSuffixR E u := by
            simp [chosenSuffixU, chosenOccU, htp, hlong, rightCutSuffixR]
          rw [hch] at hmatch_u
          have hL : ∃ w ∈ newN1 E ∪ newN3A E, u.length < w.length ∧
              (rightCutSuffixL E u = rightCutSuffixL E w ∨
                rightCutSuffixL E u = rightCutSuffixR E w) := by
            simpa [hasLongerMatchingSuffixL] using hlong
          exact lemma_sp45 hu (by simp [htp]) ⟨hL, ⟨v, hv, huv, hmatch_u⟩⟩
        · have hch : chosenSuffixU E u = rightCutSuffixL E u := by
            simp [chosenSuffixU, chosenOccU, htp, hlong, rightCutSuffixL]
          rw [hch] at hmatch_u
          have htrue : hasLongerMatchingSuffixL E u = true := by
            simp only [hasLongerMatchingSuffixL, decide_eq_true_eq]
            exact ⟨v, hv, huv, hmatch_u⟩
          exact hlong htrue
    rcases hlt_or with hxy | hyx
    · exact haux hx hy hxy heq
    · exact haux hy hx hyx heq.symm

/-- **Lemma 4 (`lem:U_x`)**: For every $x \in \mathsf{N}_1 \cup \mathsf{N}_{3\mathrm{A}}$,
$U(x) \in \mathsf{M}(T)$. -/
theorem lemma_U_mem {E : SingleEdit α} {x : List α} (hx : x ∈ newN1 E ∪ newN3A E) :
    mapU E x ∈ maxSubstrFinset E.src := by
  rw [mem_maxSubstrFinset, mapU]
  apply isMaximalSubstring_lexp
  have hch_mem := chosenOccU_mem hx
  set lG := chosenOccU E x
  set S := E.tgt.extract E.rightCut (lG + x.length)
  change IsRightMaximal E.src S
  have ⟨hS_suf, hS_prefR, hS_inf, hS_len⟩ := rightCutSuffix_props hch_mem
  rcases Finset.mem_union.mp hx with h1 | h3a
  · -- Case (a): x ∈ N1 ⊆ RightM(T)
    exact isRightMaximal_of_suffix_of_isRightMaximal hS_suf (mem_newN1.mp h1).2
  · -- x ∈ N3A
    obtain ⟨h3, hnot3b⟩ := mem_newN3A.mp h3a
    obtain ⟨hN, hnotRM_src, hnotLM_src⟩ := mem_newN3.mp h3
    obtain ⟨hM_tgt, _, _⟩ := mem_newMaxRepeats.mp hN
    have hlG_occ := (mem_rightCutOccs.mp hch_mem).1
    have hlG_ge := (mem_rightCutOccs.mp hch_mem).2.2
    have hlG_le := occPositions_le hlG_occ
    -- If lG ends at E.tgt.length, then S = E.right <:+ E.src
    by_cases hend : lG + x.length = E.tgt.length
    · refine ⟨hS_inf, Or.inl ?_⟩
      have hSr : S = E.right := by
        rw [show S = E.tgt.extract E.rightCut E.tgt.length by simp only [S, hend],
          E.extract_ge_rightCut_eq_right le_rfl, Nat.sub_self, E.tgt_length_eq,
          Nat.add_sub_cancel_left, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero,
          List.take_length]
      rw [hSr]
      exact E.right_isSuffix_src
    · -- Otherwise a = E.tgt[lG + x.length] follows S in E.right, so S ++ [a] <:+: E.src
      have hlt_G : lG + x.length < E.tgt.length := by omega
      set a := E.tgt[lG + x.length]'hlt_G
      have hSa_src : S ++ [a] <:+: E.src := by
        have hcat : E.tgt.extract E.rightCut (lG + x.length + 1) = S ++ [a] := by
          rw [← List.extract_append_extract E.tgt hlG_ge (by omega),
            List.extract_eq_singleton (List.getElem?_eq_getElem hlt_G)]
        rw [← hcat]
        exact extract_isInfix_src_of_rightCut_le E le_rfl
      -- Helper: any suffix-occ or right-ext b ≠ a from a non-leftCut occ gives S ∈ RightM(T)
      have h_from_non_leftCut :
          (∃ l ∈ occPositions E.tgt x, l ∉ leftCutOccs E x ∧
            (l + x.length = E.tgt.length ∨ ∃ b, b ≠ a ∧ E.tgt[l + x.length]? = some b)) →
          IsRightMaximal E.src S := by
        rintro ⟨l, hl, hnlc, hdisj⟩
        have hpres := rightExt_src_of_not_leftCut hl hnlc
        rcases hdisj with hsuf | ⟨b, hba, hgb⟩
        · exact ⟨hS_inf, Or.inl (hS_suf.trans (hpres.2.1 hsuf))⟩
        · have hxb : x ++ [b] <:+: E.src := hpres.2.2 b hgb
          have hSb : S ++ [b] <:+: E.src := by
            rcases hS_suf with ⟨u, hu⟩
            rw [← hu, List.append_assoc] at hxb
            exact (List.suffix_append u (S ++ [b])).isInfix.trans hxb
          exact ⟨hS_inf, Or.inr (Finset.one_lt_card.mpr
            ⟨a, mem_rightExtFinset.mpr hSa_src, b, mem_rightExtFinset.mpr hSb, hba.symm⟩)⟩
      -- Helper: any rightCut occ l' ≥ lG that is a suffix or followed by b ≠ a gives S ∈ RightM(T)
      have h_from_ge_rightCut :
          (∃ l' ∈ rightCutOccs E x, lG ≤ l' ∧
            (l' + x.length = E.tgt.length ∨ ∃ b, b ≠ a ∧ E.tgt[l' + x.length]? = some b)) →
          IsRightMaximal E.src S := by
        rintro ⟨l', hl', hge_l, hdisj⟩
        have hl'_occ := (mem_rightCutOccs.mp hl').1
        have hl'_le := occPositions_le hl'_occ
        have hS_len_le : S.length ≤ x.length := hS_suf.length_le
        have hS_at_l' : E.tgt.extract (l' + x.length - S.length) (l' + x.length) = S := by
          have h1' : (E.tgt.extract l' (l' + x.length)).extract (x.length - S.length) x.length =
              E.tgt.extract (l' + (x.length - S.length)) (l' + x.length) :=
            List.extract_extract E.tgt (by omega)
          rw [occPositions_eq_extract hl'_occ] at h1'
          have h2' : x.extract (x.length - S.length) x.length = S := by
            rcases hS_suf with ⟨u, hu⟩
            have hlen_x : x.length = u.length + S.length := by
              rw [← hu, List.length_append]
            rw [List.extract_eq_take_drop,
              show x.length - S.length = u.length by omega,
              show x.length - u.length = S.length by omega,
              ← hu, List.drop_left, List.take_length]
          rw [h2'] at h1'
          rw [show l' + x.length - S.length = l' + (x.length - S.length) by omega]
          exact h1'.symm
        have hS_len' : S.length = lG + x.length - E.rightCut := hS_len
        have hstart_ge : E.rightCut ≤ l' + x.length - S.length := by omega
        rcases hdisj with hsuf | ⟨b, hba, hgb⟩
        · refine ⟨hS_inf, Or.inl ?_⟩
          have hdrop : E.tgt.extract (l' + x.length - S.length) (l' + x.length) =
              E.right.drop (l' + x.length - S.length - E.rightCut) := by
            rw [E.extract_ge_rightCut_eq_right hstart_ge]
            set a0 := l' + x.length - S.length - E.rightCut
            have hb0 : l' + x.length - E.rightCut = E.right.length := by
              have := E.tgt_length_eq; omega
            rw [hb0, List.extract_eq_take_drop,
              show E.right.length - a0 = (E.right.drop a0).length by simp only [List.length_drop],
              List.take_length]
          rw [← hS_at_l', hdrop]
          exact (List.drop_suffix _ E.right).trans E.right_isSuffix_src
        · have hSb_eq :
              E.tgt.extract (l' + x.length - S.length) (l' + x.length + 1) = S ++ [b] := by
            rw [← List.extract_append_extract E.tgt (a := l' + x.length - S.length)
                (b := l' + x.length) (c := l' + x.length + 1) (by omega) (by omega),
              hS_at_l', List.extract_eq_singleton hgb]
          have hSb_src : S ++ [b] <:+: E.src := by
            rw [← hSb_eq]
            exact extract_isInfix_src_of_rightCut_le E hstart_ge
          exact ⟨hS_inf, Or.inr (Finset.one_lt_card.mpr
            ⟨a, mem_rightExtFinset.mpr hSa_src, b, mem_rightExtFinset.mpr hSb_src, hba.symm⟩)⟩
      -- Now check if non-leftCut or ge-rightCut already succeeds; otherwise derive x ∈ N3B!
      by_cases h1_ok : ∃ l ∈ occPositions E.tgt x, l ∉ leftCutOccs E x ∧
          (l + x.length = E.tgt.length ∨ ∃ b, b ≠ a ∧ E.tgt[l + x.length]? = some b)
      · exact h_from_non_leftCut h1_ok
      by_cases h2_ok : ∃ l' ∈ rightCutOccs E x, lG ≤ l' ∧
          (l' + x.length = E.tgt.length ∨ ∃ b, b ≠ a ∧ E.tgt[l' + x.length]? = some b)
      · exact h_from_ge_rightCut h2_ok
      -- Case: if rightCut type is type5, then paper type is type5, so N3A forces a non-paper rext!
      have hx_ne := rightCutOccs_nonempty_of_mem_n1UnionN3A hx
      by_cases hrc_type5 : classifyCrossingType E.tgt x (rightCutOccs E x) = .type5
      · have hrc_spec := classifyCrossingType_eq_type5_iff.mp hrc_type5
        have hsub_rc := rightCutOccs_subset_paperCrossOccs E x
        have hpaper_type5 : classifyCrossingType E.tgt x (paperCrossOccs E x) = .type5 := by
          rw [classifyCrossingType_eq_type5_iff]
          refine ⟨hrc_spec.1.trans (Finset.card_le_card hsub_rc), ?_, ?_⟩
          · rcases hrc_spec.2.1 with h0 | hc
            · exact Or.inl (hsub_rc h0)
            · right
              have hsub_le : leftExtsOf E.tgt (rightCutOccs E x) ⊆
                  leftExtsOf E.tgt (paperCrossOccs E x) := by
                intro c hc'
                obtain ⟨l, hl, hpos, hget⟩ := mem_leftExtsOf.mp hc'
                exact mem_leftExtsOf.mpr ⟨l, hsub_rc hl, hpos, hget⟩
              exact hc.trans (Finset.card_le_card hsub_le)
          · rcases hrc_spec.2.2 with ⟨l, hl, hsf⟩ | hc
            · exact Or.inl ⟨l, hsub_rc hl, hsf⟩
            · right
              have hsub_re : rightExtsOf E.tgt x (rightCutOccs E x) ⊆
                  rightExtsOf E.tgt x (paperCrossOccs E x) := by
                intro c hc'
                obtain ⟨l, hl, hget⟩ := mem_rightExtsOf.mp hc'
                exact mem_rightExtsOf.mpr ⟨l, hsub_rc hl, hget⟩
              exact hc.trans (Finset.card_le_card hsub_re)
        have hnot_sub : ¬ rightExtFinset E.tgt x ⊆ rightExtsOf E.tgt x (paperCrossOccs E x) :=
          fun hsub ↦ hnot3b (mem_newN3B.mpr ⟨h3, hpaper_type5, hsub⟩)
        rw [Finset.not_subset] at hnot_sub
        obtain ⟨b, hb_in, hb_not⟩ := hnot_sub
        obtain ⟨l, hl⟩ := isInfix_iff_occPositions_nonempty.mp (mem_rightExtFinset.mp hb_in)
        obtain ⟨hwl, hget⟩ := occPositions_concat.mp hl
        have hba : b ≠ a := by
          rintro rfl
          exact hb_not (mem_rightExtsOf.mpr ⟨lG, hsub_rc hch_mem, List.getElem?_eq_getElem hlt_G⟩)
        have hnlc : l ∉ leftCutOccs E x := fun hlc ↦
          hb_not (mem_rightExtsOf.mpr ⟨l, leftCutOccs_subset_paperCrossOccs E x hlc, hget⟩)
        exact h_from_non_leftCut ⟨l, hwl, hnlc, Or.inr ⟨b, hba, hget⟩⟩
      · -- Otherwise, we must have lG = rightCutOccL E x (or if type4, ¬ isRightMaxOn rightCutOccs!)
        -- In fact, in ALL remaining cases, NO rightCutOcc has suffix or right-ext ≠ a!
        have hno_rc_other : ∀ l' ∈ rightCutOccs E x,
            l' + x.length ≠ E.tgt.length ∧ ∀ b, E.tgt[l' + x.length]? = some b → b = a := by
          intro l' hl'
          by_cases hge : lG ≤ l'
          · constructor
            · intro hsf; exact h2_ok ⟨l', hl', hge, Or.inl hsf⟩
            · intro b hgb; by_contra hba; exact h2_ok ⟨l', hl', hge, Or.inr ⟨b, hba, hgb⟩⟩
          · -- l' < lG implies lG ≠ rightCutOccL, so type must be type4 (since ≠ type5)
            have htp4 : classifyCrossingType E.tgt x (rightCutOccs E x) = .type4 := by
              have hne_L : lG ≠ rightCutOccL E x := by
                have := Finset.min'_le (rightCutOccs E x) l' hl'
                rw [← rightCutOccL_eq_min' hx_ne] at this
                omega
              cases htp : classifyCrossingType E.tgt x (rightCutOccs E x) with
              | type4 => rfl
              | type5 => exact absurd htp hrc_type5
              | type1 | type2 | type3 =>
                exfalso; apply hne_L
                simp [lG, chosenOccU, htp]
            have hnot_rm : ¬ isRightMaxOn E.tgt x (rightCutOccs E x) :=
              not_isRightMaxOn_of_classifyCrossingType_eq_type4 htp4
            have ⟨_, hall⟩ := all_right_ext_eq_of_not_isRightMaxOn hx_ne
              (fun l hl ↦ (mem_rightCutOccs.mp hl).1) hnot_rm
            obtain ⟨hlt', heq'⟩ := hall l' hl'
            obtain ⟨_, heqG⟩ := hall lG hch_mem
            rw [List.getElem?_eq_getElem hlt_G] at heqG
            have heq_a : E.tgt[l' + x.length]? = some a := heq'.trans heqG.symm
            refine ⟨by omega, fun b hgb ↦ Option.some.inj (hgb.symm.trans heq_a)⟩
        -- Since x ∈ RightM(T'), there is SOME occurrence l* of x in T' that is suffix or has b ≠ a
        obtain ⟨lstar, hlstar_occ, hstar_prop⟩ :
            ∃ lstar ∈ occPositions E.tgt x,
              lstar + x.length = E.tgt.length ∨
                ∃ b, b ≠ a ∧ E.tgt[lstar + x.length]? = some b := by
          rcases hM_tgt.2.2 with hsuf | hcard
          · obtain ⟨hlen, hl⟩ := suffix_mem_occPositions_iff.mpr hsuf
            exact ⟨E.tgt.length - x.length, hl, Or.inl (by omega)⟩
          · obtain ⟨b, hb_mem, hba⟩ :=
              Finset.exists_mem_ne (by omega : 1 < (rightExtFinset E.tgt x).card) a
            obtain ⟨l, hl⟩ := isInfix_iff_occPositions_nonempty.mp (mem_rightExtFinset.mp hb_mem)
            obtain ⟨hwl, hget⟩ := occPositions_concat.mp hl
            exact ⟨l, hwl, Or.inr ⟨b, hba, hget⟩⟩
        -- lstar is in leftCutOccs E x (by ¬ h1_ok) and NOT in rightCutOccs E x (by hno_rc_other)
        have hlstar_lc : lstar ∈ leftCutOccs E x := by
          by_contra hnlc
          exact h1_ok ⟨lstar, hlstar_occ, hnlc, hstar_prop⟩
        have hlstar_nrc : lstar ∉ rightCutOccs E x := by
          intro hrc
          obtain ⟨hns, hall_a'⟩ := hno_rc_other lstar hrc
          rcases hstar_prop with hsf | ⟨b, hba, hgb⟩
          · exact hns hsf
          · exact hba (hall_a' b hgb)
        -- Now prove x ∈ newN3B E for contradiction!
        exfalso
        apply hnot3b
        rw [mem_newN3B]
        refine ⟨h3, ?_, ?_⟩
        · -- Paper Type (v)
          rw [classifyCrossingType_eq_type5_iff]
          have hlstar_p : lstar ∈ paperCrossOccs E x :=
            leftCutOccs_subset_paperCrossOccs E x hlstar_lc
          have hlG_p : lG ∈ paperCrossOccs E x :=
            rightCutOccs_subset_paperCrossOccs E x hch_mem
          have hne_star_G : lstar ≠ lG := fun h ↦ hlstar_nrc (h ▸ hch_mem)
          refine ⟨Finset.one_lt_card.mpr ⟨lstar, hlstar_p, lG, hlG_p, hne_star_G⟩, ?_, ?_⟩
          · -- isLeftMaxOn E.tgt (paperCrossOccs E x)
            have hpres := leftExt_src_of_not_rightCut hlstar_occ hlstar_nrc
            have hlstar_pos : 0 < lstar := by
              by_contra h0
              have h0' : lstar = 0 := by omega
              exact hnotLM_src ⟨hpres.1, Or.inl (hpres.2.1 h0')⟩
            have hlstar_le := occPositions_le hlstar_occ
            set u := E.tgt[lstar - 1]'(by omega)
            have hux_src : u :: x <:+: E.src :=
              hpres.2.2 u hlstar_pos (List.getElem?_eq_getElem (by omega))
            -- Since x ∈ LeftM(T'), either x <+: T' (at a rightCut occ) or ∃ v ≠ u with v :: x
            rcases hM_tgt.1.2 with hpref | hcard
            · left
              have h0 := zero_mem_occPositions_iff.mpr hpref
              by_cases h0_rc : 0 ∈ rightCutOccs E x
              · exact rightCutOccs_subset_paperCrossOccs E x h0_rc
              · exact absurd ⟨(leftExt_src_of_not_rightCut h0 h0_rc).1,
                  Or.inl ((leftExt_src_of_not_rightCut h0 h0_rc).2.1 rfl)⟩ hnotLM_src
            · right
              obtain ⟨v, hv_mem, hvu⟩ :=
                Finset.exists_mem_ne (by omega : 1 < (leftExtFinset E.tgt x).card) u
              obtain ⟨lv, hlv⟩ := isInfix_iff_occPositions_nonempty.mp (mem_leftExtFinset.mp hv_mem)
              obtain ⟨_, hgv, hwv⟩ := occPositions_cons.mp hlv
              have hlv_rc : lv + 1 ∈ rightCutOccs E x := by
                by_contra hnrc
                have hvx_src : v :: x <:+: E.src :=
                  (leftExt_src_of_not_rightCut hwv hnrc).2.2 v (Nat.succ_pos lv)
                    (by simpa using hgv)
                exact hnotLM_src ⟨hpres.1, Or.inr (Finset.one_lt_card.mpr
                  ⟨u, mem_leftExtFinset.mpr hux_src,
                    v, mem_leftExtFinset.mpr hvx_src, hvu.symm⟩)⟩
              have hu_in : u ∈ leftExtsOf E.tgt (paperCrossOccs E x) :=
                mem_leftExtsOf.mpr
                  ⟨lstar, hlstar_p, hlstar_pos, List.getElem?_eq_getElem (by omega)⟩
              have hv_in : v ∈ leftExtsOf E.tgt (paperCrossOccs E x) :=
                mem_leftExtsOf.mpr ⟨lv + 1, rightCutOccs_subset_paperCrossOccs E x hlv_rc,
                  Nat.succ_pos lv, by simpa using hgv⟩
              exact Finset.one_lt_card.mpr ⟨u, hu_in, v, hv_in, hvu.symm⟩
          · -- isRightMaxOn E.tgt x (paperCrossOccs E x)
            rcases hstar_prop with hsf | ⟨b, hba, hgb⟩
            · exact Or.inl ⟨lstar, hlstar_p, hsf⟩
            · right
              have ha_in : a ∈ rightExtsOf E.tgt x (paperCrossOccs E x) :=
                mem_rightExtsOf.mpr ⟨lG, hlG_p, List.getElem?_eq_getElem hlt_G⟩
              have hb_in : b ∈ rightExtsOf E.tgt x (paperCrossOccs E x) :=
                mem_rightExtsOf.mpr ⟨lstar, hlstar_p, hgb⟩
              exact Finset.one_lt_card.mpr ⟨a, ha_in, b, hb_in, hba.symm⟩
        · -- Every right-extension of x in T' comes from paperCrossOccs E x
          intro c hc
          obtain ⟨l, hl⟩ := isInfix_iff_occPositions_nonempty.mp (mem_rightExtFinset.mp hc)
          obtain ⟨hwl, hget⟩ := occPositions_concat.mp hl
          by_cases hlc : l ∈ leftCutOccs E x
          · exact mem_rightExtsOf.mpr ⟨l, leftCutOccs_subset_paperCrossOccs E x hlc, hget⟩
          · have hca : c = a := by
              by_contra hne
              exact h1_ok ⟨l, hwl, hlc, Or.inr ⟨c, hne, hget⟩⟩
            subst hca
            exact mem_rightExtsOf.mpr
              ⟨lG, rightCutOccs_subset_paperCrossOccs E x hch_mem, List.getElem?_eq_getElem hlt_G⟩

/-- **Lemma 5 (`lem:U_xU_y`)**: For distinct $x, y \in \mathsf{N}_1 \cup \mathsf{N}_{3\mathrm{A}}$,
$U(x) \ne U(y)$. -/
theorem lemma_U_inj {E : SingleEdit α} {x y : List α}
    (hx : x ∈ newN1 E ∪ newN3A E) (hy : y ∈ newN1 E ∪ newN3A E) (hne : x ≠ y) :
    mapU E x ≠ mapU E y := by
  intro heq
  have hSx_ne_Sy : chosenSuffixU E x ≠ chosenSuffixU E y := chosenSuffixU_inj hx hy hne
  have ⟨_, hSx_prefR, hSx_inf, _⟩ := rightCutSuffix_props (chosenOccU_mem hx)
  have ⟨_, hSy_prefR, hSy_inf, _⟩ := rightCutSuffix_props (chosenOccU_mem hy)
  change chosenSuffixU E x <+: E.right at hSx_prefR
  change chosenSuffixU E y <+: E.right at hSy_prefR
  have hlen_ne : (chosenSuffixU E x).length ≠ (chosenSuffixU E y).length := by
    intro hlen
    rcases hSx_prefR with ⟨tx, htx⟩
    rcases hSy_prefR with ⟨ty, hty⟩
    have h1 : chosenSuffixU E x = E.right.take (chosenSuffixU E x).length := by
      rw [← htx, List.take_left]
    have h2 : chosenSuffixU E y = E.right.take (chosenSuffixU E y).length := by
      rw [← hty, List.take_left]
    exact hSx_ne_Sy (by rw [h1, h2, hlen])
  have haux : ∀ {u v : List α}, u ∈ newN1 E ∪ newN3A E → v ∈ newN1 E ∪ newN3A E →
      (chosenSuffixU E u).length < (chosenSuffixU E v).length →
      mapU E u = mapU E v → False := by
    intro u v hu hv hlt heq'
    set Su := chosenSuffixU E u
    set Sv := chosenSuffixU E v
    have ⟨_, hSu_prefR, hSu_inf, _⟩ := rightCutSuffix_props (chosenOccU_mem hu)
    have ⟨_, hSv_prefR, hSv_inf, _⟩ := rightCutSuffix_props (chosenOccU_mem hv)
    change Su <+: E.right at hSu_prefR
    change Su <:+: E.src at hSu_inf
    change Sv <+: E.right at hSv_prefR
    change Sv <:+: E.src at hSv_inf
    have hSu_pref_Sv : Su <+: Sv := by
      rcases hSu_prefR with ⟨tu, htu⟩
      rcases hSv_prefR with ⟨tv, htv⟩
      have h1 : Su = E.right.take Su.length := by rw [← htu, List.take_left]
      have h2 : Sv = E.right.take Sv.length := by rw [← htv, List.take_left]
      rw [h1, h2]
      have : E.right.take Su.length = (E.right.take Sv.length).take Su.length := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [this]
      exact List.take_prefix _ _
    obtain ⟨A, hA⟩ := isSuffix_lexp hSu_inf
    obtain ⟨B, hB⟩ := isSuffix_lexp hSv_inf
    have hAB_eq : A ++ Su = B ++ Sv := by
      rw [hA, hB]; exact heq'
    have hB_lt_A : B.length < A.length := by
      have := congrArg List.length hAB_eq
      simp only [List.length_append] at this
      omega
    have hBv_lm : IsLeftMaximal E.src (B ++ Sv) := by
      rw [hB]; exact lexp_isLeftMaximal hSv_inf
    have hBu_pref : B ++ Su <+: B ++ Sv := by
      rcases hSu_pref_Sv with ⟨w, hw⟩
      exact ⟨w, by rw [← hw, List.append_assoc]⟩
    have hBu_lm : IsLeftMaximal E.src (B ++ Su) :=
      isLeftMaximal_of_prefix_of_isLeftMaximal hBu_pref hBv_lm
    have hmin := (lexp_isSuffix_of_isLeftMaximal hBu_lm).length_le
    rw [← hA] at hmin
    simp only [List.length_append] at hmin
    omega
  rcases Nat.lt_or_gt_of_ne hlen_ne with hlt | hgt
  · exact haux hx hy hlt heq
  · exact haux hy hx hgt heq.symm

/-- **Lemma 6 (`lem:dt1`)**: $\sum_{x \in \mathsf{N}_1 \cup \mathsf{N}_{3\mathrm{A}}}
\mathsf{d}_{T'}(x) \le 3\mathsf{e}(T) + 2$. -/
theorem lemma_dt1 (E : SingleEdit α) :
    ∑ x ∈ newN1 E ∪ newN3A E, outDeg E.tgt x ≤ 3 * cdawgSize E.src + 2 := by
  set S1 := newN1 E ∪ newN3A E
  have hpoint : ∀ x ∈ S1,
      outDeg E.tgt x ≤ 3 * outDeg E.src (mapU E x) + (if mapU E x = E.src then 2 else 0) := by
    intro x hx
    have ⟨hS_suf, _, hS_inf, _⟩ := rightCutSuffix_props (chosenOccU_mem hx)
    change chosenSuffixU E x <:+ x at hS_suf
    change chosenSuffixU E x <:+: E.src at hS_inf
    have hd_x_le : outDeg E.src x ≤ outDeg E.src (mapU E x) := by
      rw [mapU, outDeg_lexp hS_inf]
      exact outDeg_le_of_suffix hS_suf
    have hd_tgt : outDeg E.tgt x ≤ outDeg E.src (mapU E x) + 2 :=
      (outDeg_tgt_le_add_two E x).trans (Nat.add_le_add_right hd_x_le 2)
    split_ifs with heq
    · omega
    · have h1 : 1 ≤ outDeg E.src (mapU E x) :=
        one_le_outDeg_of_isMaximalSubstring_ne (mem_maxSubstrFinset.mp (lemma_U_mem hx)) heq
      omega
  have hsum_le : ∑ x ∈ S1, outDeg E.tgt x ≤
      ∑ x ∈ S1, (3 * outDeg E.src (mapU E x) + (if mapU E x = E.src then 2 else 0)) :=
    Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
  have hinj : Set.InjOn (mapU E) (S1 : Set (List α)) :=
    fun x hx y hy hxy ↦ by_contra fun hne ↦ lemma_U_inj hx hy hne hxy
  have himg_sub : S1.image (mapU E) ⊆ maxSubstrFinset E.src := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact lemma_U_mem hx
  have hsum_U : ∑ x ∈ S1, outDeg E.src (mapU E x) ≤ cdawgSize E.src := by
    rw [cdawgSize_eq_sum,
      ← Finset.sum_image (f := outDeg E.src) (fun x hx y hy hxy ↦ hinj hx hy hxy)]
    exact Finset.sum_le_sum_of_subset (f := outDeg E.src) himg_sub
  have hbonus : ∑ x ∈ S1, (if mapU E x = E.src then 2 else 0) ≤ 2 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, Nat.add_zero, Finset.sum_const, Nat.nsmul_eq_mul]
    have hcard : (S1.filter fun x ↦ mapU E x = E.src).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      exact hinj hx.1 hy.1 (hx.2.trans hy.2.symm)
    omega
  omega

end Papers.arxiv_2502_05915
