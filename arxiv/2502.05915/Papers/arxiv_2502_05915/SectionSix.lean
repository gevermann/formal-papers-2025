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
# Section 6: Upper Bound for Total Out-Degrees on $\mathsf{N}_{3\mathrm{B}}$

This module formalizes Section 6 of Rikuya Hamai, Hiroto Fujimaru, and Shunsuke Inenaga,
*Constant sensitivity on the CDAWGs* (`arXiv:2502.05915`, `main.tex`).

## Main definitions

* `paperCrossOccL`, `paperCrossOccR`, `n3BPrefixR`, `n3BSuffixL`: extremal paper crossing
  occurrences $x_L, x_R$ and their parts $P_{x_R}, S_{x_L}$.
* `middleJ`: the string $J_x$ obtained by removing $P_{x_R}$ and $S_{x_L}$ from $x$, satisfying
  $x = P_{x_R} J_x S_{x_L}$ (Definition 7).
* `mapK`: $K(x) = \mathsf{lexp}_T(\mathsf{rexp}_T(J_x)) = \mathsf{rexp}_T(\mathsf{lexp}_T(J_x))$
  (Definition~\ref{def:K_x}).

## Main results

* `middleJ_decomp`: $P_{x_R} J_x S_{x_L} = x$.
* `lemma_J_inj`: $J_x \ne J_y$ for distinct $x, y \in \mathsf{N}_{3\mathrm{B}}$ (`lem:J_xJ_y`).
* `lemma_K_mem`, `lemma_K_ne_src`, `lemma_K_inj`: $K$ maps $\mathsf{N}_{3\mathrm{B}}$
  injectively into $\mathsf{M}(T) \setminus \{T\}$ (`lem:K_xK_y`).
* `lemma_dt3`: $\sum_{x \in \mathsf{N}_{3\mathrm{B}}} \mathsf{d}_{T'}(x) \le 2\mathsf{e}(T)$
  (`lem:dt3`).
-/

public section

namespace Papers.arxiv_2502_05915

variable {α : Type*} [DecidableEq α]

/-! ### Extremal paper crossing occurrences and Definition 7 ($J_x$) -/

/-- Leftmost paper crossing occurrence $x_L$ of `x` in `E.tgt` (or `0` if none exists). -/
def paperCrossOccL (E : SingleEdit α) (x : List α) : ℕ :=
  if h : (paperCrossOccs E x).Nonempty then (paperCrossOccs E x).min' h else 0

/-- Rightmost paper crossing occurrence $x_R$ of `x` in `E.tgt` (or `0` if none exists). -/
def paperCrossOccR (E : SingleEdit α) (x : List α) : ℕ :=
  if h : (paperCrossOccs E x).Nonempty then (paperCrossOccs E x).max' h else 0

/-- Prefix $P_{x_R}$ of $x_R$ up to `E.rightCut`. -/
def n3BPrefixR (E : SingleEdit α) (x : List α) : List α :=
  E.tgt.extract (paperCrossOccR E x) E.rightCut

/-- Suffix $S_{x_L}$ of $x_L$ from `E.leftCut`. -/
def n3BSuffixL (E : SingleEdit α) (x : List α) : List α :=
  E.tgt.extract E.leftCut (paperCrossOccL E x + x.length)

/-- **Definition 7**: For $x \in \mathsf{N}_{3\mathrm{B}}$, $J_x$ is the substring obtained by
removing $P_{x_R}$ from the front and $S_{x_L}$ from the back of $x$, so
$x = P_{x_R} J_x S_{x_L}$. -/
def middleJ (E : SingleEdit α) (x : List α) : List α :=
  x.extract (n3BPrefixR E x).length (x.length - (n3BSuffixL E x).length)

/-- **Definition 8 (`def:K_x`)**: $K(x) = \mathsf{lexp}_T(\mathsf{rexp}_T(J_x))$. -/
noncomputable def mapK (E : SingleEdit α) (x : List α) : List α :=
  lexp E.src (rexp E.src (middleJ E x))

theorem paperCrossOccs_card_ge_two_of_mem_n3B {E : SingleEdit α} {x : List α}
    (hx : x ∈ newN3B E) : 2 ≤ (paperCrossOccs E x).card :=
  (classifyCrossingType_eq_type5_iff.mp (mem_newN3B.mp hx).2.1).1

theorem paperCrossOccs_nonempty_of_mem_n3B {E : SingleEdit α} {x : List α}
    (hx : x ∈ newN3B E) : (paperCrossOccs E x).Nonempty :=
  Finset.card_pos.mp (by have := paperCrossOccs_card_ge_two_of_mem_n3B hx; omega)

theorem paperCrossOccL_eq_min' {E : SingleEdit α} {x : List α}
    (h : (paperCrossOccs E x).Nonempty) :
    paperCrossOccL E x = (paperCrossOccs E x).min' h := by
  simp [paperCrossOccL, h]

theorem paperCrossOccR_eq_max' {E : SingleEdit α} {x : List α}
    (h : (paperCrossOccs E x).Nonempty) :
    paperCrossOccR E x = (paperCrossOccs E x).max' h := by
  simp [paperCrossOccR, h]

theorem paperCrossOccL_mem {E : SingleEdit α} {x : List α} (h : (paperCrossOccs E x).Nonempty) :
    paperCrossOccL E x ∈ paperCrossOccs E x := by
  rw [paperCrossOccL_eq_min' h]; exact Finset.min'_mem _ h

theorem paperCrossOccR_mem {E : SingleEdit α} {x : List α} (h : (paperCrossOccs E x).Nonempty) :
    paperCrossOccR E x ∈ paperCrossOccs E x := by
  rw [paperCrossOccR_eq_max' h]; exact Finset.max'_mem _ h

theorem paperCrossOccL_lt_paperCrossOccR {E : SingleEdit α} {x : List α} (hx : x ∈ newN3B E) :
    paperCrossOccL E x < paperCrossOccR E x := by
  have hne := paperCrossOccs_nonempty_of_mem_n3B hx
  have hcard2 := paperCrossOccs_card_ge_two_of_mem_n3B hx
  have hle : paperCrossOccL E x ≤ paperCrossOccR E x := by
    rw [paperCrossOccL_eq_min' hne, paperCrossOccR_eq_max' hne]
    exact Finset.min'_le _ _ (Finset.max'_mem _ hne)
  by_contra hge
  have heq : (paperCrossOccs E x).min' hne = (paperCrossOccs E x).max' hne := by
    rw [← paperCrossOccL_eq_min' hne, ← paperCrossOccR_eq_max' hne]; omega
  have hcard1 : (paperCrossOccs E x).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    have := Finset.min'_le _ a ha
    have := Finset.le_max' _ a ha
    have := Finset.min'_le _ b hb
    have := Finset.le_max' _ b hb
    omega
  omega

/-- Structural bounds and decomposition for $x \in \mathsf{N}_{3\mathrm{B}}$:
`x_L` lies on/left of `E.leftCut`, `x_R` reaches `E.rightCut`, `|P_{x_R}| + |S_{x_L}| ≤ |x|`,
and $P_{x_R} J_x S_{x_L} = x$ with $J_x$ appearing both as a suffix of `E.left` and as a prefix of
`E.right`. -/
theorem middleJ_props {E : SingleEdit α} {x : List α} (hx : x ∈ newN3B E) :
    paperCrossOccL E x ≤ E.leftCut ∧
    E.leftCut ≤ paperCrossOccL E x + x.length ∧
    paperCrossOccR E x ≤ E.rightCut ∧
    E.rightCut ≤ paperCrossOccR E x + x.length ∧
    (n3BPrefixR E x).length = E.rightCut - paperCrossOccR E x ∧
    (n3BSuffixL E x).length = paperCrossOccL E x + x.length - E.leftCut ∧
    (n3BPrefixR E x).length + (n3BSuffixL E x).length ≤ x.length ∧
    n3BPrefixR E x ++ middleJ E x ++ n3BSuffixL E x = x ∧
    middleJ E x = E.tgt.extract (E.leftCut - (middleJ E x).length) E.leftCut ∧
    middleJ E x = E.tgt.extract E.rightCut (E.rightCut + (middleJ E x).length) ∧
    middleJ E x <:+ E.left ∧
    middleJ E x <+: E.right := by
  have hne := paperCrossOccs_nonempty_of_mem_n3B hx
  have hlt := paperCrossOccL_lt_paperCrossOccR hx
  obtain ⟨hxL_occ, hxL_leR, hxL_geL⟩ := mem_paperCrossOccs.mp (paperCrossOccL_mem hne)
  obtain ⟨hxR_occ, hxR_leR, hxR_geL⟩ := mem_paperCrossOccs.mp (paperCrossOccR_mem hne)
  have hxL_end := occPositions_le hxL_occ
  have hxR_end := occPositions_le hxR_occ
  have hlr := E.leftCut_le_rightCut
  have hrl := E.rightCut_le_leftCut_add_one
  have hxL_leL : paperCrossOccL E x ≤ E.leftCut := by omega
  have hxR_geR : E.rightCut ≤ paperCrossOccR E x + x.length := by omega
  have hP_len : (n3BPrefixR E x).length = E.rightCut - paperCrossOccR E x := by
    have := E.rightCut_le_tgt_length
    simp only [n3BPrefixR, List.extract_eq_take_drop, List.length_take, List.length_drop]
    omega
  have hS_len : (n3BSuffixL E x).length = paperCrossOccL E x + x.length - E.leftCut := by
    simp only [n3BSuffixL, List.extract_eq_take_drop, List.length_take, List.length_drop]
    omega
  have hsum_le : (n3BPrefixR E x).length + (n3BSuffixL E x).length ≤ x.length := by omega
  have hP_pref_x : x.extract 0 (n3BPrefixR E x).length = n3BPrefixR E x := by
    have h1 := List.extract_extract E.tgt (a := paperCrossOccR E x)
      (b := paperCrossOccR E x + x.length) (c := 0) (d := (n3BPrefixR E x).length) (by omega)
    rw [occPositions_eq_extract hxR_occ, Nat.add_zero,
      show paperCrossOccR E x + (n3BPrefixR E x).length = E.rightCut by omega] at h1
    exact h1
  have hS_suf_x : x.extract (x.length - (n3BSuffixL E x).length) x.length = n3BSuffixL E x := by
    have h1 := List.extract_extract E.tgt (a := paperCrossOccL E x)
      (b := paperCrossOccL E x + x.length) (c := x.length - (n3BSuffixL E x).length)
      (d := x.length) (by omega)
    rw [occPositions_eq_extract hxL_occ,
      show paperCrossOccL E x + (x.length - (n3BSuffixL E x).length) = E.leftCut by omega] at h1
    exact h1
  have hdecomp : n3BPrefixR E x ++ middleJ E x ++ n3BSuffixL E x = x := by
    rw [← hP_pref_x, ← hS_suf_x, middleJ,
      List.extract_append_extract x (by omega) (by omega),
      List.extract_append_extract x (by omega) (by omega),
      List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, List.take_length]
  have hJ_len :
      (middleJ E x).length = x.length - (n3BPrefixR E x).length - (n3BSuffixL E x).length := by
    have := congrArg List.length hdecomp
    simp only [List.length_append] at this
    omega
  have hJ_left : middleJ E x = E.tgt.extract (E.leftCut - (middleJ E x).length) E.leftCut := by
    have h1 := List.extract_extract E.tgt (a := paperCrossOccL E x)
      (b := paperCrossOccL E x + x.length) (c := (n3BPrefixR E x).length)
      (d := x.length - (n3BSuffixL E x).length) (by omega)
    rw [occPositions_eq_extract hxL_occ] at h1
    have hc1 : paperCrossOccL E x + (n3BPrefixR E x).length = E.leftCut - (middleJ E x).length := by
      omega
    have hd1 : paperCrossOccL E x + (x.length - (n3BSuffixL E x).length) = E.leftCut := by omega
    rw [hc1, hd1] at h1
    exact h1
  have hJ_right : middleJ E x = E.tgt.extract E.rightCut (E.rightCut + (middleJ E x).length) := by
    have h1 := List.extract_extract E.tgt (a := paperCrossOccR E x)
      (b := paperCrossOccR E x + x.length) (c := (n3BPrefixR E x).length)
      (d := x.length - (n3BSuffixL E x).length) (by omega)
    rw [occPositions_eq_extract hxR_occ] at h1
    have hc2 : paperCrossOccR E x + (n3BPrefixR E x).length = E.rightCut := by omega
    have hd2 : paperCrossOccR E x + (x.length - (n3BSuffixL E x).length) =
        E.rightCut + (middleJ E x).length := by omega
    rw [hc2, hd2] at h1
    exact h1
  have hJ_sufL : middleJ E x <:+ E.left := by
    rw [hJ_left, E.extract_le_leftCut_eq_left le_rfl, List.extract_eq_take_drop,
      show E.leftCut - (E.leftCut - (middleJ E x).length) =
        (E.left.drop (E.leftCut - (middleJ E x).length)).length by
          rw [E.leftCut_eq, List.length_drop],
      List.take_length]
    exact List.drop_suffix _ E.left
  have hJ_prefR : middleJ E x <+: E.right := by
    rw [hJ_right, E.extract_ge_rightCut_eq_right le_rfl, Nat.sub_self,
      Nat.add_sub_cancel_left, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
    exact List.take_prefix _ E.right
  exact ⟨hxL_leL, hxL_geL, hxR_leR, hxR_geR, hP_len, hS_len, hsum_le, hdecomp,
    hJ_left, hJ_right, hJ_sufL, hJ_prefR⟩

theorem middleJ_isInfix_src {E : SingleEdit α} {x : List α} (hx : x ∈ newN3B E) :
    middleJ E x <:+: E.src :=
  (middleJ_props hx).2.2.2.2.2.2.2.2.2.2.2.isInfix.trans E.right_isSuffix_src.isInfix

/-- **Definition 8 (`def:K_x`) identity**:
$K(x) = \mathsf{lexp}_T(\mathsf{rexp}_T(J_x)) = \mathsf{rexp}_T(\mathsf{lexp}_T(J_x))$. -/
theorem mapK_eq_rexp_lexp {E : SingleEdit α} {x : List α} (hx : x ∈ newN3B E) :
    mapK E x = rexp E.src (lexp E.src (middleJ E x)) :=
  lexp_rexp_eq_rexp_lexp (middleJ_isInfix_src hx)

/-! ### Lemmas 13, 14, and 15 (`lem:J_xJ_y`, `lem:K_xK_y`, `lem:dt3`) -/

/-- **Lemma 13 (`lem:J_xJ_y`)**: For distinct $x, y \in \mathsf{N}_{3\mathrm{B}}$, $J_x \ne J_y$. -/
theorem lemma_J_inj {E : SingleEdit α} {x y : List α}
    (hx : x ∈ newN3B E) (hy : y ∈ newN3B E) (hne : x ≠ y) :
    middleJ E x ≠ middleJ E y := by
  intro hJ_eq
  -- Helper: |S_{u_L}| < |S_{v_L}| is impossible when J_u = J_v
  have hS_no_lt : ∀ {u v : List α}, u ∈ newN3B E → v ∈ newN3B E →
      middleJ E u = middleJ E v → (n3BSuffixL E u).length < (n3BSuffixL E v).length → False := by
    intro u v hu hv hJ hlt
    have hpu := middleJ_props hu
    have hpv := middleJ_props hv
    have hu_ne := paperCrossOccs_nonempty_of_mem_n3B hu
    have hv_ne := paperCrossOccs_nonempty_of_mem_n3B hv
    have huL_occ := (mem_paperCrossOccs.mp (paperCrossOccL_mem hu_ne)).1
    have huR_occ := (mem_paperCrossOccs.mp (paperCrossOccR_mem hu_ne)).1
    have hvL_occ := (mem_paperCrossOccs.mp (paperCrossOccL_mem hv_ne)).1
    have hvR_occ := (mem_paperCrossOccs.mp (paperCrossOccR_mem hv_ne)).1
    have hvL_end := occPositions_le hvL_occ
    have hvR_end := occPositions_le hvR_occ
    have hu_len_decomp : (n3BPrefixR E u).length + (middleJ E u).length +
        (n3BSuffixL E u).length = u.length := by
      have := congrArg List.length hpu.2.2.2.2.2.2.2.1
      simp only [List.length_append] at this; exact this
    have hv_len_decomp : (n3BPrefixR E v).length + (middleJ E v).length +
        (n3BSuffixL E v).length = v.length := by
      have := congrArg List.length hpv.2.2.2.2.2.2.2.1
      simp only [List.length_append] at this; exact this
    have hJ_len : (middleJ E u).length = (middleJ E v).length := congrArg List.length hJ
    have huL_lt : paperCrossOccL E u + u.length < E.tgt.length := by omega
    have huR_lt : paperCrossOccR E u + u.length < E.tgt.length := by omega
    -- In v_L, E.tgt[u_L + |u|] = (n3BSuffixL E v)[|S_{u_L}|]
    have h_a : E.tgt[paperCrossOccL E u + u.length]'huL_lt =
        (n3BSuffixL E v)[(n3BSuffixL E u).length]'hlt := by
      have h1 :
          (E.tgt.extract E.leftCut (paperCrossOccL E v + v.length))[(n3BSuffixL E u).length]? =
          E.tgt[E.leftCut + (n3BSuffixL E u).length]? :=
        List.getElem?_extract E.tgt (by omega)
      change (n3BSuffixL E v)[(n3BSuffixL E u).length]? = _ at h1
      rw [show E.leftCut + (n3BSuffixL E u).length = paperCrossOccL E u + u.length by omega,
        List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem huL_lt] at h1
      exact (Option.some.inj h1).symm
    -- In v_R, E.tgt[u_R + |u|] = v[|P_{v_R}| + |J_v| + |S_{u_L}|] = (n3BSuffixL E v)[|S_{u_L}|]
    have h_b : E.tgt[paperCrossOccR E u + u.length]'huR_lt =
        (n3BSuffixL E v)[(n3BSuffixL E u).length]'hlt := by
      have hidx_v :
          (n3BPrefixR E v).length + (middleJ E v).length + (n3BSuffixL E u).length < v.length := by
        omega
      have h1 := getElem_of_mem_occPositions hvR_occ hidx_v
      have hpos_eq : paperCrossOccR E v +
          ((n3BPrefixR E v).length + (middleJ E v).length + (n3BSuffixL E u).length) =
          paperCrossOccR E u + u.length := by
        omega
      have h_get_v :
          v[(n3BPrefixR E v).length + (middleJ E v).length + (n3BSuffixL E u).length]'hidx_v =
          (n3BSuffixL E v)[(n3BSuffixL E u).length]'hlt := by
        have hdecomp_v := hpv.2.2.2.2.2.2.2.1
        have hget := List.getElem?_append_right (l₁ := n3BPrefixR E v ++ middleJ E v)
          (l₂ := n3BSuffixL E v)
          (i := (n3BPrefixR E v).length + (middleJ E v).length + (n3BSuffixL E u).length)
          (by simp only [List.length_append]; omega)
        rw [hdecomp_v, List.length_append, Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem hidx_v, List.getElem?_eq_getElem hlt] at hget
        exact Option.some.inj hget
      calc
        E.tgt[paperCrossOccR E u + u.length]'huR_lt
          = E.tgt[paperCrossOccR E v +
              ((n3BPrefixR E v).length + (middleJ E v).length +
                (n3BSuffixL E u).length)]'(by omega) := by
            congr 1; exact hpos_eq.symm
        _ = v[(n3BPrefixR E v).length + (middleJ E v).length +
              (n3BSuffixL E u).length]'hidx_v := h1
        _ = (n3BSuffixL E v)[(n3BSuffixL E u).length]'hlt := h_get_v
    -- Contradicts right_ext_ne_of_isRightMaxOn_lt (since u is Type (v) and u_R + |u| < |T'|)
    have hrm := (classifyCrossingType_eq_type5_iff.mp (mem_newN3B.mp hu).2.1).2.2
    have hne_opt := right_ext_ne_of_isRightMaxOn_lt hu_ne
      (fun l hl ↦ (mem_paperCrossOccs.mp hl).1)
      (fun l₁ h1 l₂ h2 ↦ paperCrossOccs_diam E u h1 h2)
      hrm (by rwa [← paperCrossOccR_eq_max' hu_ne])
    rw [← paperCrossOccL_eq_min' hu_ne, ← paperCrossOccR_eq_max' hu_ne,
      List.getElem?_eq_getElem huL_lt, List.getElem?_eq_getElem huR_lt] at hne_opt
    exact hne_opt (congrArg some (h_a.trans h_b.symm))
  -- Dual helper: |P_{u_R}| < |P_{v_R}| is impossible when J_u = J_v
  have hP_no_lt : ∀ {u v : List α}, u ∈ newN3B E → v ∈ newN3B E →
      middleJ E u = middleJ E v → (n3BPrefixR E u).length < (n3BPrefixR E v).length → False := by
    intro u v hu hv hJ hlt
    have hpu := middleJ_props hu
    have hpv := middleJ_props hv
    have hu_ne := paperCrossOccs_nonempty_of_mem_n3B hu
    have hv_ne := paperCrossOccs_nonempty_of_mem_n3B hv
    have huL_occ := (mem_paperCrossOccs.mp (paperCrossOccL_mem hu_ne)).1
    have huR_occ := (mem_paperCrossOccs.mp (paperCrossOccR_mem hu_ne)).1
    have hvL_occ := (mem_paperCrossOccs.mp (paperCrossOccL_mem hv_ne)).1
    have hvR_occ := (mem_paperCrossOccs.mp (paperCrossOccR_mem hv_ne)).1
    have huL_end := occPositions_le huL_occ
    have huR_end := occPositions_le huR_occ
    have hu_len_decomp : (n3BPrefixR E u).length + (middleJ E u).length +
        (n3BSuffixL E u).length = u.length := by
      have := congrArg List.length hpu.2.2.2.2.2.2.2.1
      simp only [List.length_append] at this; exact this
    have hv_len_decomp : (n3BPrefixR E v).length + (middleJ E v).length +
        (n3BSuffixL E v).length = v.length := by
      have := congrArg List.length hpv.2.2.2.2.2.2.2.1
      simp only [List.length_append] at this; exact this
    have hJ_len : (middleJ E u).length = (middleJ E v).length := congrArg List.length hJ
    have huR_pos : 0 < paperCrossOccR E u := by omega
    have huL_pos : 0 < paperCrossOccL E u := by omega
    set k := (n3BPrefixR E v).length - 1 - (n3BPrefixR E u).length
    have hk_lt : k < (n3BPrefixR E v).length := by omega
    -- In v_R, E.tgt[u_R - 1] = (n3BPrefixR E v)[k]
    have h_c : E.tgt[paperCrossOccR E u - 1]'(by omega) = (n3BPrefixR E v)[k]'hk_lt := by
      have h1 : (E.tgt.extract (paperCrossOccR E v) E.rightCut)[k]? =
          E.tgt[paperCrossOccR E v + k]? :=
        List.getElem?_extract E.tgt (by omega)
      change (n3BPrefixR E v)[k]? = _ at h1
      rw [show paperCrossOccR E v + k = paperCrossOccR E u - 1 by omega,
        List.getElem?_eq_getElem hk_lt, List.getElem?_eq_getElem (by omega)] at h1
      exact (Option.some.inj h1).symm
    -- In v_L, E.tgt[u_L - 1] = v[k] = (n3BPrefixR E v)[k]
    have h_d : E.tgt[paperCrossOccL E u - 1]'(by omega) = (n3BPrefixR E v)[k]'hk_lt := by
      have hk_v : k < v.length := by omega
      have h1 := getElem_of_mem_occPositions hvL_occ hk_v
      have hpos_eq : paperCrossOccL E v + k = paperCrossOccL E u - 1 := by omega
      have h_get_v : v[k]'hk_v = (n3BPrefixR E v)[k]'hk_lt := by
        have hdecomp_v := hpv.2.2.2.2.2.2.2.1
        rw [List.append_assoc] at hdecomp_v
        have hget := List.getElem?_append_left (l₁ := n3BPrefixR E v)
          (l₂ := middleJ E v ++ n3BSuffixL E v) hk_lt
        rw [hdecomp_v, List.getElem?_eq_getElem hk_v, List.getElem?_eq_getElem hk_lt] at hget
        exact Option.some.inj hget
      calc
        E.tgt[paperCrossOccL E u - 1]'(by omega)
          = E.tgt[paperCrossOccL E v + k]'(by omega) := by congr 1; exact hpos_eq.symm
        _ = v[k]'hk_v := h1
        _ = (n3BPrefixR E v)[k]'hk_lt := h_get_v
    -- Contradicts left_ext_ne_of_isLeftMaxOn_pos (since u is Type (v) and 0 < u_L)
    have hlm := (classifyCrossingType_eq_type5_iff.mp (mem_newN3B.mp hu).2.1).2.1
    have hne_opt := left_ext_ne_of_isLeftMaxOn_pos hu_ne
      (fun l hl ↦ (mem_paperCrossOccs.mp hl).1)
      (fun l₁ h1 l₂ h2 ↦ paperCrossOccs_diam E u h1 h2)
      hlm (by rwa [← paperCrossOccL_eq_min' hu_ne])
    rw [← paperCrossOccL_eq_min' hu_ne, ← paperCrossOccR_eq_max' hu_ne,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hne_opt
    exact hne_opt (congrArg some (h_d.trans h_c.symm))
  have hS_len_eq : (n3BSuffixL E x).length = (n3BSuffixL E y).length := by
    by_contra hne_len
    rcases Nat.lt_or_gt_of_ne hne_len with hlt | hgt
    · exact hS_no_lt hx hy hJ_eq hlt
    · exact hS_no_lt hy hx hJ_eq.symm hgt
  have hP_len_eq : (n3BPrefixR E x).length = (n3BPrefixR E y).length := by
    by_contra hne_len
    rcases Nat.lt_or_gt_of_ne hne_len with hlt | hgt
    · exact hP_no_lt hx hy hJ_eq hlt
    · exact hP_no_lt hy hx hJ_eq.symm hgt
  have hpx := middleJ_props hx
  have hpy := middleJ_props hy
  have hS_eq : n3BSuffixL E x = n3BSuffixL E y := by
    unfold n3BSuffixL
    congr 1; omega
  have hP_eq : n3BPrefixR E x = n3BPrefixR E y := by
    unfold n3BPrefixR
    congr 1; omega
  have hxy : x = y := by
    rw [← hpx.2.2.2.2.2.2.2.1, ← hpy.2.2.2.2.2.2.2.1, hP_eq, hJ_eq, hS_eq]
  exact hne hxy

theorem lemma_K_mem {E : SingleEdit α} {x : List α} (hx : x ∈ newN3B E) :
    mapK E x ∈ maxSubstrFinset E.src := by
  rw [mem_maxSubstrFinset, mapK]
  exact isMaximalSubstring_lexp (rexp_isRightMaximal (middleJ_isInfix_src hx))

theorem lemma_K_ne_src {E : SingleEdit α} {x : List α} (hx : x ∈ newN3B E) :
    mapK E x ≠ E.src := by
  intro heq
  have hpx := middleJ_props hx
  have hJ_sufL := hpx.2.2.2.2.2.2.2.2.2.2.1
  have hJ_prefR := hpx.2.2.2.2.2.2.2.2.2.2.2
  have hJ_inf := middleJ_isInfix_src hx
  by_cases hJ_nil : middleJ E x = []
  · -- If J_x = [], then K(x) = [] (since [] ∈ M(T)), so E.src = [], impossible since x ∈ N3B!
    have hK_nil : mapK E x = [] := by
      rw [mapK, hJ_nil, rexp_of_isRightMaximal (isMaximalSubstring_nil E.src).isRightMaximal,
        lexp_of_isLeftMaximal (isMaximalSubstring_nil E.src).isLeftMaximal]
    have hsrc_nil : E.src = [] := heq.symm.trans hK_nil
    -- Then E.tgt.length ≤ 1, so every x ∈ M(E.tgt) \ {E.tgt} is [] ∈ M(E.src), impossible!
    have htgt_le1 : E.tgt.length ≤ 1 := by
      have := E.tgt_length_le_src_add_one
      rw [hsrc_nil] at this
      exact this
    have hN := (mem_newN3.mp (mem_newN3B.mp hx).1).1
    obtain ⟨hM_tgt, hnot_src, hne_tgt⟩ := mem_newMaxRepeats.mp hN
    have hx_len : x.length ≤ E.tgt.length := hM_tgt.isInfix.length_le
    have hx_nil : x = [] := by
      cases hx_c : x with
      | nil => rfl
      | cons a t =>
        exfalso
        rw [hx_c] at hx_len
        have hlen1 : (a :: t).length = E.tgt.length := by
          simp only [List.length_cons] at hx_len ⊢; omega
        rcases hM_tgt.isInfix with ⟨s1, s2, hs⟩
        have hlen_s := congrArg List.length hs
        simp only [List.length_append, hx_c] at hlen_s
        have hs1 : s1 = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hs2 : s2 = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hs1; subst hs2
        simp only [List.nil_append, List.append_nil] at hs
        exact hne_tgt hs
    subst hx_nil
    exact hnot_src (isMaximalSubstring_nil E.src)
  · -- J_x is nonempty, so J_x occurs in E.src at l1 = E.left.length - |J_x| < E.left.length
    -- AND at l2 = E.src.length - E.right.length ≥ E.left.length, giving 2 occurrences of K(x)!
    have hJ_pos : 0 < (middleJ E x).length := List.length_pos_of_ne_nil hJ_nil
    have hJ_le_left : (middleJ E x).length ≤ E.left.length := hJ_sufL.length_le
    have hocc1 : E.left.length - (middleJ E x).length ∈ occPositions E.src (middleJ E x) := by
      rcases hJ_sufL with ⟨s, hs⟩
      rcases E.left_isPrefix_src with ⟨t, ht⟩
      have hlen_s : s.length = E.left.length - (middleJ E x).length := by
        rw [← hs, List.length_append]; omega
      rw [← hlen_s, mem_occPositions]
      refine ⟨by rw [← ht, ← hs]; simp, ?_⟩
      rw [← ht, ← hs, List.append_assoc, List.extract_eq_take_drop, List.drop_left,
        Nat.add_sub_cancel_left, List.take_left]
    have hocc2 : E.src.length - E.right.length ∈ occPositions E.src (middleJ E x) := by
      rcases hJ_prefR with ⟨t, ht⟩
      rcases E.right_isSuffix_src with ⟨s, hs⟩
      have hlen_s : s.length = E.src.length - E.right.length := by
        rw [← hs, List.length_append]; omega
      rw [← hlen_s, mem_occPositions]
      refine ⟨by rw [← hs, ← ht]; simp, ?_⟩
      rw [← hs, ← ht, List.extract_eq_take_drop, List.drop_left,
        Nat.add_sub_cancel_left, List.take_left]
    have hleft_le : E.left.length ≤ E.src.length - E.right.length := by
      have := E.left_add_right_le_src_length; omega
    have h1_lt_2 : E.left.length - (middleJ E x).length < E.src.length - E.right.length := by
      omega
    obtain ⟨hsub1, hK1⟩ := occPositions_lexp_of_mem (occPositions_rexp_of_mem hocc1)
    obtain ⟨hsub2, hK2⟩ := occPositions_lexp_of_mem (occPositions_rexp_of_mem hocc2)
    change _ ∈ occPositions E.src (mapK E x) at hK1 hK2
    rw [heq, occPositions_self, Finset.mem_singleton] at hK1 hK2
    omega

/-- **Lemma 14 (`lem:K_xK_y`)**: For distinct $x, y \in \mathsf{N}_{3\mathrm{B}}$,
$K(x) \ne K(y)$. -/
theorem lemma_K_inj {E : SingleEdit α} {x y : List α}
    (hx : x ∈ newN3B E) (hy : y ∈ newN3B E) (hne : x ≠ y) :
    mapK E x ≠ mapK E y := by
  intro heq
  have hJ_ne := lemma_J_inj hx hy hne
  have hJx_prefR := (middleJ_props hx).2.2.2.2.2.2.2.2.2.2.2
  have hJy_prefR := (middleJ_props hy).2.2.2.2.2.2.2.2.2.2.2
  have hlen_ne : (middleJ E x).length ≠ (middleJ E y).length := by
    intro hlen
    rcases hJx_prefR with ⟨tx, htx⟩
    rcases hJy_prefR with ⟨ty, hty⟩
    have h1 : middleJ E x = E.right.take (middleJ E x).length := by rw [← htx, List.take_left]
    have h2 : middleJ E y = E.right.take (middleJ E y).length := by rw [← hty, List.take_left]
    exact hJ_ne (by rw [h1, h2, hlen])
  have haux : ∀ {u v : List α}, u ∈ newN3B E → v ∈ newN3B E →
      (middleJ E u).length < (middleJ E v).length → mapK E u = mapK E v → False := by
    intro u v hu hv hlt heq'
    set Ju := middleJ E u
    set Jv := middleJ E v
    have hJu_sufL : Ju <:+ E.left := (middleJ_props hu).2.2.2.2.2.2.2.2.2.2.1
    have hJv_sufL : Jv <:+ E.left := (middleJ_props hv).2.2.2.2.2.2.2.2.2.2.1
    have hJu_prefR : Ju <+: E.right := (middleJ_props hu).2.2.2.2.2.2.2.2.2.2.2
    have hJv_prefR : Jv <+: E.right := (middleJ_props hv).2.2.2.2.2.2.2.2.2.2.2
    have hJu_pref_Jv : Ju <+: Jv := by
      rcases hJu_prefR with ⟨tu, htu⟩
      rcases hJv_prefR with ⟨tv, htv⟩
      have h1 : Ju = E.right.take Ju.length := by rw [← htu, List.take_left]
      have h2 : Jv = E.right.take Jv.length := by rw [← htv, List.take_left]
      rw [h1, h2, show E.right.take Ju.length = (E.right.take Jv.length).take Ju.length by
        rw [List.take_take, Nat.min_eq_left (by omega)]]
      exact List.take_prefix _ _
    have hJu_suf_Jv : Ju <:+ Jv := by
      rcases hJu_sufL with ⟨su, hsu⟩
      rcases hJv_sufL with ⟨sv, hsv⟩
      have h1 : Ju = E.left.drop (E.left.length - Ju.length) := by
        have : E.left.length - Ju.length = su.length := by rw [← hsu, List.length_append]; omega
        rw [this, ← hsu, List.drop_left]
      have h2 : Jv = E.left.drop (E.left.length - Jv.length) := by
        have : E.left.length - Jv.length = sv.length := by rw [← hsv, List.length_append]; omega
        rw [this, ← hsv, List.drop_left]
      have hlen_v : Jv.length ≤ E.left.length := by rw [← hsv, List.length_append]; omega
      rw [h1, h2, show E.left.drop (E.left.length - Ju.length) =
          (E.left.drop (E.left.length - Jv.length)).drop (Jv.length - Ju.length) by
            rw [List.drop_drop]; congr 1; omega]
      exact List.drop_suffix _ _
    -- Jv occurs in mapK E v = mapK E u, and Ju occurs at two positions (0 and |Jv|-|Ju|) in Jv!
    have hJv_inf_Kv : Jv <:+: mapK E v := by
      have h1 : Jv <:+: rexp E.src Jv := (isPrefix_rexp (middleJ_isInfix_src hv)).isInfix
      have h2 : rexp E.src Jv <:+: lexp E.src (rexp E.src Jv) :=
        (isSuffix_lexp (rexp_isRightMaximal (middleJ_isInfix_src hv)).isInfix).isInfix
      exact h1.trans h2
    rw [← heq'] at hJv_inf_Kv
    obtain ⟨t, ht⟩ := isInfix_iff_occPositions_nonempty.mp hJv_inf_Kv
    have hocc_sub : ∀ {p : ℕ}, p ∈ occPositions Jv Ju → t + p ∈ occPositions (mapK E u) Ju := by
      intro p hp
      have hle_t := occPositions_le ht
      have hle_p := occPositions_le hp
      rw [mem_occPositions]
      refine ⟨by omega, ?_⟩
      have h1' := List.extract_extract (mapK E u) (a := t) (b := t + Jv.length)
        (c := p) (d := p + Ju.length) (by omega)
      rw [occPositions_eq_extract ht, occPositions_eq_extract hp] at h1'
      simpa [Nat.add_assoc] using h1'.symm
    have hp1 : t + 0 ∈ occPositions (mapK E u) Ju :=
      hocc_sub (zero_mem_occPositions_iff.mpr hJu_pref_Jv)
    have hp2 : t + (Jv.length - Ju.length) ∈ occPositions (mapK E u) Ju :=
      hocc_sub (suffix_mem_occPositions_iff.mpr hJu_suf_Jv).2
    exact not_two_occ_in_lexp_rexp (middleJ_isInfix_src hu) hp1 hp2 (by omega)
  rcases Nat.lt_or_gt_of_ne hlen_ne with hlt | hgt
  · exact haux hx hy hlt heq
  · exact haux hy hx hgt heq.symm

/-- **Lemma 15 (`lem:dt3`)**: $\sum_{x \in \mathsf{N}_{3\mathrm{B}}} \mathsf{d}_{T'}(x)
\le 2\mathsf{e}(T)$. -/
theorem lemma_dt3 (E : SingleEdit α) :
    ∑ x ∈ newN3B E, outDeg E.tgt x ≤ 2 * cdawgSize E.src := by
  have hpoint : ∀ x ∈ newN3B E, outDeg E.tgt x ≤ 2 * outDeg E.src (mapK E x) := by
    intro x hx
    have hsub := (mem_newN3B.mp hx).2.2
    have hcard_le2 : outDeg E.tgt x ≤ 2 := by
      rw [outDeg_eq_card]
      exact (Finset.card_le_card hsub).trans
        (rightExtsOf_card_le_two (fun l hl ↦ (mem_paperCrossOccs.mp hl).1)
          (fun l₁ h1 l₂ h2 ↦ paperCrossOccs_diam E x h1 h2))
    have h1 : 1 ≤ outDeg E.src (mapK E x) :=
      one_le_outDeg_of_isMaximalSubstring_ne (mem_maxSubstrFinset.mp (lemma_K_mem hx))
        (lemma_K_ne_src hx)
    omega
  have hsum_le : ∑ x ∈ newN3B E, outDeg E.tgt x ≤
      2 * ∑ x ∈ newN3B E, outDeg E.src (mapK E x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpoint
  have hinj : Set.InjOn (mapK E) (newN3B E : Set (List α)) :=
    fun x hx y hy hxy ↦ by_contra fun hne ↦ lemma_K_inj hx hy hne hxy
  have himg_sub : (newN3B E).image (mapK E) ⊆ maxSubstrFinset E.src := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact lemma_K_mem hx
  have hsum_K : ∑ x ∈ newN3B E, outDeg E.src (mapK E x) ≤ cdawgSize E.src := by
    rw [cdawgSize_eq_sum,
      ← Finset.sum_image (f := outDeg E.src) (fun x hx y hy hxy ↦ hinj hx hy hxy)]
    exact Finset.sum_le_sum_of_subset (f := outDeg E.src) himg_sub
  omega

end Papers.arxiv_2502_05915
