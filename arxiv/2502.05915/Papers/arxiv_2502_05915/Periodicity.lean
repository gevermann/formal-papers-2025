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

public import Papers.arxiv_2502_05915.Edits
import Mathlib.Data.Finset.Card

/-!
# Periodicity and Extension Preservation Across a Single Edit

This module proves the two combinatorial engines underlying Sections 3–6 of
Rikuya Hamai, Hiroto Fujimaru, and Shunsuke Inenaga, *Constant sensitivity on the CDAWGs*
(`arXiv:2502.05915`, `main.tex`):

1. **Non-crossing preservation**: occurrences not crossing `E.rightCut` preserve prefixhood and
   left-extensions from `E.tgt` back to `E.src`; occurrences not crossing `E.leftCut` preserve
   suffixhood and right-extensions from `E.tgt` back to `E.src`.
2. **Crossing periodicity**: for any family of occurrences `S ⊆ occPositions T' x` with diameter
   at most `x.length + 1` (covering `cutCrossOccs` and `paperCrossOccs`), all occurrences except
   `S.min'` share the same left-extension character and all occurrences except `S.max'` share the
   same right-extension character.

## Main results

* `leftExt_src_of_not_rightCut`, `rightCutOccs_nonempty_of_isLeftMaximal_diff`: left-extension
  preservation and existence of right-cut crossing occurrences.
* `rightExt_src_of_not_leftCut`, `leftCutOccs_nonempty_of_isRightMaximal_diff`,
  `leftCutOccs_nonempty_of_outDeg_lt`: right-extension preservation and existence of left-cut
  crossing occurrences.
* `right_ext_eq_of_three_occ_le_add_one`, `left_ext_eq_of_three_occ_le_add_one`: unified
  periodicity for three crossing occurrences.
* `rightExtsOf_card_le_two`, `leftExtsOf_card_le_two`, `outDeg_tgt_le_add_two`: at most two
  distinct crossing extensions and $\mathsf{d}_{T'}(x) \le \mathsf{d}_T(x) + 2$.
-/

public section

namespace Papers.arxiv_2502_05915

section NoDec

variable {α : Type*}

/-! ### Non-crossing extension preservation -/

theorem extract_isInfix_src_of_le_leftCut (E : SingleEdit α) {a b : ℕ} (hb : b ≤ E.leftCut) :
    E.tgt.extract a b <:+: E.src := by
  rw [E.extract_le_leftCut_eq_left hb]
  exact (List.extract_isInfix E.left a b).trans E.left_isPrefix_src.isInfix

theorem extract_isInfix_src_of_rightCut_le (E : SingleEdit α) {a b : ℕ} (ha : E.rightCut ≤ a) :
    E.tgt.extract a b <:+: E.src := by
  rw [E.extract_ge_rightCut_eq_right ha]
  exact (List.extract_isInfix E.right _ _).trans E.right_isSuffix_src.isInfix

end NoDec

variable {α : Type*} [DecidableEq α]

/-- Any occurrence of `x` in `E.tgt` that is not a paper crossing occurrence lies entirely in
`E.left` or entirely in `E.right`, hence `x` is a substring of `E.src`. -/
theorem isInfix_src_of_not_paperCross {E : SingleEdit α} {x : List α} {l : ℕ}
    (hl : l ∈ occPositions E.tgt x) (hnc : l ∉ paperCrossOccs E x) : x <:+: E.src := by
  rw [mem_paperCrossOccs] at hnc
  have hdisj : E.rightCut < l ∨ l + x.length < E.leftCut := by
    have : ¬ (l ≤ E.rightCut ∧ E.leftCut ≤ l + x.length) := fun h ↦ hnc ⟨hl, h⟩
    omega
  rw [← occPositions_eq_extract hl]
  rcases hdisj with hgt | hlt
  · exact extract_isInfix_src_of_rightCut_le E (by omega)
  · exact extract_isInfix_src_of_le_leftCut E (by omega)

/-- An occurrence of `x` in `E.tgt` not crossing `E.rightCut` preserves substringhood, prefixhood,
and its immediately preceding character back to `E.src`. -/
theorem leftExt_src_of_not_rightCut {E : SingleEdit α} {x : List α} {l : ℕ}
    (hl : l ∈ occPositions E.tgt x) (hnc : l ∉ rightCutOccs E x) :
    x <:+: E.src ∧ (l = 0 → x <+: E.src) ∧
      (∀ a, 0 < l → E.tgt[l - 1]? = some a → a :: x <:+: E.src) := by
  rw [mem_rightCutOccs] at hnc
  have hdisj : E.rightCut < l ∨ l + x.length < E.rightCut := by
    have : ¬ (l ≤ E.rightCut ∧ E.rightCut ≤ l + x.length) := fun h ↦ hnc ⟨hl, h⟩
    omega
  have hle := occPositions_le hl
  have hrl := E.rightCut_le_leftCut_add_one
  rcases hdisj with hgt | hlt
  · refine ⟨?_, fun h0 ↦ by omega, ?_⟩
    · rw [← occPositions_eq_extract hl]
      exact extract_isInfix_src_of_rightCut_le E (by omega)
    · intro a hpos hget
      have hcons : l - 1 ∈ occPositions E.tgt (a :: x) :=
        occPositions_cons.mpr ⟨by omega, hget, by rwa [Nat.sub_add_cancel hpos]⟩
      rw [← occPositions_eq_extract hcons]
      exact extract_isInfix_src_of_rightCut_le E (by omega)
  · have hle_left : l + x.length ≤ E.leftCut := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [← occPositions_eq_extract hl]
      exact extract_isInfix_src_of_le_leftCut E hle_left
    · intro h0
      subst h0
      have heq := occPositions_eq_extract hl
      rw [E.extract_le_leftCut_eq_left hle_left, Nat.zero_add, List.extract_eq_take_drop,
        List.drop_zero, Nat.sub_zero] at heq
      rw [← heq]
      exact (List.take_prefix x.length E.left).trans E.left_isPrefix_src
    · intro a hpos hget
      have hcons : l - 1 ∈ occPositions E.tgt (a :: x) :=
        occPositions_cons.mpr ⟨by omega, hget, by rwa [Nat.sub_add_cancel hpos]⟩
      rw [← occPositions_eq_extract hcons]
      have hend : l - 1 + (a :: x).length ≤ E.leftCut := by simp only [List.length_cons]; omega
      exact extract_isInfix_src_of_le_leftCut E hend

theorem rightCutOccs_nonempty_of_isLeftMaximal_diff {E : SingleEdit α} {x : List α}
    (htgt : IsLeftMaximal E.tgt x) (hsrc : ¬ IsLeftMaximal E.src x) :
    (rightCutOccs E x).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hnc : ∀ l ∈ occPositions E.tgt x, l ∉ rightCutOccs E x := fun l _ h ↦ by simp [hempty] at h
  obtain ⟨l₀, hl₀⟩ := isInfix_iff_occPositions_nonempty.mp htgt.isInfix
  have hx_inf : x <:+: E.src := (leftExt_src_of_not_rightCut hl₀ (hnc l₀ hl₀)).1
  apply hsrc
  refine ⟨hx_inf, ?_⟩
  rcases htgt.2 with hpref | hcard
  · left
    have h0 := zero_mem_occPositions_iff.mpr hpref
    exact (leftExt_src_of_not_rightCut h0 (hnc 0 h0)).2.1 rfl
  · right
    have hsub : leftExtFinset E.tgt x ⊆ leftExtFinset E.src x := by
      intro a ha
      rw [mem_leftExtFinset, isInfix_iff_occPositions_nonempty] at ha
      obtain ⟨l, hl⟩ := ha
      obtain ⟨_, hget, hwl⟩ := occPositions_cons.mp hl
      rw [mem_leftExtFinset]
      exact (leftExt_src_of_not_rightCut hwl (hnc _ hwl)).2.2 a (Nat.succ_pos l)
        (by simpa using hget)
    exact hcard.trans (Finset.card_le_card hsub)

/-- An occurrence of `x` in `E.tgt` not crossing `E.leftCut` preserves substringhood, suffixhood,
and its immediately following character back to `E.src`. -/
theorem rightExt_src_of_not_leftCut {E : SingleEdit α} {x : List α} {l : ℕ}
    (hl : l ∈ occPositions E.tgt x) (hnc : l ∉ leftCutOccs E x) :
    x <:+: E.src ∧ (l + x.length = E.tgt.length → x <:+ E.src) ∧
      (∀ a, E.tgt[l + x.length]? = some a → x ++ [a] <:+: E.src) := by
  rw [mem_leftCutOccs] at hnc
  have hdisj : E.leftCut < l ∨ l + x.length < E.leftCut := by
    have : ¬ (l ≤ E.leftCut ∧ E.leftCut ≤ l + x.length) := fun h ↦ hnc ⟨hl, h⟩
    omega
  have hle := occPositions_le hl
  rcases hdisj with hgt | hlt
  · have hge_right : E.rightCut ≤ l := by
      have := E.rightCut_le_leftCut_add_one; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [← occPositions_eq_extract hl]
      exact extract_isInfix_src_of_rightCut_le E hge_right
    · intro hend
      have heq := occPositions_eq_extract hl
      rw [E.extract_ge_rightCut_eq_right hge_right] at heq
      have hlen_t := E.tgt_length_eq
      have h1 : E.right.extract (l - E.rightCut) (l + x.length - E.rightCut) =
          E.right.drop (l - E.rightCut) := by
        rw [List.extract_eq_take_drop,
          show l + x.length - E.rightCut - (l - E.rightCut) =
            (E.right.drop (l - E.rightCut)).length by simp only [List.length_drop]; omega,
          List.take_length]
      rw [h1] at heq
      rw [← heq]
      exact (List.drop_suffix _ E.right).trans E.right_isSuffix_src
    · intro a hget
      have hcat : l ∈ occPositions E.tgt (x ++ [a]) := occPositions_concat.mpr ⟨hl, hget⟩
      rw [← occPositions_eq_extract hcat]
      exact extract_isInfix_src_of_rightCut_le E hge_right
  · refine ⟨?_, ?_, ?_⟩
    · rw [← occPositions_eq_extract hl]
      exact extract_isInfix_src_of_le_leftCut E (by omega)
    · intro hend
      have := E.leftCut_le_tgt_length
      omega
    · intro a hget
      have hcat : l ∈ occPositions E.tgt (x ++ [a]) := occPositions_concat.mpr ⟨hl, hget⟩
      rw [← occPositions_eq_extract hcat]
      have hend : l + (x ++ [a]).length ≤ E.leftCut := by
        simp only [List.length_append, List.length_singleton]; omega
      exact extract_isInfix_src_of_le_leftCut E hend

theorem rightExt_sdiff_subset_leftCut (E : SingleEdit α) (x : List α) :
    rightExtFinset E.tgt x \ rightExtFinset E.src x ⊆
      rightExtsOf E.tgt x (leftCutOccs E x) := by
  intro a ha
  rw [Finset.mem_sdiff, mem_rightExtFinset, mem_rightExtFinset] at ha
  obtain ⟨l, hl⟩ := isInfix_iff_occPositions_nonempty.mp ha.1
  obtain ⟨hwl, hget⟩ := occPositions_concat.mp hl
  by_cases hcross : l ∈ leftCutOccs E x
  · exact mem_rightExtsOf.mpr ⟨l, hcross, hget⟩
  · exact absurd ((rightExt_src_of_not_leftCut hwl hcross).2.2 a hget) ha.2

theorem leftCutOccs_nonempty_of_isRightMaximal_diff {E : SingleEdit α} {x : List α}
    (htgt : IsRightMaximal E.tgt x) (hsrc : ¬ IsRightMaximal E.src x) :
    (leftCutOccs E x).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hnc : ∀ l ∈ occPositions E.tgt x, l ∉ leftCutOccs E x := fun l _ h ↦ by simp [hempty] at h
  obtain ⟨l₀, hl₀⟩ := isInfix_iff_occPositions_nonempty.mp htgt.isInfix
  have hx_inf : x <:+: E.src := (rightExt_src_of_not_leftCut hl₀ (hnc l₀ hl₀)).1
  apply hsrc
  refine ⟨hx_inf, ?_⟩
  rcases htgt.2 with hsuf | hcard
  · left
    obtain ⟨hlen, hl⟩ := suffix_mem_occPositions_iff.mpr hsuf
    exact (rightExt_src_of_not_leftCut hl (hnc _ hl)).2.1 (by omega)
  · right
    have hsub : rightExtFinset E.tgt x ⊆ rightExtFinset E.src x := by
      intro a ha
      rw [mem_rightExtFinset, isInfix_iff_occPositions_nonempty] at ha
      obtain ⟨l, hl⟩ := ha
      obtain ⟨hwl, hget⟩ := occPositions_concat.mp hl
      rw [mem_rightExtFinset]
      exact (rightExt_src_of_not_leftCut hwl (hnc l hwl)).2.2 a hget
    exact hcard.trans (Finset.card_le_card hsub)

theorem leftCutOccs_nonempty_of_outDeg_lt {E : SingleEdit α} {x : List α}
    (hlt : outDeg E.src x < outDeg E.tgt x) : (leftCutOccs E x).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hdiff : rightExtFinset E.tgt x \ rightExtFinset E.src x = ∅ := by
    have hsub := rightExt_sdiff_subset_leftCut E x
    rw [hempty, rightExtsOf_empty] at hsub
    exact Finset.subset_empty.mp hsub
  have hsub : rightExtFinset E.tgt x ⊆ rightExtFinset E.src x :=
    Finset.sdiff_eq_empty_iff_subset.mp hdiff
  have hle : outDeg E.tgt x ≤ outDeg E.src x := by
    rw [outDeg_eq_card, outDeg_eq_card]
    exact Finset.card_le_card hsub
  omega

/-! ### Periodicity for crossing occurrences -/

omit [DecidableEq α] in
/-- Elementary Euclidean periodicity lemma (ordered case `p ≤ q`): if a word `x` of length
`p + q - 1` (`1 ≤ p ≤ q`) has both period `p` and period `q`, then `x[p - 1] = x[q - 1]`. -/
private theorem period_pair_eq_at_pred_le :
    ∀ (s : ℕ) {p q : ℕ} {x : List α},
      p + q = s → (hp : 1 ≤ p) → (hpq : p ≤ q) → (hlen : x.length = p + q - 1) →
      (∀ i (hi : i + p < x.length), x[i]'(by omega) = x[i + p]'hi) →
      (∀ i (hi : i + q < x.length), x[i]'(by omega) = x[i + q]'hi) →
      x[p - 1]'(by omega) = x[q - 1]'(by omega) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro p q x hs hp hpq hlen hper_p hper_q
    by_cases heq : p = q
    · subst heq; rfl
    · have hlt : p < q := by omega
      set y := x.drop p
      have hylen : y.length = p + (q - p) - 1 := by
        simp only [y, List.length_drop]; omega
      have hy_p : ∀ i (hi : i + p < y.length), y[i]'(by omega) = y[i + p]'hi := by
        intro i hi
        simp only [y, List.getElem_drop]
        have h1 := hper_p (p + i) (by omega)
        simpa [Nat.add_assoc] using h1
      have hy_qp : ∀ i (hi : i + (q - p) < y.length),
          y[i]'(by omega) = y[i + (q - p)]'hi := by
        intro i hi
        simp only [y, List.getElem_drop]
        have h1 : x[i]'(by omega) = x[i + p]'(by omega) := hper_p i (by omega)
        have h2 : x[i]'(by omega) = x[i + q]'(by omega) := hper_q i (by omega)
        calc
          x[p + i]'(by omega) = x[i + p]'(by omega) := by congr 1; omega
          _ = x[i]'(by omega) := h1.symm
          _ = x[i + q]'(by omega) := h2
          _ = x[p + (i + (q - p))]'(by omega) := by congr 1; omega
      have hrec : y[p - 1]'(by omega) = y[q - p - 1]'(by omega) := by
        by_cases hcmp : p ≤ q - p
        · exact ih (p + (q - p)) (by omega) (p := p) (q := q - p) (x := y)
            rfl hp hcmp hylen hy_p hy_qp
        · exact (ih ((q - p) + p) (by omega) (p := q - p) (q := p) (x := y)
            rfl (by omega) (by omega) (by omega) hy_qp hy_p).symm
      simp only [y, List.getElem_drop] at hrec
      have h1 : x[p - 1]'(by omega) = x[p - 1 + p]'(by omega) := hper_p (p - 1) (by omega)
      calc
        x[p - 1]'(by omega) = x[p - 1 + p]'(by omega) := h1
        _ = x[p + (p - 1)]'(by omega) := by congr 1; omega
        _ = x[p + (q - p - 1)]'(by omega) := hrec
        _ = x[q - 1]'(by omega) := by congr 1; omega

omit [DecidableEq α] in
/-- Elementary Euclidean periodicity lemma: if a word `x` of length `p + q - 1` (`p, q ≥ 1`)
has both period `p` and period `q`, then `x[p - 1] = x[q - 1]`. -/
private theorem period_pair_eq_at_pred {p q : ℕ} {x : List α}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hlen : x.length = p + q - 1)
    (hper_p : ∀ i (hi : i + p < x.length), x[i]'(by omega) = x[i + p]'hi)
    (hper_q : ∀ i (hi : i + q < x.length), x[i]'(by omega) = x[i + q]'hi) :
    x[p - 1]'(by omega) = x[q - 1]'(by omega) := by
  by_cases hpq : p ≤ q
  · exact period_pair_eq_at_pred_le (p + q) rfl hp hpq hlen hper_p hper_q
  · exact (period_pair_eq_at_pred_le (q + p) rfl hq (by omega) (by omega) hper_q hper_p).symm

/-- Unified right-extension periodicity: for three occurrences `l₁ < l₂ < l₃` of `x` in `T'`
with `l₃ ≤ l₁ + x.length + 1`, the occurrences at `l₁` and `l₂` have the exact same immediately
following character. -/
theorem right_ext_eq_of_three_occ_le_add_one {T' x : List α} {l₁ l₂ l₃ : ℕ}
    (h1 : l₁ ∈ occPositions T' x) (h2 : l₂ ∈ occPositions T' x) (h3 : l₃ ∈ occPositions T' x)
    (h12 : l₁ < l₂) (h23 : l₂ < l₃) (hdiam : l₃ ≤ l₁ + x.length + 1) :
    T'[l₁ + x.length]? = T'[l₂ + x.length]? := by
  have hle3 := occPositions_le h3
  have hlt1 : l₁ + x.length < T'.length := by omega
  have hlt2 : l₂ + x.length < T'.length := by omega
  rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2]
  congr 1
  by_cases hcase : l₃ ≤ l₁ + x.length
  · set k := l₁ + x.length - l₃
    have hk1 : k < x.length := by omega
    have hk2 : k + (l₂ - l₁) < x.length := by omega
    have h_t1 : T'[l₁ + x.length]'hlt1 = x[k]'hk1 := by
      have := getElem_of_mem_occPositions h3 hk1
      simpa [k, show l₃ + (l₁ + x.length - l₃) = l₁ + x.length by omega] using this
    have h_t2 : T'[l₂ + x.length]'hlt2 = x[k + (l₂ - l₁)]'hk2 := by
      have := getElem_of_mem_occPositions h3 hk2
      simpa [k, show l₃ + (l₁ + x.length - l₃ + (l₂ - l₁)) = l₂ + x.length by omega] using this
    have h_p1 : T'[l₂ + k]'(by omega) = x[k]'hk1 := getElem_of_mem_occPositions h2 hk1
    have h_p2 : T'[l₁ + (k + (l₂ - l₁))]'(by omega) = x[k + (l₂ - l₁)]'hk2 :=
      getElem_of_mem_occPositions h1 hk2
    have hidx : l₁ + (k + (l₂ - l₁)) = l₂ + k := by omega
    calc
      T'[l₁ + x.length]'hlt1 = x[k]'hk1 := h_t1
      _ = T'[l₂ + k]'(by omega) := h_p1.symm
      _ = T'[l₁ + (k + (l₂ - l₁))]'(by omega) := by congr 1; exact hidx.symm
      _ = x[k + (l₂ - l₁)]'hk2 := h_p2
      _ = T'[l₂ + x.length]'hlt2 := h_t2.symm
  · have hbound : l₃ = l₁ + x.length + 1 := by omega
    set p := l₂ - l₁
    set q := l₃ - l₂
    have hper_p : ∀ i (hi : i + p < x.length), x[i]'(by omega) = x[i + p]'hi := by
      intro i hi
      have ha := getElem_of_mem_occPositions h2 (k := i) (by omega)
      have hb := getElem_of_mem_occPositions h1 (k := i + p) hi
      calc
        x[i]'(by omega) = T'[l₂ + i]'(by omega) := ha.symm
        _ = T'[l₁ + (i + p)]'(by omega) := by congr 1; omega
        _ = x[i + p]'hi := hb
    have hper_q : ∀ i (hi : i + q < x.length), x[i]'(by omega) = x[i + q]'hi := by
      intro i hi
      have ha := getElem_of_mem_occPositions h3 (k := i) (by omega)
      have hb := getElem_of_mem_occPositions h2 (k := i + q) hi
      calc
        x[i]'(by omega) = T'[l₃ + i]'(by omega) := ha.symm
        _ = T'[l₂ + (i + q)]'(by omega) := by congr 1; omega
        _ = x[i + q]'hi := hb
    have h_eq := period_pair_eq_at_pred (by omega) (by omega) (by omega) hper_p hper_q
    have h_t1 : T'[l₁ + x.length]'hlt1 = x[q - 1]'(by omega) := by
      have := getElem_of_mem_occPositions h2 (k := q - 1) (by omega)
      simpa [q, show l₂ + (l₃ - l₂ - 1) = l₁ + x.length by omega] using this
    have h_t2 : T'[l₂ + x.length]'hlt2 = x[p - 1]'(by omega) := by
      have := getElem_of_mem_occPositions h3 (k := p - 1) (by omega)
      simpa [p, show l₃ + (l₂ - l₁ - 1) = l₂ + x.length by omega] using this
    exact h_t1.trans (h_eq.symm.trans h_t2.symm)

/-- Unified left-extension periodicity: for three occurrences `l₁ < l₂ < l₃` of `x` in `T'`
with `l₃ ≤ l₁ + x.length + 1`, the occurrences at `l₂` and `l₃` have the exact same immediately
preceding character. -/
theorem left_ext_eq_of_three_occ_le_add_one {T' x : List α} {l₁ l₂ l₃ : ℕ}
    (h1 : l₁ ∈ occPositions T' x) (h2 : l₂ ∈ occPositions T' x) (h3 : l₃ ∈ occPositions T' x)
    (h12 : l₁ < l₂) (h23 : l₂ < l₃) (hdiam : l₃ ≤ l₁ + x.length + 1) :
    T'[l₂ - 1]? = T'[l₃ - 1]? := by
  have hle3 := occPositions_le h3
  have hlt2 : l₂ - 1 < T'.length := by omega
  have hlt3 : l₃ - 1 < T'.length := by omega
  rw [List.getElem?_eq_getElem hlt2, List.getElem?_eq_getElem hlt3]
  congr 1
  by_cases hcase : l₃ ≤ l₁ + x.length
  · set k := l₂ - 1 - l₁
    have hk1 : k < x.length := by omega
    have hk2 : k + (l₃ - l₂) < x.length := by omega
    have h_t2 : T'[l₂ - 1]'hlt2 = x[k]'hk1 := by
      have := getElem_of_mem_occPositions h1 hk1
      simpa [k, show l₁ + (l₂ - 1 - l₁) = l₂ - 1 by omega] using this
    have h_t3 : T'[l₃ - 1]'hlt3 = x[k + (l₃ - l₂)]'hk2 := by
      have := getElem_of_mem_occPositions h1 hk2
      simpa [k, show l₁ + (l₂ - 1 - l₁ + (l₃ - l₂)) = l₃ - 1 by omega] using this
    have h_p1 : T'[l₃ + k]'(by omega) = x[k]'hk1 := getElem_of_mem_occPositions h3 hk1
    have h_p2 : T'[l₂ + (k + (l₃ - l₂))]'(by omega) = x[k + (l₃ - l₂)]'hk2 :=
      getElem_of_mem_occPositions h2 hk2
    have hidx : l₂ + (k + (l₃ - l₂)) = l₃ + k := by omega
    calc
      T'[l₂ - 1]'hlt2 = x[k]'hk1 := h_t2
      _ = T'[l₃ + k]'(by omega) := h_p1.symm
      _ = T'[l₂ + (k + (l₃ - l₂))]'(by omega) := by congr 1; exact hidx.symm
      _ = x[k + (l₃ - l₂)]'hk2 := h_p2
      _ = T'[l₃ - 1]'hlt3 := h_t3.symm
  · have hbound : l₃ = l₁ + x.length + 1 := by omega
    set p := l₂ - l₁
    set q := l₃ - l₂
    have hper_p : ∀ i (hi : i + p < x.length), x[i]'(by omega) = x[i + p]'hi := by
      intro i hi
      have ha := getElem_of_mem_occPositions h2 (k := i) (by omega)
      have hb := getElem_of_mem_occPositions h1 (k := i + p) hi
      calc
        x[i]'(by omega) = T'[l₂ + i]'(by omega) := ha.symm
        _ = T'[l₁ + (i + p)]'(by omega) := by congr 1; omega
        _ = x[i + p]'hi := hb
    have hper_q : ∀ i (hi : i + q < x.length), x[i]'(by omega) = x[i + q]'hi := by
      intro i hi
      have ha := getElem_of_mem_occPositions h3 (k := i) (by omega)
      have hb := getElem_of_mem_occPositions h2 (k := i + q) hi
      calc
        x[i]'(by omega) = T'[l₃ + i]'(by omega) := ha.symm
        _ = T'[l₂ + (i + q)]'(by omega) := by congr 1; omega
        _ = x[i + q]'hi := hb
    have h_eq := period_pair_eq_at_pred (by omega) (by omega) (by omega) hper_p hper_q
    have h_t2 : T'[l₂ - 1]'hlt2 = x[p - 1]'(by omega) := by
      have := getElem_of_mem_occPositions h1 (k := p - 1) (by omega)
      simpa [p, show l₁ + (l₂ - l₁ - 1) = l₂ - 1 by omega] using this
    have h_t3 : T'[l₃ - 1]'hlt3 = x[q - 1]'(by omega) := by
      have := getElem_of_mem_occPositions h2 (k := q - 1) (by omega)
      simpa [q, show l₂ + (l₃ - l₂ - 1) = l₃ - 1 by omega] using this
    exact h_t2.trans (h_eq.trans h_t3.symm)

/-! ### Diameter bounds and consequences on crossing sets -/

theorem paperCrossOccs_diam (E : SingleEdit α) (x : List α) {l₁ l₂ : ℕ}
    (h1 : l₁ ∈ paperCrossOccs E x) (h2 : l₂ ∈ paperCrossOccs E x) :
    l₂ ≤ l₁ + x.length + 1 := by
  rw [mem_paperCrossOccs] at h1 h2
  have := E.rightCut_le_leftCut_add_one
  omega

theorem cutCrossOccs_diam (T' x : List α) (c : ℕ) {l₁ l₂ : ℕ}
    (h1 : l₁ ∈ cutCrossOccs T' c x) (h2 : l₂ ∈ cutCrossOccs T' c x) :
    l₂ ≤ l₁ + x.length + 1 := by
  rw [mem_cutCrossOccs] at h1 h2
  omega

theorem rightCutOccs_diam (E : SingleEdit α) (x : List α) {l₁ l₂ : ℕ}
    (h1 : l₁ ∈ rightCutOccs E x) (h2 : l₂ ∈ rightCutOccs E x) :
    l₂ ≤ l₁ + x.length + 1 := by
  rw [mem_rightCutOccs] at h1 h2
  omega

theorem leftCutOccs_diam (E : SingleEdit α) (x : List α) {l₁ l₂ : ℕ}
    (h1 : l₁ ∈ leftCutOccs E x) (h2 : l₂ ∈ leftCutOccs E x) :
    l₂ ≤ l₁ + x.length + 1 := by
  rw [mem_leftCutOccs] at h1 h2
  omega

theorem rightExtsOf_subset_endpoints {T' x : List α} {S : Finset ℕ} (hS : S.Nonempty)
    (hsub : S ⊆ occPositions T' x)
    (hdiam : ∀ l₁ ∈ S, ∀ l₂ ∈ S, l₂ ≤ l₁ + x.length + 1) :
    ∀ a ∈ rightExtsOf T' x S,
      T'[S.min' hS + x.length]? = some a ∨ T'[S.max' hS + x.length]? = some a := by
  intro a ha
  obtain ⟨l, hl, hget⟩ := mem_rightExtsOf.mp ha
  set xL := S.min' hS
  set xR := S.max' hS
  have hxL : xL ∈ S := Finset.min'_mem S hS
  have hxR : xR ∈ S := Finset.max'_mem S hS
  have hle1 : xL ≤ l := Finset.min'_le S l hl
  have hle2 : l ≤ xR := Finset.le_max' S l hl
  by_cases h1 : l = xL
  · left; rwa [← h1]
  by_cases h2 : l = xR
  · right; rwa [← h2]
  · left
    have heq := right_ext_eq_of_three_occ_le_add_one (hsub hxL) (hsub hl) (hsub hxR)
      (by omega) (by omega) (hdiam xL hxL xR hxR)
    exact heq.trans hget

theorem leftExtsOf_subset_endpoints {T' x : List α} {S : Finset ℕ} (hS : S.Nonempty)
    (hsub : S ⊆ occPositions T' x)
    (hdiam : ∀ l₁ ∈ S, ∀ l₂ ∈ S, l₂ ≤ l₁ + x.length + 1) :
    ∀ a ∈ leftExtsOf T' S,
      (0 < S.min' hS ∧ T'[S.min' hS - 1]? = some a) ∨
        (0 < S.max' hS ∧ T'[S.max' hS - 1]? = some a) := by
  intro a ha
  obtain ⟨l, hl, hpos, hget⟩ := mem_leftExtsOf.mp ha
  set xL := S.min' hS
  set xR := S.max' hS
  have hxL : xL ∈ S := Finset.min'_mem S hS
  have hxR : xR ∈ S := Finset.max'_mem S hS
  have hle1 : xL ≤ l := Finset.min'_le S l hl
  have hle2 : l ≤ xR := Finset.le_max' S l hl
  by_cases h1 : l = xL
  · left; subst h1; exact ⟨hpos, hget⟩
  by_cases h2 : l = xR
  · right; subst h2; exact ⟨hpos, hget⟩
  · right
    have heq := left_ext_eq_of_three_occ_le_add_one (hsub hxL) (hsub hl) (hsub hxR)
      (by omega) (by omega) (hdiam xL hxL xR hxR)
    exact ⟨by omega, heq.symm.trans hget⟩

theorem rightExtsOf_card_le_two {T' x : List α} {S : Finset ℕ}
    (hsub : S ⊆ occPositions T' x)
    (hdiam : ∀ l₁ ∈ S, ∀ l₂ ∈ S, l₂ ≤ l₁ + x.length + 1) :
    (rightExtsOf T' x S).card ≤ 2 := by
  by_cases hS : S.Nonempty
  · set xL := S.min' hS
    set xR := S.max' hS
    let sL : Finset α := match T'[xL + x.length]? with | some a => {a} | none => ∅
    let sR : Finset α := match T'[xR + x.length]? with | some a => {a} | none => ∅
    have hsub_pair : rightExtsOf T' x S ⊆ sL ∪ sR := by
      intro a ha
      rw [Finset.mem_union]
      rcases rightExtsOf_subset_endpoints hS hsub hdiam a ha with hL | hR
      · left; simp [sL, xL, hL]
      · right; simp [sR, xR, hR]
    have hcardL : sL.card ≤ 1 := by
      dsimp only [sL]
      cases T'[xL + x.length]? <;> simp
    have hcardR : sR.card ≤ 1 := by
      dsimp only [sR]
      cases T'[xR + x.length]? <;> simp
    calc
      (rightExtsOf T' x S).card ≤ (sL ∪ sR).card := Finset.card_le_card hsub_pair
      _ ≤ sL.card + sR.card := Finset.card_union_le sL sR
      _ ≤ 2 := by omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    simp [hS]

theorem rightExtsOf_card_le_one_of_card_le_one {T' x : List α} {S : Finset ℕ}
    (hcard : S.card ≤ 1) : (rightExtsOf T' x S).card ≤ 1 := by
  by_cases hS : S.Nonempty
  · have h1 : S.card = 1 := by
      have := Finset.card_pos.mpr hS; omega
    obtain ⟨l, rfl⟩ := Finset.card_eq_one.mp h1
    exact rightExtsOf_singleton_card_le T' x l
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    simp [hS]

theorem outDeg_tgt_le_add_two (E : SingleEdit α) (x : List α) :
    outDeg E.tgt x ≤ outDeg E.src x + 2 := by
  have h1 : (rightExtFinset E.tgt x \ rightExtFinset E.src x).card ≤ 2 := by
    have hsub := rightExt_sdiff_subset_leftCut E x
    have hcard := rightExtsOf_card_le_two (T' := E.tgt) (x := x) (S := leftCutOccs E x)
      (fun l hl ↦ (mem_leftCutOccs.mp hl).1)
      (fun l₁ h1 l₂ h2 ↦ leftCutOccs_diam E x h1 h2)
    exact (Finset.card_le_card hsub).trans hcard
  have h2 : (rightExtFinset E.tgt x).card ≤
      (rightExtFinset E.src x).card + (rightExtFinset E.tgt x \ rightExtFinset E.src x).card := by
    have hsub : rightExtFinset E.tgt x ⊆
        rightExtFinset E.src x ∪ (rightExtFinset E.tgt x \ rightExtFinset E.src x) := by
      intro a ha
      by_cases hs : a ∈ rightExtFinset E.src x
      · exact Finset.mem_union_left _ hs
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, hs⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [outDeg_eq_card, outDeg_eq_card]
  omega

/-- If `S` is nonempty and `¬ isLeftMaxOn T' S`, then `0 < S.min' hS` and every `l ∈ S` is
preceded by the exact same character `T'[S.min' hS - 1]`. -/
theorem all_left_ext_eq_of_not_isLeftMaxOn {T' x : List α} {S : Finset ℕ} (hS : S.Nonempty)
    (hsub : S ⊆ occPositions T' x) (hnot : ¬ isLeftMaxOn T' S) :
    0 < S.min' hS ∧
      ∀ l ∈ S, 0 < l ∧ T'[l - 1]? = T'[S.min' hS - 1]? := by
  have h0 : 0 ∉ S := fun h ↦ hnot (Or.inl h)
  have hlt2 : (leftExtsOf T' S).card < 2 := by
    by_contra hge; exact hnot (Or.inr (by omega))
  have hxL_mem : S.min' hS ∈ S := Finset.min'_mem S hS
  have hxL_pos : 0 < S.min' hS := by
    by_contra h; exact h0 (show 0 = S.min' hS by omega ▸ hxL_mem)
  refine ⟨hxL_pos, ?_⟩
  intro l hl
  have hl_pos : 0 < l := by
    have := Finset.min'_le S l hl; omega
  have hle_l := occPositions_le (hsub hl)
  have hle_xL := occPositions_le (hsub hxL_mem)
  have hmem_l : T'[l - 1]'(by omega) ∈ leftExtsOf T' S :=
    mem_leftExtsOf.mpr ⟨l, hl, hl_pos, List.getElem?_eq_getElem (by omega)⟩
  have hmem_xL : T'[S.min' hS - 1]'(by omega) ∈ leftExtsOf T' S :=
    mem_leftExtsOf.mpr ⟨S.min' hS, hxL_mem, hxL_pos, List.getElem?_eq_getElem (by omega)⟩
  have heq : T'[l - 1]'(by omega) = T'[S.min' hS - 1]'(by omega) := by
    by_contra hne
    have h2 : 2 ≤ (leftExtsOf T' S).card :=
      Finset.one_lt_card.mpr ⟨_, hmem_l, _, hmem_xL, hne⟩
    omega
  exact ⟨hl_pos, by
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), heq]⟩

/-- If `S` is nonempty and `¬ isRightMaxOn T' x S`, then `S.max' hS + x.length < T'.length` and
every `l ∈ S` is followed by the exact same character `T'[S.min' hS + x.length]`. -/
theorem all_right_ext_eq_of_not_isRightMaxOn {T' x : List α} {S : Finset ℕ} (hS : S.Nonempty)
    (hsub : S ⊆ occPositions T' x) (hnot : ¬ isRightMaxOn T' x S) :
    S.max' hS + x.length < T'.length ∧
      ∀ l ∈ S, l + x.length < T'.length ∧
        T'[l + x.length]? = T'[S.min' hS + x.length]? := by
  have hnosuf : ∀ l ∈ S, l + x.length ≠ T'.length := fun l hl h ↦ hnot (Or.inl ⟨l, hl, h⟩)
  have hlt2 : (rightExtsOf T' x S).card < 2 := by
    by_contra hge; exact hnot (Or.inr (by omega))
  have hxL_mem : S.min' hS ∈ S := Finset.min'_mem S hS
  have hxR_mem : S.max' hS ∈ S := Finset.max'_mem S hS
  have hle_xR := occPositions_le (hsub hxR_mem)
  have hle_xL := occPositions_le (hsub hxL_mem)
  have hlt_xR : S.max' hS + x.length < T'.length := by
    have := hnosuf _ hxR_mem; omega
  have hlt_xL : S.min' hS + x.length < T'.length := by
    have := hnosuf _ hxL_mem; omega
  refine ⟨hlt_xR, ?_⟩
  intro l hl
  have hle_l := occPositions_le (hsub hl)
  have hlt_l : l + x.length < T'.length := by
    have := hnosuf l hl; omega
  have hmem_l : T'[l + x.length]'hlt_l ∈ rightExtsOf T' x S :=
    mem_rightExtsOf.mpr ⟨l, hl, List.getElem?_eq_getElem hlt_l⟩
  have hmem_xL : T'[S.min' hS + x.length]'hlt_xL ∈ rightExtsOf T' x S :=
    mem_rightExtsOf.mpr ⟨S.min' hS, hxL_mem, List.getElem?_eq_getElem hlt_xL⟩
  have heq : T'[l + x.length]'hlt_l = T'[S.min' hS + x.length]'hlt_xL := by
    by_contra hne
    have h2 : 2 ≤ (rightExtsOf T' x S).card :=
      Finset.one_lt_card.mpr ⟨_, hmem_l, _, hmem_xL, hne⟩
    omega
  exact ⟨hlt_l, by rw [List.getElem?_eq_getElem hlt_l, List.getElem?_eq_getElem hlt_xL, heq]⟩

/-- If `isLeftMaxOn T' S` and `0 < S.min' hS`, then `S.min'` and `S.max'` are preceded by
distinct characters in `T'`. -/
theorem left_ext_ne_of_isLeftMaxOn_pos {T' x : List α} {S : Finset ℕ} (hS : S.Nonempty)
    (hsub : S ⊆ occPositions T' x)
    (hdiam : ∀ l₁ ∈ S, ∀ l₂ ∈ S, l₂ ≤ l₁ + x.length + 1)
    (hlm : isLeftMaxOn T' S) (hpos : 0 < S.min' hS) :
    T'[S.min' hS - 1]? ≠ T'[S.max' hS - 1]? := by
  have h0 : 0 ∉ S := fun h ↦ by have := Finset.min'_le S 0 h; omega
  have hcard : 2 ≤ (leftExtsOf T' S).card := hlm.resolve_left h0
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (leftExtsOf T' S).card)
  have ha' := leftExtsOf_subset_endpoints hS hsub hdiam a ha
  have hb' := leftExtsOf_subset_endpoints hS hsub hdiam b hb
  intro heq
  rcases ha' with ⟨_, haL⟩ | ⟨_, haR⟩ <;> rcases hb' with ⟨_, hbL⟩ | ⟨_, hbR⟩
  · exact hab (Option.some.inj (haL.symm.trans hbL))
  · exact hab (Option.some.inj (haL.symm.trans (heq.trans hbR)))
  · exact hab (Option.some.inj (haR.symm.trans (heq.symm.trans hbL)))
  · exact hab (Option.some.inj (haR.symm.trans hbR))

/-- If `isRightMaxOn T' x S` and `S.max' hS + x.length < T'.length`, then `S.min'` and `S.max'`
are followed by distinct characters in `T'`. -/
theorem right_ext_ne_of_isRightMaxOn_lt {T' x : List α} {S : Finset ℕ} (hS : S.Nonempty)
    (hsub : S ⊆ occPositions T' x)
    (hdiam : ∀ l₁ ∈ S, ∀ l₂ ∈ S, l₂ ≤ l₁ + x.length + 1)
    (hrm : isRightMaxOn T' x S) (hlt : S.max' hS + x.length < T'.length) :
    T'[S.min' hS + x.length]? ≠ T'[S.max' hS + x.length]? := by
  have hnosuf : ¬ ∃ l ∈ S, l + x.length = T'.length := by
    rintro ⟨l, hl, heq⟩
    have := Finset.le_max' S l hl
    omega
  have hcard : 2 ≤ (rightExtsOf T' x S).card := hrm.resolve_left hnosuf
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (rightExtsOf T' x S).card)
  have ha' := rightExtsOf_subset_endpoints hS hsub hdiam a ha
  have hb' := rightExtsOf_subset_endpoints hS hsub hdiam b hb
  intro heq
  rcases ha' with haL | haR <;> rcases hb' with hbL | hbR
  · exact hab (Option.some.inj (haL.symm.trans hbL))
  · exact hab (Option.some.inj (haL.symm.trans (heq.trans hbR)))
  · exact hab (Option.some.inj (haR.symm.trans (heq.symm.trans hbL)))
  · exact hab (Option.some.inj (haR.symm.trans hbR))

end Papers.arxiv_2502_05915
