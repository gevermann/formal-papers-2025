module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Barrese, Jennifer Elder, Pamela E.
   Harris, Anthony Simpson, "Enumerating Flat Fubini Rankings", arXiv:2504.06466,
   https://arxiv.org/abs/2504.06466. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Standardization
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2504_06466.WeakFlatRunBounds

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

/-!
# Median Definitions and Run-Split Helpers for Weakly Flattened Rankings

Definitions and structural lemmas for the median-based maximum run-count analysis in
*Enumerating Flat Fubini Rankings* (`arXiv:2504.06466`, Section 3.2):

- **Sorted content word and rational median (`sortedWordOfContent`, `wordMedian`,
  `contentMedian`, `contentBelowMedian`, `contentAboveMedian`)**: canonical non-decreasing word
  realizing a content list `a`, exact rational median via `lexNormalForm`, and invariance of the
  strictly below-median and strictly above-median counts under fixed content
  (`count_lt_wordMedian_eq`, `count_gt_wordMedian_eq`, `card_filter_lt_wordMedian_eq`,
  `card_filter_gt_wordMedian_eq`).
- **Fixed-content objective and run-partition helpers (`maxWeakFlatRunsWithContent`,
  `sorted_median_bounds`, `mem_filter_of_perm`, `head_weakAscentRuns_le`)**: maximum run count
  among weakly flattened Fubini rankings of content `a`, together with median-tail bounds,
  ranking reconstruction from valid words, and leading-term monotonicity lemmas.

## Main declarations

- `Papers.«arxiv-2504.06466».sortedWordOfContentAux`,
  `Papers.«arxiv-2504.06466».sortedWordOfContent`,
  `Papers.«arxiv-2504.06466».wordContent_sortedWordOfContent`,
  `Papers.«arxiv-2504.06466».perm_toWord_sortedWordOfContent`,
  `Papers.«arxiv-2504.06466».lexNormalForm_toWord_eq_sortedWordOfContent`,
  `Papers.«arxiv-2504.06466».isFubiniWord_sortedWordOfContent`.
- `Papers.«arxiv-2504.06466».wordMedian`, `Papers.«arxiv-2504.06466».contentMedian`,
  `Papers.«arxiv-2504.06466».contentBelowMedian`,
  `Papers.«arxiv-2504.06466».contentAboveMedian`,
  `Papers.«arxiv-2504.06466».wordMedian_toWord_eq`,
  `Papers.«arxiv-2504.06466».count_lt_wordMedian_eq`,
  `Papers.«arxiv-2504.06466».count_gt_wordMedian_eq`,
  `Papers.«arxiv-2504.06466».card_filter_lt_wordMedian_eq`,
  `Papers.«arxiv-2504.06466».card_filter_gt_wordMedian_eq`.
- `Papers.«arxiv-2504.06466».maxWeakFlatRunsWithContent`,
  `Papers.«arxiv-2504.06466».rankingOfFubiniWord'`,
  `Papers.«arxiv-2504.06466».toWord_rankingOfFubiniWord'`,
  `Papers.«arxiv-2504.06466».mem_filter_of_perm`,
  `Papers.«arxiv-2504.06466».sorted_median_bounds`,
  `Papers.«arxiv-2504.06466».head_weakAscentRuns_le`.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2504.06466`, Section 3.2):
- Median definitions (`article.tex:619, 634-638`): `wordMedian`, `contentMedian`,
  `contentBelowMedian`, `contentAboveMedian`.
- Fixed-content maximum run objective (`article.tex:617-625`): `maxWeakFlatRunsWithContent` and
  structural lemmas preparing Theorem `\ref{thm:sec6}`.

-/

public section

namespace Papers.arxiv_2504_06466

/-! ### Sorted content words, rational median, and below/above-median counts -/

section MedianDefinitions

/-- Auxiliary construction of the canonical weakly increasing 1-indexed word realizing a content
list `a`, shifted by `offset`. -/
def sortedWordOfContentAux (offset : ℕ) : List ℕ → List ℕ
  | [] => []
  | k :: ks => List.replicate k (offset + 1) ++ sortedWordOfContentAux (offset + 1) ks

/-- Canonical weakly increasing 1-indexed word realizing the content vector `a`. -/
def sortedWordOfContent (a : List ℕ) : List ℕ :=
  sortedWordOfContentAux 0 a

theorem sortedWordOfContent_def (a : List ℕ) :
    sortedWordOfContent a = sortedWordOfContentAux 0 a := by
  unfold sortedWordOfContent; rfl

private theorem sortedWordOfContentAux_nil (offset : ℕ) :
    sortedWordOfContentAux offset [] = [] := by
  unfold sortedWordOfContentAux; rfl

private theorem sortedWordOfContentAux_cons (offset k : ℕ) (ks : List ℕ) :
    sortedWordOfContentAux offset (k :: ks) =
      List.replicate k (offset + 1) ++ sortedWordOfContentAux (offset + 1) ks := by
  rfl

private theorem length_sortedWordOfContentAux (offset : ℕ) (a : List ℕ) :
    (sortedWordOfContentAux offset a).length = a.sum := by
  induction a generalizing offset with
  | nil => simp [sortedWordOfContentAux_nil]
  | cons k ks ih => simp [sortedWordOfContentAux_cons, ih]

@[simp]
theorem length_sortedWordOfContent (a : List ℕ) :
    (sortedWordOfContent a).length = a.sum := by
  rw [sortedWordOfContent_def, length_sortedWordOfContentAux]

private theorem bounds_sortedWordOfContentAux (offset : ℕ) (a : List ℕ) :
    ∀ x ∈ sortedWordOfContentAux offset a, offset + 1 ≤ x ∧ x ≤ offset + a.length := by
  induction a generalizing offset with
  | nil => simp [sortedWordOfContentAux_nil]
  | cons k ks ih =>
    intro x hx
    rw [sortedWordOfContentAux_cons, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | hx
    · simp
    · obtain ⟨h1, h2⟩ := ih (offset + 1) x hx
      simp only [List.length_cons]
      omega

private theorem pairwise_le_sortedWordOfContentAux (offset : ℕ) (a : List ℕ) :
    (sortedWordOfContentAux offset a).Pairwise (· ≤ ·) := by
  induction a generalizing offset with
  | nil => simp [sortedWordOfContentAux_nil]
  | cons k ks ih =>
    rw [sortedWordOfContentAux_cons, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih (offset + 1), ?_⟩
    intro x hx y hy
    rw [List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩
    have hyb := (bounds_sortedWordOfContentAux (offset + 1) ks y hy).1
    omega

theorem pairwise_le_sortedWordOfContent (a : List ℕ) :
    (sortedWordOfContent a).Pairwise (· ≤ ·) :=
  pairwise_le_sortedWordOfContentAux 0 a

private theorem count_sortedWordOfContentAux (offset : ℕ) (a : List ℕ) (i : ℕ) :
    (sortedWordOfContentAux offset a).count (offset + 1 + i) =
      if hi : i < a.length then a[i] else 0 := by
  induction a generalizing offset i with
  | nil => simp [sortedWordOfContentAux_nil]
  | cons k ks ih =>
    rw [sortedWordOfContentAux_cons, List.count_append, List.count_replicate]
    cases i with
    | zero =>
      have h0 : (sortedWordOfContentAux (offset + 1) ks).count (offset + 1 + 0) = 0 := by
        rw [List.count_eq_zero]
        intro hm
        have hb := (bounds_sortedWordOfContentAux (offset + 1) ks _ hm).1
        omega
      simp [h0]
    | succ j =>
      have hshift : offset + 1 + (j + 1) = (offset + 1) + 1 + j := by omega
      have hne : (offset + 1 == offset + 1 + (j + 1)) = false := by simp
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add, hshift, ih (offset + 1) j,
        List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ]

theorem count_sortedWordOfContent (a : List ℕ) (i : ℕ) :
    (sortedWordOfContent a).count (i + 1) = if hi : i < a.length then a[i] else 0 := by
  rw [sortedWordOfContent_def]
  simpa [Nat.add_comm] using count_sortedWordOfContentAux 0 a i

private theorem count_sortedWordOfContent_zero (a : List ℕ) :
    (sortedWordOfContent a).count 0 = 0 := by
  rw [List.count_eq_zero, sortedWordOfContent_def]
  intro hm
  have hb := (bounds_sortedWordOfContentAux 0 a 0 hm).1
  omega

theorem wordContent_sortedWordOfContent {a : List ℕ} :
    wordContent a.length (sortedWordOfContent a) = a := by
  apply List.ext_getElem
  · simp [length_wordContent]
  · intro i hi1 hi2
    rw [length_wordContent] at hi1
    rw [getElem_wordContent _ _ i hi1, count_sortedWordOfContent]
    simp [hi2]

theorem perm_toWord_sortedWordOfContent {n : ℕ} (r : Fin n → Fin n) :
    (toWord r).Perm (sortedWordOfContent (content r)) := by
  rw [List.perm_iff_count]
  intro x
  cases x with
  | zero =>
    have h1 : (toWord r).count 0 = 0 := by
      rw [List.count_eq_zero, mem_toWord_iff]
      rintro ⟨p, hp⟩
      omega
    rw [h1, count_sortedWordOfContent_zero]
  | succ i =>
    rw [count_sortedWordOfContent]
    by_cases hi : i < n
    · have hi' : i < (content r).length := by simp [length_content, hi]
      simp only [hi', ↓reduceDIte]
      have hcnt := content_eq_wordContent r
      have hget := congrArg (fun l : List ℕ ↦ l[i]?) hcnt
      simp only [content_def, wordContent_def, List.getElem?_ofFn, hi, ↓reduceDIte,
        Option.some.injEq] at hget
      rw [getElem_content r i hi', hget]
    · have hni : ¬ i < (content r).length := by simp [length_content, hi]
      simp only [hni, ↓reduceDIte]
      rw [List.count_eq_zero, mem_toWord_iff]
      rintro ⟨p, hp⟩
      have hlt := (r p).isLt
      omega

theorem lexNormalForm_toWord_eq_sortedWordOfContent {n : ℕ} (r : Fin n → Fin n) :
    (toWord r).lexNormalForm = sortedWordOfContent (content r) := by
  have h1 := (List.lexNormalForm_eq_self_iff (w := sortedWordOfContent (content r))).mpr
    (pairwise_le_sortedWordOfContent (content r))
  rw [← h1, List.lexNormalForm_eq_iff_perm]
  exact perm_toWord_sortedWordOfContent r

/-- The canonical sorted word realizing a valid Fubini content vector `a` is a Fubini word. -/
theorem isFubiniWord_sortedWordOfContent {a : List ℕ} (ha : IsFubiniContent a) :
    IsFubiniWord (sortedWordOfContent a) := by
  let b := a.filter fun x ↦ decide (0 < x)
  have hb_pos : ∀ k ∈ b, 1 ≤ k := by
    intro k hk
    rw [List.mem_filter] at hk
    have hk' : 0 < k := by simpa using hk.2
    omega
  have hsum : b.sum = a.length := by
    dsimp only [b]
    rw [sum_filter_pos_eq_sum, ((isFubiniContent_def a).mp ha).1]
  have hperm : (canonicalFubiniWord b).Perm (sortedWordOfContent a) := by
    rw [List.perm_iff_count]
    intro x
    cases x with
    | zero =>
      have h1 : (canonicalFubiniWord b).count 0 = 0 := by
        rw [List.count_eq_zero, canonicalFubiniWord_def]
        intro hm
        have hb := (bounds_canonicalFubiniWordAux 0 hb_pos 0 hm).1
        omega
      rw [h1, count_sortedWordOfContent_zero]
    | succ i =>
      rw [count_sortedWordOfContent]
      by_cases hi : i < a.length
      · simp only [hi, ↓reduceDIte]
        have hwc := wordContent_canonicalFubiniWord hb_pos
        rw [hsum, expandReducedContent_filter_pos ha] at hwc
        have hget := congrArg (fun l : List ℕ ↦ l[i]?) hwc
        simp only [wordContent_def, List.getElem?_ofFn, hi, ↓reduceDIte] at hget
        rw [List.getElem?_eq_getElem hi] at hget
        exact Option.some.inj hget
      · simp only [hi, ↓reduceDIte]
        rw [List.count_eq_zero, canonicalFubiniWord_def]
        intro hm
        have hb := (bounds_canonicalFubiniWordAux 0 hb_pos (i + 1) hm).2
        omega
  exact (isFubiniWord_canonicalFubiniWord hb_pos).perm hperm

/-- Rational median of a word `w : List ℕ` (defined as `0` for `w = []`): the middle entry of
`w.lexNormalForm` if `w.length` is odd, and the arithmetic mean of the two middle entries if
`w.length` is even. -/
def wordMedian (w : List ℕ) : ℚ :=
  let s := w.lexNormalForm
  if _ : w.length = 0 then 0
  else if w.length % 2 = 1 then
    (s[w.length / 2]'(by rw [List.length_lexNormalForm]; omega) : ℚ)
  else
    ((s[w.length / 2 - 1]'(by rw [List.length_lexNormalForm]; omega) : ℚ) +
     (s[w.length / 2]'(by rw [List.length_lexNormalForm]; omega) : ℚ)) / 2

theorem wordMedian_def (w : List ℕ) :
    wordMedian w =
      let s := w.lexNormalForm
      if _ : w.length = 0 then 0
      else if w.length % 2 = 1 then
        (s[w.length / 2]'(by rw [List.length_lexNormalForm]; omega) : ℚ)
      else
        ((s[w.length / 2 - 1]'(by rw [List.length_lexNormalForm]; omega) : ℚ) +
         (s[w.length / 2]'(by rw [List.length_lexNormalForm]; omega) : ℚ)) / 2 := by
  unfold wordMedian; rfl

theorem wordMedian_perm {w₁ w₂ : List ℕ} (hperm : w₁.Perm w₂) :
    wordMedian w₁ = wordMedian w₂ := by
  have hlen : w₁.length = w₂.length := hperm.length_eq
  have hlex : w₁.lexNormalForm = w₂.lexNormalForm := List.lexNormalForm_eq_iff_perm.mpr hperm
  have hgen : ∀ (n₁ n₂ : ℕ) (s₁ s₂ : List ℕ)
      (hs₁ : s₁.length = n₁) (hs₂ : s₂.length = n₂),
      n₁ = n₂ → s₁ = s₂ →
      (if _ : n₁ = 0 then (0 : ℚ)
       else if n₁ % 2 = 1 then (s₁[n₁ / 2]'(by rw [hs₁]; omega) : ℚ)
       else ((s₁[n₁ / 2 - 1]'(by rw [hs₁]; omega) : ℚ) +
             (s₁[n₁ / 2]'(by rw [hs₁]; omega) : ℚ)) / 2) =
      (if _ : n₂ = 0 then (0 : ℚ)
       else if n₂ % 2 = 1 then (s₂[n₂ / 2]'(by rw [hs₂]; omega) : ℚ)
       else ((s₂[n₂ / 2 - 1]'(by rw [hs₂]; omega) : ℚ) +
             (s₂[n₂ / 2]'(by rw [hs₂]; omega) : ℚ)) / 2) := by
    rintro _ _ _ _ hs₁ hs₂ rfl rfl
    rfl
  rw [wordMedian_def, wordMedian_def]
  exact hgen w₁.length w₂.length w₁.lexNormalForm w₂.lexNormalForm
    (List.length_lexNormalForm w₁) (List.length_lexNormalForm w₂) hlen hlex

/-- Median associated to a content vector `a : List ℕ`. -/
def contentMedian (a : List ℕ) : ℚ :=
  wordMedian (sortedWordOfContent a)

theorem contentMedian_def (a : List ℕ) :
    contentMedian a = wordMedian (sortedWordOfContent a) := by
  unfold contentMedian; rfl

/-- Number of entries $m_a$ strictly below the median in a content vector `a`. -/
def contentBelowMedian (a : List ℕ) : ℕ :=
  ((sortedWordOfContent a).filter fun x : ℕ ↦ decide ((x : ℚ) < contentMedian a)).length

theorem contentBelowMedian_def (a : List ℕ) :
    contentBelowMedian a =
      ((sortedWordOfContent a).filter fun x : ℕ ↦ decide ((x : ℚ) < contentMedian a)).length := by
  unfold contentBelowMedian; rfl

/-- Number of entries $M_a$ strictly above the median in a content vector `a`. -/
def contentAboveMedian (a : List ℕ) : ℕ :=
  ((sortedWordOfContent a).filter fun x : ℕ ↦ decide (contentMedian a < (x : ℚ))).length

theorem contentAboveMedian_def (a : List ℕ) :
    contentAboveMedian a =
      ((sortedWordOfContent a).filter fun x : ℕ ↦ decide (contentMedian a < (x : ℚ))).length := by
  unfold contentAboveMedian; rfl

theorem wordMedian_toWord_eq {n : ℕ} {r : Fin n → Fin n} {a : List ℕ} (hc : content r = a) :
    wordMedian (toWord r) = contentMedian a := by
  rw [contentMedian_def, ← hc]
  exact wordMedian_perm (perm_toWord_sortedWordOfContent r)

/-- For any ranking `r` with `content r = a`, the number of entries of `toWord r` strictly less
than `wordMedian (toWord r)` equals `contentBelowMedian a`. -/
theorem count_lt_wordMedian_eq {n : ℕ} {r : Fin n → Fin n} {a : List ℕ} (hc : content r = a) :
    ((toWord r).filter fun x : ℕ ↦ decide ((x : ℚ) < wordMedian (toWord r))).length =
      contentBelowMedian a := by
  rw [contentBelowMedian_def, wordMedian_toWord_eq hc, ← hc]
  exact ((perm_toWord_sortedWordOfContent r).filter _).length_eq

/-- For any ranking `r` with `content r = a`, the number of entries of `toWord r` strictly greater
than `wordMedian (toWord r)` equals `contentAboveMedian a`. -/
theorem count_gt_wordMedian_eq {n : ℕ} {r : Fin n → Fin n} {a : List ℕ} (hc : content r = a) :
    ((toWord r).filter fun x : ℕ ↦ decide (wordMedian (toWord r) < (x : ℚ))).length =
      contentAboveMedian a := by
  rw [contentAboveMedian_def, wordMedian_toWord_eq hc, ← hc]
  exact ((perm_toWord_sortedWordOfContent r).filter _).length_eq

private theorem length_filter_ofFn_pred {n : ℕ} (f : Fin n → ℕ) (p : ℕ → Bool) :
    ((List.ofFn f).filter p).length = (Finset.univ.filter fun i ↦ p (f i)).card := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.filter_cons, Fin.card_filter_univ_succ]
    cases hp : p (f 0) <;> simp [ih (fun i ↦ f i.succ), add_comm]

theorem card_filter_lt_wordMedian_eq {n : ℕ} {r : Fin n → Fin n} {a : List ℕ}
    (hc : content r = a) :
    (Finset.univ.filter fun p : Fin n ↦ ((r p : ℕ) + 1 : ℚ) < wordMedian (toWord r)).card =
      contentBelowMedian a := by
  rw [← count_lt_wordMedian_eq hc, toWord_def,
    length_filter_ofFn_pred (fun i ↦ (r i : ℕ) + 1)
      (fun x : ℕ ↦ decide ((x : ℚ) < wordMedian (List.ofFn fun i : Fin n ↦ (r i : ℕ) + 1)))]
  congr 1
  ext p
  simp

theorem card_filter_gt_wordMedian_eq {n : ℕ} {r : Fin n → Fin n} {a : List ℕ}
    (hc : content r = a) :
    (Finset.univ.filter fun p : Fin n ↦ wordMedian (toWord r) < ((r p : ℕ) + 1 : ℚ)).card =
      contentAboveMedian a := by
  rw [← count_gt_wordMedian_eq hc, toWord_def,
    length_filter_ofFn_pred (fun i ↦ (r i : ℕ) + 1)
      (fun x : ℕ ↦ decide (wordMedian (List.ofFn fun i : Fin n ↦ (r i : ℕ) + 1) < (x : ℚ)))]
  congr 1
  ext p
  simp

end MedianDefinitions

/-! ### Fixed-content maximum run objective and median/run-partition helpers -/

section FixedContentMaxRuns

/-- Maximum number of runs of weak ascents among weakly flattened Fubini rankings of length
`a.length` with content `a`. -/
def maxWeakFlatRunsWithContent (a : List ℕ) : ℕ :=
  ((weakFlatWeakRunsFR a.length).filter fun r ↦ content r = a).sup fun r ↦
    weakAscentRunCount (toWord r)

theorem maxWeakFlatRunsWithContent_def (a : List ℕ) :
    maxWeakFlatRunsWithContent a =
      ((weakFlatWeakRunsFR a.length).filter fun r ↦ content r = a).sup fun r ↦
        weakAscentRunCount (toWord r) := by
  unfold maxWeakFlatRunsWithContent; rfl

/-- Construct a `Fin n → Fin n` ranking from a Fubini word `w` of length `n`. -/
noncomputable def rankingOfFubiniWord' {n : ℕ} (w : List ℕ) (hw : IsFubiniWord w)
    (hlen : w.length = n) : Fin n → Fin n :=
  let hbounds : ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length := fun x hx ↦
    ⟨((isFubiniWord_def w).mp hw x hx).1, ((isFubiniWord_def w).mp hw x hx).2.1⟩
  Fin.cast hlen ∘ ofWord w hbounds ∘ Fin.cast hlen.symm

/-- Converting `rankingOfFubiniWord' w hw hlen` back to a word recovers `w`. -/
theorem toWord_rankingOfFubiniWord' {n : ℕ} (w : List ℕ) (hw : IsFubiniWord w)
    (hlen : w.length = n) : toWord (rankingOfFubiniWord' w hw hlen) = w := by
  apply List.ext_getElem
  · rw [length_toWord]; exact hlen.symm
  · intro i hi1 hi2
    have hbounds : ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length := fun x hx ↦
      ⟨((isFubiniWord_def w).mp hw x hx).1, ((isFubiniWord_def w).mp hw x hx).2.1⟩
    have hmem := hbounds w[i] (List.getElem_mem hi2)
    rw [getElem_toWord]
    simp only [rankingOfFubiniWord', Function.comp_apply, Fin.val_cast, ofWord_apply]
    omega

/-- Any weakly flattened permutation of `sortedWordOfContent a` lifts to a ranking in the
fixed-content weakly flattened filter `weakFlatWeakRunsFR a.length`. -/
theorem mem_filter_of_perm {a w : List ℕ} (ha : IsFubiniContent a)
    (hperm : w.Perm (sortedWordOfContent a)) (hflat : IsWeaklyFlattenedWeakAscent w) :
    let hw : IsFubiniWord w := (isFubiniWord_sortedWordOfContent ha).perm hperm.symm
    let hlen : w.length = a.length := by
      rw [hperm.length_eq, length_sortedWordOfContent, ((isFubiniContent_def a).mp ha).1]
    let r := rankingOfFubiniWord' w hw hlen
    r ∈ (weakFlatWeakRunsFR a.length).filter (fun r ↦ content r = a) ∧ toWord r = w := by
  intro hw hlen r
  have hto : toWord r = w := toWord_rankingOfFubiniWord' w hw hlen
  have hfub : IsFubiniRanking r := by
    rw [isFubiniRanking_iff_isFubiniWord_toWord, hto]
    exact hw
  have hcont : content r = a := by
    rw [content_eq_wordContent, hto, wordContent_eq_of_perm a.length hperm,
      wordContent_sortedWordOfContent]
  refine ⟨Finset.mem_filter.mpr ⟨mem_weakFlatWeakRunsFR.mpr ⟨hfub, by rw [hto]; exact hflat⟩,
    hcont⟩, hto⟩

/-- Partition of a list's length into entries strictly below, equal to, and strictly above a
rational threshold `μ`. -/
theorem length_filter_partition_rat (s : List ℕ) (μ : ℚ) :
    (s.filter fun x : ℕ ↦ decide ((x : ℚ) < μ)).length +
      (s.filter fun x : ℕ ↦ decide ((x : ℚ) = μ)).length +
      (s.filter fun x : ℕ ↦ decide (μ < (x : ℚ))).length = s.length := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    rcases lt_trichotomy (x : ℚ) μ with hlt | heq | hgt
    · have h1 : ¬ ((x : ℚ) = μ) := ne_of_lt hlt
      have h2 : ¬ (μ < (x : ℚ)) := not_lt.mpr (le_of_lt hlt)
      simp [hlt, h1, h2]
      omega
    · simp [heq]
      omega
    · have h1 : ¬ ((x : ℚ) < μ) := not_lt.mpr (le_of_lt hgt)
      have h2 : ¬ ((x : ℚ) = μ) := ne_of_gt hgt
      simp [hgt, h1, h2]
      omega

/-- Expresses the length of a filtered list as a `Finset.card` over `Fin s.length`. -/
theorem length_filter_eq_card_fin {s : List ℕ} (p : ℕ → Bool) :
    (s.filter p).length = (Finset.univ.filter fun i : Fin s.length ↦ p s[i.1]).card := by
  have hs : s = List.ofFn fun i : Fin s.length ↦ s[i.1] := (List.ofFn_getElem (xs := s)).symm
  conv_lhs => rw [hs, length_filter_ofFn_pred]

/-- Median-tail cardinality bounds and integer-median criterion for a nonempty sorted list `s`. -/
theorem sorted_median_bounds {s : List ℕ} (hs : s.Pairwise (· ≤ ·)) (hn : 1 ≤ s.length) :
    let n := s.length
    let μ := wordMedian s
    let m := (s.filter fun x : ℕ ↦ decide ((x : ℚ) < μ)).length
    let M := (s.filter fun x : ℕ ↦ decide (μ < (x : ℚ))).length
    let eqc := (s.filter fun x : ℕ ↦ decide ((x : ℚ) = μ)).length
    m ≤ n / 2 ∧ M ≤ n / 2 ∧
      (m = 0 ∨ M = 0 ∨ 2 * (m + M) ≤ n →
        (∃ v : ℕ, μ = (v : ℚ)) ∧ (m = 0 ∨ M = 0 → m + M < eqc)) := by
  intro n μ m M eqc
  have hlex : s.lexNormalForm = s := List.lexNormalForm_eq_self_iff.mpr hs
  have hpw := List.pairwise_iff_getElem.mp hs
  have hμ_val :
      (n % 2 = 1 → μ = (s[n / 2]'(by omega) : ℚ)) ∧
      (n % 2 = 0 →
        μ = ((s[n / 2 - 1]'(by omega) : ℚ) + (s[n / 2]'(by omega) : ℚ)) / 2) := by
    have h0 : s.length ≠ 0 := by omega
    constructor <;> intro hmod
    · dsimp only [μ, n] at hmod ⊢
      rw [wordMedian_def]
      simp [h0, hmod, hlex]
    · dsimp only [μ, n] at hmod ⊢
      rw [wordMedian_def]
      simp [h0, hmod, hlex]
  have hm_le : m ≤ n / 2 := by
    dsimp only [m]
    rw [length_filter_eq_card_fin]
    have hsub : (Finset.univ.filter fun i : Fin s.length ↦ decide ((s[i.1] : ℚ) < μ)) ⊆
        Finset.univ.filter fun i : Fin s.length ↦ i.1 < n / 2 := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi ⊢
      by_contra hge
      have hle_i : n / 2 ≤ i.1 := by omega
      rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
      · rw [hμ_val.2 heven] at hi
        have h1 : s[n / 2 - 1]'(by omega) ≤ s[n / 2]'(by omega) := by
          rcases eq_or_lt_of_le (show n / 2 - 1 ≤ n / 2 by omega) with h | h
          · exact le_of_eq (by congr 1)
          · exact hpw _ _ (by omega) (by omega) h
        have h2 : s[n / 2]'(by omega) ≤ s[i.1] := by
          rcases eq_or_lt_of_le hle_i with h | h
          · exact le_of_eq (by congr 1)
          · exact hpw _ _ (by omega) i.isLt h
        have hq1 : (s[n / 2 - 1]'(by omega) : ℚ) ≤ s[n / 2]'(by omega) := by exact_mod_cast h1
        have hq2 : (s[n / 2]'(by omega) : ℚ) ≤ s[i.1] := by exact_mod_cast h2
        linarith
      · rw [hμ_val.1 hodd] at hi
        have h2 : s[n / 2]'(by omega) ≤ s[i.1] := by
          rcases eq_or_lt_of_le hle_i with h | h
          · exact le_of_eq (by congr 1)
          · exact hpw _ _ (by omega) i.isLt h
        have hq2 : (s[n / 2]'(by omega) : ℚ) ≤ s[i.1] := by exact_mod_cast h2
        linarith
    have hcard := Finset.card_le_card hsub
    have heqv : (Finset.univ.filter fun i : Fin s.length ↦ i.1 < n / 2).card = n / 2 := by
      conv_rhs => rw [← Finset.card_range (n / 2)]
      refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro i _ j _ h; exact Fin.ext h
      · intro b hb
        rw [Finset.mem_range] at hb
        exact ⟨⟨b, by omega⟩, by simp [hb], rfl⟩
    rw [heqv] at hcard
    exact hcard
  have hM_le : M ≤ n / 2 := by
    dsimp only [M]
    rw [length_filter_eq_card_fin]
    have hsub : (Finset.univ.filter fun i : Fin s.length ↦ decide (μ < (s[i.1] : ℚ))) ⊆
        Finset.univ.filter fun i : Fin s.length ↦ n - n / 2 ≤ i.1 := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi ⊢
      by_contra hlt
      rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
      · have hle_i : i.1 ≤ n / 2 - 1 := by omega
        rw [hμ_val.2 heven] at hi
        have h1 : s[n / 2 - 1]'(by omega) ≤ s[n / 2]'(by omega) := by
          rcases eq_or_lt_of_le (show n / 2 - 1 ≤ n / 2 by omega) with h | h
          · exact le_of_eq (by congr 1)
          · exact hpw _ _ (by omega) (by omega) h
        have h2 : s[i.1] ≤ s[n / 2 - 1]'(by omega) := by
          rcases eq_or_lt_of_le hle_i with h | h
          · exact le_of_eq (by congr 1)
          · exact hpw _ _ i.isLt (by omega) h
        have hq1 : (s[n / 2 - 1]'(by omega) : ℚ) ≤ s[n / 2]'(by omega) := by exact_mod_cast h1
        have hq2 : (s[i.1] : ℚ) ≤ s[n / 2 - 1]'(by omega) := by exact_mod_cast h2
        linarith
      · have hle_i : i.1 ≤ n / 2 := by omega
        rw [hμ_val.1 hodd] at hi
        have h2 : s[i.1] ≤ s[n / 2]'(by omega) := by
          rcases eq_or_lt_of_le hle_i with h | h
          · exact le_of_eq (by congr 1)
          · exact hpw _ _ i.isLt (by omega) h
        have hq2 : (s[i.1] : ℚ) ≤ s[n / 2]'(by omega) := by exact_mod_cast h2
        linarith
    have hcard := Finset.card_le_card hsub
    have heqv : (Finset.univ.filter fun i : Fin s.length ↦ n - n / 2 ≤ i.1).card = n / 2 := by
      conv_rhs => rw [← Finset.card_range (n / 2)]
      refine Finset.card_bij (fun i _ ↦ i.1 - (n - n / 2)) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Finset.mem_range]
        have hi' : i.1 < n := i.isLt
        omega
      · intro i hi j hj hij
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        exact Fin.ext (by omega)
      · intro b hb
        rw [Finset.mem_range] at hb
        exact ⟨⟨n - n / 2 + b, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩,
          Nat.add_sub_cancel_left _ _⟩
    rw [heqv] at hcard
    exact hcard
  refine ⟨hm_le, hM_le, ?_⟩
  intro hcond
  have hpart := length_filter_partition_rat s μ
  have hv_pair : ∃ v : ℕ, μ = (v : ℚ) ∧
      (n % 2 = 0 → m ≤ n / 2 - 1 ∧ M ≤ n / 2 - 1) := by
    rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
    · have h2le : 2 ≤ n := by omega
      have hmid_le : s[n / 2 - 1]'(by omega) ≤ s[n / 2]'(by omega) :=
        hpw _ _ (by omega) (by omega) (by omega)
      have hmid_eq : s[n / 2 - 1]'(by omega) = s[n / 2]'(by omega) := by
        by_contra hne
        have hlt_mid : s[n / 2 - 1]'(by omega) < s[n / 2]'(by omega) := lt_of_le_of_ne hmid_le hne
        have hm_ge : n / 2 ≤ m := by
          dsimp only [m]
          rw [length_filter_eq_card_fin]
          have hsub : (Finset.univ.filter fun i : Fin s.length ↦ i.1 < n / 2) ⊆
              Finset.univ.filter fun i : Fin s.length ↦ decide ((s[i.1] : ℚ) < μ) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi ⊢
            rw [hμ_val.2 heven]
            have hle_i : s[i.1] ≤ s[n / 2 - 1]'(by omega) := by
              rcases eq_or_lt_of_le (show i.1 ≤ n / 2 - 1 by omega) with h | h
              · exact le_of_eq (by congr 1)
              · exact hpw _ _ i.isLt (by omega) h
            have hq1 : (s[i.1] : ℚ) ≤ s[n / 2 - 1]'(by omega) := by exact_mod_cast hle_i
            have hq2 : (s[n / 2 - 1]'(by omega) : ℚ) < s[n / 2]'(by omega) := by
              exact_mod_cast hlt_mid
            linarith
          have hc := Finset.card_le_card hsub
          have heqv : (Finset.univ.filter fun i : Fin s.length ↦ i.1 < n / 2).card = n / 2 := by
            conv_rhs => rw [← Finset.card_range (n / 2)]
            refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact Finset.mem_range.mpr hi
            · intro i _ j _ h; exact Fin.ext h
            · intro b hb; rw [Finset.mem_range] at hb; exact ⟨⟨b, by omega⟩, by simp [hb], rfl⟩
          rw [heqv] at hc
          exact hc
        have hM_ge : n / 2 ≤ M := by
          dsimp only [M]
          rw [length_filter_eq_card_fin]
          have hsub : (Finset.univ.filter fun i : Fin s.length ↦ n / 2 ≤ i.1) ⊆
              Finset.univ.filter fun i : Fin s.length ↦ decide (μ < (s[i.1] : ℚ)) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi ⊢
            rw [hμ_val.2 heven]
            have hle_i : s[n / 2]'(by omega) ≤ s[i.1] := by
              rcases eq_or_lt_of_le hi with h | h
              · exact le_of_eq (by congr 1)
              · exact hpw _ _ (by omega) i.isLt h
            have hq1 : (s[n / 2]'(by omega) : ℚ) ≤ s[i.1] := by exact_mod_cast hle_i
            have hq2 : (s[n / 2 - 1]'(by omega) : ℚ) < s[n / 2]'(by omega) := by
              exact_mod_cast hlt_mid
            linarith
          have hc := Finset.card_le_card hsub
          have heqv : (Finset.univ.filter fun i : Fin s.length ↦ n / 2 ≤ i.1).card = n / 2 := by
            conv_rhs => rw [← Finset.card_range (n / 2)]
            refine Finset.card_bij (fun i _ ↦ i.1 - n / 2) ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              rw [Finset.mem_range]; have := i.isLt; omega
            · intro i hi j hj hij
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
              exact Fin.ext (by omega)
            · intro b hb
              rw [Finset.mem_range] at hb
              exact ⟨⟨n / 2 + b, by omega⟩, by simp, Nat.add_sub_cancel_left _ _⟩
          rw [heqv] at hc
          exact hc
        rcases hcond with h0 | h0 | hle
        · omega
        · omega
        · omega
      have hμ_v : μ = (s[n / 2]'(by omega) : ℚ) := by
        rw [hμ_val.2 heven, hmid_eq]
        ring
      refine ⟨s[n / 2]'(by omega), hμ_v, fun _ ↦ ⟨?_, ?_⟩⟩
      · have hfilt : Finset.univ.filter (fun i : Fin s.length ↦ decide ((s[i.1] : ℚ) < μ)) ⊆
            (Finset.univ.filter fun i : Fin s.length ↦ i.1 < n / 2).erase
              ⟨n / 2 - 1, by omega⟩ := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
            Finset.mem_erase, ne_eq] at hi ⊢
          refine ⟨fun hEq ↦ ?_, ?_⟩
          · have hival : i.1 = n / 2 - 1 := congrArg Fin.val hEq
            have hsi : s[i.1] = s[n / 2]'(by omega) := by
              rw [← hmid_eq]
              congr 1
            rw [hμ_v, hsi] at hi
            exact lt_irrefl _ hi
          · by_contra hge
            have hle_i : n / 2 ≤ i.1 := by omega
            have h2 : s[n / 2]'(by omega) ≤ s[i.1] := by
              rcases eq_or_lt_of_le hle_i with h | h
              · exact le_of_eq (by congr 1)
              · exact hpw _ _ (by omega) i.isLt h
            have hq2 : (s[n / 2]'(by omega) : ℚ) ≤ s[i.1] := by exact_mod_cast h2
            linarith [hμ_v]
        have hc := Finset.card_le_card hfilt
        have heqv : (Finset.univ.filter fun i : Fin s.length ↦ i.1 < n / 2).card = n / 2 := by
          conv_rhs => rw [← Finset.card_range (n / 2)]
          refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_range.mpr hi
          · intro i _ j _ h; exact Fin.ext h
          · intro b hb; rw [Finset.mem_range] at hb; exact ⟨⟨b, by omega⟩, by simp [hb], rfl⟩
        rw [Finset.card_erase_of_mem (by simp; omega), heqv] at hc
        dsimp only [m]
        rw [length_filter_eq_card_fin]
        exact hc
      · have hfilt : Finset.univ.filter (fun i : Fin s.length ↦ decide (μ < (s[i.1] : ℚ))) ⊆
            (Finset.univ.filter fun i : Fin s.length ↦ n / 2 ≤ i.1).erase ⟨n / 2, by omega⟩ := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
            Finset.mem_erase, ne_eq] at hi ⊢
          refine ⟨fun hEq ↦ ?_, ?_⟩
          · have hival : i.1 = n / 2 := congrArg Fin.val hEq
            have hsi : s[i.1] = s[n / 2]'(by omega) := by congr 1
            rw [hμ_v, hsi] at hi
            exact lt_irrefl _ hi
          · by_contra hlt
            have hle_i : i.1 ≤ n / 2 - 1 := by omega
            have h2 : s[i.1] ≤ s[n / 2 - 1]'(by omega) := by
              rcases eq_or_lt_of_le hle_i with h | h
              · exact le_of_eq (by congr 1)
              · exact hpw _ _ i.isLt (by omega) h
            have hq2 : (s[i.1] : ℚ) ≤ s[n / 2]'(by omega) := by
              exact_mod_cast (hmid_eq ▸ h2)
            linarith [hμ_v]
        have hc := Finset.card_le_card hfilt
        have heqv : (Finset.univ.filter fun i : Fin s.length ↦ n / 2 ≤ i.1).card = n / 2 := by
          conv_rhs => rw [← Finset.card_range (n / 2)]
          refine Finset.card_bij (fun i _ ↦ i.1 - n / 2) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [Finset.mem_range]; have := i.isLt; omega
          · intro i hi j hj hij
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
            exact Fin.ext (by omega)
          · intro b hb
            rw [Finset.mem_range] at hb
            exact ⟨⟨n / 2 + b, by omega⟩, by simp, Nat.add_sub_cancel_left _ _⟩
        rw [Finset.card_erase_of_mem (by simp), heqv] at hc
        dsimp only [M]
        rw [length_filter_eq_card_fin]
        exact hc
    · exact ⟨s[n / 2]'(by omega), hμ_val.1 hodd, fun hev ↦ by omega⟩
  obtain ⟨v, hv, hstrict⟩ := hv_pair
  refine ⟨⟨v, hv⟩, ?_⟩
  intro hm0M0
  have hpart' : m + eqc + M = n := hpart
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · obtain ⟨hm_st, hM_st⟩ := hstrict heven
    rcases hm0M0 with hm0 | hM0 <;> omega
  · rcases hm0M0 with hm0 | hM0 <;> omega

/-- Splitting a list `s` into elements `< v`, copies of `v`, and elements `v < ·` yields a
permutation of `s`. -/
theorem perm_filter_split (s : List ℕ) (v : ℕ) :
    s.Perm
      (s.filter (· < v) ++ List.replicate (s.filter (· = v)).length v ++ s.filter (v < ·)) := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    rcases lt_trichotomy x v with hlt | heq | hgt
    · have h1 : ¬ (x = v) := ne_of_lt hlt
      have h2 : ¬ (v < x) := not_lt.mpr (le_of_lt hlt)
      simpa [hlt, h1, h2] using List.Perm.cons x ih
    · subst heq
      rw [List.filter_cons_of_neg (by simp), List.filter_cons_of_pos (by simp),
        List.filter_cons_of_neg (by simp), List.length_cons]
      have hmid := List.perm_middle (a := x) (l₁ := xs.filter (· < x))
        (l₂ := List.replicate (xs.filter (· = x)).length x)
      refine (List.Perm.cons x ih).trans ?_
      simpa [List.append_assoc, List.replicate_succ] using hmid.symm.append_right _
    · have h1 : ¬ (x < v) := not_lt.mpr (le_of_lt hgt)
      have h2 : ¬ (x = v) := ne_of_gt hgt
      simp only [List.filter_cons, h1, h2, decide_false, hgt, decide_true]
      have hmid := List.perm_middle (a := x)
        (l₁ := xs.filter (· < v) ++ List.replicate (xs.filter (· = v)).length v)
        (l₂ := xs.filter (v < ·))
      exact (List.Perm.cons x ih).trans (by simpa [List.append_assoc] using hmid.symm)

/-- Filtering a `List ℕ` by `((· : ℚ) < (v : ℚ))` agrees with filtering by `(· < v)`. -/
theorem filter_cast_lt_eq (s : List ℕ) (v : ℕ) :
    (s.filter fun x : ℕ ↦ decide ((x : ℚ) < (v : ℚ))) = s.filter (· < v) := by
  congr 1; funext x; simp

/-- Filtering a `List ℕ` by `((· : ℚ) = (v : ℚ))` agrees with filtering by `(· = v)`. -/
theorem filter_cast_eq_eq (s : List ℕ) (v : ℕ) :
    (s.filter fun x : ℕ ↦ decide ((x : ℚ) = (v : ℚ))) = s.filter (· = v) := by
  congr 1; funext x; simp

/-- Filtering a `List ℕ` by `((v : ℚ) < (· : ℚ))` agrees with filtering by `(v < ·)`. -/
theorem filter_cast_gt_eq (s : List ℕ) (v : ℕ) :
    (s.filter fun x : ℕ ↦ decide ((v : ℚ) < (x : ℚ))) = s.filter (v < ·) := by
  congr 1; funext x; simp

/-- Flattening a list of two-element blocks `[f x, g x]` is a permutation of `L.map f ++ L.map g`.
-/
theorem perm_flatten_map_pair' {α β : Type*} (f g : α → β) (L : List α) :
    (L.map fun x ↦ [f x, g x]).flatten.Perm (L.map f ++ L.map g) := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.flatten_cons, List.cons_append]
    exact List.Perm.cons (f a) ((List.Perm.cons (g a) ih).trans List.perm_middle.symm)

/-- `filterMap` with `some ∘ f` simplifies to `List.map f`. -/
theorem filterMap_some_fn {α β : Type*} (f : α → β) (l : List α) :
    l.filterMap (fun x ↦ some (f x)) = l.map f := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

/-- Adjacent blocks `[x, v]` with `x < v` fail to weakly ascend across boundaries. -/
theorem isChain_weak_sep_leftPairs (v : ℕ) (xs : List ℕ) (hxs : ∀ x ∈ xs, x < v) :
    (xs.map fun x ↦ [x, v]).IsChain
      (fun u w ↦ ∃ (hu : u ≠ []) (hw : w ≠ []), ¬ (u.getLast hu ≤ w.head hw)) := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      have ih' := ih fun x hx ↦ hxs x (List.mem_cons_of_mem _ hx)
      rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
      refine ⟨⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ?_⟩, ih'⟩
      have hb : b < v := hxs b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simpa using hb

/-- Adjacent blocks `[v, y]` with `v < y` fail to weakly ascend across boundaries. -/
theorem isChain_weak_sep_rightPairs (v : ℕ) (ys : List ℕ) (hys : ∀ y ∈ ys, v < y) :
    (ys.map fun y ↦ [v, y]).IsChain
      (fun u w ↦ ∃ (hu : u ≠ []) (hw : w ≠ []), ¬ (u.getLast hu ≤ w.head hw)) := by
  induction ys with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      have ih' := ih fun y hy ↦ hys y (List.mem_cons_of_mem _ hy)
      rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
      refine ⟨⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ?_⟩, ih'⟩
      have ha : v < a := hys a (List.mem_cons_self ..)
      simpa using ha

/-- Sum of filtered counts across `weakAscentRuns w` equals the filtered count on `w`. -/
theorem sum_filter_weakAscentRuns {w : List ℕ} (p : ℕ → Bool) :
    ((weakAscentRuns w).map fun u ↦ (u.filter p).length).sum = (w.filter p).length := by
  have hflat : (weakAscentRuns w).flatten = w := by
    rw [weakAscentRuns_def, flatten_splitByRel]
  conv_rhs => rw [← hflat, List.filter_flatten, List.length_flatten]
  simp [List.map_map, Function.comp_def]

/-- Sum of a `List ℕ` expressed as a `Finset` sum indexed by `Fin l.length`. -/
theorem sum_list_nat_eq_sum_fin (l : List ℕ) :
    l.sum = ∑ i : Fin l.length, l[i.1] := by
  have h : l = List.ofFn fun i : Fin l.length ↦ l[i.1] := (List.ofFn_getElem (xs := l)).symm
  conv_lhs => rw [h, List.sum_ofFn]

private theorem getElem_filterMap_head?' {α : Type*} (rs : List (List α)) (i : ℕ)
    (hi : i < rs.length) (hne : ∀ u ∈ rs, u ≠ []) :
    ∃ hi' : i < (rs.filterMap List.head?).length,
      (rs.filterMap List.head?)[i]'hi' = (rs[i]).head (hne rs[i] (List.getElem_mem hi)) := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons u us ih =>
    have hu : u ≠ [] := hne u (List.mem_cons_self ..)
    obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hu
    cases i with
    | zero => exact ⟨by simp, by simp⟩
    | succ j =>
      obtain ⟨hj', hres⟩ := ih j (by simpa using hi)
        (fun v hv ↦ hne v (List.mem_cons_of_mem _ hv))
      exact ⟨by simpa using hj', by simpa using hres⟩

/-- In a weakly flattened word, the leading elements of `weakAscentRuns w` are non-decreasing.
-/
theorem head_weakAscentRuns_le {w : List ℕ} (hflat : IsWeaklyFlattenedWeakAscent w)
    {i j : ℕ} (hi : i < (weakAscentRuns w).length) (hj : j < (weakAscentRuns w).length)
    (hij : i ≤ j) (hu : (weakAscentRuns w)[i] ≠ []) (hv : (weakAscentRuns w)[j] ≠ []) :
    (weakAscentRuns w)[i].head hu ≤ (weakAscentRuns w)[j].head hv := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hne_all : ∀ u ∈ weakAscentRuns w, u ≠ [] := fun _ h ↦ by
      rw [weakAscentRuns_def] at h
      exact ne_nil_of_mem_splitByRel (· ≤ ·) h
    obtain ⟨hi', hgeti⟩ := getElem_filterMap_head?' (weakAscentRuns w) i hi hne_all
    obtain ⟨hj', hgetj⟩ := getElem_filterMap_head?' (weakAscentRuns w) j hj hne_all
    have hpw := (isWeaklyFlattenedWeakAscent_iff w).mp hflat
    rw [weakAscentLeadingTerms_def, leadingTermsByRel_def, ← weakAscentRuns_def] at hpw
    have hle := (List.pairwise_iff_getElem.mp hpw) i j hi' hj' hlt
    rwa [hgeti, hgetj] at hle

end FixedContentMaxRuns

end Papers.arxiv_2504_06466
