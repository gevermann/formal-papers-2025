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

public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import Papers.arxiv_2504_06466.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Content and Reduced Content of Fubini Rankings

Content-vector foundations for *Enumerating Flat Fubini Rankings* (`arXiv:2504.06466`, Section 3):

- **Content (`content`, `wordContent`, `IsFubiniContent`)**: rank-multiplicity vector
  `(a_1, ..., a_n)` of a ranking or 1-indexed word, characterization
  `isFubiniRanking_iff_isFubiniContent`, and the `n = 7` example `(1, 3, 3, 2, 5, 5, 5)`.
- **Reduced content and recovery (`reducedContent`, `wordReducedContent`, `expandReducedContent`)**:
  removal of zero entries, membership in `Combinatorics.posCompositions n`, and unique recovery of
  a Fubini content vector from its reduced content (`expandReducedContent_filter_pos`,
  `expandReducedContent_reducedContent`).
- **Canonical construction (`canonicalFubiniWord`)**: existence of Fubini rankings and weakly
  flattened weak-ascent Fubini rankings realizing every composition
  (`exists_fubiniRanking_reducedContent`, `exists_weakFlatWeakRunsFR_reducedContent`).

## Main declarations

- `Papers.«arxiv-2504.06466».content`, `Papers.«arxiv-2504.06466».wordContent`,
  `Papers.«arxiv-2504.06466».content_eq_wordContent`,
  `Papers.«arxiv-2504.06466».IsFubiniContent`,
  `Papers.«arxiv-2504.06466».isFubiniRanking_iff_isFubiniContent`,
  `Papers.«arxiv-2504.06466».content_example_seven`.
- `Papers.«arxiv-2504.06466».reducedContent`, `Papers.«arxiv-2504.06466».wordReducedContent`,
  `Papers.«arxiv-2504.06466».mem_posCompositions_reducedContent`,
  `Papers.«arxiv-2504.06466».expandReducedContent`,
  `Papers.«arxiv-2504.06466».expandReducedContent_filter_pos`,
  `Papers.«arxiv-2504.06466».expandReducedContent_reducedContent`.
- `Papers.«arxiv-2504.06466».canonicalFubiniWord`,
  `Papers.«arxiv-2504.06466».pairwise_le_canonicalFubiniWord`,
  `Papers.«arxiv-2504.06466».isFubiniWord_canonicalFubiniWord`,
  `Papers.«arxiv-2504.06466».wordContent_canonicalFubiniWord`,
  `Papers.«arxiv-2504.06466».exists_fubiniRanking_reducedContent`,
  `Papers.«arxiv-2504.06466».exists_weakFlatWeakRunsFR_reducedContent`.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2504.06466`, Section 3:
Definition `\ref{def:content_fub}`, Example, Reduced content, Lemma
`\ref{lem:valid reduced contents}`, and Lemma `\ref{lem:valid content}`).

-/

public section

namespace Papers.arxiv_2504_06466

/-! ### Content and reduced content of Fubini rankings -/

section Content

/-- The *content* of a ranking `r : Fin n → Fin n` (`Definition \ref{def:content_fub}`): the
length-`n` list `(a_1, ..., a_n)` whose `i`-th entry counts competitors with rank `i + 1`. -/
def content {n : ℕ} (r : Fin n → Fin n) : List ℕ :=
  List.ofFn fun i : Fin n ↦ rankMultiplicity r i

theorem content_def {n : ℕ} (r : Fin n → Fin n) :
    content r = List.ofFn fun i : Fin n ↦ rankMultiplicity r i := by
  unfold content; rfl

@[simp]
theorem length_content {n : ℕ} (r : Fin n → Fin n) :
    (content r).length = n := by
  simp [content_def]

@[simp]
theorem getElem_content {n : ℕ} (r : Fin n → Fin n) (i : ℕ) (hi : i < (content r).length) :
    (content r)[i] = rankMultiplicity r ⟨i, by simpa [length_content] using hi⟩ := by
  simp [content_def]

theorem sum_content {n : ℕ} (r : Fin n → Fin n) :
    (content r).sum = n := by
  rw [content_def, List.sum_ofFn]
  exact sum_rankMultiplicity r

/-- The length-`n` content list of a 1-indexed word `w : List ℕ`, counting `1, 2, ..., n`. -/
def wordContent (n : ℕ) (w : List ℕ) : List ℕ :=
  List.ofFn fun i : Fin n ↦ w.count (i.1 + 1)

theorem wordContent_def (n : ℕ) (w : List ℕ) :
    wordContent n w = List.ofFn fun i : Fin n ↦ w.count (i.1 + 1) := by
  unfold wordContent; rfl

@[simp]
theorem length_wordContent (n : ℕ) (w : List ℕ) :
    (wordContent n w).length = n := by
  simp [wordContent_def]

@[simp]
theorem getElem_wordContent (n : ℕ) (w : List ℕ) (i : ℕ) (hi : i < n) :
    (wordContent n w)[i]'(by simpa using hi) = w.count (i + 1) := by
  simp [wordContent_def]

theorem wordContent_eq_of_perm (n : ℕ) {w₁ w₂ : List ℕ} (hperm : w₁.Perm w₂) :
    wordContent n w₁ = wordContent n w₂ := by
  simp only [wordContent_def]
  congr 1
  funext i
  exact hperm.count_eq (i.1 + 1)

private theorem count_ofFn_eq_card_filter {n : ℕ} (f : Fin n → ℕ) (x : ℕ) :
    (List.ofFn f).count x = (Finset.univ.filter fun j ↦ f j = x).card := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.card_filter_univ_succ]
    by_cases h : f 0 = x
    · simp [ih (fun j ↦ f j.succ), h, add_comm]
    · simp [ih (fun j ↦ f j.succ), h]

theorem content_eq_wordContent {n : ℕ} (r : Fin n → Fin n) :
    content r = wordContent n (toWord r) := by
  simp only [content_def, wordContent_def, toWord_def]
  congr 1
  funext i
  rw [count_ofFn_eq_card_filter, rankMultiplicity_def]
  refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
  simp [Fin.ext_iff]

/-- Predicate characterizing lists `a` that arise as the content of a Fubini ranking of length
`a.length`. -/
def IsFubiniContent (a : List ℕ) : Prop :=
  a.sum = a.length ∧
    ∀ i : ℕ, (hi : i < a.length) → 0 < a[i] →
      i + a[i] ≤ a.length ∧
        ∀ j : ℕ, (hj : j < a.length) → i < j → j < i + a[i] → a[j] = 0

theorem isFubiniContent_def (a : List ℕ) :
    IsFubiniContent a ↔
      a.sum = a.length ∧
        ∀ i : ℕ, (hi : i < a.length) → 0 < a[i] →
          i + a[i] ≤ a.length ∧
            ∀ j : ℕ, (hj : j < a.length) → i < j → j < i + a[i] → a[j] = 0 := by
  unfold IsFubiniContent; rfl

theorem isFubiniRanking_iff_isFubiniContent {n : ℕ} (r : Fin n → Fin n) :
    IsFubiniRanking r ↔ IsFubiniContent (content r) := by
  rw [isFubiniRanking_iff_tie_gaps, isFubiniContent_def]
  constructor
  · intro h
    refine ⟨by simpa [length_content] using sum_content r, ?_⟩
    intro i hi hpos
    have hi' : i < n := by simpa [length_content] using hi
    have hpos' : 0 < rankMultiplicity r ⟨i, hi'⟩ := by simpa [getElem_content] using hpos
    obtain ⟨hle, hzero⟩ := h ⟨i, hi'⟩ hpos'
    refine ⟨by simpa [length_content, getElem_content] using hle, ?_⟩
    intro j hj hij hjlt
    have hj' : j < n := by simpa [length_content] using hj
    have hz := hzero ⟨j, hj'⟩ hij (by simpa [getElem_content] using hjlt)
    simpa [getElem_content] using hz
  · rintro ⟨_, h⟩ i hpos
    have hi' : (i : ℕ) < (content r).length := by simp [length_content]
    obtain ⟨hle, hzero⟩ := h i.1 hi' (by simpa [getElem_content] using hpos)
    refine ⟨by simpa [length_content, getElem_content] using hle, ?_⟩
    intro j hij hjlt
    have hj' : (j : ℕ) < (content r).length := by simp [length_content]
    have hz := hzero j.1 hj' hij (by simpa [getElem_content] using hjlt)
    simpa [getElem_content] using hz

/-- Concrete content example from the paper (`n = 7`): `(1, 3, 3, 2, 5, 5, 5) ∈ FR_7` has content
`(1, 1, 2, 0, 3, 0, 0)`. -/
theorem content_example_seven :
    let w : List ℕ := [1, 3, 3, 2, 5, 5, 5]
    IsFubiniWord w ∧ wordContent 7 w = [1, 1, 2, 0, 3, 0, 0] := by
  decide

/-- The *reduced content* of a ranking `r : Fin n → Fin n`: its content with zeros removed. -/
def reducedContent {n : ℕ} (r : Fin n → Fin n) : List ℕ :=
  (content r).filter fun x ↦ decide (0 < x)

theorem reducedContent_def {n : ℕ} (r : Fin n → Fin n) :
    reducedContent r = (content r).filter fun x ↦ decide (0 < x) := by
  unfold reducedContent; rfl

/-- The reduced content of a 1-indexed word `w` of length `n`. -/
def wordReducedContent (n : ℕ) (w : List ℕ) : List ℕ :=
  (wordContent n w).filter fun x ↦ decide (0 < x)

theorem wordReducedContent_def (n : ℕ) (w : List ℕ) :
    wordReducedContent n w = (wordContent n w).filter fun x ↦ decide (0 < x) := by
  unfold wordReducedContent; rfl

theorem reducedContent_eq_wordReducedContent {n : ℕ} (r : Fin n → Fin n) :
    reducedContent r = wordReducedContent n (toWord r) := by
  rw [reducedContent_def, wordReducedContent_def, content_eq_wordContent]

theorem sum_filter_pos_eq_sum (l : List ℕ) :
    (l.filter fun x ↦ decide (0 < x)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : 0 < x
    · simp [hx, ih]
    · have hx0 : x = 0 := by omega
      subst hx0
      simp [ih]

theorem mem_posCompositions_reducedContent {n : ℕ} (r : Fin n → Fin n) :
    reducedContent r ∈ Combinatorics.posCompositions n := by
  rw [Combinatorics.mem_posCompositions_iff]
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [reducedContent_def, List.mem_filter] at hk
    have hk' : 0 < k := by simpa using hk.2
    exact hk'
  · rw [reducedContent_def, sum_filter_pos_eq_sum, sum_content]

/-- Recover a Fubini content vector from a reduced content list by inserting `k - 1` zeros after
each positive entry `k`. -/
def expandReducedContent : List ℕ → List ℕ
  | [] => []
  | k :: ks => k :: List.replicate (k - 1) 0 ++ expandReducedContent ks

theorem expandReducedContent_nil : expandReducedContent [] = [] := by
  unfold expandReducedContent; rfl

theorem expandReducedContent_cons (k : ℕ) (ks : List ℕ) :
    expandReducedContent (k :: ks) =
      k :: List.replicate (k - 1) 0 ++ expandReducedContent ks := by
  rfl

theorem length_expandReducedContent {a : List ℕ} (ha : ∀ k ∈ a, 1 ≤ k) :
    (expandReducedContent a).length = a.sum := by
  induction a with
  | nil => simp [expandReducedContent_nil]
  | cons k ks ih =>
    have hk : 1 ≤ k := ha k (List.mem_cons_self ..)
    have hks : ∀ x ∈ ks, 1 ≤ x := fun x hx ↦ ha x (List.mem_cons_of_mem _ hx)
    simp [expandReducedContent_cons, ih hks]
    omega

theorem sum_expandReducedContent (a : List ℕ) :
    (expandReducedContent a).sum = a.sum := by
  induction a with
  | nil => simp [expandReducedContent_nil]
  | cons k ks ih => simp [expandReducedContent_cons, ih]

theorem filter_expandReducedContent {a : List ℕ} (ha : ∀ k ∈ a, 1 ≤ k) :
    (expandReducedContent a).filter (fun x ↦ decide (0 < x)) = a := by
  induction a with
  | nil => simp [expandReducedContent_nil]
  | cons k ks ih =>
    have hk : 1 ≤ k := ha k (List.mem_cons_self ..)
    have hks : ∀ x ∈ ks, 1 ≤ x := fun x hx ↦ ha x (List.mem_cons_of_mem _ hx)
    have hrep : (List.replicate (k - 1) 0).filter (fun x : ℕ ↦ decide (0 < x)) = [] := by
      simp
    rw [expandReducedContent_cons, List.cons_append, List.filter_cons,
      decide_eq_true (by omega : 0 < k), List.filter_append, hrep, ih hks]
    simp

private theorem length_expandReducedContent_cons {k : ℕ} (hk : 1 ≤ k) (ks : List ℕ) :
    (expandReducedContent (k :: ks)).length = k + (expandReducedContent ks).length := by
  simp [expandReducedContent_cons]
  omega

private theorem getElem_expandReducedContent_cons {k : ℕ} (hk : 1 ≤ k) (ks : List ℕ) (m : ℕ)
    (hm : m < (expandReducedContent (k :: ks)).length) :
    (expandReducedContent (k :: ks))[m] =
      if _ : m = 0 then k
      else if _ : m < k then 0
      else (expandReducedContent ks)[m - k]'(by
        have hlen := length_expandReducedContent_cons hk ks
        omega) := by
  have hgen : ∀ (l : List ℕ) (hl : l = k :: List.replicate (k - 1) 0 ++ expandReducedContent ks)
      (hm' : m < l.length),
      l[m]'hm' =
        if _ : m = 0 then k
        else if _ : m < k then 0
        else (expandReducedContent ks)[m - k]'(by rw [hl] at hm'; simp at hm'; omega) := by
    rintro _ rfl hm'
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
      by_cases hmk : m' + 1 < k
      · simp only [hmk, ↓reduceDIte]
        have hm'_lt : m' < (List.replicate (k - 1) 0).length := by simp; omega
        have hcomp : (k :: List.replicate (k - 1) 0 ++ expandReducedContent ks)[m' + 1] =
            (List.replicate (k - 1) 0 ++ expandReducedContent ks)[m']'(by simp at hm' ⊢; omega) :=
          rfl
        rw [hcomp, List.getElem_append_left hm'_lt, List.getElem_replicate]
      · simp only [hmk, ↓reduceDIte]
        have hm'_ge : (List.replicate (k - 1) 0).length ≤ m' := by simp; omega
        have hcomp : (k :: List.replicate (k - 1) 0 ++ expandReducedContent ks)[m' + 1] =
            (List.replicate (k - 1) 0 ++ expandReducedContent ks)[m']'(by simp at hm' ⊢; omega) :=
          rfl
        rw [hcomp, List.getElem_append_right hm'_ge]
        congr 1
        simp; omega
  exact hgen (expandReducedContent (k :: ks)) (expandReducedContent_cons k ks) hm

theorem isFubiniContent_expandReducedContent {a : List ℕ} (ha : ∀ k ∈ a, 1 ≤ k) :
    IsFubiniContent (expandReducedContent a) := by
  induction a with
  | nil =>
    rw [isFubiniContent_def, expandReducedContent_nil]
    simp
  | cons k ks ih =>
    have hk : 1 ≤ k := ha k (List.mem_cons_self ..)
    have hks : ∀ x ∈ ks, 1 ≤ x := fun x hx ↦ ha x (List.mem_cons_of_mem _ hx)
    obtain ⟨_, ihgap⟩ := (isFubiniContent_def _).mp (ih hks)
    rw [isFubiniContent_def]
    refine ⟨by rw [length_expandReducedContent ha, sum_expandReducedContent], ?_⟩
    have hlen := length_expandReducedContent_cons hk ks
    intro i hi hpos
    have hget_i := getElem_expandReducedContent_cons hk ks i hi
    rw [hget_i] at hpos
    split_ifs at hpos with hi0 hik
    · subst hi0
      have hget0 : (expandReducedContent (k :: ks))[0] = k := by
        rw [hget_i]; simp
      refine ⟨by rw [hget0, hlen]; omega, ?_⟩
      intro j hj hj0 hjk
      have hj_lt : j < k := by rw [hget0] at hjk; omega
      have hj_ne0 : j ≠ 0 := by omega
      rw [getElem_expandReducedContent_cons hk ks j hj]
      simp [hj_ne0, hj_lt]
    · omega
    · have hsub_i : i - k < (expandReducedContent ks).length := by omega
      obtain ⟨hsub_le, hsub_zero⟩ := ihgap (i - k) hsub_i hpos
      have hget_ival : (expandReducedContent (k :: ks))[i] = (expandReducedContent ks)[i - k] := by
        rw [hget_i]; simp [hi0, hik]
      refine ⟨by rw [hget_ival, hlen]; omega, ?_⟩
      intro j hj hij hjlt
      rw [hget_ival] at hjlt
      have hj_ne0 : j ≠ 0 := by omega
      have hj_nlt : ¬ j < k := by omega
      rw [getElem_expandReducedContent_cons hk ks j hj]
      simp only [hj_ne0, ↓reduceDIte, hj_nlt]
      exact hsub_zero (j - k) (by omega) (by omega) (by omega)

private theorem sum_list_eq_sum_fin (l : List ℕ) :
    ∑ i : Fin l.length, l[i.1] = l.sum := by
  have h : l = List.ofFn fun i : Fin l.length ↦ l[i.1] := (List.ofFn_getElem (xs := l)).symm
  conv_rhs => rw [h]
  rw [List.sum_ofFn]

private theorem isFubiniContent_head_pos {x : ℕ} {xs : List ℕ} (h : IsFubiniContent (x :: xs)) :
    0 < x := by
  obtain ⟨hsum, hgap⟩ := (isFubiniContent_def _).mp h
  by_contra hx0
  have hx : x = 0 := by omega
  let S := Finset.univ.filter fun i : Fin (x :: xs).length ↦ 0 < (x :: xs)[i.1]
  have hsum' : ∑ i : Fin (x :: xs).length, (x :: xs)[i.1] = (x :: xs).length := by
    rw [sum_list_eq_sum_fin, hsum]
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin (x :: xs).length))
      (fun i ↦ Finset.Ico i.1 (i.1 + (x :: xs)[i.1])) := by
    intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hmi hmj
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    simp only [Finset.mem_Ico] at hmi hmj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hz := (hgap i.1 i.isLt hi).2 j.1 j.isLt (Fin.lt_def.mp hlt) (by omega)
      omega
    · have hz := (hgap j.1 j.isLt hj).2 i.1 i.isLt (Fin.lt_def.mp hgt) (by omega)
      omega
  have hsub : S.biUnion (fun i ↦ Finset.Ico i.1 (i.1 + (x :: xs)[i.1])) ⊆
      Finset.Ico 1 (x :: xs).length := by
    intro m hm
    simp only [S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico] at hm ⊢
    obtain ⟨i, hipos, hmi1, hmi2⟩ := hm
    have hi0 : i.1 ≠ 0 := by
      intro h0
      have hget0 : (x :: xs)[i.1] = 0 := by simp [h0, hx]
      omega
    have hle := (hgap i.1 i.isLt hipos).1
    omega
  have hcard_bi := Finset.card_biUnion hdisj
  have hcard_le := Finset.card_le_card hsub
  simp only [Nat.card_Ico, add_tsub_cancel_left] at hcard_bi hcard_le
  have hsum_pos : ∑ i ∈ S, (x :: xs)[i.1] = (x :: xs).length := by
    have hsub_eq : ∑ i ∈ S, (x :: xs)[i.1] =
        ∑ i : Fin (x :: xs).length, (x :: xs)[i.1] := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i _ hnot
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hnot
      exact hnot
    exact hsub_eq.trans hsum'
  rw [hsum_pos] at hcard_bi
  have hlen_pos : 0 < (x :: xs).length := by simp
  omega

/-- Recovering the full content of a Fubini ranking from its reduced content
(`article.tex:373-374`). -/
theorem expandReducedContent_filter_pos {a : List ℕ} (ha : IsFubiniContent a) :
    expandReducedContent (a.filter fun x ↦ decide (0 < x)) = a := by
  suffices h : ∀ n : ℕ, ∀ l : List ℕ, l.length = n → IsFubiniContent l →
      expandReducedContent (l.filter fun x ↦ decide (0 < x)) = l from
    h a.length a rfl ha
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen hl
    cases l with
    | nil => simp [expandReducedContent_nil]
    | cons x xs =>
      have hxpos : 0 < x := isFubiniContent_head_pos hl
      obtain ⟨hsum, hgap⟩ := (isFubiniContent_def _).mp hl
      have hlen_ge : x ≤ xs.length + 1 := by
        have h0 := (hgap 0 (by simp) hxpos).1
        simp only [List.getElem_cons_zero, List.length_cons, Nat.zero_add] at h0
        exact h0
      have hzeros : ∀ j, (hj : j < xs.length) → j < x - 1 → xs[j] = 0 := by
        intro j hj hjl
        have h1 := (hgap 0 (by simp) hxpos).2 (j + 1) (by simp; omega) (by omega)
          (by simp; omega)
        simpa using h1
      have hxs : xs = List.replicate (x - 1) 0 ++ xs.drop (x - 1) := by
        apply List.ext_getElem
        · simp; omega
        · intro j hj1 hj2
          by_cases hjlt : j < x - 1
          · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
            exact hzeros j hj1 hjlt
          · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
            congr 1
            simp only [List.length_replicate]
            omega
      have hsplit : x :: xs = x :: List.replicate (x - 1) 0 ++ xs.drop (x - 1) :=
        congrArg (x :: ·) hxs
      have hdrop_sum : (xs.drop (x - 1)).sum = (xs.drop (x - 1)).length := by
        have h1 : (x :: xs).sum = x + (List.replicate (x - 1) 0).sum + (xs.drop (x - 1)).sum := by
          conv_lhs => rw [hsplit]
          simp [List.sum_append]
        have hlen1 : (x :: xs).length = x + (xs.drop (x - 1)).length := by
          simp only [List.length_cons, List.length_drop]
          omega
        simp only [List.sum_replicate, smul_eq_mul, mul_zero, add_zero] at h1
        omega
      have hdrop_fc : IsFubiniContent (xs.drop (x - 1)) := by
        rw [isFubiniContent_def]
        refine ⟨hdrop_sum, ?_⟩
        intro i hi hpos
        have hi' : i + x < (x :: xs).length := by simp at hi ⊢; omega
        have hget_i : (x :: xs)[i + x] = (xs.drop (x - 1))[i] := by
          rw [List.getElem_drop]
          have hidx : i + x = (x - 1 + i) + 1 := by omega
          have : (x :: xs)[i + x] = (x :: xs)[(x - 1 + i) + 1] := by congr 1
          rw [this, List.getElem_cons_succ]
        have hpos' : 0 < (x :: xs)[i + x] := by rw [hget_i]; exact hpos
        obtain ⟨hle', hz'⟩ := hgap (i + x) hi' hpos'
        refine ⟨by
          simp only [List.length_cons, List.length_drop] at hle' ⊢
          rw [hget_i] at hle'
          omega, ?_⟩
        intro j hj hij hjlt
        have hj' : j + x < (x :: xs).length := by simp at hj ⊢; omega
        have hget_j : (x :: xs)[j + x] = (xs.drop (x - 1))[j] := by
          rw [List.getElem_drop]
          have hidx : j + x = (x - 1 + j) + 1 := by omega
          have : (x :: xs)[j + x] = (x :: xs)[(x - 1 + j) + 1] := by congr 1
          rw [this, List.getElem_cons_succ]
        have hjlt' : j + x < i + x + (x :: xs)[i + x] := by rw [hget_i]; omega
        have hz_j := hz' (j + x) hj' (by omega) hjlt'
        rwa [hget_j] at hz_j
      have hih := ih (xs.drop (x - 1)).length (by simp at hlen ⊢; omega) (xs.drop (x - 1)) rfl
        hdrop_fc
      have hfilt : (x :: xs).filter (fun z ↦ decide (0 < z)) =
          x :: (xs.drop (x - 1)).filter (fun z ↦ decide (0 < z)) := by
        conv_lhs => rw [hsplit]
        have hrep : (List.replicate (x - 1) 0).filter (fun z : ℕ ↦ decide (0 < z)) = [] := by
          simp
        rw [List.cons_append, List.filter_cons, decide_eq_true hxpos, List.filter_append, hrep]
        simp
      rw [hfilt, expandReducedContent_cons, hih, ← hsplit]

theorem expandReducedContent_reducedContent {n : ℕ} {r : Fin n → Fin n}
    (hr : IsFubiniRanking r) :
    expandReducedContent (reducedContent r) = content r := by
  rw [reducedContent_def]
  exact expandReducedContent_filter_pos ((isFubiniRanking_iff_isFubiniContent r).mp hr)

/-- Canonical weakly increasing Fubini word with reduced content `a` shifted by `offset`. -/
def canonicalFubiniWordAux (offset : ℕ) : List ℕ → List ℕ
  | [] => []
  | k :: ks => List.replicate k (offset + 1) ++ canonicalFubiniWordAux (offset + k) ks

/-- Canonical weakly increasing Fubini word with reduced content `a`. -/
def canonicalFubiniWord (a : List ℕ) : List ℕ :=
  canonicalFubiniWordAux 0 a

theorem canonicalFubiniWord_def (a : List ℕ) :
    canonicalFubiniWord a = canonicalFubiniWordAux 0 a := by
  unfold canonicalFubiniWord; rfl

theorem canonicalFubiniWordAux_nil (offset : ℕ) :
    canonicalFubiniWordAux offset [] = [] := by
  unfold canonicalFubiniWordAux; rfl

theorem canonicalFubiniWordAux_cons (offset k : ℕ) (ks : List ℕ) :
    canonicalFubiniWordAux offset (k :: ks) =
      List.replicate k (offset + 1) ++ canonicalFubiniWordAux (offset + k) ks := by
  rfl

@[simp]
theorem length_canonicalFubiniWordAux (offset : ℕ) (a : List ℕ) :
    (canonicalFubiniWordAux offset a).length = a.sum := by
  induction a generalizing offset with
  | nil => simp [canonicalFubiniWordAux_nil]
  | cons k ks ih => simp [canonicalFubiniWordAux_cons, ih]

@[simp]
theorem length_canonicalFubiniWord (a : List ℕ) :
    (canonicalFubiniWord a).length = a.sum := by
  rw [canonicalFubiniWord_def, length_canonicalFubiniWordAux]

theorem bounds_canonicalFubiniWordAux (offset : ℕ) {a : List ℕ} (ha : ∀ k ∈ a, 1 ≤ k) :
    ∀ z ∈ canonicalFubiniWordAux offset a, offset + 1 ≤ z ∧ z ≤ offset + a.sum := by
  induction a generalizing offset with
  | nil => simp [canonicalFubiniWordAux_nil]
  | cons k ks ih =>
    have hk : 1 ≤ k := ha k (List.mem_cons_self ..)
    have hks : ∀ x ∈ ks, 1 ≤ x := fun x hx ↦ ha x (List.mem_cons_of_mem _ hx)
    intro z hz
    rw [canonicalFubiniWordAux_cons, List.mem_append, List.mem_replicate] at hz
    rcases hz with ⟨_, rfl⟩ | hz
    · simp; omega
    · obtain ⟨h1, h2⟩ := ih (offset + k) hks z hz
      simp only [List.sum_cons]
      omega

theorem pairwise_le_canonicalFubiniWordAux (offset : ℕ) {a : List ℕ} (ha : ∀ k ∈ a, 1 ≤ k) :
    (canonicalFubiniWordAux offset a).Pairwise (· ≤ ·) := by
  induction a generalizing offset with
  | nil => simp [canonicalFubiniWordAux_nil]
  | cons k ks ih =>
    have hk : 1 ≤ k := ha k (List.mem_cons_self ..)
    have hks : ∀ x ∈ ks, 1 ≤ x := fun x hx ↦ ha x (List.mem_cons_of_mem _ hx)
    rw [canonicalFubiniWordAux_cons, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih (offset + k) hks, ?_⟩
    intro x hx y hy
    rw [List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩
    have hyb := (bounds_canonicalFubiniWordAux (offset + k) hks y hy).1
    omega

theorem pairwise_le_canonicalFubiniWord {a : List ℕ} (ha : ∀ k ∈ a, 1 ≤ k) :
    (canonicalFubiniWord a).Pairwise (· ≤ ·) :=
  pairwise_le_canonicalFubiniWordAux 0 ha

private theorem filter_lt_canonicalFubiniWordAux (offset : ℕ) {a : List ℕ} (ha : ∀ k ∈ a, 1 ≤ k) :
    ∀ z ∈ canonicalFubiniWordAux offset a,
      ((canonicalFubiniWordAux offset a).filter (· < z)).length = z - (offset + 1) := by
  induction a generalizing offset with
  | nil => simp [canonicalFubiniWordAux_nil]
  | cons k ks ih =>
    have hk : 1 ≤ k := ha k (List.mem_cons_self ..)
    have hks : ∀ x ∈ ks, 1 ≤ x := fun x hx ↦ ha x (List.mem_cons_of_mem _ hx)
    intro z hz
    rw [canonicalFubiniWordAux_cons] at hz ⊢
    rw [List.mem_append, List.mem_replicate] at hz
    rcases hz with ⟨_, rfl⟩ | hz
    · rw [List.filter_append, List.length_append]
      have h1 : (List.replicate k (offset + 1)).filter (· < offset + 1) = [] := by
        simp
      have h2 : (canonicalFubiniWordAux (offset + k) ks).filter (· < offset + 1) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        have hyb := (bounds_canonicalFubiniWordAux (offset + k) hks y hy).1
        simp only [decide_eq_true_eq, not_lt]
        omega
      rw [h1, h2]
      simp
    · have hyb := (bounds_canonicalFubiniWordAux (offset + k) hks z hz).1
      rw [List.filter_append, List.length_append]
      have h1 : (List.replicate k (offset + 1)).filter (· < z) = List.replicate k (offset + 1) := by
        simp [show offset + 1 < z by omega]
      rw [h1, List.length_replicate, ih (offset + k) hks z hz]
      omega

theorem isFubiniWord_canonicalFubiniWord {a : List ℕ} (ha : ∀ k ∈ a, 1 ≤ k) :
    IsFubiniWord (canonicalFubiniWord a) := by
  rw [isFubiniWord_def, canonicalFubiniWord_def, length_canonicalFubiniWordAux]
  intro z hz
  obtain ⟨h1, h2⟩ := bounds_canonicalFubiniWordAux 0 ha z hz
  have hfilt := filter_lt_canonicalFubiniWordAux 0 ha z hz
  refine ⟨by omega, by omega, by simpa using hfilt⟩

private theorem count_canonicalFubiniWordAux (offset : ℕ) {a : List ℕ} (ha : ∀ k ∈ a, 1 ≤ k)
    (m : ℕ) :
    (canonicalFubiniWordAux offset a).count (offset + m + 1) =
      if hm : m < (expandReducedContent a).length then (expandReducedContent a)[m] else 0 := by
  induction a generalizing offset m with
  | nil => simp [canonicalFubiniWordAux_nil, expandReducedContent_nil]
  | cons k ks ih =>
    have hk : 1 ≤ k := ha k (List.mem_cons_self ..)
    have hks : ∀ x ∈ ks, 1 ≤ x := fun x hx ↦ ha x (List.mem_cons_of_mem _ hx)
    have hlen_cons := length_expandReducedContent_cons hk ks
    rw [canonicalFubiniWordAux_cons, List.count_append, List.count_replicate]
    by_cases hm0 : m = 0
    · subst hm0
      have h0 : (canonicalFubiniWordAux (offset + k) ks).count (offset + 0 + 1) = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        have hb := (bounds_canonicalFubiniWordAux (offset + k) hks _ hmem).1
        omega
      have hm_lt : 0 < (expandReducedContent (k :: ks)).length := by omega
      have hget0 := getElem_expandReducedContent_cons hk ks 0 hm_lt
      simp only [↓reduceDIte] at hget0
      rw [h0]
      simp [hm_lt, hget0]
    · by_cases hmk : m < k
      · have h0 : (canonicalFubiniWordAux (offset + k) ks).count (offset + m + 1) = 0 := by
          rw [List.count_eq_zero]
          intro hmem
          have hb := (bounds_canonicalFubiniWordAux (offset + k) hks _ hmem).1
          omega
        have hm_lt : m < (expandReducedContent (k :: ks)).length := by omega
        have hgetm := getElem_expandReducedContent_cons hk ks m hm_lt
        simp only [hm0, ↓reduceDIte, hmk] at hgetm
        rw [h0]
        simp [hm0, hm_lt, hgetm]
      · have hshift : offset + m + 1 = (offset + k) + (m - k) + 1 := by omega
        have hif : (if (offset + 1 == offset + m + 1) = true then k else 0) = 0 := by
          simp [hm0]
        rw [hif, zero_add, hshift, ih (offset + k) hks (m - k)]
        by_cases hlen' : m - k < (expandReducedContent ks).length
        · have hm_lt : m < (expandReducedContent (k :: ks)).length := by omega
          have hgetm := getElem_expandReducedContent_cons hk ks m hm_lt
          simp only [hm0, ↓reduceDIte, hmk] at hgetm
          simp [hlen', hm_lt, hgetm]
        · have hm_nlt : ¬ m < (expandReducedContent (k :: ks)).length := by omega
          simp [hlen', hm_nlt]

theorem wordContent_canonicalFubiniWord {a : List ℕ} (ha : ∀ k ∈ a, 1 ≤ k) :
    wordContent a.sum (canonicalFubiniWord a) = expandReducedContent a := by
  apply List.ext_getElem
  · simp [length_expandReducedContent ha]
  · intro i hi1 hi2
    rw [length_wordContent] at hi1
    rw [getElem_wordContent _ _ i hi1, canonicalFubiniWord_def]
    have hc := count_canonicalFubiniWordAux 0 ha i
    simp only [Nat.zero_add, hi2, ↓reduceDIte] at hc
    exact hc

theorem wordReducedContent_canonicalFubiniWord {a : List ℕ} (ha : ∀ k ∈ a, 1 ≤ k) :
    wordReducedContent a.sum (canonicalFubiniWord a) = a := by
  rw [wordReducedContent_def, wordContent_canonicalFubiniWord ha, filter_expandReducedContent ha]

/-- **Lemma `\ref{lem:valid reduced contents}`**: every composition `a` of `n` (positive entries)
is the reduced content of some Fubini ranking of length `n = a.sum`. -/
theorem exists_fubiniRanking_reducedContent {a : List ℕ} (ha : ∀ k ∈ a, 1 ≤ k) :
    ∃ r ∈ fubiniRankings a.sum, reducedContent r = a := by
  have hw := isFubiniWord_canonicalFubiniWord ha
  have hlen : (canonicalFubiniWord a).length = a.sum := length_canonicalFubiniWord a
  let w := canonicalFubiniWord a
  have hbounds : ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length := fun x hx ↦
    ⟨((isFubiniWord_def w).mp hw x hx).1, ((isFubiniWord_def w).mp hw x hx).2.1⟩
  let r₀ : Fin w.length → Fin w.length := ofWord w hbounds
  let r : Fin a.sum → Fin a.sum := Fin.cast hlen ∘ r₀ ∘ Fin.cast hlen.symm
  have hto : toWord r = w := by
    apply List.ext_getElem
    · rw [length_toWord]; exact hlen.symm
    · intro i hi1 hi2
      rw [getElem_toWord]
      have hmem := hbounds w[i] (List.getElem_mem hi2)
      simp only [r, r₀, Function.comp_apply, Fin.val_cast, ofWord_apply]
      omega
  have hr_fub : IsFubiniRanking r := by
    rw [isFubiniRanking_iff_isFubiniWord_toWord, hto]
    exact hw
  refine ⟨r, mem_fubiniRankings.mpr hr_fub, ?_⟩
  rw [reducedContent_eq_wordReducedContent, hto]
  exact wordReducedContent_canonicalFubiniWord ha

/-- **Lemma `\ref{lem:valid content}`**: every composition `a` of `n` is the reduced content of a
weakly flattened (indeed flattened) Fubini ranking with runs of weak ascents. -/
theorem exists_weakFlatWeakRunsFR_reducedContent {n : ℕ} {a : List ℕ}
    (ha : a ∈ Combinatorics.posCompositions n) :
    ∃ r ∈ weakFlatWeakRunsFR n, reducedContent r = a := by
  rw [Combinatorics.mem_posCompositions_iff] at ha
  obtain ⟨hpos, rfl⟩ := ha
  have hw := isFubiniWord_canonicalFubiniWord hpos
  have hlen : (canonicalFubiniWord a).length = a.sum := length_canonicalFubiniWord a
  let w := canonicalFubiniWord a
  have hbounds : ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length := fun x hx ↦
    ⟨((isFubiniWord_def w).mp hw x hx).1, ((isFubiniWord_def w).mp hw x hx).2.1⟩
  let r₀ : Fin w.length → Fin w.length := ofWord w hbounds
  let r : Fin a.sum → Fin a.sum := Fin.cast hlen ∘ r₀ ∘ Fin.cast hlen.symm
  have hto : toWord r = w := by
    apply List.ext_getElem
    · rw [length_toWord]; exact hlen.symm
    · intro i hi1 hi2
      rw [getElem_toWord]
      have hmem := hbounds w[i] (List.getElem_mem hi2)
      simp only [r, r₀, Function.comp_apply, Fin.val_cast, ofWord_apply]
      omega
  have hr_fub : IsFubiniRanking r := by
    rw [isFubiniRanking_iff_isFubiniWord_toWord, hto]
    exact hw
  have hrun : weakAscentRunCount (toWord r) ≤ 1 := by
    rw [hto, weakAscentRunCount_le_one_iff_pairwise_le]
    exact pairwise_le_canonicalFubiniWord hpos
  have hflat : IsWeaklyFlattenedWeakAscent (toWord r) :=
    (isFlattenedWeakAscent_of_weakAscentRunCount_le_one hrun).isWeaklyFlattenedWeakAscent
  refine ⟨r, mem_weakFlatWeakRunsFR.mpr ⟨hr_fub, hflat⟩, ?_⟩
  rw [reducedContent_eq_wordReducedContent, hto]
  exact wordReducedContent_canonicalFubiniWord hpos

end Content

end Papers.arxiv_2504_06466
