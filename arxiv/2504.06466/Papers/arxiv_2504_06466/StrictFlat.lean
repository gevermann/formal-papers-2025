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

public import Papers.arxiv_2504_06466.Content

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

/-!
# Strictly Flattened Fubini Rankings and Reduced-Content Realizability

Formalization of Section 4, Section 5.2 existence, concrete Section 1–2 examples, and small-`n`
table checks in *Enumerating Flat Fubini Rankings* (`arXiv:2504.06466`), under standard Lean
axioms:

- **Reduced-content characterization (`flatRunsFR_reducedContent_le_succ`,
  `exists_flatRunsFR_reducedContent_of_le_succ`, `exists_flatRunsFR_reducedContent_iff`)**: a
  positive composition `a = (a_1, ..., a_k)` of `n` is the reduced content of some flattened
  Fubini ranking with runs of strict ascents if and only if `a[i] ≤ i + 1` for all `i < k`.
- **Concrete examples (`strictFlat_example_123`, `strictFlat_nonextension_example`,
  `strictFlat_witness_1114`)**: the `a = (1, 2, 3)` witness `(1, 2, 4, 2, 4, 4)`, the
  non-extendability of `(1, 3, 2)` to reduced content `(1, 1, 1, 4)`, and the valid witness
  `(1, 4, 2, 4, 3, 4, 4)`.
- **Section 5.2 existence (`exists_flatWeakRunsFR_reducedContent`)**: every positive composition
  of `n` is realized by a single-run flattened Fubini ranking with runs of weak ascents.
- **Section 1–2 examples and Tables 1–4 (`n ≤ 3`)**: concrete membership checks and exact small-`n`
  cardinality verifications for all four classes.

## Main declarations

- `Papers.«arxiv-2504.06466».strictFlat_example_123`
- `Papers.«arxiv-2504.06466».flatRunsFR_reducedContent_le_succ`
- `Papers.«arxiv-2504.06466».exists_flatRunsFR_reducedContent_of_le_succ`
- `Papers.«arxiv-2504.06466».exists_flatRunsFR_reducedContent_iff`
- `Papers.«arxiv-2504.06466».strictFlat_nonextension_example`
- `Papers.«arxiv-2504.06466».strictFlat_witness_1114`
- `Papers.«arxiv-2504.06466».exists_flatWeakRunsFR_reducedContent`
- `Papers.«arxiv-2504.06466».weakFlatWeakRunsFR_example_1331`
- `Papers.«arxiv-2504.06466».flatRunsFR_example_1224`
- `Papers.«arxiv-2504.06466».isFlattenedAscent_example_123245`
- `Papers.«arxiv-2504.06466».isWeaklyFlattenedWeakAscent_example_123145233`
- `Papers.«arxiv-2504.06466».table1_weakFlatWeakRunsFRk_le_three`
- `Papers.«arxiv-2504.06466».table2_flatRunsFRk_le_three`
- `Papers.«arxiv-2504.06466».table3_weakFlatRunsFRk_le_three`
- `Papers.«arxiv-2504.06466».table4_flatWeakRunsFRk_le_three`

## Source correspondence

Corresponds to `article.tex` (`arXiv:2504.06466`):
- Section 1–2 examples: `article.tex:218, 220, 292-293`.
- Section 4 (`\label{sec:strongflat}`): Example (`article.tex:723-731`), Theorem `\ref{sscontent}`
  (`article.tex:749-751, 753-776, 778-780, 794-797`), non-extension example and witness
  (`article.tex:799-805`).
- Section 5.2 (`article.tex:988`): existence for `\flatwruns(\FR_n)`.
- Tables 1–4 (`article.tex:470-498, 828-856, 960-984, 1034-1057`) for `n = 1, 2, 3`.

-/

public section

namespace Papers.arxiv_2504_06466

/-! ### Computable mirrors for `decide` checks -/

section ComputableMirrors

private def splitWord {α : Type*} (r : α → α → Prop) [DecidableRel r] :
    List α → List (List α)
  | [] => []
  | [x] => [[x]]
  | x :: y :: xs =>
    match splitWord r (y :: xs) with
    | [] => [[x]]
    | run :: runs => if r x y then (x :: run) :: runs else [x] :: run :: runs

private theorem splitByRel_eq_splitWord {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (w : List α) : splitByRel r w = splitWord r w := by
  induction w with
  | nil => simp [splitWord]
  | cons x xs ih =>
    cases xs with
    | nil => simp [splitWord]
    | cons y ys =>
      rw [splitByRel_cons_cons, ih]
      rfl

private def wordOfFun {n : ℕ} (r : Fin n → Fin n) : List ℕ :=
  List.ofFn fun i ↦ (r i : ℕ) + 1

private theorem toWord_eq_wordOfFun {n : ℕ} (r : Fin n → Fin n) :
    toWord r = wordOfFun r := by
  rw [toWord_def]; rfl

private theorem isFubiniRanking_iff_wordOfFun {n : ℕ} (r : Fin n → Fin n) :
    IsFubiniRanking r ↔
      ∀ x ∈ wordOfFun r,
        1 ≤ x ∧ x ≤ (wordOfFun r).length ∧ ((wordOfFun r).filter (· < x)).length = x - 1 := by
  rw [isFubiniRanking_iff_isFubiniWord_toWord, isFubiniWord_def, toWord_eq_wordOfFun]

private theorem isFlattenedAscent_iff_splitWord {α : Type*} [LinearOrder α] (w : List α) :
    IsFlattenedAscent w ↔
      ((splitWord (· < ·) w).filterMap List.head?).Pairwise (· < ·) := by
  rw [isFlattenedAscent_iff, ascentLeadingTerms_def, leadingTermsByRel_def,
    splitByRel_eq_splitWord]

private theorem isWeaklyFlattenedAscent_iff_splitWord {α : Type*} [LinearOrder α] (w : List α) :
    IsWeaklyFlattenedAscent w ↔
      ((splitWord (· < ·) w).filterMap List.head?).Pairwise (· ≤ ·) := by
  rw [isWeaklyFlattenedAscent_iff, ascentLeadingTerms_def, leadingTermsByRel_def,
    splitByRel_eq_splitWord]

private theorem isFlattenedWeakAscent_iff_splitWord {α : Type*} [LinearOrder α] (w : List α) :
    IsFlattenedWeakAscent w ↔
      ((splitWord (· ≤ ·) w).filterMap List.head?).Pairwise (· < ·) := by
  rw [isFlattenedWeakAscent_iff, weakAscentLeadingTerms_def, leadingTermsByRel_def,
    splitByRel_eq_splitWord]

private theorem isWeaklyFlattenedWeakAscent_iff_splitWord {α : Type*} [LinearOrder α]
    (w : List α) :
    IsWeaklyFlattenedWeakAscent w ↔
      ((splitWord (· ≤ ·) w).filterMap List.head?).Pairwise (· ≤ ·) := by
  rw [isWeaklyFlattenedWeakAscent_iff, weakAscentLeadingTerms_def, leadingTermsByRel_def,
    splitByRel_eq_splitWord]

private theorem ascentRunCount_eq_splitWord {α : Type*} [LinearOrder α] (w : List α) :
    ascentRunCount w = (splitWord (· < ·) w).length := by
  rw [ascentRunCount_def, ascentRuns_def, splitByRel_eq_splitWord]

private theorem weakAscentRunCount_eq_splitWord {α : Type*} [LinearOrder α] (w : List α) :
    weakAscentRunCount w = (splitWord (· ≤ ·) w).length := by
  rw [weakAscentRunCount_def, weakAscentRuns_def, splitByRel_eq_splitWord]

private theorem wordReducedContent_eq_exposed (n : ℕ) (w : List ℕ) :
    wordReducedContent n w =
      (List.ofFn fun i : Fin n ↦ w.count (i.1 + 1)).filter fun x ↦ decide (0 < x) := by
  rw [wordReducedContent_def, wordContent_def]

private theorem exists_ranking_toWord_eq {n : ℕ} (w : List ℕ) (hlen : w.length = n)
    (hbnd : ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length) :
    ∃ r : Fin n → Fin n, toWord r = w := by
  let r : Fin n → Fin n := Fin.cast hlen ∘ ofWord w hbnd ∘ Fin.cast hlen.symm
  refine ⟨r, ?_⟩
  apply List.ext_getElem
  · rw [length_toWord]; exact hlen.symm
  · intro i hi1 hi2
    rw [getElem_toWord]
    have hmem := hbnd w[i] (List.getElem_mem hi2)
    simp only [r, Function.comp_apply, Fin.val_cast, ofWord_apply]
    omega

end ComputableMirrors

/-! ### Section 4 example and Theorem `\ref{sscontent}` -/

section StrictFlatContent

/-- `(1, 2, 4, 2, 4, 4)` is a flattened Fubini ranking with runs of strict ascents and reduced
content `(1, 2, 3)`. -/
theorem strictFlat_example_123 :
    ∃ r ∈ flatRunsFR 6, toWord r = [1, 2, 4, 2, 4, 4] ∧ reducedContent r = [1, 2, 3] := by
  let w : List ℕ := [1, 2, 4, 2, 4, 4]
  have hw : ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length := by decide
  refine ⟨ofWord w hw, ?_, toWord_ofWord w hw, ?_⟩
  · rw [mem_flatRunsFR, toWord_ofWord]
    refine ⟨isFubiniRanking_ofWord ?_, ?_⟩
    · rw [isFubiniWord_def]; decide
    · rw [isFlattenedAscent_iff_splitWord]; decide
  · rw [reducedContent_eq_wordReducedContent, toWord_ofWord, wordReducedContent_eq_exposed]
    decide

private theorem exists_idx_filter {α : Type*} (p : α → Bool) (l : List α) (i : ℕ)
    (hi : i < (l.filter p).length) :
    ∃ m : ℕ, ∃ _ : m < l.length,
      p l[m] = true ∧
      (l.filter p)[i] = l[m] ∧
      ((l.take (m + 1)).filter p).length = i + 1 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases hx : p x
    · have hi' : i < (xs.filter p).length := by simpa [hx] using hi
      obtain ⟨m', hm', hp', heq', htake'⟩ := ih i hi'
      refine ⟨m' + 1, by simp; omega, ?_, ?_, ?_⟩
      · simpa using hp'
      · simpa [hx] using heq'
      · simpa [hx] using htake'
    · cases i with
      | zero =>
        refine ⟨0, by simp, ?_, ?_, ?_⟩
        · simpa using hx
        · simp [hx]
        · simp [hx]
      | succ i' =>
        have hi' : i' < (xs.filter p).length := by simpa [hx] using hi
        obtain ⟨m', hm', hp', heq', htake'⟩ := ih i' hi'
        refine ⟨m' + 1, by simp; omega, ?_, ?_, ?_⟩
        · simpa using hp'
        · simpa [hx] using heq'
        · simp [hx, htake']

private theorem take_eq_ofFn {α : Type*} (l : List α) (k : ℕ) (hk : k ≤ l.length) :
    l.take k = List.ofFn fun i : Fin k ↦ l[i.1]'(by omega) := by
  apply List.ext_getElem
  · simp [List.length_take_of_le hk]
  · intro i hi1 hi2; simp

private theorem length_filter_ofFn {n : ℕ} (f : Fin n → ℕ) (p : ℕ → Bool) :
    ((List.ofFn f).filter p).length = (Finset.univ.filter fun i ↦ p (f i)).card := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.filter_cons, Fin.card_filter_univ_succ]
    cases hp : p (f 0) <;> simp [ih (fun i ↦ f i.succ), add_comm]

private theorem count_flatten_eq_length_filter {α : Type*} [DecidableEq α]
    (rs : List (List α)) (hnodup : ∀ u ∈ rs, u.Nodup) (v : α) :
    rs.flatten.count v = (rs.filter fun u ↦ decide (v ∈ u)).length := by
  induction rs with
  | nil => simp
  | cons u us ih =>
    rw [List.flatten_cons, List.count_append, List.filter_cons]
    have hu := hnodup u (List.mem_cons_self ..)
    have ihu := ih fun y hy ↦ hnodup y (List.mem_cons_of_mem _ hy)
    by_cases hv : v ∈ u
    · have hle : u.count v ≤ 1 := List.nodup_iff_count_le_one.mp hu v
      have hpos : 0 < u.count v := List.count_pos_iff.mpr hv
      have h1 : u.count v = 1 := by omega
      simp [hv, h1, ihu, add_comm]
    · simp [hv, List.count_eq_zero.mpr hv, ihu]

private theorem head_le_of_isChain_lt {u : List ℕ} (hne : u ≠ [])
    (hch : u.IsChain (· < ·)) {v : ℕ} (hv : v ∈ u) :
    u.head hne ≤ v := by
  have hpw := List.isChain_iff_pairwise.mp hch
  cases u with
  | nil => exact absurd rfl hne
  | cons a as =>
    rcases List.mem_cons.mp hv with rfl | hvas
    · exact le_rfl
    · exact le_of_lt (List.rel_of_pairwise_cons hpw hvas)

private theorem length_filterMap_head?_of_ne_nil {α : Type*} (rs : List (List α))
    (hrs : ∀ u ∈ rs, u ≠ []) :
    (rs.filterMap List.head?).length = rs.length := by
  induction rs with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil (hrs u (List.mem_cons_self ..))
    simp [ih fun v hv ↦ hrs v (List.mem_cons_of_mem _ hv)]

/-- Forward bound for reduced-content realizability in `flatRunsFR n`: if `r ∈ flatRunsFR n`,
then the `i`-th entry of `reducedContent r` is at most `i + 1`. -/
theorem flatRunsFR_reducedContent_le_succ {n : ℕ} {r : Fin n → Fin n}
    (hr : r ∈ flatRunsFR n) (i : ℕ) (hi : i < (reducedContent r).length) :
    (reducedContent r)[i] ≤ i + 1 := by
  rw [mem_flatRunsFR] at hr
  obtain ⟨hfub, hflat⟩ := hr
  have hw := (isFubiniRanking_iff_isFubiniWord_toWord r).mp hfub
  let c := content r
  let w := toWord r
  have hred : reducedContent r = c.filter (fun x ↦ decide (0 < x)) := reducedContent_def r
  have hi' : i < (c.filter (fun x ↦ decide (0 < x))).length := by simpa [hred] using hi
  obtain ⟨m, hm, _, hm_eq, htake⟩ := exists_idx_filter (fun x ↦ decide (0 < x)) c i hi'
  have hm_n : m < n := by simpa [c, length_content] using hm
  have hc_get : ∀ k (hk : k < n),
      c[k]'(by simpa [c, length_content] using hk) = w.count (k + 1) := fun k hk ↦ by
    simpa [c, content_eq_wordContent] using getElem_wordContent n w k hk
  have hred_eq : (reducedContent r)[i] = w.count (m + 1) := by
    calc (reducedContent r)[i]
      _ = (c.filter (fun x ↦ decide (0 < x)))[i]'(by simpa [hred] using hi) := by simp [hred]
      _ = c[m] := hm_eq
      _ = w.count (m + 1) := hc_get m hm_n
  let v := m + 1
  let rv := (ascentRuns w).filter fun u ↦ decide (v ∈ u)
  let lv := rv.filterMap List.head?
  have hrv_sub : rv.Sublist (ascentRuns w) := List.filter_sublist
  have hlv_sub : lv.Sublist (ascentLeadingTerms w) := by
    rw [ascentLeadingTerms_def, leadingTermsByRel_def, ← ascentRuns_def]
    exact hrv_sub.filterMap List.head?
  have hlv_pw : lv.Pairwise (· < ·) :=
    ((isFlattenedAscent_iff w).mp hflat).sublist hlv_sub
  have hlv_nodup : lv.Nodup :=
    List.nodup_iff_pairwise_ne.mpr (hlv_pw.imp fun hlt ↦ ne_of_lt hlt)
  have hnodup_runs : ∀ u ∈ ascentRuns w, u.Nodup := by
    intro u hu
    rw [ascentRuns_def] at hu
    have hpw := List.isChain_iff_pairwise.mp (isChain_of_mem_splitByRel (· < ·) hu)
    exact List.nodup_iff_pairwise_ne.mpr (hpw.imp fun hlt ↦ ne_of_lt hlt)
  have hlv_len : lv.length = w.count v := by
    have hne : ∀ u ∈ rv, u ≠ [] := fun u hu ↦
      ne_nil_of_mem_splitByRel (· < ·) (by
        have hmem := (List.mem_filter.mp hu).1
        rwa [← ascentRuns_def])
    rw [length_filterMap_head?_of_ne_nil rv hne]
    have hflat_w : (ascentRuns w).flatten = w := by rw [ascentRuns_def, flatten_splitByRel]
    conv_rhs => rw [← hflat_w, count_flatten_eq_length_filter (ascentRuns w) hnodup_runs v]
  let T : Finset (Fin (m + 1)) := Finset.univ.filter fun j ↦ 0 < c[j.1]'(by omega)
  have hsub_fin : lv.toFinset ⊆ T.image (fun j ↦ j.1 + 1) := by
    intro x hx
    rw [List.mem_toFinset] at hx
    have hx_lt : x ∈ ascentLeadingTerms w := hlv_sub.mem hx
    have hx_w : x ∈ w := by
      rw [ascentLeadingTerms_def] at hx_lt
      exact mem_of_mem_leadingTermsByRel (· < ·) hx_lt
    have hx1 : 1 ≤ x := ((isFubiniWord_def w).mp hw x hx_w).1
    have hxm : x ≤ v := by
      rw [List.mem_filterMap] at hx
      obtain ⟨u, hu, hhead⟩ := hx
      have hu_mem := List.mem_filter.mp hu
      have hu_runs : u ∈ splitByRel (· < ·) w := by simpa [ascentRuns_def] using hu_mem.1
      have hne := ne_nil_of_mem_splitByRel (· < ·) hu_runs
      have hch := isChain_of_mem_splitByRel (· < ·) hu_runs
      have hhead_eq : u.head hne = x := by
        cases u with
        | nil => exact absurd rfl hne
        | cons a as => simpa using hhead
      rw [← hhead_eq]
      exact head_le_of_isChain_lt hne hch (by simpa using hu_mem.2)
    have hx_cnt : 0 < c[x - 1]'(by omega) := by
      rw [hc_get (x - 1) (by omega), show x - 1 + 1 = x by omega]
      exact List.count_pos_iff.mpr hx_w
    refine Finset.mem_image.mpr ⟨⟨x - 1, by omega⟩, by simpa [T] using hx_cnt, by dsimp; omega⟩
  have hT_card : T.card = i + 1 := by
    rw [← htake, take_eq_ofFn c (m + 1) (by omega), length_filter_ofFn]
    exact congrArg Finset.card (Finset.filter_congr fun j _ ↦ by simp)
  calc (reducedContent r)[i]
    _ = lv.length := by rw [hred_eq, hlv_len]
    _ = lv.toFinset.card := (List.toFinset_card_of_nodup hlv_nodup).symm
    _ ≤ (T.image (fun j : Fin (m + 1) ↦ j.1 + 1)).card := Finset.card_le_card hsub_fin
    _ ≤ T.card := Finset.card_image_le
    _ = i + 1 := hT_card

private def StrictFlatCond1 (w : List ℕ) : Prop :=
  ∀ p : Fin w.length,
    (0 < p.1 → w[p.1] ≤ w[p.1 - 1]'(by omega)) →
    ∀ q : Fin w.length, p < q → w[p.1] < w[q.1]

private def StrictFlatCond2 (w : List ℕ) : Prop :=
  ∀ v ∈ w, ∃ p : Fin w.length, w[p.1] = v ∧ ∀ q : Fin w.length, p < q → v < w[q.1]

private theorem ascentLeadingTerms_cons_exists_indices (a : ℕ) (as : List ℕ) :
    ∃ idxs : List (Fin (a :: as).length),
      idxs.Pairwise (· < ·) ∧
      (∀ p ∈ idxs, 0 < p.1 ∧ (a :: as)[p.1] ≤ (a :: as)[p.1 - 1]'(by omega)) ∧
      ascentLeadingTerms (a :: as) = a :: idxs.map (fun p ↦ (a :: as)[p.1]) := by
  induction as generalizing a with
  | nil =>
    refine ⟨[], List.Pairwise.nil, by simp, ?_⟩
    simp [ascentLeadingTerms_def]
  | cons y ys ih =>
    obtain ⟨idxs', hpw', hdec', heq'⟩ := ih y
    let idxsSucc : List (Fin (a :: y :: ys).length) := idxs'.map Fin.succ
    have hpwSucc : idxsSucc.Pairwise (· < ·) :=
      List.pairwise_map.mpr (hpw'.imp fun h ↦ Fin.succ_lt_succ_iff.mpr h)
    have hdecSucc :
        ∀ p ∈ idxsSucc,
          0 < p.1 ∧ (a :: y :: ys)[p.1] ≤ (a :: y :: ys)[p.1 - 1]'(by omega) := by
      intro p hp
      rw [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hqpos, hqdec⟩ := hdec' q hq
      refine ⟨by simp, ?_⟩
      have hq_lt := q.isLt
      have hleft : (a :: y :: ys)[(Fin.succ q).1] = (y :: ys)[q.1] := rfl
      have hsub : (Fin.succ q).1 - 1 = (q.1 - 1) + 1 := by simp; omega
      have hright :
          (a :: y :: ys)[(Fin.succ q).1 - 1]'(by simp) =
            (y :: ys)[q.1 - 1]'(by omega) := by
        simp only [hsub, List.getElem_cons_succ]
      rw [hleft, hright]
      exact hqdec
    have hmapSucc :
        idxsSucc.map (fun p ↦ (a :: y :: ys)[p.1]) = idxs'.map (fun p ↦ (y :: ys)[p.1]) := by
      simp [idxsSucc, List.map_map, Function.comp_def]
    rw [ascentLeadingTerms_def, leadingTermsByRel_cons_cons]
    by_cases hay : a < y
    · refine ⟨idxsSucc, hpwSucc, hdecSucc, ?_⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hay h), ← ascentLeadingTerms_def, heq',
        List.tail_cons, hmapSucc]
    · refine ⟨⟨1, by simp⟩ :: idxsSucc, ?_, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨fun p hp ↦ ?_, hpwSucc⟩
        rw [List.mem_map] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        have hqpos := (hdec' q hq).1
        exact Fin.lt_def.mpr (by change 1 < q.1 + 1; omega)
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨by simp, by simp [Nat.not_lt.mp hay]⟩
        · exact hdecSucc p hp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hay), ← ascentLeadingTerms_def, heq',
          ← hmapSucc]
        rfl

private theorem isFlattenedAscent_of_cond1 {w : List ℕ} (h1 : StrictFlatCond1 w) :
    IsFlattenedAscent w := by
  rw [isFlattenedAscent_iff]
  cases w with
  | nil => simp [ascentLeadingTerms_def]
  | cons a as =>
    obtain ⟨idxs, hpw, hdec, heq⟩ := ascentLeadingTerms_cons_exists_indices a as
    rw [heq, List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact h1 ⟨0, by simp⟩ (fun h ↦ by simp at h) p (Fin.lt_def.mpr (hdec p hp).1)
    · rw [List.pairwise_map]
      exact hpw.imp_of_mem fun {p q} hp _ hpq ↦ h1 p (fun _ ↦ (hdec p hp).2) q hpq

private def insertAt {α : Type*} (u : List α) (p : ℕ) (x : α) : List α :=
  u.take p ++ x :: u.drop p

private theorem length_insertAt {α : Type*} (u : List α) (p : ℕ) (x : α) (hp : p ≤ u.length) :
    (insertAt u p x).length = u.length + 1 := by
  simp [insertAt, List.length_take_of_le hp]; omega

private theorem perm_insertAt {α : Type*} (u : List α) (p : ℕ) (x : α) :
    (insertAt u p x).Perm (x :: u) := by
  rw [insertAt]
  conv_rhs => rw [← List.take_append_drop p u]
  exact List.perm_middle

private theorem mem_insertAt {α : Type*} {u : List α} {p : ℕ} {x z : α} :
    z ∈ insertAt u p x ↔ z = x ∨ z ∈ u := by
  rw [(perm_insertAt u p x).mem_iff, List.mem_cons]

private theorem getElem_insertAt_of_lt {α : Type*} {u : List α} {p i : ℕ} {x : α}
    (hp : p ≤ u.length) (hi : i < p) :
    (insertAt u p x)[i]'(by rw [length_insertAt u p x hp]; omega) = u[i]'(by omega) := by
  simp only [insertAt]
  rw [List.getElem_append_left (by simp [List.length_take_of_le hp]; omega), List.getElem_take]

private theorem getElem_insertAt_self {α : Type*} {u : List α} {p : ℕ} {x : α}
    (hp : p ≤ u.length) :
    (insertAt u p x)[p]'(by rw [length_insertAt u p x hp]; omega) = x := by
  simp only [insertAt]
  rw [List.getElem_append_right (by simp [List.length_take_of_le hp])]
  simp [List.length_take_of_le hp]

private theorem getElem_insertAt_of_gt {α : Type*} {u : List α} {p i : ℕ} {x : α}
    (hp : p ≤ u.length) (hi : p < i) (hiu : i ≤ u.length) :
    (insertAt u p x)[i]'(by rw [length_insertAt u p x hp]; omega) = u[i - 1]'(by omega) := by
  simp only [insertAt]
  rw [List.getElem_append_right (by simp [List.length_take_of_le hp]; omega)]
  have hsub : i - (u.take p).length = (i - p - 1) + 1 := by
    rw [List.length_take_of_le hp]; omega
  simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
  congr 1; omega

private theorem insertAt_right_lt {u : List ℕ} {p : ℕ} (hp : p ≤ u.length)
    {M x px : ℕ} (hxM : x < M) (hpx_lt : px < u.length)
    (hright : ∀ q : Fin u.length, px < q.1 → x < u[q.1]) :
    let u' := insertAt u p M
    let px' := if px < p then px else px + 1
    ∃ _ : px' < u'.length,
      u'[px'] = u[px] ∧ ∀ q : Fin u'.length, px' < q.1 → x < u'[q.1] := by
  intro u' px'
  have hlen : u'.length = u.length + 1 := length_insertAt u p M hp
  by_cases hlt : px < p
  · have hpx' : px' < u'.length := by simp [px', hlt, hlen]; omega
    refine ⟨hpx', by simp [px', hlt, u', getElem_insertAt_of_lt hp hlt], fun q hq ↦ ?_⟩
    have hq_nat : px < q.1 := by simpa [px', hlt] using hq
    rcases lt_trichotomy q.1 p with hqp | hqp | hqp
    · rw [getElem_insertAt_of_lt hp hqp]
      exact hright ⟨q.1, by omega⟩ hq_nat
    · have : u'[q.1] = M := by simp [u', hqp, getElem_insertAt_self hp]
      rw [this]; exact hxM
    · have hqu : q.1 ≤ u.length := by rw [hlen] at q; omega
      rw [getElem_insertAt_of_gt hp hqp hqu]
      exact hright ⟨q.1 - 1, by omega⟩ (by dsimp; omega)
  · have hge : p ≤ px := Nat.le_of_not_lt hlt
    have hpx' : px' < u'.length := by simp [px', hlt, hlen]; omega
    refine ⟨hpx', ?_, fun q hq ↦ ?_⟩
    · simp only [px', ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
      exact getElem_insertAt_of_gt hp (by omega) (by omega)
    · have hq_nat : px + 1 < q.1 := by simpa [px', hlt] using hq
      have hqu : q.1 ≤ u.length := by rw [hlen] at q; omega
      rw [getElem_insertAt_of_gt hp (by omega) hqu]
      exact hright ⟨q.1 - 1, by omega⟩ (by dsimp; omega)

private def StepState (M : ℕ) (u : List ℕ) : Prop :=
  (∃ _ : 0 < u.length, u[0] < M) ∧
    (∀ z ∈ u, z ≤ M) ∧ M ∈ u ∧ StrictFlatCond1 u ∧ StrictFlatCond2 u

private def InsertTarget (M : ℕ) (u : List ℕ) (v : ℕ) : Prop :=
  v < M ∧
    ∃ p : Fin u.length, u[p.1] = v ∧
      (∀ q : Fin u.length, p < q → v < u[q.1]) ∧
      ∃ _ : 0 < p.1, u[p.1 - 1] < M

private theorem step_insert_one {M v : ℕ} {u rest : List ℕ}
    (hs : StepState M u) (ht : InsertTarget M u v)
    (hrest : ∀ y ∈ rest, y ≠ v ∧ InsertTarget M u y) :
    ∃ u' : List ℕ, u'.Perm (M :: u) ∧ StepState M u' ∧ ∀ y ∈ rest, InsertTarget M u' y := by
  rcases hs with ⟨⟨hu0, hu0M⟩, hubnd, hMu, hc1, hc2⟩
  rcases ht with ⟨hvM, p, hpv, hpright, hppos, hprevM⟩
  let u' := insertAt u p.1 M
  have hp_le : p.1 ≤ u.length := Nat.le_of_lt p.isLt
  have hlen : u'.length = u.length + 1 := length_insertAt u p.1 M hp_le
  have hu'0 : 0 < u'.length := by omega
  have hu'0_lt : u'[0] < M := by
    simpa [u', getElem_insertAt_of_lt (u := u) (x := M) hp_le hppos] using hu0M
  have hu'bnd : ∀ z ∈ u', z ≤ M := fun z hz ↦
    (mem_insertAt.mp hz).elim (fun h ↦ h ▸ le_rfl) (hubnd z)
  have hu'c1 : StrictFlatCond1 u' := by
    intro i hi_dec q hiq
    have hi_lt : i.1 < u.length + 1 := by simpa [hlen] using i.isLt
    have hq_lt : q.1 < u.length + 1 := by simpa [hlen] using q.isLt
    have hiq_nat : i.1 < q.1 := Fin.lt_def.mp hiq
    rcases lt_trichotomy i.1 p.1 with hip | hip | hip
    · have hui : u'[i.1] = u[i.1] := getElem_insertAt_of_lt hp_le hip
      have hidec_u : 0 < i.1 → u[i.1] ≤ u[i.1 - 1]'(by omega) := fun hi0 ↦ by
        have hpred : u'[i.1 - 1]'(by omega) = u[i.1 - 1]'(by omega) :=
          getElem_insertAt_of_lt hp_le (i := i.1 - 1) (by omega)
        have hd := hi_dec hi0
        rwa [hui, hpred] at hd
      rw [hui]
      rcases lt_trichotomy q.1 p.1 with hqp | hqp | hqp
      · rw [getElem_insertAt_of_lt hp_le hqp]
        exact hc1 ⟨i.1, by omega⟩ hidec_u ⟨q.1, by omega⟩ (Fin.lt_def.mpr hiq_nat)
      · have huq : u'[q.1] = M := by simp [u', hqp, getElem_insertAt_self hp_le]
        have hlt_v : u[i.1] < u[p.1] :=
          hc1 ⟨i.1, by omega⟩ hidec_u p (Fin.lt_def.mpr hip)
        rw [huq]; omega
      · rw [getElem_insertAt_of_gt hp_le hqp (by omega)]
        exact hc1 ⟨i.1, by omega⟩ hidec_u ⟨q.1 - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
    · exfalso
      have hui : u'[i.1] = M := by simp [u', hip, getElem_insertAt_self hp_le]
      have hpred : u'[i.1 - 1]'(by omega) = u[p.1 - 1]'(by omega) := by
        simpa [hip] using getElem_insertAt_of_lt (u := u) (x := M) hp_le (i := p.1 - 1) (by omega)
      have hdec0 := hi_dec (by omega)
      rw [hui, hpred] at hdec0; omega
    · by_cases hip1 : i.1 = p.1 + 1
      · have hui : u'[i.1] = v := by
          simpa [u', hip1, hpv] using getElem_insertAt_of_gt (u := u) (x := M) hp_le hip (by omega)
        rw [hui, getElem_insertAt_of_gt hp_le (by omega) (by omega)]
        exact hpright ⟨q.1 - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
      · have hui : u'[i.1] = u[i.1 - 1]'(by omega) :=
          getElem_insertAt_of_gt hp_le hip (by omega)
        have hpred : u'[i.1 - 1]'(by omega) = u[i.1 - 2]'(by omega) := by
          simpa [show i.1 - 1 - 1 = i.1 - 2 by omega] using
            getElem_insertAt_of_gt (u := u) (x := M) hp_le (i := i.1 - 1) (by omega) (by omega)
        have hidec_u : 0 < i.1 - 1 → u[i.1 - 1]'(by omega) ≤ u[(i.1 - 1) - 1]'(by omega) := by
          intro _
          have hdec0 := hi_dec (by omega)
          rw [hui, hpred] at hdec0
          simpa [show (i.1 - 1) - 1 = i.1 - 2 by omega] using hdec0
        rw [hui, getElem_insertAt_of_gt hp_le (by omega) (by omega)]
        exact hc1 ⟨i.1 - 1, by omega⟩ hidec_u ⟨q.1 - 1, by omega⟩
          (Fin.lt_def.mpr (by dsimp; omega))
  have hu'c2 : StrictFlatCond2 u' := by
    intro x hx
    by_cases hxM : x = M
    · obtain ⟨pM, hpM_eq, hpM_right⟩ := hc2 M hMu
      have hpM_lt := pM.isLt
      have hpM_gt : p.1 < pM.1 := by
        by_contra hle
        have hle' : pM.1 ≤ p.1 := Nat.le_of_not_lt hle
        rcases eq_or_lt_of_le hle' with heq | hlt
        · have : u[p.1] = M := by simpa [heq] using hpM_eq
          omega
        · have := hpM_right p (Fin.lt_def.mpr hlt)
          omega
      refine ⟨⟨pM.1 + 1, by rw [hlen]; omega⟩, ?_, fun q hq ↦ ?_⟩
      · rw [hxM]
        exact (getElem_insertAt_of_gt hp_le (i := pM.1 + 1) (by omega) (by omega)).trans hpM_eq
      · have hq_nat : pM.1 + 1 < q.1 := Fin.lt_def.mp hq
        have hqu : q.1 ≤ u.length := by rw [hlen] at q; omega
        rw [hxM, getElem_insertAt_of_gt hp_le (by omega) hqu]
        exact hpM_right ⟨q.1 - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
    · have hxu : x ∈ u := (mem_insertAt.mp hx).resolve_left hxM
      have hx_lt_M : x < M := lt_of_le_of_ne (hubnd x hxu) hxM
      obtain ⟨px, hpx_eq, hpx_right⟩ := hc2 x hxu
      obtain ⟨hpx', hpx'_eq, hpx'_right⟩ := insertAt_right_lt hp_le hx_lt_M px.isLt
        (fun q hq ↦ hpx_right q (Fin.lt_def.mpr hq))
      exact ⟨⟨_, hpx'⟩, hpx'_eq.trans hpx_eq, fun q hq ↦ hpx'_right q (Fin.lt_def.mp hq)⟩
  have hrest' : ∀ y ∈ rest, InsertTarget M u' y := by
    intro y hy
    obtain ⟨hy_ne, hyM, py, hpy, hyright, hypos, hyprevM⟩ := hrest y hy
    have hpy_lt := py.isLt
    have hpy_ne : py.1 ≠ p.1 := fun heq ↦
      hy_ne (by have h1 : u[py.1] = u[p.1] := congrArg (fun idx ↦ u[idx.1]) (Fin.ext heq); omega)
    obtain ⟨hpy', hpy'_eq, hpy'_right⟩ := insertAt_right_lt hp_le hyM py.isLt
      (fun q hq ↦ hyright q (Fin.lt_def.mpr hq))
    refine ⟨hyM, ⟨_, hpy'⟩, hpy'_eq.trans hpy, fun q hq ↦ hpy'_right q (Fin.lt_def.mp hq), ?_, ?_⟩
    · by_cases hlt : py.1 < p.1 <;> simp [hlt, hypos]
    · by_cases hlt : py.1 < p.1
      · simpa [u', hlt,
          getElem_insertAt_of_lt (u := u) (x := M) hp_le (i := py.1 - 1) (by omega)] using hyprevM
      · have hgt : p.1 < py.1 := lt_of_le_of_ne (Nat.le_of_not_lt hlt) hpy_ne.symm
        simpa [u', hlt,
          getElem_insertAt_of_gt (u := u) (x := M) hp_le hgt (by omega)] using hyprevM
  exact ⟨u', perm_insertAt u p.1 M,
    ⟨⟨hu'0, hu'0_lt⟩, hu'bnd, mem_insertAt.mpr (Or.inl rfl), hu'c1, hu'c2⟩, hrest'⟩

private theorem step_insert_list {M : ℕ} (targets : List ℕ) (hnodup : targets.Nodup) :
    ∀ {u : List ℕ}, StepState M u → (∀ y ∈ targets, InsertTarget M u y) →
      ∃ u' : List ℕ, u'.Perm (u ++ List.replicate targets.length M) ∧ StepState M u' := by
  induction targets with
  | nil => intro u hs _; exact ⟨u, by simp, hs⟩
  | cons v rest ih =>
    intro u hs htargets
    obtain ⟨hv_nmem, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    obtain ⟨u₁, hperm₁, hs₁, hrest₁⟩ := step_insert_one hs (htargets v (List.mem_cons_self ..))
      (fun y hy ↦ ⟨fun heq ↦ hv_nmem (heq ▸ hy), htargets y (List.mem_cons_of_mem _ hy)⟩)
    obtain ⟨u', hperm', hs'⟩ := ih hrest_nodup hs₁ hrest₁
    refine ⟨u', hperm'.trans ?_, hs'⟩
    have hp1 := hperm₁.append_right (List.replicate rest.length M)
    have hp2 : ((M :: u) ++ List.replicate rest.length M).Perm
        (u ++ List.replicate (rest.length + 1) M) := by
      rw [List.replicate_succ]
      simpa [List.cons_append] using
        List.perm_append_comm_assoc [M] u (List.replicate rest.length M)
    simpa using hp1.trans hp2

private theorem step_append_one_M {w : List ℕ} {M : ℕ}
    (hbnd : ∀ z ∈ w, z < M) (hc1 : StrictFlatCond1 w) (hc2 : StrictFlatCond2 w) :
    StrictFlatCond1 (w ++ [M]) ∧ StrictFlatCond2 (w ++ [M]) := by
  have hlen : (w ++ [M]).length = w.length + 1 := by simp
  constructor
  · intro p hp_dec q hpq
    have hpq_nat : p.1 < q.1 := Fin.lt_def.mp hpq
    have hq_le : q.1 ≤ w.length := by rw [hlen] at q; omega
    have hp_lt : p.1 < w.length := by omega
    have hwp : (w ++ [M])[p.1] = w[p.1] := List.getElem_append_left hp_lt
    have hp_dec_w : 0 < p.1 → w[p.1] ≤ w[p.1 - 1]'(by omega) := fun hp0 ↦ by
      simpa [hwp, List.getElem_append_left (show p.1 - 1 < w.length by omega)] using hp_dec hp0
    rw [hwp]
    rcases lt_or_eq_of_le hq_le with hq_lt | hq_eq
    · rw [List.getElem_append_left hq_lt]
      exact hc1 ⟨p.1, hp_lt⟩ hp_dec_w ⟨q.1, hq_lt⟩ (Fin.lt_def.mpr hpq_nat)
    · have hqM : (w ++ [M])[q.1] = M := by simp [hq_eq]
      rw [hqM]; exact hbnd w[p.1] (List.getElem_mem hp_lt)
  · intro v hv
    rcases List.mem_append.mp hv with hvw | hvM
    · obtain ⟨p, hpv, hpright⟩ := hc2 v hvw
      refine ⟨⟨p.1, by rw [hlen]; omega⟩,
        (List.getElem_append_left p.isLt).trans hpv, fun q hq ↦ ?_⟩
      have hq_nat : p.1 < q.1 := Fin.lt_def.mp hq
      have hq_le : q.1 ≤ w.length := by rw [hlen] at q; omega
      rcases lt_or_eq_of_le hq_le with hq_lt | hq_eq
      · rw [List.getElem_append_left hq_lt]
        exact hpright ⟨q.1, hq_lt⟩ (Fin.lt_def.mpr hq_nat)
      · have hqM : (w ++ [M])[q.1] = M := by simp [hq_eq]
        rw [hqM]; exact hbnd v hvw
    · simp only [List.mem_singleton] at hvM
      subst hvM
      refine ⟨⟨w.length, by rw [hlen]; omega⟩, by simp, fun q hq ↦ ?_⟩
      have hq_nat : w.length < q.1 := Fin.lt_def.mp hq
      omega

private theorem append_two_M_right_lt {w : List ℕ} {M v : ℕ} {p : Fin w.length}
    (hvM : v < M) (hright : ∀ q : Fin w.length, p < q → v < w[q.1]) :
    ∀ q : Fin (w ++ [M, M]).length, p.1 < q.1 → v < (w ++ [M, M])[q.1] := by
  intro q hq
  have hq_len : q.1 < w.length + 2 := by simpa using q.isLt
  by_cases hqw : q.1 < w.length
  · rw [List.getElem_append_left hqw]
    exact hright ⟨q.1, hqw⟩ (Fin.lt_def.mpr hq)
  · have hqM : (w ++ [M, M])[q.1] = M := by
      rcases (by omega : q.1 = w.length ∨ q.1 = w.length + 1) with hq0 | hq1
      · simp [hq0]
      · simp [hq1]
    rw [hqM]; exact hvM

private theorem step_append_two_M {w : List ℕ} {M : ℕ} (hne : w ≠ [])
    (hbnd : ∀ z ∈ w, z < M) (hc1 : StrictFlatCond1 w) (hc2 : StrictFlatCond2 w) :
    StepState M (w ++ [M, M]) ∧
      ∀ v ∈ w.toFinset.erase (w[0]'(List.length_pos_iff.mpr hne)),
        InsertTarget M (w ++ [M, M]) v := by
  have h0_pos : 0 < w.length := List.length_pos_iff.mpr hne
  let u₀ := w ++ [M, M]
  have hlen : u₀.length = w.length + 2 := by simp [u₀]
  have hu0M : u₀[0] < M := by
    simpa [u₀, List.getElem_append_left h0_pos] using hbnd w[0] (List.getElem_mem h0_pos)
  have hubnd : ∀ z ∈ u₀, z ≤ M := by
    intro z hz
    rcases List.mem_append.mp hz with hzw | hzM
    · exact le_of_lt (hbnd z hzw)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hzM
      rcases hzM with rfl | rfl <;> exact le_rfl
  have hc1_u0 : StrictFlatCond1 u₀ := by
    intro p hp_dec q hpq
    have hpq_nat : p.1 < q.1 := Fin.lt_def.mp hpq
    have hp_is : p.1 < u₀.length := p.isLt
    have hp_lt_len : p.1 < w.length + 2 := by simpa [hlen] using p.isLt
    have hq_lt_len : q.1 < w.length + 2 := by simpa [hlen] using q.isLt
    by_cases hp_w : p.1 < w.length
    · have hup : u₀[p.1] = w[p.1] := List.getElem_append_left hp_w
      have hp_dec_w : 0 < p.1 → w[p.1] ≤ w[p.1 - 1]'(by omega) := fun hp0 ↦ by
        have hpred : u₀[p.1 - 1]'(by omega) = w[p.1 - 1]'(by omega) :=
          List.getElem_append_left (show p.1 - 1 < w.length by omega)
        have hd := hp_dec hp0
        rwa [hup, hpred] at hd
      rw [hup]
      by_cases hq_w : q.1 < w.length
      · rw [List.getElem_append_left hq_w]
        exact hc1 ⟨p.1, hp_w⟩ hp_dec_w ⟨q.1, hq_w⟩ (Fin.lt_def.mpr hpq_nat)
      · have hqM : u₀[q.1] = M := by
          rcases (by omega : q.1 = w.length ∨ q.1 = w.length + 1) with hq0 | hq1
          · simp [u₀, hq0]
          · simp [u₀, hq1]
        rw [hqM]; exact hbnd w[p.1] (List.getElem_mem hp_w)
    · rcases (by omega : p.1 = w.length ∨ p.1 = w.length + 1) with hp0 | hp1
      · exfalso
        have hup : u₀[p.1] = M := by simp [u₀, hp0]
        have hpred : u₀[p.1 - 1]'(by omega) = w[w.length - 1]'(by omega) := by
          have h1 : u₀[p.1 - 1]'(by omega) = w[p.1 - 1]'(by omega) :=
            List.getElem_append_left (show p.1 - 1 < w.length by omega)
          rw [h1]
          simp only [hp0]
        have hdec0 := hp_dec (by omega)
        rw [hup, hpred] at hdec0
        have hwlast := hbnd w[w.length - 1] (List.getElem_mem (by omega))
        omega
      · omega
  have hc2_u0 : StrictFlatCond2 u₀ := by
    intro v hv
    rcases List.mem_append.mp hv with hvw | hvM
    · obtain ⟨p, hpv, hpright⟩ := hc2 v hvw
      exact ⟨⟨p.1, by rw [hlen]; omega⟩, (List.getElem_append_left p.isLt).trans hpv,
        fun q hq ↦ append_two_M_right_lt (hbnd v hvw) hpright q (Fin.lt_def.mp hq)⟩
    · have hv_eq : v = M := by simpa using hvM
      subst hv_eq
      refine ⟨⟨w.length + 1, by rw [hlen]; omega⟩, ?_, fun q hq ↦ ?_⟩
      · dsimp [u₀]
        rw [List.getElem_append_right (by omega)]
        simp
      · have hq_nat : w.length + 1 < q.1 := Fin.lt_def.mp hq
        omega
  refine ⟨⟨⟨by rw [hlen]; omega, hu0M⟩, hubnd, by simp, hc1_u0, hc2_u0⟩, ?_⟩
  intro v hv
  rw [Finset.mem_erase, List.mem_toFinset] at hv
  obtain ⟨hv_ne, hv_w⟩ := hv
  obtain ⟨p, hpv, hpright⟩ := hc2 v hv_w
  have hp_pos : 0 < p.1 := by
    by_contra hp0
    exact hv_ne (by simpa [show p.1 = 0 by omega] using hpv.symm)
  refine ⟨hbnd v hv_w, ⟨p.1, by rw [hlen]; omega⟩, (List.getElem_append_left p.isLt).trans hpv,
    fun q hq ↦ append_two_M_right_lt (hbnd v hv_w) hpright q (Fin.lt_def.mp hq), hp_pos, ?_⟩
  rw [show u₀[p.1 - 1]'(by omega) = w[p.1 - 1]'(by omega) from List.getElem_append_left (by omega)]
  exact hbnd w[p.1 - 1] (List.getElem_mem (by omega))

private theorem expandReducedContent_append_singleton (a : List ℕ) (b : ℕ) :
    expandReducedContent (a ++ [b]) =
      expandReducedContent a ++ b :: List.replicate (b - 1) 0 := by
  induction a with
  | nil => simp [expandReducedContent_cons, expandReducedContent_nil]
  | cons x xs ih =>
    rw [List.cons_append, expandReducedContent_cons, ih, expandReducedContent_cons,
      List.append_assoc]

private theorem wordContent_append_replicate_eq {a w w' : List ℕ} {b : ℕ}
    (ha : ∀ k ∈ a, 1 ≤ k) (hb : 1 ≤ b) (hbnd : ∀ z ∈ w, 1 ≤ z ∧ z ≤ a.sum)
    (hc : wordContent a.sum w = expandReducedContent a)
    (hperm : w'.Perm (w ++ List.replicate b (a.sum + 1))) :
    wordContent (a.sum + b) w' = expandReducedContent (a ++ [b]) := by
  rw [wordContent_eq_of_perm (a.sum + b) hperm, expandReducedContent_append_singleton]
  have hlen_exp : (expandReducedContent a).length = a.sum := length_expandReducedContent ha
  apply List.ext_getElem
  · simp [hlen_exp]; omega
  · intro i hi1 hi2
    rw [length_wordContent] at hi1
    rw [getElem_wordContent (a.sum + b) (w ++ List.replicate b (a.sum + 1)) i hi1,
      List.count_append, List.count_replicate]
    by_cases hia : i < a.sum
    · have hc_i := congrArg (fun l : List ℕ ↦ l[i]?) hc
      simp only [wordContent_def, List.getElem?_ofFn, hia, ↓reduceDIte] at hc_i
      have hget_exp : (expandReducedContent a)[i]'(by omega) = w.count (i + 1) := by
        have hget? : (expandReducedContent a)[i]? = some (w.count (i + 1)) := hc_i.symm
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hget?
        exact hget?
      have hne : (a.sum + 1 == i + 1) = false := by simp only [beq_eq_false_iff_ne]; omega
      rw [hne, ite_eq_right_iff.mpr (fun h ↦ by simp at h), add_zero,
        List.getElem_append_left (by rw [hlen_exp]; exact hia), hget_exp]
    · have h0_w : w.count (i + 1) = 0 := List.count_eq_zero.mpr fun hm ↦ by
        have := (hbnd (i + 1) hm).2; omega
      rw [h0_w, zero_add, List.getElem_append_right (by rw [hlen_exp]; omega)]
      by_cases hi_eq : i = a.sum
      · subst hi_eq; simp [hlen_exp]
      · have hne : (a.sum + 1 == i + 1) = false := by simp only [beq_eq_false_iff_ne]; omega
        rw [hne, ite_eq_right_iff.mpr (fun h ↦ by simp at h)]
        have hsub : i - (expandReducedContent a).length = (i - a.sum - 1) + 1 := by
          rw [hlen_exp]; omega
        simp only [hsub, List.getElem_cons_succ, List.getElem_replicate]

private theorem isFubiniWord_of_perm_append_replicate {a w w' : List ℕ} {b : ℕ}
    (hw : IsFubiniWord w) (hlen : w.length = a.sum)
    (hbnd : ∀ z ∈ w, 1 ≤ z ∧ z ≤ a.sum) (hb : 1 ≤ b)
    (hperm : w'.Perm (w ++ List.replicate b (a.sum + 1))) :
    IsFubiniWord w' := by
  rw [isFubiniWord_def]
  have hlen' : w'.length = a.sum + b := by
    rw [hperm.length_eq, List.length_append, List.length_replicate, hlen]
  intro z hz
  have hz' : z ∈ w ∨ z = a.sum + 1 := by
    rw [hperm.mem_iff, List.mem_append, List.mem_replicate] at hz
    exact hz.elim Or.inl (fun ⟨_, h⟩ ↦ Or.inr h)
  have hfp := hperm.filter (· < z)
  rw [hfp.length_eq, List.filter_append, List.length_append]
  rcases hz' with hzw | rfl
  · obtain ⟨hz1, _, hzfilt⟩ := (isFubiniWord_def w).mp hw z hzw
    have hzm : z ≤ a.sum := (hbnd z hzw).2
    have hrep : (List.replicate b (a.sum + 1)).filter (· < z) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy; rw [List.mem_replicate] at hy; simp only [decide_eq_true_eq, not_lt]; omega
    rw [hrep, List.length_nil, add_zero, hzfilt]
    exact ⟨hz1, by omega, rfl⟩
  · have hwf : w.filter (· < a.sum + 1) = w := List.filter_eq_self.mpr fun y hy ↦ by
      simp only [decide_eq_true_eq]; have := (hbnd y hy).2; omega
    have hrep : (List.replicate b (a.sum + 1)).filter (· < a.sum + 1) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy; rw [List.mem_replicate] at hy; simp only [decide_eq_true_eq, not_lt]; omega
    rw [hwf, hrep, List.length_nil, add_zero, hlen]
    exact ⟨by omega, by omega, by omega⟩

private theorem card_toFinset_eq_length_of_wordContent {a w : List ℕ}
    (ha : ∀ k ∈ a, 1 ≤ k) (hbnd : ∀ z ∈ w, 1 ≤ z ∧ z ≤ a.sum)
    (hc : wordContent a.sum w = expandReducedContent a) :
    w.toFinset.card = a.length := by
  let S : Finset (Fin a.sum) :=
    Finset.univ.filter fun m ↦ 0 < (expandReducedContent a)[m.1]'(by
      rw [length_expandReducedContent ha]; exact m.isLt)
  have himg : w.toFinset = S.image (fun m : Fin a.sum ↦ m.1 + 1) := by
    ext z
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      S]
    constructor
    · intro hzw
      obtain ⟨hz1, hz_le⟩ := hbnd z hzw
      have hm_lt : z - 1 < a.sum := by omega
      have hget := congrArg (fun l : List ℕ ↦ l[z - 1]?) hc
      simp only [wordContent_def, List.getElem?_ofFn, hm_lt, ↓reduceDIte] at hget
      rw [show z - 1 + 1 = z by omega,
        List.getElem?_eq_getElem (by rw [length_expandReducedContent ha]; exact hm_lt),
        Option.some.injEq] at hget
      refine ⟨⟨z - 1, hm_lt⟩, ?_, by dsimp; omega⟩
      simpa [← hget] using List.count_pos_iff.mpr hzw
    · rintro ⟨m, hm_pos, rfl⟩
      have hget := congrArg (fun l : List ℕ ↦ l[m.1]?) hc
      simp only [wordContent_def, List.getElem?_ofFn, m.isLt, ↓reduceDIte] at hget
      rw [List.getElem?_eq_getElem (by rw [length_expandReducedContent ha]; exact m.isLt),
        Option.some.injEq] at hget
      exact List.count_pos_iff.mp (by simpa [← hget] using hm_pos)
  have hinj : Function.Injective (fun m : Fin a.sum ↦ m.1 + 1) :=
    fun m₁ m₂ heq ↦ Fin.ext (by dsimp at heq; omega)
  rw [himg, Finset.card_image_of_injective S hinj]
  have hlen_exp : (expandReducedContent a).length = a.sum := length_expandReducedContent ha
  have hofFn :
      expandReducedContent a =
        List.ofFn fun m : Fin a.sum ↦
          (expandReducedContent a)[m.1]'(by rw [hlen_exp]; exact m.isLt) := by
    apply List.ext_getElem <;> simp [hlen_exp]
  have hS_eq :
      S.card = ((expandReducedContent a).filter (fun x ↦ decide (0 < x))).length := by
    conv_rhs => rw [hofFn, length_filter_ofFn]
    exact (congrArg Finset.card (Finset.filter_congr fun m _ ↦ by simp)).symm
  rw [hS_eq, filter_expandReducedContent ha]

private theorem exists_strictFlatWord_of_le_succ {a : List ℕ} (hne : a ≠ [])
    (ha : ∀ k ∈ a, 1 ≤ k) (hle : ∀ i : ℕ, (hi : i < a.length) → a[i] ≤ i + 1) :
    ∃ w : List ℕ,
      w ≠ [] ∧
      w.length = a.sum ∧
      (∀ z ∈ w, 1 ≤ z ∧ z ≤ a.sum) ∧
      IsFubiniWord w ∧
      wordContent a.sum w = expandReducedContent a ∧
      StrictFlatCond1 w ∧
      StrictFlatCond2 w := by
  induction a using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton a b ih =>
    by_cases ha_nil : a = []
    · subst ha_nil
      have hb1 : b ≥ 1 := ha b (by simp)
      have hb_le : b ≤ 1 := by simpa using hle 0 (by simp)
      have hb_eq : b = 1 := by omega
      subst hb_eq
      refine ⟨[1], by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
      · rw [isFubiniWord_def]; decide
      · rw [List.nil_append, wordContent_def, expandReducedContent_cons, expandReducedContent_nil]
        decide
      · intro p _ q hpq
        have hp0 : p.1 < 1 := p.isLt
        have hq0 : q.1 < 1 := q.isLt
        have hpq_nat : p.1 < q.1 := Fin.lt_def.mp hpq
        omega
      · intro v hv
        simp only [List.mem_singleton] at hv
        subst hv
        refine ⟨⟨0, by simp⟩, rfl, fun q hq ↦ ?_⟩
        have hq0 : q.1 < 1 := q.isLt
        have hq_nat : 0 < q.1 := Fin.lt_def.mp hq
        omega
    · have ha_pos : ∀ k ∈ a, 1 ≤ k := fun k hk ↦ ha k (List.mem_append_left _ hk)
      have ha_le : ∀ i : ℕ, (hi : i < a.length) → a[i] ≤ i + 1 := fun i hi ↦ by
        have h := hle i (by simp; omega)
        rwa [List.getElem_append_left hi] at h
      obtain ⟨w, hw_ne, hw_len, hw_bnd, hw_fub, hw_wc, hw_c1, hw_c2⟩ := ih ha_nil ha_pos ha_le
      have hb_pos : 1 ≤ b := ha b (by simp)
      have hb_le : b ≤ a.length + 1 := by simpa using hle a.length (by simp)
      let M := a.sum + 1
      have hw_lt_M : ∀ z ∈ w, z < M := fun z hz ↦ Nat.lt_succ_of_le (hw_bnd z hz).2
      have hb_sum : (a ++ [b]).sum = a.sum + b := by simp
      by_cases hb1 : b = 1
      · subst hb1
        let w' := w ++ [M]
        have hperm : w'.Perm (w ++ List.replicate 1 M) := by simp [w']
        obtain ⟨hc1', hc2'⟩ := step_append_one_M hw_lt_M hw_c1 hw_c2
        refine ⟨w', by simp [w'], by simp [w', hw_len], ?_, ?_, ?_, hc1', hc2'⟩
        · intro z hz
          rcases List.mem_append.mp hz with hzw | hzM
          · exact ⟨(hw_bnd z hzw).1, by have := (hw_bnd z hzw).2; omega⟩
          · simp only [List.mem_singleton] at hzM; subst hzM; exact ⟨by omega, by omega⟩
        · exact isFubiniWord_of_perm_append_replicate hw_fub hw_len hw_bnd hb_pos hperm
        · rw [hb_sum]; exact wordContent_append_replicate_eq ha_pos hb_pos hw_bnd hw_wc hperm
      · have hb2 : 2 ≤ b := by omega
        obtain ⟨hs₀, htargets₀⟩ := step_append_two_M hw_ne hw_lt_M hw_c1 hw_c2
        have hcard_w := card_toFinset_eq_length_of_wordContent ha_pos hw_bnd hw_wc
        have hw0_mem : w[0]'(List.length_pos_iff.mpr hw_ne) ∈ w.toFinset :=
          List.mem_toFinset.mpr (List.getElem_mem _)
        have hb_sub_le :
            b - 2 ≤ (w.toFinset.erase (w[0]'(List.length_pos_iff.mpr hw_ne))).card := by
          rw [Finset.card_erase_of_mem hw0_mem, hcard_w]; omega
        obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hb_sub_le
        let targets := S.toList
        have htargets_len : targets.length = b - 2 := by rw [Finset.length_toList, hS_card]
        obtain ⟨w', hperm', ⟨⟨hw'0, _⟩, _, _, hw'c1, hw'c2⟩⟩ :=
          step_insert_list targets (Finset.nodup_toList S) hs₀
            (fun y hy ↦ htargets₀ y (hS_sub (Finset.mem_toList.mp hy)))
        have hperm_all : w'.Perm (w ++ List.replicate b M) := by
          have hrep : 2 + targets.length = b := by rw [htargets_len]; omega
          refine hperm'.trans ?_
          rw [List.append_assoc]
          refine List.Perm.append_left w ?_
          have hleft : [M, M] ++ List.replicate targets.length M =
              List.replicate (2 + targets.length) M := by
            change List.replicate 2 M ++ List.replicate targets.length M = _
            rw [← List.replicate_add]
          rw [hleft, hrep]
        have hw'_bnd : ∀ z ∈ w', 1 ≤ z ∧ z ≤ (a ++ [b]).sum := by
          intro z hz
          rw [hperm_all.mem_iff, List.mem_append, List.mem_replicate] at hz
          rcases hz with hzw | ⟨_, rfl⟩
          · exact ⟨(hw_bnd z hzw).1, by have := (hw_bnd z hzw).2; omega⟩
          · exact ⟨by omega, by omega⟩
        refine ⟨w', List.ne_nil_of_length_pos hw'0, ?_, hw'_bnd, ?_, ?_, hw'c1, hw'c2⟩
        · rw [hperm_all.length_eq, List.length_append, List.length_replicate, hw_len, hb_sum]
        · exact isFubiniWord_of_perm_append_replicate hw_fub hw_len hw_bnd hb_pos hperm_all
        · rw [hb_sum]
          exact wordContent_append_replicate_eq ha_pos hb_pos hw_bnd hw_wc hperm_all

/-- Constructive realizability for `flatRunsFR n`: if `a` is a positive composition of `n`
satisfying `a[i] ≤ i + 1` for all `i < a.length`, then there exists `r ∈ flatRunsFR n` with
`reducedContent r = a`. -/
theorem exists_flatRunsFR_reducedContent_of_le_succ {n : ℕ} {a : List ℕ}
    (ha : a ∈ Combinatorics.posCompositions n)
    (hle : ∀ i : ℕ, (hi : i < a.length) → a[i] ≤ i + 1) :
    ∃ r ∈ flatRunsFR n, reducedContent r = a := by
  rw [Combinatorics.mem_posCompositions_iff] at ha
  obtain ⟨hpos, hn⟩ := ha
  by_cases ha_nil : a = []
  · subst ha_nil
    have hn0 : n = 0 := by simpa using hn.symm
    subst hn0
    let r : Fin 0 → Fin 0 := Fin.elim0
    refine ⟨r, mem_flatRunsFR.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [isFubiniRanking_def]; intro i; exact Fin.elim0 i
    · have hto : toWord r = [] := by rw [toWord_def]; rfl
      rw [hto, isFlattenedAscent_iff, ascentLeadingTerms_def]; simp
    · rw [reducedContent_def, content_def]; simp
  · subst hn
    obtain ⟨w, _, hw_len, hw_bnd, hw_fub, hw_wc, hw_c1, _⟩ :=
      exists_strictFlatWord_of_le_succ ha_nil hpos hle
    have hw_bounds : ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length := fun x hx ↦
      ⟨(hw_bnd x hx).1, by rw [hw_len]; exact (hw_bnd x hx).2⟩
    obtain ⟨r, hto⟩ := exists_ranking_toWord_eq w hw_len hw_bounds
    have hr_fub : IsFubiniRanking r := by
      rw [isFubiniRanking_iff_isFubiniWord_toWord, hto]; exact hw_fub
    have hr_flat : IsFlattenedAscent (toWord r) := by
      rw [hto]; exact isFlattenedAscent_of_cond1 hw_c1
    refine ⟨r, mem_flatRunsFR.mpr ⟨hr_fub, hr_flat⟩, ?_⟩
    rw [reducedContent_eq_wordReducedContent, hto, wordReducedContent_def, hw_wc]
    exact filter_expandReducedContent hpos

/-- Reduced-content characterization for flattened Fubini rankings with runs of strict ascents:
a positive composition `a` of `n` is the reduced content of some `r ∈ flatRunsFR n` if and only
if `a[i] ≤ i + 1` for all `i < a.length`. -/
theorem exists_flatRunsFR_reducedContent_iff {n : ℕ} {a : List ℕ}
    (ha : a ∈ Combinatorics.posCompositions n) :
    (∃ r ∈ flatRunsFR n, reducedContent r = a) ↔
      ∀ i : ℕ, (hi : i < a.length) → a[i] ≤ i + 1 :=
  ⟨fun ⟨_, hr, hred⟩ i hi ↦ hred ▸ flatRunsFR_reducedContent_le_succ hr i (hred ▸ hi),
   exists_flatRunsFR_reducedContent_of_le_succ ha⟩

end StrictFlatContent

/-! ### Non-extension example (`article.tex:799-805`) and Section 5.2 existence -/

section NonExtensionAndWeakRuns

private theorem list_split_around_elem {p : ℕ → Bool} {l : List ℕ} {a : ℕ} {as : List ℕ}
    (hall : ∀ x ∈ l, x = 4 ∨ p x = true) (hf : l.filter p = a :: as) :
    ∃ c : ℕ, ∃ l' : List ℕ, l = List.replicate c 4 ++ a :: l' ∧ l'.filter p = as := by
  induction l with
  | nil => simp at hf
  | cons x xs ih =>
    cases hx : p x
    · have hx4 : x = 4 := (hall x (List.mem_cons_self ..)).resolve_right (by simp [hx])
      subst hx4
      obtain ⟨c, l', hl', hfl'⟩ :=
        ih (fun y hy ↦ hall y (List.mem_cons_of_mem _ hy)) (by simpa [hx] using hf)
      exact ⟨c + 1, l', by rw [hl', List.replicate_succ, List.cons_append], hfl'⟩
    · obtain ⟨rfl, hxs⟩ := List.cons.inj (by simpa [hx] using hf : x :: xs.filter p = a :: as)
      exact ⟨0, xs, rfl, hxs⟩

private theorem replicate_eq_of_forall_eq_four {l : List ℕ} (h : ∀ x ∈ l, x = 4) :
    l = List.replicate l.length 4 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : x = 4 := h x (List.mem_cons_self ..)
    subst hx
    rw [List.length_cons, List.replicate_succ, ← ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]

private theorem no_flat_132_with_four_fours :
    ∀ c₀ : Fin 5, ∀ c₁ : Fin 5, ∀ c₂ : Fin 5, ∀ c₃ : Fin 5,
      c₀.1 + c₁.1 + c₂.1 + c₃.1 = 4 →
        ¬ ((splitWord (· < ·)
          (List.replicate c₀.1 4 ++ [1] ++ List.replicate c₁.1 4 ++ [3] ++
            List.replicate c₂.1 4 ++ [2] ++ List.replicate c₃.1 4)).filterMap
              List.head?).Pairwise (· < ·) := by
  decide

/-- Non-extension counterexample: `(1, 3, 2)` is a flattened Fubini ranking in `flatRunsFR 3`
with reduced content `(1, 1, 1)`, yet no `r ∈ flatRunsFR 7` with reduced content `(1, 1, 1, 4)`
restricts to `(1, 3, 2)` on entries `≤ 3`. -/
theorem strictFlat_nonextension_example :
    (∃ r₀ ∈ flatRunsFR 3, toWord r₀ = [1, 3, 2] ∧ reducedContent r₀ = [1, 1, 1]) ∧
      ¬ ∃ r ∈ flatRunsFR 7,
        reducedContent r = [1, 1, 1, 4] ∧ (toWord r).filter (· ≤ 3) = [1, 3, 2] := by
  constructor
  · let w₀ : List ℕ := [1, 3, 2]
    have hw₀ : ∀ x ∈ w₀, 1 ≤ x ∧ x ≤ w₀.length := by decide
    refine ⟨ofWord w₀ hw₀, ?_, toWord_ofWord w₀ hw₀, ?_⟩
    · rw [mem_flatRunsFR, toWord_ofWord]
      refine ⟨isFubiniRanking_ofWord ?_, ?_⟩
      · rw [isFubiniWord_def]; decide
      · rw [isFlattenedAscent_iff_splitWord]; decide
    · rw [reducedContent_eq_wordReducedContent, toWord_ofWord, wordReducedContent_eq_exposed]
      decide
  · rintro ⟨r, hr, hred, hfilt⟩
    rw [mem_flatRunsFR] at hr
    obtain ⟨hfub, hflat⟩ := hr
    let w := toWord r
    have hw := (isFubiniRanking_iff_isFubiniWord_toWord r).mp hfub
    have hcont : content r = [1, 1, 1, 4, 0, 0, 0] := by
      have h1 := expandReducedContent_reducedContent hfub
      rw [hred] at h1
      have h2 : expandReducedContent [1, 1, 1, 4] = [1, 1, 1, 4, 0, 0, 0] := by
        simp [expandReducedContent_cons, expandReducedContent_nil]
      rw [← h1, h2]
    have hwc : wordContent 7 w = [1, 1, 1, 4, 0, 0, 0] := by
      simpa [w, content_eq_wordContent] using hcont
    have hcnt : ∀ k (hk : k < 7),
        w.count (k + 1) = ([1, 1, 1, 4, 0, 0, 0] : List ℕ)[k] := fun k hk ↦ by
      have hq := congrArg (fun l : List ℕ ↦ l[k]?) hwc
      rw [List.getElem?_eq_getElem (by rw [length_wordContent]; exact hk),
        List.getElem?_eq_getElem (by simp; omega), Option.some.injEq,
        getElem_wordContent 7 w k hk] at hq
      exact hq
    have hcnt4 : w.count 4 = 4 := hcnt 3 (by decide)
    have hcnt5 : w.count 5 = 0 := hcnt 4 (by decide)
    have hcnt6 : w.count 6 = 0 := hcnt 5 (by decide)
    have hcnt7 : w.count 7 = 0 := hcnt 6 (by decide)
    have hall : ∀ x ∈ w, x = 4 ∨ decide (x ≤ 3) = true := by
      intro x hx
      obtain ⟨_, hx7, _⟩ := (isFubiniWord_def w).mp hw x hx
      have hx_len : x ≤ 7 := by simpa [w, length_toWord] using hx7
      have hpos : 0 < w.count x := List.count_pos_iff.mpr hx
      by_cases hx3 : x ≤ 3
      · exact Or.inr (decide_eq_true hx3)
      · left
        rcases (by omega : x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7) with rfl | rfl | rfl | rfl <;> omega
    have hall_sub : ∀ (l : List ℕ), (∀ x ∈ l, x ∈ w) → ∀ x ∈ l, x = 4 ∨ decide (x ≤ 3) = true :=
      fun l hl x hx ↦ hall x (hl x hx)
    obtain ⟨c₀, l₁, hw_eq1, hf₁⟩ := list_split_around_elem hall hfilt
    have hl₁_sub : ∀ x ∈ l₁, x ∈ w := fun x hx ↦ by
      rw [hw_eq1]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
    obtain ⟨c₁, l₂, hl₁_eq2, hf₂⟩ := list_split_around_elem (hall_sub l₁ hl₁_sub) hf₁
    have hl₂_sub : ∀ x ∈ l₂, x ∈ w := fun x hx ↦ hl₁_sub x (by
      rw [hl₁_eq2]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    obtain ⟨c₂, l₃, hl₂_eq3, hf₃⟩ := list_split_around_elem (hall_sub l₂ hl₂_sub) hf₂
    have hl₃_sub : ∀ x ∈ l₃, x ∈ w := fun x hx ↦ hl₂_sub x (by
      rw [hl₂_eq3]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have hl₃_4 : ∀ x ∈ l₃, x = 4 := fun x hx ↦
      (hall_sub l₃ hl₃_sub x hx).resolve_right fun hp ↦ by
        have hmem_filt : x ∈ l₃.filter (· ≤ 3) :=
          List.mem_filter.mpr ⟨hx, by simpa using hp⟩
        rw [hf₃] at hmem_filt; simp at hmem_filt
    have hw_decomp :
        w = List.replicate c₀ 4 ++ [1] ++ List.replicate c₁ 4 ++ [3] ++
          List.replicate c₂ 4 ++ [2] ++ List.replicate l₃.length 4 := by
      rw [hw_eq1, hl₁_eq2, hl₂_eq3, replicate_eq_of_forall_eq_four hl₃_4]
      simp [List.append_assoc]
    have hsum : c₀ + c₁ + c₂ + l₃.length = 4 := by
      have hc := congrArg (List.count 4) hw_decomp
      simp [hcnt4, List.count_append] at hc
      omega
    have hflat_sw := (isFlattenedAscent_iff_splitWord w).mp hflat
    rw [hw_decomp] at hflat_sw
    exact no_flat_132_with_four_fours ⟨c₀, by omega⟩ ⟨c₁, by omega⟩ ⟨c₂, by omega⟩
      ⟨l₃.length, by omega⟩ hsum hflat_sw

/-- `(1, 4, 2, 4, 3, 4, 4)` is a flattened Fubini ranking in `flatRunsFR 7` with reduced
content `(1, 1, 1, 4)`. -/
theorem strictFlat_witness_1114 :
    ∃ r ∈ flatRunsFR 7, toWord r = [1, 4, 2, 4, 3, 4, 4] ∧ reducedContent r = [1, 1, 1, 4] := by
  let w : List ℕ := [1, 4, 2, 4, 3, 4, 4]
  have hw : ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length := by decide
  refine ⟨ofWord w hw, ?_, toWord_ofWord w hw, ?_⟩
  · rw [mem_flatRunsFR, toWord_ofWord]
    refine ⟨isFubiniRanking_ofWord ?_, ?_⟩
    · rw [isFubiniWord_def]; decide
    · rw [isFlattenedAscent_iff_splitWord]; decide
  · rw [reducedContent_eq_wordReducedContent, toWord_ofWord, wordReducedContent_eq_exposed]
    decide

/-- Every positive composition `a` of `n` is the reduced content of a flattened Fubini ranking
with runs of weak ascents. -/
theorem exists_flatWeakRunsFR_reducedContent {n : ℕ} {a : List ℕ}
    (ha : a ∈ Combinatorics.posCompositions n) :
    ∃ r ∈ flatWeakRunsFR n, reducedContent r = a := by
  rw [Combinatorics.mem_posCompositions_iff] at ha
  obtain ⟨hpos, rfl⟩ := ha
  have hw := isFubiniWord_canonicalFubiniWord hpos
  let w := canonicalFubiniWord a
  have hbounds : ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length := fun x hx ↦
    ⟨((isFubiniWord_def w).mp hw x hx).1, ((isFubiniWord_def w).mp hw x hx).2.1⟩
  obtain ⟨r, hto⟩ := exists_ranking_toWord_eq w (length_canonicalFubiniWord a) hbounds
  have hr_fub : IsFubiniRanking r := by
    rw [isFubiniRanking_iff_isFubiniWord_toWord, hto]; exact hw
  have hrun : weakAscentRunCount (toWord r) ≤ 1 := by
    rw [hto, weakAscentRunCount_le_one_iff_pairwise_le]
    exact pairwise_le_canonicalFubiniWord hpos
  refine ⟨r, mem_flatWeakRunsFR.mpr
    ⟨hr_fub, isFlattenedWeakAscent_of_weakAscentRunCount_le_one hrun⟩, ?_⟩
  rw [reducedContent_eq_wordReducedContent, hto]
  exact wordReducedContent_canonicalFubiniWord hpos

end NonExtensionAndWeakRuns

/-! ### Section 1–2 concrete examples and Tables 1–4 (`n ≤ 3`) -/

section ExamplesAndTables

/-- `(1, 3, 3, 1)` belongs to `weakFlatWeakRunsFR 4` and has `2` runs of weak ascents. -/
theorem weakFlatWeakRunsFR_example_1331 :
    ∃ r ∈ weakFlatWeakRunsFR 4,
      toWord r = [1, 3, 3, 1] ∧ weakAscentRunCount (toWord r) = 2 := by
  let w : List ℕ := [1, 3, 3, 1]
  have hw : ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length := by decide
  refine ⟨ofWord w hw, ?_, toWord_ofWord w hw, ?_⟩
  · rw [mem_weakFlatWeakRunsFR, toWord_ofWord]
    refine ⟨isFubiniRanking_ofWord ?_, ?_⟩
    · rw [isFubiniWord_def]; decide
    · rw [isWeaklyFlattenedWeakAscent_iff_splitWord]; decide
  · rw [toWord_ofWord, weakAscentRunCount_eq_splitWord]; decide

/-- `(1, 2, 2, 4)` belongs to `flatRunsFR 4` and has `2` runs of strict ascents. -/
theorem flatRunsFR_example_1224 :
    ∃ r ∈ flatRunsFR 4,
      toWord r = [1, 2, 2, 4] ∧ ascentRunCount (toWord r) = 2 := by
  let w : List ℕ := [1, 2, 2, 4]
  have hw : ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length := by decide
  refine ⟨ofWord w hw, ?_, toWord_ofWord w hw, ?_⟩
  · rw [mem_flatRunsFR, toWord_ofWord]
    refine ⟨isFubiniRanking_ofWord ?_, ?_⟩
    · rw [isFubiniWord_def]; decide
    · rw [isFlattenedAscent_iff_splitWord]; decide
  · rw [toWord_ofWord, ascentRunCount_eq_splitWord]; decide

/-- `[1, 2, 3, 2, 4, 5]` is flattened with runs of strict ascents. -/
theorem isFlattenedAscent_example_123245 :
    IsFlattenedAscent [1, 2, 3, 2, 4, 5] := by
  rw [isFlattenedAscent_iff_splitWord]
  decide

/-- `[1, 2, 3, 1, 4, 5, 2, 3, 3]` is weakly flattened with runs of weak ascents. -/
theorem isWeaklyFlattenedWeakAscent_example_123145233 :
    IsWeaklyFlattenedWeakAscent [1, 2, 3, 1, 4, 5, 2, 3, 3] := by
  rw [isWeaklyFlattenedWeakAscent_iff_splitWord]
  decide

private theorem weakFlatWeakRunsFRk_eq_filter (n k : ℕ) :
    weakFlatWeakRunsFRk n k =
      Finset.univ.filter fun r : Fin n → Fin n ↦
        (∀ x ∈ wordOfFun r,
          1 ≤ x ∧ x ≤ (wordOfFun r).length ∧
            ((wordOfFun r).filter (· < x)).length = x - 1) ∧
        ((splitWord (· ≤ ·) (wordOfFun r)).filterMap List.head?).Pairwise (· ≤ ·) ∧
        (splitWord (· ≤ ·) (wordOfFun r)).length = k := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_weakFlatWeakRunsFRk,
    isFubiniRanking_iff_wordOfFun, isWeaklyFlattenedWeakAscent_iff_splitWord,
    weakAscentRunCount_eq_splitWord, toWord_eq_wordOfFun]

private theorem flatRunsFRk_eq_filter (n k : ℕ) :
    flatRunsFRk n k =
      Finset.univ.filter fun r : Fin n → Fin n ↦
        (∀ x ∈ wordOfFun r,
          1 ≤ x ∧ x ≤ (wordOfFun r).length ∧
            ((wordOfFun r).filter (· < x)).length = x - 1) ∧
        ((splitWord (· < ·) (wordOfFun r)).filterMap List.head?).Pairwise (· < ·) ∧
        (splitWord (· < ·) (wordOfFun r)).length = k := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_flatRunsFRk,
    isFubiniRanking_iff_wordOfFun, isFlattenedAscent_iff_splitWord,
    ascentRunCount_eq_splitWord, toWord_eq_wordOfFun]

private theorem weakFlatRunsFRk_eq_filter (n k : ℕ) :
    weakFlatRunsFRk n k =
      Finset.univ.filter fun r : Fin n → Fin n ↦
        (∀ x ∈ wordOfFun r,
          1 ≤ x ∧ x ≤ (wordOfFun r).length ∧
            ((wordOfFun r).filter (· < x)).length = x - 1) ∧
        ((splitWord (· < ·) (wordOfFun r)).filterMap List.head?).Pairwise (· ≤ ·) ∧
        (splitWord (· < ·) (wordOfFun r)).length = k := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_weakFlatRunsFRk,
    isFubiniRanking_iff_wordOfFun, isWeaklyFlattenedAscent_iff_splitWord,
    ascentRunCount_eq_splitWord, toWord_eq_wordOfFun]

private theorem flatWeakRunsFRk_eq_filter (n k : ℕ) :
    flatWeakRunsFRk n k =
      Finset.univ.filter fun r : Fin n → Fin n ↦
        (∀ x ∈ wordOfFun r,
          1 ≤ x ∧ x ≤ (wordOfFun r).length ∧
            ((wordOfFun r).filter (· < x)).length = x - 1) ∧
        ((splitWord (· ≤ ·) (wordOfFun r)).filterMap List.head?).Pairwise (· < ·) ∧
        (splitWord (· ≤ ·) (wordOfFun r)).length = k := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_flatWeakRunsFRk,
    isFubiniRanking_iff_wordOfFun, isFlattenedWeakAscent_iff_splitWord,
    weakAscentRunCount_eq_splitWord, toWord_eq_wordOfFun]

/-- Cardinality counts for `weakFlatWeakRunsFRk n k` across `1 ≤ n, k ≤ 3`. -/
theorem table1_weakFlatWeakRunsFRk_le_three :
    ((weakFlatWeakRunsFRk 1 1).card = 1 ∧ (weakFlatWeakRunsFRk 1 2).card = 0 ∧
      (weakFlatWeakRunsFRk 1 3).card = 0) ∧
    ((weakFlatWeakRunsFRk 2 1).card = 2 ∧ (weakFlatWeakRunsFRk 2 2).card = 0 ∧
      (weakFlatWeakRunsFRk 2 3).card = 0) ∧
    ((weakFlatWeakRunsFRk 3 1).card = 4 ∧ (weakFlatWeakRunsFRk 3 2).card = 2 ∧
      (weakFlatWeakRunsFRk 3 3).card = 0) := by
  simp only [weakFlatWeakRunsFRk_eq_filter]
  decide

/-- Cardinality counts for `flatRunsFRk n k` across `1 ≤ n, k ≤ 3`. -/
theorem table2_flatRunsFRk_le_three :
    ((flatRunsFRk 1 1).card = 1 ∧ (flatRunsFRk 1 2).card = 0 ∧
      (flatRunsFRk 1 3).card = 0) ∧
    ((flatRunsFRk 2 1).card = 1 ∧ (flatRunsFRk 2 2).card = 0 ∧
      (flatRunsFRk 2 3).card = 0) ∧
    ((flatRunsFRk 3 1).card = 1 ∧ (flatRunsFRk 3 2).card = 2 ∧
      (flatRunsFRk 3 3).card = 0) := by
  simp only [flatRunsFRk_eq_filter]
  decide

/-- Cardinality counts for `weakFlatRunsFRk n k` across `1 ≤ n, k ≤ 3`. -/
theorem table3_weakFlatRunsFRk_le_three :
    ((weakFlatRunsFRk 1 1).card = 1 ∧ (weakFlatRunsFRk 1 2).card = 0 ∧
      (weakFlatRunsFRk 1 3).card = 0) ∧
    ((weakFlatRunsFRk 2 1).card = 1 ∧ (weakFlatRunsFRk 2 2).card = 1 ∧
      (weakFlatRunsFRk 2 3).card = 0) ∧
    ((weakFlatRunsFRk 3 1).card = 1 ∧ (weakFlatRunsFRk 3 2).card = 4 ∧
      (weakFlatRunsFRk 3 3).card = 1) := by
  simp only [weakFlatRunsFRk_eq_filter]
  decide

/-- Cardinality counts for `flatWeakRunsFRk n k` across `1 ≤ n, k ≤ 3`. -/
theorem table4_flatWeakRunsFRk_le_three :
    ((flatWeakRunsFRk 1 1).card = 1 ∧ (flatWeakRunsFRk 1 2).card = 0 ∧
      (flatWeakRunsFRk 1 3).card = 0) ∧
    ((flatWeakRunsFRk 2 1).card = 2 ∧ (flatWeakRunsFRk 2 2).card = 0 ∧
      (flatWeakRunsFRk 2 3).card = 0) ∧
    ((flatWeakRunsFRk 3 1).card = 4 ∧ (flatWeakRunsFRk 3 2).card = 1 ∧
      (flatWeakRunsFRk 3 3).card = 0) := by
  simp only [flatWeakRunsFRk_eq_filter]
  decide

end ExamplesAndTables

end Papers.arxiv_2504_06466
