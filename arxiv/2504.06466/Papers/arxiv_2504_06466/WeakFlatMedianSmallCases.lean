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

public import Papers.arxiv_2504_06466.WeakFlatMedianDefs

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

/-!
# Small-Tail Cases for Fixed-Content Weakly Flattened Median Run Bounds

Formalization of Cases 1–3 of Theorem `\ref{thm:sec6}` in *Enumerating Flat Fubini Rankings*
(`arXiv:2504.06466`, Section 3.2), covering all fixed-content configurations where at least one of
the strictly below-median or strictly above-median tail counts vanishes:

1. `1` when `m_a = 0 ∧ M_a = 0` (`maxWeakFlatRunsWithContent_eq_one_of_eq_zero`),
2. `M_a + 1` when `m_a = 0 ∧ 0 < M_a` (`maxWeakFlatRunsWithContent_eq_above_add_one`),
3. `m_a` when `M_a = 0 ∧ 0 < m_a` (`maxWeakFlatRunsWithContent_eq_below`).

## Main declarations

- `Papers.«arxiv-2504.06466».maxWeakFlatRunsWithContent_eq_one_of_eq_zero`
- `Papers.«arxiv-2504.06466».maxWeakFlatRunsWithContent_eq_above_add_one`
- `Papers.«arxiv-2504.06466».maxWeakFlatRunsWithContent_eq_below`

## Source correspondence

Corresponds to `article.tex` (`arXiv:2504.06466`, Section 3.2):
- Theorem `\ref{thm:sec6}`, Cases 1–3 (`article.tex:617-672`):
  `maxWeakFlatRunsWithContent_eq_one_of_eq_zero`, `maxWeakFlatRunsWithContent_eq_above_add_one`,
  `maxWeakFlatRunsWithContent_eq_below`.

-/

public section

namespace Papers.arxiv_2504_06466

/-! ### Small-tail cases of Theorem `\ref{thm:sec6}` (Cases 1–3) -/

section FixedContentSmallCases

private theorem sortedWord_setup {a : List ℕ} (hn : 1 ≤ a.length) (ha : IsFubiniContent a) :
    (sortedWordOfContent a).length = a.length ∧
    (sortedWordOfContent a).Pairwise (· ≤ ·) ∧
    1 ≤ (sortedWordOfContent a).length := by
  have hsum_a : a.sum = a.length := ((isFubiniContent_def a).mp ha).1
  have hslen : (sortedWordOfContent a).length = a.length := by
    rw [length_sortedWordOfContent, hsum_a]
  exact ⟨hslen, pairwise_le_sortedWordOfContent a, by omega⟩

/-- **Theorem `\ref{thm:sec6}`, Case 1**: if `m_a = 0` and `M_a = 0`, the maximum number of runs
of weak ascents in a weakly flattened Fubini ranking with content `a` is `1`. -/
theorem maxWeakFlatRunsWithContent_eq_one_of_eq_zero {n : ℕ} (hn : 1 ≤ n) {a : List ℕ}
    (ha : IsFubiniContent a) (hlen : a.length = n)
    (hm0 : contentBelowMedian a = 0) (hM0 : contentAboveMedian a = 0) :
    maxWeakFlatRunsWithContent a = 1 := by
  subst hlen
  let s := sortedWordOfContent a
  obtain ⟨hslen, hs_pw, hs_pos⟩ : s.length = a.length ∧ s.Pairwise (· ≤ ·) ∧ 1 ≤ s.length :=
    sortedWord_setup hn ha
  obtain ⟨⟨v, hv⟩, _⟩ := (sorted_median_bounds hs_pw hs_pos).2.2 (Or.inl (by
    rw [← hm0, contentBelowMedian_def, contentMedian_def]))
  have hall_s : ∀ x ∈ s, x = v := by
    intro x hx
    rcases lt_trichotomy (x : ℚ) (v : ℚ) with hlt | heq | hgt
    · have hpos : 0 < (s.filter fun y : ℕ ↦ decide ((y : ℚ) < contentMedian a)).length :=
        List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr
          ⟨hx, by simp [contentMedian_def, s, hv, hlt]⟩))
      rw [← contentBelowMedian_def] at hpos
      omega
    · exact Nat.cast_injective heq
    · have hpos : 0 < (s.filter fun y : ℕ ↦ decide (contentMedian a < (y : ℚ))).length :=
        List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr
          ⟨hx, by simp [contentMedian_def, s, hv, hgt]⟩))
      rw [← contentAboveMedian_def] at hpos
      omega
  rw [maxWeakFlatRunsWithContent_def]
  apply le_antisymm
  · refine Finset.sup_le fun r hr ↦ ?_
    rw [Finset.mem_filter, mem_weakFlatWeakRunsFR] at hr
    rcases hr with ⟨⟨_, _⟩, hcont⟩
    have hperm : (toWord r).Perm s := by
      change (toWord r).Perm (sortedWordOfContent a)
      conv_rhs => rw [← hcont]
      exact perm_toWord_sortedWordOfContent r
    have hpw : (toWord r).Pairwise (· ≤ ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj _
      have hmi := hall_s _ (hperm.mem_iff.mp (List.getElem_mem hi))
      have hmj := hall_s _ (hperm.mem_iff.mp (List.getElem_mem hj))
      omega
    exact (weakAscentRunCount_le_one_iff_pairwise_le (toWord r)).mpr hpw
  · have hs_flat : IsWeaklyFlattenedWeakAscent s :=
      (isFlattenedWeakAscent_of_weakAscentRunCount_le_one
        ((weakAscentRunCount_le_one_iff_pairwise_le s).mpr hs_pw)).isWeaklyFlattenedWeakAscent
    obtain ⟨hr_mem, hto⟩ := mem_filter_of_perm ha (List.Perm.refl s) hs_flat
    have hcnt : weakAscentRunCount s = 1 := by
      rw [weakAscentRunCount_eq_one_iff_pairwise_le (by
        intro h; rw [h] at hslen; simp at hslen; omega)]
      exact hs_pw
    calc
      1 = weakAscentRunCount s := hcnt.symm
      _ = weakAscentRunCount (toWord _) := by rw [hto]
      _ ≤ ((weakFlatWeakRunsFR a.length).filter fun r ↦ content r = a).sup fun r ↦
            weakAscentRunCount (toWord r) :=
          Finset.le_sup (f := fun r ↦ weakAscentRunCount (toWord r)) hr_mem

/-- **Theorem `\ref{thm:sec6}`, Case 2**: if `m_a = 0` and `0 < M_a`, the maximum number of runs
of weak ascents in a weakly flattened Fubini ranking with content `a` is `M_a + 1`. -/
theorem maxWeakFlatRunsWithContent_eq_above_add_one {n : ℕ} (hn : 1 ≤ n) {a : List ℕ}
    (ha : IsFubiniContent a) (hlen : a.length = n)
    (hm0 : contentBelowMedian a = 0) (hMpos : 0 < contentAboveMedian a) :
    maxWeakFlatRunsWithContent a = contentAboveMedian a + 1 := by
  subst hlen
  let s := sortedWordOfContent a
  obtain ⟨hslen, hs_pw, hs_pos⟩ : s.length = a.length ∧ s.Pairwise (· ≤ ·) ∧ 1 ≤ s.length :=
    sortedWord_setup hn ha
  obtain ⟨⟨v, hv⟩, heqc_gt⟩ := (sorted_median_bounds hs_pw hs_pos).2.2 (Or.inl (by
    rw [← hm0, contentBelowMedian_def, contentMedian_def]))
  have hM_lt_eqc : contentAboveMedian a < (s.filter (· = v)).length := by
    have heq1 : contentAboveMedian a = (s.filter (v < ·)).length := by
      rw [contentAboveMedian_def, contentMedian_def]
      change (s.filter fun x : ℕ ↦ decide (wordMedian s < (x : ℚ))).length = _
      rw [hv, filter_cast_gt_eq]
    have heq2 : (s.filter fun x : ℕ ↦ decide ((x : ℚ) = wordMedian s)) = s.filter (· = v) := by
      rw [hv, filter_cast_eq_eq]
    have hlt := heqc_gt (Or.inl (by rw [← hm0, contentBelowMedian_def, contentMedian_def]))
    rw [hv, filter_cast_lt_eq, filter_cast_gt_eq, filter_cast_eq_eq] at hlt
    rw [heq1]
    omega
  have hL_empty : s.filter (· < v) = [] := by
    rw [← List.length_eq_zero_iff]
    rw [contentBelowMedian_def, contentMedian_def] at hm0
    change (s.filter fun x : ℕ ↦ decide ((x : ℚ) < wordMedian s)).length = 0 at hm0
    rwa [hv, filter_cast_lt_eq] at hm0
  have hge_v : ∀ x ∈ s, v ≤ x := by
    intro x hx
    by_contra hlt
    have hmem : x ∈ s.filter (· < v) := List.mem_filter.mpr ⟨hx, by simp; omega⟩
    rw [hL_empty] at hmem
    simp at hmem
  rw [maxWeakFlatRunsWithContent_def]
  apply le_antisymm
  · refine Finset.sup_le fun r hr ↦ ?_
    rw [Finset.mem_filter, mem_weakFlatWeakRunsFR] at hr
    rcases hr with ⟨⟨_, _⟩, hcont⟩
    have hperm : (toWord r).Perm s := by
      change (toWord r).Perm (sortedWordOfContent a)
      conv_rhs => rw [← hcont]
      exact perm_toWord_sortedWordOfContent r
    let rs := weakAscentRuns (toWord r)
    rw [weakAscentRunCount_def]
    change rs.length ≤ contentAboveMedian a + 1
    by_cases hk1 : rs.length ≤ 1
    · omega
    · have hsep := isChain_adj_not_rel_splitByRel (· ≤ ·) (toWord r)
      rw [← weakAscentRuns_def] at hsep
      have hcnt_gt : ∀ i : ℕ, (hi : i + 1 < rs.length) →
          1 ≤ (rs[i].filter (v < ·)).length := by
        intro i hi
        obtain ⟨hu, hv', hnot⟩ := (List.isChain_iff_getElem.mp hsep) i hi
        change ¬ (rs[i].getLast hu ≤ rs[i + 1].head hv') at hnot
        have hhead_mem : rs[i + 1].head hv' ∈ toWord r := by
          rw [← flatten_splitByRel (· ≤ ·) (toWord r), ← weakAscentRuns_def]
          exact List.mem_flatten.mpr ⟨rs[i + 1], List.getElem_mem (by omega), List.head_mem hv'⟩
        have hlast_mem : rs[i].getLast hu ∈ rs[i] := List.getLast_mem hu
        have hhead_ge : v ≤ rs[i + 1].head hv' := hge_v _ (hperm.mem_iff.mp hhead_mem)
        have hlast_gt : v < rs[i].getLast hu := by omega
        exact List.length_pos_iff.mpr (List.ne_nil_of_mem
          (List.mem_filter.mpr ⟨hlast_mem, by simp [hlast_gt]⟩))
      have hsum_all := sum_filter_weakAscentRuns (w := toWord r) (v < ·)
      rw [sum_list_nat_eq_sum_fin] at hsum_all
      have hsum_all' : (∑ i : Fin rs.length, (rs[i.1].filter (v < ·)).length) =
          ((toWord r).filter (v < ·)).length := by
        have hlm : (rs.map fun u ↦ (u.filter (v < ·)).length).length = rs.length :=
          List.length_map _
        have heqv := Fintype.sum_equiv (finCongr hlm)
          (fun i : Fin ((rs.map fun u ↦ (u.filter (v < ·)).length).length) ↦
            (rs.map fun u ↦ (u.filter (v < ·)).length)[i.1])
          (fun i : Fin rs.length ↦ (rs[i.1].filter (v < ·)).length)
          (fun i ↦ by simp [rs])
        exact heqv.symm.trans hsum_all
      have hsum_s : ((toWord r).filter (v < ·)).length = contentAboveMedian a := by
        rw [contentAboveMedian_def, contentMedian_def]
        change _ = (s.filter fun x : ℕ ↦ decide (wordMedian s < (x : ℚ))).length
        rw [hv, filter_cast_gt_eq]
        exact (hperm.filter _).length_eq
      rw [hsum_s] at hsum_all'
      have hkm : rs.length = (rs.length - 1) + 1 := by omega
      have hle_sum : rs.length - 1 ≤ ∑ i : Fin rs.length, (rs[i.1].filter (v < ·)).length := by
        have hsub : rs.length - 1 ≤ ∑ i : Fin (rs.length - 1),
            ((rs[i.1]'(by omega)).filter (v < ·)).length := by
          calc
            rs.length - 1 = ∑ _i : Fin (rs.length - 1), 1 := by simp
            _ ≤ ∑ i : Fin (rs.length - 1),
                ((rs[i.1]'(by omega)).filter (v < ·)).length := by
              refine Finset.sum_le_sum fun i _ ↦ hcnt_gt i.1 (by omega)
        have hcast : ∀ (k : ℕ) (hk : rs.length = k + 1),
            (∑ i : Fin (rs.length - 1), ((rs[i.1]'(by omega)).filter (v < ·)).length) ≤
              ∑ i : Fin rs.length, (rs[i.1].filter (v < ·)).length := by
          intro k hk
          have h1 : (∑ i : Fin rs.length, (rs[i.1].filter (v < ·)).length) =
              ∑ i : Fin (k + 1), ((rs[i.1]'(by omega)).filter (v < ·)).length :=
            Fintype.sum_equiv (finCongr hk) _ _ (fun _ ↦ rfl)
          rw [h1, Fin.sum_univ_castSucc]
          have h2 : (∑ i : Fin (rs.length - 1), ((rs[i.1]'(by omega)).filter (v < ·)).length) =
              ∑ i : Fin k, ((rs[(Fin.castSucc i).1]'(by omega)).filter (v < ·)).length :=
            Fintype.sum_equiv (finCongr (by omega : rs.length - 1 = k)) _ _ (fun _ ↦ rfl)
          rw [h2]
          omega
        exact le_trans hsub (hcast (rs.length - 1) hkm)
      rw [hsum_all'] at hle_sum
      omega
  · let R := s.filter (v < ·)
    let eqc := (s.filter (· = v)).length
    have hRlen : R.length = contentAboveMedian a := by
      rw [contentAboveMedian_def, contentMedian_def]
      change R.length = (s.filter fun x : ℕ ↦ decide (wordMedian s < (x : ℚ))).length
      rw [hv, filter_cast_gt_eq]
    have hR_gt : ∀ y ∈ R, v < y := fun y hy ↦ by simpa [R] using (List.mem_filter.mp hy).2
    let pairs := R.map fun y ↦ [v, y]
    let lastRun := List.replicate (eqc - R.length) v
    let runs := pairs ++ [lastRun]
    let w := runs.flatten
    have hperm_s : w.Perm s := by
      have hp1 : pairs.flatten.Perm (List.replicate R.length v ++ R) := by
        have hpm := perm_flatten_map_pair' (fun _ ↦ v) (fun y ↦ y) R
        simpa [pairs, List.map_const'] using hpm
      have hp2 : w.Perm ((List.replicate R.length v ++ R) ++ lastRun) := by
        simpa [w, runs] using hp1.append_right lastRun
      have hp3 : (List.replicate R.length v ++ R ++ lastRun).Perm
          (List.replicate eqc v ++ R) := by
        have hcomm : (List.replicate R.length v ++ R ++ lastRun).Perm
            (List.replicate R.length v ++ lastRun ++ R) := by
          simp only [List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm
        have hrep : List.replicate R.length v ++ lastRun = List.replicate eqc v := by
          dsimp only [lastRun]
          rw [← List.replicate_add]
          congr 1
          omega
        rw [hrep] at hcomm
        exact hcomm
      have hsplit := perm_filter_split s v
      rw [hL_empty, List.nil_append] at hsplit
      exact hp2.trans (hp3.trans hsplit.symm)
    have hruns : weakAscentRuns w = runs := by
      symm
      rw [weakAscentRuns_def, eq_splitByRel_iff]
      refine ⟨rfl, ?_, ?_⟩
      · intro u hu
        rw [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · rw [List.mem_map] at hu
          obtain ⟨y, hy, rfl⟩ := hu
          exact ⟨List.cons_ne_nil v _,
            List.isChain_cons_cons.mpr ⟨le_of_lt (hR_gt y hy), by simp⟩⟩
        · have hne : eqc - R.length ≠ 0 := by omega
          exact ⟨by simp [lastRun, hne], (List.pairwise_replicate.mpr (Or.inr le_rfl)).isChain⟩
      · refine (isChain_weak_sep_rightPairs v R hR_gt).append (by simp) ?_
        intro u hu w' hw'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw'
        subst hw'
        have hu_mem : u ∈ pairs := List.mem_of_getLast? hu
        rw [List.mem_map] at hu_mem
        obtain ⟨y, hy, rfl⟩ := hu_mem
        have hne_last : lastRun ≠ [] := by simp [lastRun]; omega
        refine ⟨List.cons_ne_nil _ _, hne_last, ?_⟩
        have hlast_head? : lastRun.head? = some v := by
          have h1 : eqc - R.length = (eqc - R.length - 1) + 1 := by omega
          dsimp only [lastRun]
          rw [h1, List.replicate_succ]
          rfl
        have hhead : lastRun.head hne_last = v := by
          obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp hlast_head?
          simp [htl]
        rw [hhead]
        simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, not_le]
        exact hR_gt y hy
    have hflat : IsWeaklyFlattenedWeakAscent w := by
      rw [isWeaklyFlattenedWeakAscent_iff, weakAscentLeadingTerms_def, leadingTermsByRel_def,
        ← weakAscentRuns_def, hruns, List.filterMap_append, List.filterMap_map]
      have hlast_head : lastRun.head? = some v := by
        have h1 : eqc - R.length = (eqc - R.length - 1) + 1 := by omega
        dsimp only [lastRun]
        rw [h1, List.replicate_succ]
        rfl
      simp only [Function.comp_def, List.head?_cons, List.filterMap_cons, hlast_head,
        List.filterMap_nil]
      rw [filterMap_some_fn, List.map_const', ← List.replicate_succ']
      exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    obtain ⟨hr_mem, hto⟩ := mem_filter_of_perm ha hperm_s hflat
    have hcnt : weakAscentRunCount w = contentAboveMedian a + 1 := by
      rw [weakAscentRunCount_def, hruns]
      simp [runs, pairs, hRlen]
    calc
      contentAboveMedian a + 1 = weakAscentRunCount w := hcnt.symm
      _ = weakAscentRunCount (toWord _) := by rw [hto]
      _ ≤ ((weakFlatWeakRunsFR a.length).filter fun r ↦ content r = a).sup fun r ↦
            weakAscentRunCount (toWord r) :=
          Finset.le_sup (f := fun r ↦ weakAscentRunCount (toWord r)) hr_mem

/-- **Theorem `\ref{thm:sec6}`, Case 3**: if `M_a = 0` and `0 < m_a`, the maximum number of runs
of weak ascents in a weakly flattened Fubini ranking with content `a` is `m_a`. -/
theorem maxWeakFlatRunsWithContent_eq_below {n : ℕ} (hn : 1 ≤ n) {a : List ℕ}
    (ha : IsFubiniContent a) (hlen : a.length = n)
    (hM0 : contentAboveMedian a = 0) (hmpos : 0 < contentBelowMedian a) :
    maxWeakFlatRunsWithContent a = contentBelowMedian a := by
  subst hlen
  let s := sortedWordOfContent a
  obtain ⟨hslen, hs_pw, hs_pos⟩ : s.length = a.length ∧ s.Pairwise (· ≤ ·) ∧ 1 ≤ s.length :=
    sortedWord_setup hn ha
  obtain ⟨⟨v, hv⟩, heqc_gt⟩ := (sorted_median_bounds hs_pw hs_pos).2.2 (Or.inr (Or.inl (by
    rw [← hM0, contentAboveMedian_def, contentMedian_def])))
  have hm_lt_eqc : contentBelowMedian a < (s.filter (· = v)).length := by
    have heq1 : contentBelowMedian a = (s.filter (· < v)).length := by
      rw [contentBelowMedian_def, contentMedian_def]
      change (s.filter fun x : ℕ ↦ decide ((x : ℚ) < wordMedian s)).length = _
      rw [hv, filter_cast_lt_eq]
    have hlt := heqc_gt (Or.inr (by rw [← hM0, contentAboveMedian_def, contentMedian_def]))
    rw [hv, filter_cast_lt_eq, filter_cast_gt_eq, filter_cast_eq_eq] at hlt
    rw [heq1]
    omega
  have hR_empty : s.filter (v < ·) = [] := by
    rw [← List.length_eq_zero_iff]
    rw [contentAboveMedian_def, contentMedian_def] at hM0
    change (s.filter fun x : ℕ ↦ decide (wordMedian s < (x : ℚ))).length = 0 at hM0
    rwa [hv, filter_cast_gt_eq] at hM0
  have hle_v : ∀ x ∈ s, x ≤ v := by
    intro x hx
    by_contra hgt
    have hmem : x ∈ s.filter (v < ·) := List.mem_filter.mpr ⟨hx, by simp; omega⟩
    rw [hR_empty] at hmem
    simp at hmem
  rw [maxWeakFlatRunsWithContent_def]
  apply le_antisymm
  · refine Finset.sup_le fun r hr ↦ ?_
    rw [Finset.mem_filter, mem_weakFlatWeakRunsFR] at hr
    rcases hr with ⟨⟨_, hflat⟩, hcont⟩
    have hperm : (toWord r).Perm s := by
      change (toWord r).Perm (sortedWordOfContent a)
      conv_rhs => rw [← hcont]
      exact perm_toWord_sortedWordOfContent r
    let rs := weakAscentRuns (toWord r)
    rw [weakAscentRunCount_def]
    change rs.length ≤ contentBelowMedian a
    by_cases hk1 : rs.length ≤ 1
    · omega
    · have hsep := isChain_adj_not_rel_splitByRel (· ≤ ·) (toWord r)
      rw [← weakAscentRuns_def] at hsep
      have hhead_lt : ∀ i : ℕ, (hi : i < rs.length) →
          ∃ hne : rs[i] ≠ [], rs[i].head hne < v := by
        intro i hi
        have hne_i : rs[i] ≠ [] := by
          have hm : rs[i] ∈ splitByRel (· ≤ ·) (toWord r) := by
            rw [← weakAscentRuns_def]; exact List.getElem_mem hi
          exact ne_nil_of_mem_splitByRel (· ≤ ·) hm
        refine ⟨hne_i, ?_⟩
        cases i with
        | zero =>
          have h1lt : 1 < rs.length := by omega
          obtain ⟨hu, hv', hnot⟩ := (List.isChain_iff_getElem.mp hsep) 0 h1lt
          change ¬ (rs[0].getLast hu ≤ rs[1].head hv') at hnot
          have hlast_mem : rs[0].getLast hu ∈ toWord r := by
            rw [← flatten_splitByRel (· ≤ ·) (toWord r), ← weakAscentRuns_def]
            exact List.mem_flatten.mpr ⟨rs[0], List.getElem_mem (by omega), List.getLast_mem hu⟩
          have hlast_le : rs[0].getLast hu ≤ v := hle_v _ (hperm.mem_iff.mp hlast_mem)
          have h1_lt : rs[1].head hv' < v := by omega
          have h0_le_1 := head_weakAscentRuns_le hflat hi h1lt (by omega) hne_i hv'
          change rs[0].head hne_i ≤ rs[1].head hv' at h0_le_1
          omega
        | succ j =>
          obtain ⟨hu, hv', hnot⟩ := (List.isChain_iff_getElem.mp hsep) j hi
          change ¬ (rs[j].getLast hu ≤ rs[j + 1].head hv') at hnot
          have hlast_mem : rs[j].getLast hu ∈ toWord r := by
            rw [← flatten_splitByRel (· ≤ ·) (toWord r), ← weakAscentRuns_def]
            exact List.mem_flatten.mpr
              ⟨rs[j], List.getElem_mem (Nat.lt_of_succ_lt hi), List.getLast_mem hu⟩
          have hlast_le : rs[j].getLast hu ≤ v := hle_v _ (hperm.mem_iff.mp hlast_mem)
          have h_eq : hv' = hne_i := rfl
          omega
      have hcnt_lt : ∀ i : Fin rs.length, 1 ≤ (rs[i.1].filter (· < v)).length := by
        intro i
        obtain ⟨hne_i, hlt⟩ := hhead_lt i.1 i.isLt
        exact List.length_pos_iff.mpr (List.ne_nil_of_mem
          (List.mem_filter.mpr ⟨List.head_mem hne_i, by simp [hlt]⟩))
      have hsum_all := sum_filter_weakAscentRuns (w := toWord r) (· < v)
      rw [sum_list_nat_eq_sum_fin] at hsum_all
      have hsum_all' : (∑ i : Fin rs.length, (rs[i.1].filter (· < v)).length) =
          ((toWord r).filter (· < v)).length := by
        have hlm : (rs.map fun u ↦ (u.filter (· < v)).length).length = rs.length :=
          List.length_map _
        have heqv := Fintype.sum_equiv (finCongr hlm)
          (fun i : Fin ((rs.map fun u ↦ (u.filter (· < v)).length).length) ↦
            (rs.map fun u ↦ (u.filter (· < v)).length)[i.1])
          (fun i : Fin rs.length ↦ (rs[i.1].filter (· < v)).length)
          (fun i ↦ by simp [rs])
        exact heqv.symm.trans hsum_all
      have hsum_s : ((toWord r).filter (· < v)).length = contentBelowMedian a := by
        rw [contentBelowMedian_def, contentMedian_def]
        change _ = (s.filter fun x : ℕ ↦ decide ((x : ℚ) < wordMedian s)).length
        rw [hv, filter_cast_lt_eq]
        exact (hperm.filter _).length_eq
      rw [hsum_s] at hsum_all'
      calc
        rs.length = ∑ _i : Fin rs.length, 1 := by simp
        _ ≤ ∑ i : Fin rs.length, (rs[i.1].filter (· < v)).length :=
          Finset.sum_le_sum fun i _ ↦ hcnt_lt i
        _ = contentBelowMedian a := hsum_all'
  · let L := s.filter (· < v)
    let eqc := (s.filter (· = v)).length
    have hLlen : L.length = contentBelowMedian a := by
      rw [contentBelowMedian_def, contentMedian_def]
      change L.length = (s.filter fun x : ℕ ↦ decide ((x : ℚ) < wordMedian s)).length
      rw [hv, filter_cast_lt_eq]
    have hL_lt : ∀ x ∈ L, x < v := fun x hx ↦ by simpa [L] using (List.mem_filter.mp hx).2
    have hL_pw : L.Pairwise (· ≤ ·) := hs_pw.sublist (List.filter_sublist)
    have hL_ne : L ≠ [] := by rw [← List.length_pos_iff, hLlen]; exact hmpos
    let LFront := L.dropLast
    let lLast := L.getLast hL_ne
    have hL_eq : LFront ++ [lLast] = L := List.dropLast_append_getLast hL_ne
    have hLFront_lt : ∀ x ∈ LFront, x < v := fun x hx ↦
      hL_lt x (hL_eq ▸ List.mem_append_left _ hx)
    have hlLast_lt : lLast < v := hL_lt lLast (List.getLast_mem hL_ne)
    let pairs := LFront.map fun x ↦ [x, v]
    let lastRun := lLast :: List.replicate (eqc - (L.length - 1)) v
    let runs := pairs ++ [lastRun]
    let w := runs.flatten
    have hperm_s : w.Perm s := by
      have hp1 : pairs.flatten.Perm (LFront ++ List.replicate LFront.length v) := by
        have hpm := perm_flatten_map_pair' (fun x ↦ x) (fun _ ↦ v) LFront
        simpa [pairs, List.map_const'] using hpm
      have hp2 : w.Perm ((LFront ++ List.replicate LFront.length v) ++ lastRun) := by
        simpa [w, runs] using hp1.append_right lastRun
      have hcomm : ((LFront ++ List.replicate LFront.length v) ++ lastRun).Perm
          ((LFront ++ [lLast]) ++ (List.replicate LFront.length v ++
            List.replicate (eqc - (L.length - 1)) v)) := by
        dsimp only [lastRun]
        have h1 : (LFront ++ List.replicate LFront.length v ++
            (lLast :: List.replicate (eqc - (L.length - 1)) v)).Perm
            (lLast :: (LFront ++ List.replicate LFront.length v ++
              List.replicate (eqc - (L.length - 1)) v)) := List.perm_middle
        have h2 : (lLast :: (LFront ++ List.replicate LFront.length v ++
            List.replicate (eqc - (L.length - 1)) v)).Perm
            ((LFront ++ [lLast]) ++ (List.replicate LFront.length v ++
              List.replicate (eqc - (L.length - 1)) v)) := by
          simp only [List.append_assoc]
          exact List.perm_middle.symm
        exact h1.trans h2
      have hrep : List.replicate LFront.length v ++ List.replicate (eqc - (L.length - 1)) v =
          List.replicate eqc v := by
        rw [← List.replicate_add]
        congr 1
        have : LFront.length = L.length - 1 := List.length_dropLast
        omega
      rw [hL_eq, hrep] at hcomm
      have hsplit := perm_filter_split s v
      rw [hR_empty, List.append_nil] at hsplit
      exact hp2.trans (hcomm.trans hsplit.symm)
    have hruns : weakAscentRuns w = runs := by
      symm
      rw [weakAscentRuns_def, eq_splitByRel_iff]
      refine ⟨rfl, ?_, ?_⟩
      · intro u hu
        rw [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · rw [List.mem_map] at hu
          obtain ⟨x, hx, rfl⟩ := hu
          exact ⟨List.cons_ne_nil x _,
            List.isChain_cons_cons.mpr ⟨le_of_lt (hLFront_lt x hx), by simp⟩⟩
        · refine ⟨List.cons_ne_nil lLast _, ?_⟩
          have hrep_chain : (List.replicate (eqc - (L.length - 1)) v).IsChain (· ≤ ·) :=
            (List.pairwise_replicate.mpr (Or.inr le_rfl)).isChain
          have h1 : eqc - (L.length - 1) = (eqc - (L.length - 1) - 1) + 1 := by omega
          dsimp only [lastRun]
          rw [h1, List.replicate_succ, List.isChain_cons_cons]
          refine ⟨le_of_lt hlLast_lt, ?_⟩
          simpa [← List.replicate_succ, ← h1] using hrep_chain
      · refine (isChain_weak_sep_leftPairs v LFront hLFront_lt).append (by simp) ?_
        intro u hu w' hw'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw'
        subst hw'
        have hu_mem : u ∈ pairs := List.mem_of_getLast? hu
        rw [List.mem_map] at hu_mem
        obtain ⟨x, _, rfl⟩ := hu_mem
        refine ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ?_⟩
        simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, not_le]
        exact hlLast_lt
    have hflat : IsWeaklyFlattenedWeakAscent w := by
      rw [isWeaklyFlattenedWeakAscent_iff, weakAscentLeadingTerms_def, leadingTermsByRel_def,
        ← weakAscentRuns_def, hruns, List.filterMap_append, List.filterMap_map]
      have hlast_head : lastRun.head? = some lLast := rfl
      simp only [Function.comp_def, List.head?_cons, List.filterMap_cons, hlast_head,
        List.filterMap_nil]
      rw [filterMap_some_fn, List.map_id', hL_eq]
      exact hL_pw
    obtain ⟨hr_mem, hto⟩ := mem_filter_of_perm ha hperm_s hflat
    have hcnt : weakAscentRunCount w = contentBelowMedian a := by
      rw [weakAscentRunCount_def, hruns]
      simp [runs, pairs, LFront, List.length_dropLast, hLlen]
      omega
    calc
      contentBelowMedian a = weakAscentRunCount w := hcnt.symm
      _ = weakAscentRunCount (toWord _) := by rw [hto]
      _ ≤ ((weakFlatWeakRunsFR a.length).filter fun r ↦ content r = a).sup fun r ↦
            weakAscentRunCount (toWord r) :=
          Finset.le_sup (f := fun r ↦ weakAscentRunCount (toWord r)) hr_mem

end FixedContentSmallCases

end Papers.arxiv_2504_06466
