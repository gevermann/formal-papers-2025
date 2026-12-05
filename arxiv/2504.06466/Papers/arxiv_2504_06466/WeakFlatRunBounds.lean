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

public import Papers.arxiv_2504_06466.SingleRun

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Run-Count Bounds for Weakly Flattened Fubini Rankings

Bounds on run lengths and run counts for flattened and weakly flattened Fubini rankings with runs
of weak ascents in *Enumerating Flat Fubini Rankings* (`arXiv:2504.06466`, Section 3.1):

- **Singleton runs (`eq_length_sub_one_of_length_eq_one_mem_weakAscentRuns`)**: in any weakly
  flattened (hence also any flattened) Fubini ranking with runs of weak ascents, the only run that
  can have length `1` is the final run (`two_le_length_of_lt_last`), yielding
  `2 * weakAscentRunCount (toWord r) - 1 ≤ n`.
- **Existence and singleton-run characterization (`exists_flatWeakRunsFR`,
  `exists_weakFlatWeakRunsFR`, `exists_singleton_run_iff_ne_two`)**: existence claims for
  `n ≥ 1` (`article.tex:519-522`) and the `n ≠ 2` singleton-run characterization proved in the
  proof of Corollary `\ref{tooManyRuns}` (`article.tex:523-530`).
- **Exact vanishing of `k`-run classes (`card_weakFlatWeakRunsFRk_eq_zero_iff`,
  `card_flatWeakRunsFRk_eq_zero_iff`)**: for `j ≥ 1` and `k ≥ 1`, both `|\wflatwruns_k(\FR_j)| = 0`
  and `|\flatwruns_k(\FR_j)| = 0` hold if and only if `(j + 1) / 2 < k`.

## Main declarations

- `Papers.«arxiv-2504.06466».eq_length_sub_one_of_length_eq_one_mem_weakAscentRuns`,
  `Papers.«arxiv-2504.06466».eq_length_sub_one_of_length_eq_one_mem_flatWeakRunsFR`,
  `Papers.«arxiv-2504.06466».two_le_length_of_lt_last`,
  `Papers.«arxiv-2504.06466».two_mul_weakAscentRunCount_sub_one_le_length`,
  `Papers.«arxiv-2504.06466».weakAscentRunCount_le_ceil_half`.
- `Papers.«arxiv-2504.06466».exists_flatWeakRunsFR`,
  `Papers.«arxiv-2504.06466».exists_weakFlatWeakRunsFR`,
  `Papers.«arxiv-2504.06466».exists_singleton_run_flatWeakRunsFR_iff_ne_two`,
  `Papers.«arxiv-2504.06466».exists_singleton_run_iff_ne_two`.
- `Papers.«arxiv-2504.06466».pos_card_flatWeakRunsFRk`,
  `Papers.«arxiv-2504.06466».pos_card_weakFlatWeakRunsFRk`,
  `Papers.«arxiv-2504.06466».card_flatWeakRunsFRk_eq_zero_iff`,
  `Papers.«arxiv-2504.06466».card_weakFlatWeakRunsFRk_eq_zero_iff`.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2504.06466`, Section 3.1):
- Lemma `\ref{runOne}` (`article.tex:503-516`):
  `eq_length_sub_one_of_length_eq_one_mem_weakAscentRuns`,
  `eq_length_sub_one_of_length_eq_one_mem_flatWeakRunsFR`.
- Corollary `\ref{tooManyRuns}` (`article.tex:519-530`): `exists_flatWeakRunsFR`,
  `exists_weakFlatWeakRunsFR`, `exists_singleton_run_flatWeakRunsFR_iff_ne_two`,
  `exists_singleton_run_iff_ne_two`.
- Theorem `\ref{thm:wfFub}` (`article.tex:539-563`): `pos_card_flatWeakRunsFRk`,
  `pos_card_weakFlatWeakRunsFRk`, `card_flatWeakRunsFRk_eq_zero_iff`,
  `card_weakFlatWeakRunsFRk_eq_zero_iff`.

-/

public section

namespace Papers.arxiv_2504_06466

/-! ### Singleton runs and maximum run count for weakly flattened Fubini rankings -/

section WeakFlatRunBounds

private noncomputable def rankingOfFubiniWord {n : ℕ} (w : List ℕ) (hw : IsFubiniWord w)
    (hlen : w.length = n) : Fin n → Fin n :=
  let hbounds : ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length := fun x hx ↦
    ⟨((isFubiniWord_def w).mp hw x hx).1, ((isFubiniWord_def w).mp hw x hx).2.1⟩
  Fin.cast hlen ∘ ofWord w hbounds ∘ Fin.cast hlen.symm

private theorem toWord_rankingOfFubiniWord {n : ℕ} (w : List ℕ) (hw : IsFubiniWord w)
    (hlen : w.length = n) : toWord (rankingOfFubiniWord w hw hlen) = w := by
  apply List.ext_getElem
  · rw [length_toWord]; exact hlen.symm
  · intro i hi1 hi2
    have hbounds : ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length := fun x hx ↦
      ⟨((isFubiniWord_def w).mp hw x hx).1, ((isFubiniWord_def w).mp hw x hx).2.1⟩
    have hmem := hbounds w[i] (List.getElem_mem hi2)
    rw [getElem_toWord]
    simp only [rankingOfFubiniWord, Function.comp_apply, Fin.val_cast, ofWord_apply]
    omega

private theorem isFubiniRanking_rankingOfFubiniWord {n : ℕ} (w : List ℕ) (hw : IsFubiniWord w)
    (hlen : w.length = n) : IsFubiniRanking (rankingOfFubiniWord w hw hlen) := by
  rw [isFubiniRanking_iff_isFubiniWord_toWord, toWord_rankingOfFubiniWord]
  exact hw

private theorem getElem_filterMap_head? {α : Type*} (rs : List (List α)) (i : ℕ)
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

private theorem getLast_eq_head_of_length_eq_one {α : Type*} {u : List α} (hu : u ≠ [])
    (hlen : u.length = 1) : u.getLast hu = u.head hu := by
  obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hu
  cases as with
  | nil => rfl
  | cons _ _ => simp at hlen

private theorem weakAscentRuns_eq_last_of_length_eq_one {w : List ℕ}
    (hflat : IsWeaklyFlattenedWeakAscent w) {i : ℕ} (hi : i < (weakAscentRuns w).length)
    (hlen : (weakAscentRuns w)[i].length = 1) :
    i + 1 = (weakAscentRuns w).length := by
  by_contra hne
  have hi1 : i + 1 < (weakAscentRuns w).length := by omega
  have hsep := isChain_adj_not_rel_splitByRel (· ≤ ·) w
  rw [← weakAscentRuns_def] at hsep
  obtain ⟨hu, hv, hnot⟩ := (List.isChain_iff_getElem.mp hsep) i hi1
  have hhead_last : (weakAscentRuns w)[i].getLast hu = (weakAscentRuns w)[i].head hu :=
    getLast_eq_head_of_length_eq_one hu hlen
  have hne_all : ∀ u ∈ weakAscentRuns w, u ≠ [] := fun _ h ↦ by
    rw [weakAscentRuns_def] at h
    exact ne_nil_of_mem_splitByRel (· ≤ ·) h
  obtain ⟨hi', hgeti⟩ := getElem_filterMap_head? (weakAscentRuns w) i hi hne_all
  obtain ⟨hi1', hgeti1⟩ := getElem_filterMap_head? (weakAscentRuns w) (i + 1) hi1 hne_all
  have hpw := (isWeaklyFlattenedWeakAscent_iff w).mp hflat
  rw [weakAscentLeadingTerms_def, leadingTermsByRel_def, ← weakAscentRuns_def] at hpw
  have hle := (List.pairwise_iff_getElem.mp hpw) i (i + 1) hi' hi1' (by omega)
  rw [hgeti, hgeti1] at hle
  rw [hhead_last] at hnot
  exact hnot hle

/-- **Lemma `\ref{runOne}` (weakly flattened case)**: in a weakly flattened Fubini ranking with
runs of weak ascents, the only run that can contain a single element is the final run. -/
theorem eq_length_sub_one_of_length_eq_one_mem_weakAscentRuns {n : ℕ} {r : Fin n → Fin n}
    (hr : r ∈ weakFlatWeakRunsFR n) {i : ℕ}
    (hi : i < (weakAscentRuns (toWord r)).length)
    (hlen : (weakAscentRuns (toWord r))[i].length = 1) :
    i + 1 = (weakAscentRuns (toWord r)).length :=
  weakAscentRuns_eq_last_of_length_eq_one (mem_weakFlatWeakRunsFR.mp hr).2 hi hlen

/-- **Lemma `\ref{runOne}` (flattened case)**: in a flattened Fubini ranking with runs of weak
ascents, the only run that can contain a single element is the final run. -/
theorem eq_length_sub_one_of_length_eq_one_mem_flatWeakRunsFR {n : ℕ} {r : Fin n → Fin n}
    (hr : r ∈ flatWeakRunsFR n) {i : ℕ}
    (hi : i < (weakAscentRuns (toWord r)).length)
    (hlen : (weakAscentRuns (toWord r))[i].length = 1) :
    i + 1 = (weakAscentRuns (toWord r)).length :=
  weakAscentRuns_eq_last_of_length_eq_one
    (mem_flatWeakRunsFR.mp hr).2.isWeaklyFlattenedWeakAscent hi hlen

/-- Every non-final run of weak ascents in a weakly flattened Fubini ranking has length at least
`2`. -/
theorem two_le_length_of_lt_last {n : ℕ} {r : Fin n → Fin n}
    (hr : r ∈ weakFlatWeakRunsFR n) {i : ℕ}
    (hi : i + 1 < (weakAscentRuns (toWord r)).length) :
    2 ≤ (weakAscentRuns (toWord r))[i].length := by
  have hilt : i < (weakAscentRuns (toWord r)).length := by omega
  have hne : (weakAscentRuns (toWord r))[i] ≠ [] := by
    have hm : (weakAscentRuns (toWord r))[i] ∈ splitByRel (· ≤ ·) (toWord r) := by
      rw [← weakAscentRuns_def]
      exact List.getElem_mem hilt
    exact ne_nil_of_mem_splitByRel (· ≤ ·) hm
  have hpos : 1 ≤ (weakAscentRuns (toWord r))[i].length :=
    Nat.succ_le_of_lt (List.length_pos_iff.mpr hne)
  by_contra hlt
  have hlen1 : (weakAscentRuns (toWord r))[i].length = 1 := by omega
  have heq := eq_length_sub_one_of_length_eq_one_mem_weakAscentRuns hr hilt hlen1
  omega

private theorem sum_length_weakAscentRuns {n : ℕ} (r : Fin n → Fin n) :
    ∑ i : Fin (weakAscentRuns (toWord r)).length, (weakAscentRuns (toWord r))[i.1].length = n := by
  have hof : (weakAscentRuns (toWord r)).map List.length =
      List.ofFn fun i : Fin (weakAscentRuns (toWord r)).length ↦
        (weakAscentRuns (toWord r))[i.1].length := by
    apply List.ext_getElem <;> simp
  calc
    ∑ i : Fin (weakAscentRuns (toWord r)).length, (weakAscentRuns (toWord r))[i.1].length
      = (List.ofFn fun i : Fin (weakAscentRuns (toWord r)).length ↦
          (weakAscentRuns (toWord r))[i.1].length).sum := (List.sum_ofFn).symm
    _ = ((weakAscentRuns (toWord r)).map List.length).sum := by rw [hof]
    _ = (weakAscentRuns (toWord r)).flatten.length := List.length_flatten.symm
    _ = (toWord r).length := by rw [weakAscentRuns_def, flatten_splitByRel]
    _ = n := length_toWord r

/-- In any weakly flattened Fubini ranking of length `n` with runs of weak ascents,
`2 * weakAscentRunCount (toWord r) - 1 ≤ n`. -/
theorem two_mul_weakAscentRunCount_sub_one_le_length {n : ℕ} {r : Fin n → Fin n}
    (hr : r ∈ weakFlatWeakRunsFR n) :
    2 * weakAscentRunCount (toWord r) - 1 ≤ n := by
  rw [weakAscentRunCount_def]
  cases hk : (weakAscentRuns (toWord r)).length with
  | zero => simp
  | succ m =>
    have hsum : (∑ i : Fin (m + 1),
        ((weakAscentRuns (toWord r))[i.1]'(by rw [hk]; exact i.isLt)).length) = n := by
      have h0 := sum_length_weakAscentRuns r
      have hcast : ∀ (k : ℕ) (hk' : (weakAscentRuns (toWord r)).length = k),
          (∑ i : Fin k, ((weakAscentRuns (toWord r))[i.1]'(by rw [hk']; exact i.isLt)).length) =
            ∑ i : Fin (weakAscentRuns (toWord r)).length,
              (weakAscentRuns (toWord r))[i.1].length := by
        rintro _ rfl; rfl
      rw [hcast (m + 1) hk, h0]
    rw [Fin.sum_univ_castSucc] at hsum
    have hfront : 2 * m ≤ ∑ i : Fin m,
        ((weakAscentRuns (toWord r))[i.1]'(by rw [hk]; omega)).length := by
      calc
        2 * m = ∑ _i : Fin m, 2 := by simp [mul_comm]
        _ ≤ ∑ i : Fin m, ((weakAscentRuns (toWord r))[i.1]'(by rw [hk]; omega)).length := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact two_le_length_of_lt_last hr (by rw [hk]; exact Nat.add_lt_add_right i.isLt 1)
    have hlast_ne : (weakAscentRuns (toWord r))[m]'(by rw [hk]; omega) ≠ [] := by
      have hm : (weakAscentRuns (toWord r))[m]'(by rw [hk]; omega) ∈
          splitByRel (· ≤ ·) (toWord r) := by
        rw [← weakAscentRuns_def]
        exact List.getElem_mem (by rw [hk]; omega)
      exact ne_nil_of_mem_splitByRel (· ≤ ·) hm
    have hlast_pos : 1 ≤ ((weakAscentRuns (toWord r))[m]'(by rw [hk]; omega)).length :=
      Nat.succ_le_of_lt (List.length_pos_iff.mpr hlast_ne)
    simp only [Fin.val_castSucc, Fin.val_last] at hsum
    omega

/-- Equivalently, `weakAscentRunCount (toWord r) ≤ (n + 1) / 2` for every
`r ∈ weakFlatWeakRunsFR n`. -/
theorem weakAscentRunCount_le_ceil_half {n : ℕ} {r : Fin n → Fin n}
    (hr : r ∈ weakFlatWeakRunsFR n) :
    weakAscentRunCount (toWord r) ≤ (n + 1) / 2 := by
  have h := two_mul_weakAscentRunCount_sub_one_le_length hr
  omega

private theorem isFubiniWord_range'_one (n : ℕ) : IsFubiniWord (List.range' 1 n) := by
  rw [isFubiniWord_def]
  intro x hx
  rw [List.mem_range'_1] at hx
  obtain ⟨hx1, hxn⟩ := hx
  refine ⟨hx1, by rw [List.length_range']; omega, ?_⟩
  have hsplit : List.range' 1 n = List.range' 1 (x - 1) ++ List.range' x (n + 1 - x) := by
    have hx' : x = 1 + (x - 1) := by omega
    have hlen : n = (x - 1) + (n + 1 - x) := by omega
    conv_lhs => rw [hlen, ← List.range'_append_1, ← hx']
  have hfilt1 : (List.range' 1 (x - 1)).filter (· < x) = List.range' 1 (x - 1) := by
    rw [List.filter_eq_self]
    intro y hy
    rw [List.mem_range'_1] at hy
    simp only [decide_eq_true_eq]
    omega
  have hfilt2 : (List.range' x (n + 1 - x)).filter (· < x) = [] := by
    rw [List.filter_eq_nil_iff]
    intro y hy
    rw [List.mem_range'_1] at hy
    simp only [decide_eq_true_eq, not_lt]
    omega
  rw [hsplit, List.filter_append, hfilt1, hfilt2, List.append_nil, List.length_range']

private theorem isChain_le_range' (s m : ℕ) : (List.range' s m).IsChain (· ≤ ·) :=
  (List.pairwise_le_range' (s := s) (n := m)).isChain

/-- **Corollary `\ref{tooManyRuns}` (compiled existence statement, flattened case)**: for `n ≥ 1`,
there exists a flattened Fubini ranking of length `n` with runs of weak ascents. -/
theorem exists_flatWeakRunsFR {n : ℕ} (hn : 1 ≤ n) : (flatWeakRunsFR n).Nonempty := by
  have hpos : 0 < (flatWeakRunsFRk n 1).card := by
    rw [card_flatWeakRunsFRk_one hn]
    exact pow_pos (by decide) _
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
  exact ⟨r, mem_flatWeakRunsFR.mpr ⟨(mem_flatWeakRunsFRk.mp hr).1, (mem_flatWeakRunsFRk.mp hr).2.1⟩⟩

/-- **Corollary `\ref{tooManyRuns}` (compiled existence statement, weakly flattened case)**: for
`n ≥ 1`, there exists a weakly flattened Fubini ranking of length `n` with runs of weak ascents. -/
theorem exists_weakFlatWeakRunsFR {n : ℕ} (hn : 1 ≤ n) : (weakFlatWeakRunsFR n).Nonempty := by
  have hpos : 0 < (weakFlatWeakRunsFRk n 1).card := by
    rw [card_weakFlatWeakRunsFRk_one hn]
    exact pow_pos (by decide) _
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
  exact ⟨r, mem_weakFlatWeakRunsFR.mpr
    ⟨(mem_weakFlatWeakRunsFRk.mp hr).1, (mem_weakFlatWeakRunsFRk.mp hr).2.1⟩⟩

private theorem exists_singleton_run_ne_two_aux {n : ℕ} (hn : 1 ≤ n) (hne2 : n ≠ 2) :
    ∃ r ∈ flatWeakRunsFR n, ∃ u ∈ weakAscentRuns (toWord r), u.length = 1 := by
  rcases Nat.lt_or_ge n 3 with hlt | hge3
  · have hn1 : n = 1 := by omega
    subst hn1
    let r : Fin 1 → Fin 1 := fun _ ↦ 0
    have hw : toWord r = [1] := by
      apply List.ext_getElem <;> simp [r]
    have hfub : IsFubiniRanking r := by
      rw [isFubiniRanking_iff_isFubiniWord_toWord, hw]
      exact isFubiniWord_range'_one 1
    have hruns : weakAscentRuns (toWord r) = [[1]] := by
      rw [hw, weakAscentRuns_def, splitByRel_singleton]
    have hflat : IsFlattenedWeakAscent (toWord r) :=
      isFlattenedWeakAscent_of_weakAscentRunCount_le_one
        (by rw [weakAscentRunCount_def, hruns]; simp)
    exact ⟨r, mem_flatWeakRunsFR.mpr ⟨hfub, hflat⟩, [1], by rw [hruns]; simp, rfl⟩
  · let front := 1 :: List.range' 3 (n - 2)
    let w := front ++ [2]
    have hperm : w.Perm (List.range' 1 n) := by
      have hstd : List.range' 1 n = 1 :: 2 :: List.range' 3 (n - 2) := by
        have h1 : n = (n - 1) + 1 := by omega
        have h2 : n - 1 = (n - 2) + 1 := by omega
        conv_lhs => rw [h1, List.range'_succ]
        rw [h2, List.range'_succ]
      rw [hstd]
      change (1 :: List.range' 3 (n - 2) ++ [2]).Perm (1 :: 2 :: List.range' 3 (n - 2))
      exact List.Perm.cons 1 (List.perm_append_singleton 2 (List.range' 3 (n - 2)))
    have hw_fub : IsFubiniWord w := (isFubiniWord_range'_one n).perm hperm.symm
    have hw_len : w.length = n := by simp [w, front]; omega
    let r := rankingOfFubiniWord w hw_fub hw_len
    have hto : toWord r = w := toWord_rankingOfFubiniWord w hw_fub hw_len
    have hfront_chain : front.IsChain (· ≤ ·) := by
      dsimp only [front]
      have hm : n - 2 = (n - 3) + 1 := by omega
      have hch := isChain_le_range' 3 (n - 2)
      rw [hm, List.range'_succ] at hch ⊢
      exact List.isChain_cons_cons.mpr ⟨by omega, hch⟩
    have hfront_last : front.getLast (List.cons_ne_nil 1 _) = n := by
      dsimp only [front]
      have hm : n - 2 = (n - 3) + 1 := by omega
      rw [List.getLast_cons (by rw [hm, List.range'_succ]; simp)]
      rw [List.getLast_eq_getElem]
      simp only [List.length_range', List.getElem_range']
      omega
    have hruns : weakAscentRuns w = [front, [2]] := by
      symm
      rw [weakAscentRuns_def, eq_splitByRel_iff]
      refine ⟨by simp [w], ?_, ?_⟩
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ⟨List.cons_ne_nil 1 _, hfront_chain⟩
        · exact ⟨List.cons_ne_nil 2 _, by simp⟩
      · rw [List.isChain_cons_cons]
        refine ⟨⟨List.cons_ne_nil 1 _, List.cons_ne_nil 2 _, ?_⟩, by simp⟩
        rw [hfront_last]
        simp only [List.head_cons, not_le]
        omega
    have hflat : IsFlattenedWeakAscent w := by
      rw [isFlattenedWeakAscent_iff, weakAscentLeadingTerms_def, leadingTermsByRel_def,
        ← weakAscentRuns_def, hruns]
      simp [front]
    refine ⟨r, mem_flatWeakRunsFR.mpr ⟨isFubiniRanking_rankingOfFubiniWord w hw_fub hw_len,
      by rw [hto]; exact hflat⟩, [2], ?_, rfl⟩
    rw [hto, hruns]
    simp

/-- **Corollary `\ref{tooManyRuns}` (singleton-run characterization, `article.tex:523-530`,
flattened case)**: for `n ≥ 1`, there exists a flattened Fubini ranking of length `n` with runs
of weak ascents containing a run of length `1` if and only if `n ≠ 2`. -/
theorem exists_singleton_run_flatWeakRunsFR_iff_ne_two {n : ℕ} (hn : 1 ≤ n) :
    (∃ r ∈ flatWeakRunsFR n, ∃ u ∈ weakAscentRuns (toWord r), u.length = 1) ↔ n ≠ 2 := by
  constructor
  · rintro ⟨r, hr, u, hu, hlen⟩ rfl
    have hwfr : r ∈ weakFlatWeakRunsFR 2 :=
      mem_weakFlatWeakRunsFR.mpr ⟨(mem_flatWeakRunsFR.mp hr).1,
        (mem_flatWeakRunsFR.mp hr).2.isWeaklyFlattenedWeakAscent⟩
    have hbd := two_mul_weakAscentRunCount_sub_one_le_length hwfr
    rw [weakAscentRunCount_def] at hbd
    have hpos : 1 ≤ (weakAscentRuns (toWord r)).length := by
      have hne : weakAscentRuns (toWord r) ≠ [] := by
        intro h
        rw [h] at hu
        simp at hu
      exact Nat.succ_le_of_lt (List.length_pos_iff.mpr hne)
    have hcnt1 : (weakAscentRuns (toWord r)).length = 1 := by omega
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hcnt1
    rw [ha, List.mem_singleton] at hu
    subst hu
    have hlen2 : (weakAscentRuns (toWord r)).flatten.length = 2 := by
      rw [weakAscentRuns_def, flatten_splitByRel, length_toWord]
    rw [ha] at hlen2
    simp at hlen2
    omega
  · exact exists_singleton_run_ne_two_aux hn

/-- **Corollary `\ref{tooManyRuns}` (singleton-run characterization, `article.tex:523-530`,
weakly flattened case)**: for `n ≥ 1`, there exists a weakly flattened Fubini ranking of
length `n` with runs of weak ascents containing a run of length `1` if and only if `n ≠ 2`. -/
theorem exists_singleton_run_iff_ne_two {n : ℕ} (hn : 1 ≤ n) :
    (∃ r ∈ weakFlatWeakRunsFR n, ∃ u ∈ weakAscentRuns (toWord r), u.length = 1) ↔ n ≠ 2 := by
  constructor
  · rintro ⟨r, hr, u, hu, hlen⟩ rfl
    have hbd := two_mul_weakAscentRunCount_sub_one_le_length hr
    rw [weakAscentRunCount_def] at hbd
    have hpos : 1 ≤ (weakAscentRuns (toWord r)).length := by
      have hne : weakAscentRuns (toWord r) ≠ [] := by
        intro h
        rw [h] at hu
        simp at hu
      exact Nat.succ_le_of_lt (List.length_pos_iff.mpr hne)
    have hcnt1 : (weakAscentRuns (toWord r)).length = 1 := by omega
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hcnt1
    rw [ha, List.mem_singleton] at hu
    subst hu
    have hlen2 : (weakAscentRuns (toWord r)).flatten.length = 2 := by
      rw [weakAscentRuns_def, flatten_splitByRel, length_toWord]
    rw [ha] at hlen2
    simp at hlen2
    omega
  · intro hne2
    obtain ⟨r, hr, u, hu, hlen⟩ := exists_singleton_run_ne_two_aux hn hne2
    exact ⟨r, mem_weakFlatWeakRunsFR.mpr ⟨(mem_flatWeakRunsFR.mp hr).1,
      (mem_flatWeakRunsFR.mp hr).2.isWeaklyFlattenedWeakAscent⟩, u, hu, hlen⟩

private theorem perm_flatten_map_pair {α : Type*} (f g : α → α) (L : List α) :
    (L.map fun x ↦ [f x, g x]).flatten.Perm (L.map f ++ L.map g) := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.flatten_cons, List.cons_append]
    exact List.Perm.cons (f a) ((List.Perm.cons (g a) ih).trans List.perm_middle.symm)

private theorem map_sub_range'_one (j m : ℕ) (hm : m ≤ j) :
    (List.range' 1 m).map (fun i ↦ j + 1 - i) = (List.range' (j + 1 - m) m).reverse := by
  induction m with
  | zero => simp
  | succ m' ih =>
    have hm' : m' ≤ j := by omega
    have h1 : List.range' 1 (m' + 1) = List.range' 1 m' ++ [m' + 1] := by
      rw [List.range'_1_concat, Nat.add_comm 1 m']
    have h2 : List.range' (j + 1 - (m' + 1)) (m' + 1) =
        (j + 1 - (m' + 1)) :: List.range' (j + 1 - m') m' := by
      rw [List.range'_succ]
      congr 2
      omega
    rw [h1, List.map_append, List.map_singleton, ih hm', h2, List.reverse_cons]

/-- Explicit construction for **Theorem `\ref{thm:wfFub}`** (positive direction): for `1 ≤ j` and
`1 ≤ k ≤ (j + 1) / 2`, there exists a flattened (hence also weakly flattened) Fubini ranking of
length `j` with `k` runs of weak ascents. -/
theorem pos_card_flatWeakRunsFRk {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hk2 : k ≤ (j + 1) / 2) :
    0 < (flatWeakRunsFRk j k).card := by
  have hk_bound : 2 * k ≤ j + 1 := by omega
  have hkj : k ≤ j := by linarith
  let pairs := (List.range' 1 (k - 1)).map fun i ↦ [i, j + 1 - i]
  let lastRun := List.range' k (j + 2 - 2 * k)
  let runs := pairs ++ [lastRun]
  let w := runs.flatten
  have hperm_pairs :
      pairs.flatten.Perm (List.range' 1 (k - 1) ++ List.range' (j - k + 2) (k - 1)) := by
    have hp := perm_flatten_map_pair (fun i ↦ i) (fun i ↦ j + 1 - i) (List.range' 1 (k - 1))
    have hmap1 : (List.range' 1 (k - 1)).map (fun i ↦ i) = List.range' 1 (k - 1) := List.map_id _
    have hmap2 : (List.range' 1 (k - 1)).map (fun i ↦ j + 1 - i) =
        (List.range' (j - k + 2) (k - 1)).reverse := by
      rw [map_sub_range'_one j (k - 1) (by omega), show j + 1 - (k - 1) = j - k + 2 by omega]
    rw [hmap1, hmap2] at hp
    exact hp.trans (List.Perm.append_left _ (List.reverse_perm _))
  have hperm : w.Perm (List.range' 1 j) := by
    have h1 : w.Perm
        ((List.range' 1 (k - 1) ++ List.range' (j - k + 2) (k - 1)) ++ lastRun) := by
      simpa [w, runs] using hperm_pairs.append_right lastRun
    have h2 : (List.range' 1 (k - 1) ++ List.range' (j - k + 2) (k - 1)) ++ lastRun
        |>.Perm ((List.range' 1 (k - 1) ++ lastRun) ++ List.range' (j - k + 2) (k - 1)) := by
      simp only [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    have hcat1 : List.range' 1 (k - 1) ++ lastRun = List.range' 1 (j - k + 1) := by
      have htmp : List.range' 1 (k - 1) ++ List.range' (1 + (k - 1)) (j + 2 - 2 * k) =
          List.range' 1 ((k - 1) + (j + 2 - 2 * k)) := List.range'_append_1
      rw [show 1 + (k - 1) = k by omega,
        show (k - 1) + (j + 2 - 2 * k) = j - k + 1 by omega] at htmp
      exact htmp
    have hcat2 : List.range' 1 (j - k + 1) ++ List.range' (j - k + 2) (k - 1) =
        List.range' 1 j := by
      have htmp : List.range' 1 (j - k + 1) ++ List.range' (1 + (j - k + 1)) (k - 1) =
          List.range' 1 ((j - k + 1) + (k - 1)) := List.range'_append_1
      rw [show 1 + (j - k + 1) = j - k + 2 by omega,
        show (j - k + 1) + (k - 1) = j by omega] at htmp
      exact htmp
    rw [hcat1, hcat2] at h2
    exact h1.trans h2
  have hw_fub : IsFubiniWord w := (isFubiniWord_range'_one j).perm hperm.symm
  have hw_len : w.length = j := by
    rw [hperm.length_eq, List.length_range']
  let r := rankingOfFubiniWord w hw_fub hw_len
  have hto : toWord r = w := toWord_rankingOfFubiniWord w hw_fub hw_len
  have hruns : weakAscentRuns w = runs := by
    symm
    rw [weakAscentRuns_def, eq_splitByRel_iff]
    refine ⟨rfl, ?_, ?_⟩
    · intro u hu
      rw [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · rw [List.mem_map] at hu
        obtain ⟨i, hi, rfl⟩ := hu
        rw [List.mem_range'_1] at hi
        refine ⟨List.cons_ne_nil i _, List.isChain_cons_cons.mpr ⟨by omega, by simp⟩⟩
      · have hne : j + 2 - 2 * k ≠ 0 := by omega
        refine ⟨by simp [lastRun, hne], isChain_le_range' k (j + 2 - 2 * k)⟩
    · rw [List.isChain_iff_getElem]
      intro i hi
      have hlen_runs : runs.length = k := by
        simp [runs, pairs]
        omega
      have hi1 : i < k - 1 := by omega
      have hget_i : runs[i] = [i + 1, j - i] := by
        have hlt_p : i < pairs.length := by simp [pairs]; omega
        rw [List.getElem_append_left hlt_p]
        simp [pairs]
        omega
      have hne_i : runs[i] ≠ [] := by rw [hget_i]; simp
      by_cases hi2 : i + 1 < k - 1
      · have hget_next : runs[i + 1] = [i + 2, j - (i + 1)] := by
          have hlt_p : i + 1 < pairs.length := by simp [pairs]; omega
          rw [List.getElem_append_left hlt_p]
          simp [pairs]
          omega
        have hne_next : runs[i + 1] ≠ [] := by rw [hget_next]; simp
        refine ⟨hne_i, hne_next, ?_⟩
        simp only [hget_i, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
          hget_next, List.head_cons, not_le]
        omega
      · have hi_eq : i + 1 = k - 1 := by omega
        have hget_next : runs[i + 1] = lastRun := by
          have hge_p : pairs.length ≤ i + 1 := by simp [pairs]; omega
          rw [List.getElem_append_right hge_p]
          have hidx : i + 1 - pairs.length = 0 := by simp [pairs]; omega
          simp [hidx]
        have hne_last : lastRun ≠ [] := by simp [lastRun]; omega
        have hne_next : runs[i + 1] ≠ [] := by rw [hget_next]; exact hne_last
        have hlast_head? : lastRun.head? = some k := by
          have hm : j + 2 - 2 * k = (j + 1 - 2 * k) + 1 := by omega
          dsimp only [lastRun]
          rw [hm, List.range'_succ]
          rfl
        have hhead_last : lastRun.head hne_last = k := by
          obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp hlast_head?
          simp [htl]
        refine ⟨hne_i, hne_next, ?_⟩
        simp only [hget_i, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
          hget_next, hhead_last, not_le]
        omega
  have hlts : weakAscentLeadingTerms w = List.range' 1 k := by
    rw [weakAscentLeadingTerms_def, leadingTermsByRel_def, ← weakAscentRuns_def, hruns]
    have hm : j + 2 - 2 * k = (j + 1 - 2 * k) + 1 := by omega
    have hlast_head : lastRun.head? = some k := by
      dsimp only [lastRun]
      rw [hm, List.range'_succ]
      rfl
    rw [List.filterMap_append, List.filterMap_map]
    simp only [Function.comp_def, List.head?_cons, List.filterMap_some, List.filterMap_cons,
      hlast_head, List.filterMap_nil]
    have htmp : List.range' 1 (k - 1) ++ [1 + (k - 1)] = List.range' 1 ((k - 1) + 1) :=
      List.range'_1_concat.symm
    rw [show 1 + (k - 1) = k by omega, show (k - 1) + 1 = k by omega] at htmp
    simpa [pairs] using htmp
  have hflat : IsFlattenedWeakAscent w := by
    rw [isFlattenedWeakAscent_iff, hlts]
    exact List.pairwise_lt_range'
  have hcnt : weakAscentRunCount w = k := by
    rw [weakAscentRunCount_def, hruns]
    simp [runs, pairs]
    omega
  rw [Finset.card_pos]
  exact ⟨r, mem_flatWeakRunsFRk.mpr ⟨isFubiniRanking_rankingOfFubiniWord w hw_fub hw_len,
    by rw [hto]; exact hflat, by rw [hto]; exact hcnt⟩⟩

/-- Positive cardinality for `weakFlatWeakRunsFRk j k` when `1 ≤ j` and `1 ≤ k ≤ (j + 1) / 2`. -/
theorem pos_card_weakFlatWeakRunsFRk {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k)
    (hk2 : k ≤ (j + 1) / 2) : 0 < (weakFlatWeakRunsFRk j k).card := by
  refine lt_of_lt_of_le (pos_card_flatWeakRunsFRk hj hk1 hk2) (Finset.card_le_card ?_)
  intro r hr
  rw [mem_flatWeakRunsFRk] at hr
  exact mem_weakFlatWeakRunsFRk.mpr ⟨hr.1, hr.2.1.isWeaklyFlattenedWeakAscent, hr.2.2⟩

/-- **Theorem `\ref{thm:wfFub}` (weakly flattened case)**: for `j ≥ 1` and `k ≥ 1`,
`|\wflatwruns_k(\FR_j)| = 0` if and only if `(j + 1) / 2 < k`. -/
theorem card_weakFlatWeakRunsFRk_eq_zero_iff {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (weakFlatWeakRunsFRk j k).card = 0 ↔ (j + 1) / 2 < k := by
  constructor
  · intro h0
    by_contra hle
    have hk2 : k ≤ (j + 1) / 2 := by omega
    have hpos := pos_card_weakFlatWeakRunsFRk hj hk hk2
    omega
  · intro hlt
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro r hr
    rw [mem_weakFlatWeakRunsFRk] at hr
    have hbd := weakAscentRunCount_le_ceil_half (mem_weakFlatWeakRunsFR.mpr ⟨hr.1, hr.2.1⟩)
    omega

/-- **Theorem `\ref{thm:wfFub}` (flattened case)**: for `j ≥ 1` and `k ≥ 1`,
`|\flatwruns_k(\FR_j)| = 0` if and only if `(j + 1) / 2 < k`. -/
theorem card_flatWeakRunsFRk_eq_zero_iff {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (flatWeakRunsFRk j k).card = 0 ↔ (j + 1) / 2 < k := by
  constructor
  · intro h0
    by_contra hle
    have hk2 : k ≤ (j + 1) / 2 := by omega
    have hpos := pos_card_flatWeakRunsFRk hj hk hk2
    omega
  · intro hlt
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro r hr
    rw [mem_flatWeakRunsFRk] at hr
    have hbd := weakAscentRunCount_le_ceil_half
      (mem_weakFlatWeakRunsFR.mpr ⟨hr.1, hr.2.1.isWeaklyFlattenedWeakAscent⟩)
    omega

end WeakFlatRunBounds

end Papers.arxiv_2504_06466
