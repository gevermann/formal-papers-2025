module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe A. Louza, Arnaud Lefebvre, "In-Place
   BWT and Lyndon Array Construction in Constant Space", arXiv:2512.20869,
   https://arxiv.org/abs/2512.20869. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20869.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.InsertIdx

/-!
# In-Place Burrows--Wheeler Transform Construction (Section 3)

Formalization of Section 3 (`sec:inplace-bwt`, `main.tex:276-373`) of Felipe A. Louza and Arnaud
Lefebvre, *"In-Place BWT and Lyndon Array Construction in Constant Space"* (`arXiv:2512.20869`),
proving the inductive correctness of Crochemore et al.'s right-to-left in-place BWT algorithm over
an arbitrary linearly ordered alphabet.

## Main definitions

* `Papers.arxiv_2512_20869.findEndMarker`: Step 1 — locates the unique end marker `⊥` in
  `A[s + 1, n - 1]` (`main.tex:298-299`).
* `Papers.arxiv_2512_20869.localRank`: Step 2 — computes the local rank `r` of `T_s` among
  `T_s, …, T_{n-1}` from `BWT(T_{s+1})` (`main.tex:302-305`).
* `Papers.arxiv_2512_20869.shiftLeftLoop`, `shiftLeftInsertBot`: Step 4 — shifts `A[s + 1, rGlob]`
  one position left and writes `⊥` at `rGlob` (`main.tex:310-312`, `main.tex:577-581`).
* `Papers.arxiv_2512_20869.bwtStep`, `inPlaceBwtLoop`, `inPlaceBwt`: one iteration and the full
  right-to-left in-place BWT algorithm.

## Main results

* `Papers.arxiv_2512_20869.suffixArray_cons_eq_insertIdx`: prepending a symbol `c` inserts `0`
  into `(suffixArray W).map (· + 1)` at position `ISA(c :: W)[0]`.
* `Papers.arxiv_2512_20869.getElem_inverseSuffixArray_cons_succ`: rank-shift law for
  `ISA(c :: W)[k + 1]` in terms of `ISA(W)[k]` and `r = ISA(c :: W)[0]`.
* `Papers.arxiv_2512_20869.getElem_bwt_eq_bot_iff`: the unique position of `⊥` in `BWT(W)` is
  `ISA(W)[0]` (`main.tex:292-293`).
* `Papers.arxiv_2512_20869.rank_zero_cons_eq_bwt_count`,
  `rank_zero_cons_eq_bwt_split_count`: correctness of both Step 2 rank formulas (`main.tex:304-305`
  and Appendix A `main.tex:566-571`).
* `Papers.arxiv_2512_20869.bwt_cons_eq_insertIdx_set`: correctness of Steps 3--4.
* `Papers.arxiv_2512_20869.inPlaceBwt_eq_bwt`, `inPlaceBwt_eq_bwtLast`: end-to-end correctness of
  the in-place BWT algorithm for all `T ∈ Σ$`.
* `Papers.arxiv_2512_20869.counterexample_step4_unshifted_banana`: compiling witness showing that
  using unshifted local rank `r` instead of global index `s + r` in Step 4 (`main.tex:311`) fails
  at `s = 1` on `T = BANANA$`.
-/

public section

namespace Papers.arxiv_2512_20869

/-! ## Combinatorial insertion laws for `c :: W` -/

section ConsInsertion

variable {α : Type*} [LinearOrder α]

private theorem rank_zero_cons_eq_countP_suffixArray (c : α) (W : List α) :
    (inverseSuffixArray (c :: W))[0]'(by simp) =
      (suffixArray W).countP (fun k ↦ decide (W.drop k < c :: W)) := by
  have hsa : IsSuffixArray W (suffixArray W) :=
    Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray W
  rw [getElem_inverseSuffixArray_eq_countP (c :: W) (by simp), List.length_cons,
    List.range_succ_eq_map, List.countP_cons, List.countP_map, ← hsa.perm.countP_eq]
  simp only [List.drop_zero, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rfl

private theorem drop_lt_cons_of_lt_rank (c : α) (W : List α) {q : ℕ}
    (hq : q < (inverseSuffixArray (c :: W))[0]'(by simp)) :
    W.drop ((suffixArray W)[q]'(by
      have hcnt : (inverseSuffixArray (c :: W))[0]'(by simp) ≤ (suffixArray W).length := by
        rw [rank_zero_cons_eq_countP_suffixArray]
        exact List.countP_le_length
      omega)) < c :: W := by
  have hsa : IsSuffixArray W (suffixArray W) :=
    Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray W
  have hcnt : (inverseSuffixArray (c :: W))[0]'(by simp) ≤ (suffixArray W).length := by
    rw [rank_zero_cons_eq_countP_suffixArray]
    exact List.countP_le_length
  have hq_sa : q < (suffixArray W).length := by omega
  by_contra hge
  have hle : c :: W ≤ W.drop (suffixArray W)[q] := not_lt.mp hge
  have hsplit : suffixArray W = (suffixArray W).take q ++ (suffixArray W).drop q :=
    (List.take_append_drop q (suffixArray W)).symm
  have hr : (inverseSuffixArray (c :: W))[0]'(by simp) =
      (suffixArray W).countP (fun k ↦ decide (W.drop k < c :: W)) :=
    rank_zero_cons_eq_countP_suffixArray c W
  rw [hsplit, List.countP_append] at hr
  have hdrop0 : ((suffixArray W).drop q).countP (fun k ↦ decide (W.drop k < c :: W)) = 0 := by
    rw [List.countP_eq_zero]
    intro k hk
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hk
    simp only [List.length_drop] at ht
    simp only [List.getElem_drop, decide_eq_true_eq, not_lt]
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simpa using hle
    · exact le_trans hle (le_of_lt (hsa.drop_lt_drop (by omega) (by omega)))
  have htake_le : ((suffixArray W).take q).countP (fun k ↦ decide (W.drop k < c :: W)) ≤ q :=
    le_trans List.countP_le_length (List.length_take_le q _)
  omega

private theorem cons_lt_drop_of_rank_le (c : α) (W : List α) {q : ℕ}
    (hrq : (inverseSuffixArray (c :: W))[0]'(by simp) ≤ q) (hq : q < (suffixArray W).length) :
    c :: W < W.drop (suffixArray W)[q] := by
  have hsa : IsSuffixArray W (suffixArray W) :=
    Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray W
  have hne : c :: W ≠ W.drop (suffixArray W)[q] := fun heq ↦ by
    have := congrArg List.length heq
    simp only [List.length_cons, List.length_drop] at this
    omega
  by_contra hge
  have hlt : W.drop (suffixArray W)[q] < c :: W := lt_of_le_of_ne (not_lt.mp hge) hne.symm
  have hsplit : suffixArray W = (suffixArray W).take (q + 1) ++ (suffixArray W).drop (q + 1) :=
    (List.take_append_drop (q + 1) (suffixArray W)).symm
  have hr : (inverseSuffixArray (c :: W))[0]'(by simp) =
      (suffixArray W).countP (fun k ↦ decide (W.drop k < c :: W)) :=
    rank_zero_cons_eq_countP_suffixArray c W
  rw [hsplit, List.countP_append] at hr
  have htake : ((suffixArray W).take (q + 1)).countP (fun k ↦ decide (W.drop k < c :: W)) =
      q + 1 := by
    rw [List.countP_eq_length.mpr ?_, List.length_take_of_le (by omega)]
    intro k hk
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hk
    simp only [List.length_take] at ht
    simp only [List.getElem_take, decide_eq_true_eq]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : t < q + 1)) with htq | rfl
    · exact lt_trans (hsa.drop_lt_drop htq hq) hlt
    · exact hlt
  omega

private theorem insertIdx_eq_take_drop {β : Type*} (L : List β) (r : ℕ) (a : β)
    (hr : r ≤ L.length) : L.insertIdx r a = L.take r ++ a :: L.drop r := by
  induction L generalizing r with
  | nil =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp
  | cons x tl ih =>
    cases r with
    | zero => simp
    | succ r =>
      simp only [List.insertIdx_succ_cons, List.take_succ_cons, List.drop_succ_cons,
        List.cons_append]
      exact congrArg (x :: ·) (ih r (by simpa using hr))

/-- Prepending `c` to `W` inserts `0` into `(suffixArray W).map (· + 1)` at position
`ISA(c :: W)[0]`. -/
theorem suffixArray_cons_eq_insertIdx (c : α) (W : List α) :
    suffixArray (c :: W) =
      ((suffixArray W).map (· + 1)).insertIdx ((inverseSuffixArray (c :: W))[0]'(by simp)) 0 := by
  symm
  rw [← Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_iff_eq_suffixArray]
  have hsa : IsSuffixArray W (suffixArray W) :=
    Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray W
  set r := (inverseSuffixArray (c :: W))[0]'(by simp)
  have hr_le : r ≤ ((suffixArray W).map (· + 1)).length := by
    rw [List.length_map, hsa.length_eq]
    have hlt := getElem_inverseSuffixArray_lt (c :: W) (i := 0) (by simp)
    simp only [List.length_cons] at hlt
    omega
  set M := (suffixArray W).map (· + 1)
  have hsplit : M.insertIdx r 0 = M.take r ++ 0 :: M.drop r :=
    insertIdx_eq_take_drop M r 0 hr_le
  refine ⟨?_, ?_⟩
  · refine (List.perm_insertIdx 0 M hr_le).trans ?_
    rw [List.length_cons, List.range_succ_eq_map]
    exact List.Perm.cons 0 (hsa.perm.map (· + 1))
  · rw [hsplit]
    have hM_pair : M.Pairwise (fun i j ↦ (c :: W).drop i < (c :: W).drop j) := by
      refine List.Pairwise.map (· + 1) ?_ hsa.sorted
      intro a b hab
      simpa only [List.drop_succ_cons] using hab
    have htake_pair : (M.take r).Pairwise (fun i j ↦ (c :: W).drop i < (c :: W).drop j) :=
      hM_pair.sublist (List.take_sublist r M)
    have hdrop_pair : (M.drop r).Pairwise (fun i j ↦ (c :: W).drop i < (c :: W).drop j) :=
      hM_pair.sublist (List.drop_sublist r M)
    rw [List.pairwise_append]
    refine ⟨htake_pair, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun j hj ↦ ?_, hdrop_pair⟩
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hj
      simp only [List.length_drop, M, List.length_map] at ht
      simp only [List.getElem_drop, M, List.getElem_map, List.drop_zero, List.drop_succ_cons]
      exact cons_lt_drop_of_rank_le c W (by omega) (by omega)
    · intro i hi j hj
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hi
      simp only [List.length_take, M, List.length_map] at hq
      have hqr : q < r := by omega
      simp only [List.getElem_take, M, List.getElem_map]
      rcases List.mem_cons.mp hj with rfl | hj_drop
      · simp only [List.drop_zero, List.drop_succ_cons]
        exact drop_lt_cons_of_lt_rank c W hqr
      · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hj_drop
        simp only [List.length_drop, M, List.length_map] at ht
        simp only [List.getElem_drop, M, List.getElem_map, List.drop_succ_cons]
        exact hsa.drop_lt_drop (by omega) (by omega)

/-- **Rank-shift law for prepending a symbol** (the combinatorial core of Lemma 1,
`main.tex:399-415`): for every suffix position `k < |W|`, the new rank `ISA(c :: W)[k + 1]` equals
`ISA(W)[k]` if `ISA(W)[k] < r`, and `ISA(W)[k] + 1` if `ISA(W)[k] ≥ r`, where `r = ISA(c :: W)[0]`.
-/
theorem getElem_inverseSuffixArray_cons_succ (c : α) (W : List α) {k : ℕ} (hk : k < W.length) :
    (inverseSuffixArray (c :: W))[k + 1]'(by simp; omega) =
      if (inverseSuffixArray W)[k]'(by simpa using hk) <
          (inverseSuffixArray (c :: W))[0]'(by simp) then
        (inverseSuffixArray W)[k]'(by simpa using hk)
      else
        (inverseSuffixArray W)[k]'(by simpa using hk) + 1 := by
  have hsaW : IsSuffixArray W (suffixArray W) :=
    Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray W
  have hsaCW : IsSuffixArray (c :: W) (suffixArray (c :: W)) :=
    Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray (c :: W)
  set r := (inverseSuffixArray (c :: W))[0]'(by simp)
  set q := (inverseSuffixArray W)[k]'(by simpa using hk)
  have hq_lt : q < (suffixArray W).length := by
    rw [hsaW.length_eq]
    exact getElem_inverseSuffixArray_lt W (by simpa using hk)
  have hsq : (suffixArray W)[q] = k := getElem_suffixArray_inverseSuffixArray W hk
  have hr_le : r ≤ (suffixArray W).length := by
    rw [hsaW.length_eq]
    have hlt := getElem_inverseSuffixArray_lt (c :: W) (i := 0) (by simp)
    simp only [List.length_cons] at hlt
    omega
  have hins : suffixArray (c :: W) = ((suffixArray W).map (· + 1)).insertIdx r 0 :=
    suffixArray_cons_eq_insertIdx c W
  split_ifs with hqr
  · have hq_cw : q < (suffixArray (c :: W)).length := by
      rw [hsaCW.length_eq, List.length_cons, ← hsaW.length_eq]; omega
    have hget : (suffixArray (c :: W))[q]'hq_cw = k + 1 := by
      simp only [hins, List.getElem_insertIdx_of_lt hqr, List.getElem_map, hsq]
    have hinv := getElem_inverseSuffixArray_suffixArray (c :: W) hq_cw
    simpa only [hget] using hinv
  · have hq1_cw : q + 1 < (suffixArray (c :: W)).length := by
      rw [hsaCW.length_eq, List.length_cons, ← hsaW.length_eq]; omega
    have hget : (suffixArray (c :: W))[q + 1]'hq1_cw = k + 1 := by
      have hgt : r < q + 1 := by omega
      simp only [hins, List.getElem_insertIdx_of_gt hgt, Nat.add_sub_cancel, List.getElem_map, hsq]
    have hinv := getElem_inverseSuffixArray_suffixArray (c :: W) hq1_cw
    simpa only [hget] using hinv

/-- **Step 1 invariant (`main.tex:292-293`)**: in `BWT(W)` for a word `W` with a unique end marker,
the sentinel `⊥` occurs at a unique position, namely the rank `ISA(W)[0]` of the full suffix `W`.
-/
theorem getElem_bwt_eq_bot_iff {W : List (WithBot α)} (hW : HasUniqueEndMarker W) {q : ℕ}
    (hq : q < (bwt W).length) :
    (bwt W)[q] = ⊥ ↔ q = (inverseSuffixArray W)[0]'(by simp [hW.length_pos]) := by
  have hsa : IsSuffixArray W (suffixArray W) :=
    Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray W
  have hq_sa : q < (suffixArray W).length := by simpa [hsa.length_eq] using hq
  rw [getElem_bwt W hq]
  constructor
  · intro hbot
    split_ifs at hbot with hpos
    · exfalso
      have hlt : (suffixArray W)[q] < W.length := hsa.getElem_lt hq_sa
      exact hW.ne_bot_of_lt ((suffixArray W)[q] - 1) (by omega) hbot
    · have hzero : (suffixArray W)[q] = 0 := by omega
      have hinv := getElem_inverseSuffixArray_suffixArray W hq_sa
      simpa only [hzero] using hinv.symm
  · rintro rfl
    have hzero : (suffixArray W)[(inverseSuffixArray W)[0]'(by simp [hW.length_pos])]'(by
        rw [hsa.length_eq]
        exact getElem_inverseSuffixArray_lt W (by simp [hW.length_pos])) = 0 :=
      getElem_suffixArray_inverseSuffixArray W hW.length_pos
    simp only [hzero, lt_irrefl, ↓reduceDIte]

private theorem idxOf_le_of_getElem {β : Type*} [BEq β] [LawfulBEq β] {L : List β} {a : β} {i : ℕ}
    (hi : i < L.length) (hget : L[i] = a) : L.idxOf a ≤ i := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hget
      subst hget
      simp
    | succ i =>
      simp only [List.getElem_cons_succ] at hget
      rw [List.idxOf_cons]
      split_ifs
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (ih (by simpa using hi) hget)

/-- Index of `⊥` in `BWT(W)` equals `ISA(W)[0]`. -/
theorem idxOf_bot_bwt {W : List (WithBot α)} (hW : HasUniqueEndMarker W) :
    (bwt W).idxOf ⊥ = (inverseSuffixArray W)[0]'(by simp [hW.length_pos]) := by
  have hp_lt : (inverseSuffixArray W)[0]'(by simp [hW.length_pos]) < (bwt W).length := by
    rw [length_bwt]
    exact getElem_inverseSuffixArray_lt W (by simp [hW.length_pos])
  have hbot : (bwt W)[(inverseSuffixArray W)[0]'(by simp [hW.length_pos])]'hp_lt = ⊥ :=
    (getElem_bwt_eq_bot_iff hW hp_lt).mpr rfl
  have hle : (bwt W).idxOf ⊥ ≤ (inverseSuffixArray W)[0]'(by simp [hW.length_pos]) :=
    idxOf_le_of_getElem hp_lt hbot
  have hlt_len : (bwt W).idxOf ⊥ < (bwt W).length := lt_of_le_of_lt hle hp_lt
  have hget : (bwt W)[(bwt W).idxOf ⊥]'hlt_len = ⊥ := List.getElem_idxOf hlt_len
  exact (getElem_bwt_eq_bot_iff hW hlt_len).mp hget

private theorem countP_range_eq_card_fin (n : ℕ) (p : ℕ → Bool) :
    (List.range n).countP p = (Finset.univ.filter fun i : Fin n ↦ p i.val = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add, ih,
      Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]

private theorem countP_list_eq_card_fin {β : Type*} (L : List β) (p : β → Bool) :
    L.countP p = (Finset.univ.filter fun i : Fin L.length ↦ p L[i.val] = true).card := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.countP_cons, ih]
    conv_rhs => rw [Finset.card_filter]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ,
      ← Finset.card_filter]
    by_cases hp : p a = true <;> simp [hp, Nat.add_comm]

private theorem countP_take_add_countP_drop {β : Type*} (L : List β) (k : ℕ)
    (p q : β → Bool) :
    (L.take k).countP p + (L.drop k).countP q =
      (Finset.univ.filter fun i : Fin L.length ↦
        (if i.val < k then p L[i.val] else q L[i.val]) = true).card := by
  induction L generalizing k with
  | nil => simp
  | cons a tl ih =>
    cases k with
    | zero =>
      simp only [List.take_zero, List.countP_nil, List.drop_zero, Nat.zero_add, Nat.not_lt_zero,
        ↓reduceIte]
      exact countP_list_eq_card_fin (a :: tl) q
    | succ k =>
      simp only [List.take_succ_cons, List.countP_cons, List.drop_succ_cons]
      rw [Finset.card_filter]
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, List.getElem_cons_zero, Fin.val_succ,
        Nat.succ_lt_succ_iff, List.getElem_cons_succ, ← Finset.card_filter, ← ih k]
      omega

/-- **Step 2 split-count formula (Appendix A, `main.tex:566-571`)**: when `W` has a unique end
marker and `c ≠ ⊥`, the rank `ISA(c :: W)[0]` equals the count of entries `≤ c` strictly before
`p₀ = ISA(W)[0]` in `BWT(W)` plus the count of entries `< c` from `p₀` onwards. -/
theorem rank_zero_cons_eq_bwt_split_count {W : List (WithBot α)} (hW : HasUniqueEndMarker W)
    {c : WithBot α} (hc : c ≠ ⊥) :
    (inverseSuffixArray (c :: W))[0]'(by simp) =
      ((bwt W).take ((inverseSuffixArray W)[0]'(by simp [hW.length_pos]))).countP (· ≤ c) +
        ((bwt W).drop ((inverseSuffixArray W)[0]'(by simp [hW.length_pos]))).countP (· < c) := by
  have hsa : IsSuffixArray W (suffixArray W) :=
    Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray W
  set p₀ := (inverseSuffixArray W)[0]'(by simp [hW.length_pos])
  have hp₀_lt : p₀ < W.length := getElem_inverseSuffixArray_lt W (by simp [hW.length_pos])
  have hsp₀ : (suffixArray W)[p₀]'(by rwa [hsa.length_eq]) = 0 :=
    getElem_suffixArray_inverseSuffixArray W hW.length_pos
  have hbc : (⊥ : WithBot α) < c := bot_lt_iff_ne_bot.mpr hc
  rw [rank_zero_cons_eq_countP_suffixArray, hsa.perm.countP_eq, countP_range_eq_card_fin,
    countP_take_add_countP_drop]
  -- Bijection between suffix positions `j : Fin W.length` and BWT ranks `q : Fin (bwt W).length`.
  refine Finset.card_bij
    (fun (j : Fin W.length) _ ↦
      ⟨if hlast : j.val = W.length - 1 then p₀
        else (inverseSuffixArray W)[j.val + 1]'(by simp; omega), by
        rw [length_bwt]
        split_ifs
        · exact hp₀_lt
        · exact getElem_inverseSuffixArray_lt W (by simp; omega)⟩)
    ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj ⊢
    by_cases hlast : j.val = W.length - 1
    · simp only [hlast, ↓reduceDIte, lt_irrefl, ↓reduceIte]
      have hbot : (bwt W)[p₀]'(by rw [length_bwt]; exact hp₀_lt) = ⊥ :=
        (getElem_bwt_eq_bot_iff hW (by rw [length_bwt]; exact hp₀_lt)).mpr rfl
      simp only [hbot, decide_eq_true_eq]
      exact hbc
    · simp only [hlast, ↓reduceDIte]
      have hj1 : j.val + 1 < W.length := by omega
      set q := (inverseSuffixArray W)[j.val + 1]'(by simpa using hj1)
      have hq_lt : q < W.length := getElem_inverseSuffixArray_lt W (by simpa using hj1)
      have hsq : (suffixArray W)[q]'(by rwa [hsa.length_eq]) = j.val + 1 :=
        getElem_suffixArray_inverseSuffixArray W hj1
      have hbq : (bwt W)[q]'(by rw [length_bwt]; exact hq_lt) = W[j.val] := by
        rw [getElem_bwt W (by rw [length_bwt]; exact hq_lt)]
        simp only [hsq, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
      have hdrop_j : W.drop j.val = W[j.val] :: W.drop (j.val + 1) :=
        List.drop_eq_getElem_cons j.isLt
      rw [hdrop_j] at hj
      have hlt_tail : W.drop (j.val + 1) < W ↔ q < p₀ := by
        have h := inverseSuffixArray_lt_iff W hj1 hW.length_pos
        simpa only [List.drop_zero] using h.symm
      rw [hbq]
      change List.Lex (· < ·) (W[j.val] :: W.drop (j.val + 1)) (c :: W) at hj
      rw [List.cons_lex_cons_iff] at hj
      change W[j.val] < c ∨ W[j.val] = c ∧ W.drop (j.val + 1) < W at hj
      split_ifs with hqp
      · simp only [decide_eq_true_eq]
        rcases hj with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq
      · simp only [decide_eq_true_eq]
        rcases hj with hlt | ⟨_, htail⟩
        · exact hlt
        · exact absurd (hlt_tail.mp htail) hqp
  · intro j₁ _ j₂ _ heq
    have hval : (if h1 : j₁.val = W.length - 1 then p₀
          else (inverseSuffixArray W)[j₁.val + 1]'(by simp; omega)) =
        (if h2 : j₂.val = W.length - 1 then p₀
          else (inverseSuffixArray W)[j₂.val + 1]'(by simp; omega)) :=
      congrArg Fin.val heq
    ext
    split_ifs at hval with h1 h2
    · omega
    · exfalso
      have := inverseSuffixArray_inj W (i := 0) (j := j₂.val + 1) hW.length_pos (by omega) hval
      omega
    · exfalso
      have := inverseSuffixArray_inj W (i := j₁.val + 1) (j := 0) (by omega) hW.length_pos hval
      omega
    · have := inverseSuffixArray_inj W (i := j₁.val + 1) (j := j₂.val + 1)
        (by omega) (by omega) hval
      omega
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hqW : q.val < W.length := by simpa [length_bwt] using q.isLt
    by_cases hqp₀ : q.val = p₀
    · refine ⟨⟨W.length - 1, Nat.sub_lt hW.length_pos Nat.zero_lt_one⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          hW.drop_singleton]
        exact List.Lex.rel hbc
      · ext
        simp only [↓reduceDIte, hqp₀]
    · have hsq_pos : 0 < (suffixArray W)[q.val]'(by rwa [hsa.length_eq]) := by
        by_contra h0
        have hzero : (suffixArray W)[q.val]'(by rwa [hsa.length_eq]) = 0 := by omega
        have hinv := getElem_inverseSuffixArray_suffixArray W (r := q.val) (by rwa [hsa.length_eq])
        simp only [hzero] at hinv
        exact hqp₀ hinv.symm
      have hsq_lt : (suffixArray W)[q.val]'(by rwa [hsa.length_eq]) < W.length :=
        hsa.getElem_lt (by rwa [hsa.length_eq])
      set j := (suffixArray W)[q.val]'(by rwa [hsa.length_eq]) - 1
      have hj_last : j ≠ W.length - 1 := by omega
      have hbq : (bwt W)[q.val]'q.isLt = W[j]'(by omega) := by
        rw [getElem_bwt W q.isLt]
        simp only [hsq_pos, ↓reduceDIte, j]
      have hdrop_j : W.drop j = W[j]'(by omega) :: W.drop (j + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hj1_eq : j + 1 = (suffixArray W)[q.val]'(by rwa [hsa.length_eq]) := by omega
      have hinv_j1 : (inverseSuffixArray W)[j + 1]'(by simp; omega) = q.val := by
        simp only [hj1_eq]
        exact getElem_inverseSuffixArray_suffixArray W (r := q.val) (by rwa [hsa.length_eq])
      refine ⟨⟨j, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        rw [hdrop_j]
        change List.Lex (· < ·) (W[j]'(by omega) :: W.drop (j + 1)) (c :: W)
        rw [List.cons_lex_cons_iff]
        rw [hbq] at hq
        split_ifs at hq with hlt_p₀
        · simp only [decide_eq_true_eq] at hq
          rcases lt_or_eq_of_le hq with hlt | heq
          · exact Or.inl hlt
          · refine Or.inr ⟨heq, ?_⟩
            have hcmp := (inverseSuffixArray_lt_iff W (i := j + 1) (j := 0) (by omega)
              hW.length_pos).mp (by simpa only [hinv_j1] using hlt_p₀)
            exact (show W.drop (j + 1) < W by simpa only [List.drop_zero] using hcmp)
        · simp only [decide_eq_true_eq] at hq
          exact Or.inl hq
      · ext
        simp only [hj_last, ↓reduceDIte, hinv_j1]

/-- **Step 2 formula (Section 3, `main.tex:304-305`)**: when `W` has a unique end marker and
`c ≠ ⊥`, the local rank `ISA(c :: W)[0]` equals the count of symbols strictly smaller than `c` in
`BWT(W)` plus the count of occurrences of `c` in `BWT(W)[0, p₀]`. -/
theorem rank_zero_cons_eq_bwt_count {W : List (WithBot α)} (hW : HasUniqueEndMarker W)
    {c : WithBot α} (hc : c ≠ ⊥) :
    (inverseSuffixArray (c :: W))[0]'(by simp) =
      (bwt W).countP (· < c) +
        ((bwt W).take ((inverseSuffixArray W)[0]'(by simp [hW.length_pos]) + 1)).count c := by
  set B := bwt W
  set p₀ := (inverseSuffixArray W)[0]'(by simp [hW.length_pos])
  have hp₀_lt : p₀ < B.length := by
    rw [length_bwt]
    exact getElem_inverseSuffixArray_lt W (by simp [hW.length_pos])
  have hBp₀ : B[p₀]'hp₀_lt = ⊥ := (getElem_bwt_eq_bot_iff hW hp₀_lt).mpr rfl
  have htake_succ : (B.take (p₀ + 1)).count c = (B.take p₀).count c := by
    rw [List.take_add_one, List.getElem?_eq_getElem hp₀_lt, Option.toList_some, List.count_append,
      List.count_singleton, hBp₀]
    simp [beq_eq_false_iff_ne.mpr hc.symm]
  have hle_split : ∀ L : List (WithBot α),
      L.countP (· ≤ c) = L.countP (· < c) + L.count c := by
    intro L
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.countP_cons, List.count_cons, ih, decide_eq_true_eq, beq_iff_eq]
      rcases lt_trichotomy a c with hlt | rfl | hgt
      · have hle : a ≤ c := le_of_lt hlt
        have hne : a ≠ c := ne_of_lt hlt
        simp only [hle, hlt, hne, ↓reduceIte]
        omega
      · simp only [le_refl, lt_irrefl, ↓reduceIte]
        omega
      · have hnle : ¬ (a ≤ c) := not_le.mpr hgt
        have hnlt : ¬ (a < c) := not_lt.mpr (le_of_lt hgt)
        have hne : a ≠ c := ne_of_gt hgt
        simp [hnle, hnlt, hne]
  have hB_split : B.countP (· < c) = (B.take p₀).countP (· < c) + (B.drop p₀).countP (· < c) := by
    conv_lhs => rw [← List.take_append_drop p₀ B]
    rw [List.countP_append]
  have hsplit := rank_zero_cons_eq_bwt_split_count hW hc
  change (inverseSuffixArray (c :: W))[0]'(by simp) =
    (B.take p₀).countP (· ≤ c) + (B.drop p₀).countP (· < c) at hsplit
  change (inverseSuffixArray (c :: W))[0]'(by simp) =
    B.countP (· < c) + (B.take (p₀ + 1)).count c
  rw [hsplit, htake_succ, hle_split, hB_split]
  omega

private theorem getElem_cons_of_pos {β : Type*} (c : β) (W : List β) {x : ℕ} (hpos : 0 < x)
    (hx : x < (c :: W).length) : (c :: W)[x] = W[x - 1]'(by simp at hx; omega) := by
  cases x with
  | zero => omega
  | succ m => rfl

/-- **Steps 3 and 4 law (`main.tex:307-312`)**: replacing the sentinel `⊥` at `p₀ = ISA(W)[0]` in
`BWT(W)` with `c` and inserting a new sentinel `⊥` at `r = ISA(c :: W)[0]` yields `BWT(c :: W)`. -/
theorem bwt_cons_eq_insertIdx_set {W : List (WithBot α)} (hW : HasUniqueEndMarker W)
    (c : WithBot α) :
    bwt (c :: W) =
      ((bwt W).set ((inverseSuffixArray W)[0]'(by simp [hW.length_pos])) c).insertIdx
        ((inverseSuffixArray (c :: W))[0]'(by simp)) ⊥ := by
  have hsaW : IsSuffixArray W (suffixArray W) :=
    Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray W
  have hsaCW : IsSuffixArray (c :: W) (suffixArray (c :: W)) :=
    Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray (c :: W)
  set p₀ := (inverseSuffixArray W)[0]'(by simp [hW.length_pos])
  set r := (inverseSuffixArray (c :: W))[0]'(by simp)
  have hr_le : r ≤ ((bwt W).set p₀ c).length := by
    rw [List.length_set, length_bwt]
    have hlt := getElem_inverseSuffixArray_lt (c :: W) (i := 0) (by simp)
    simp only [List.length_cons] at hlt
    omega
  have hins : suffixArray (c :: W) = ((suffixArray W).map (· + 1)).insertIdx r 0 :=
    suffixArray_cons_eq_insertIdx c W
  have hlen : (bwt (c :: W)).length = (((bwt W).set p₀ c).insertIdx r ⊥).length := by
    rw [List.length_insertIdx_of_le_length hr_le, List.length_set, length_bwt, length_bwt,
      List.length_cons]
  refine List.ext_getElem hlen fun q hq₁ hq₂ ↦ ?_
  have hq_saCW : q < (suffixArray (c :: W)).length := by simpa [hsaCW.length_eq] using hq₁
  rw [getElem_bwt (c :: W) hq₁]
  rcases lt_trichotomy q r with hqr | rfl | hrq
  · have hq_W : q < W.length := by
      have : r ≤ W.length := by simpa [List.length_set, length_bwt] using hr_le
      omega
    have hq_saW : q < (suffixArray W).length := by rwa [hsaW.length_eq]
    have hsa_q : (suffixArray (c :: W))[q]'hq_saCW = (suffixArray W)[q]'hq_saW + 1 := by
      simp only [hins, List.getElem_insertIdx_of_lt hqr, List.getElem_map]
    simp only [hsa_q, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel,
      List.getElem_insertIdx_of_lt hqr]
    by_cases hqp₀ : q = p₀
    · subst hqp₀
      have hzero : (suffixArray W)[p₀]'hq_saW = 0 :=
        getElem_suffixArray_inverseSuffixArray W hW.length_pos
      simp [hzero]
    · rw [List.getElem_set_of_ne (Ne.symm hqp₀), getElem_bwt W (by rw [length_bwt]; exact hq_W)]
      have hpos : 0 < (suffixArray W)[q]'hq_saW := by
        by_contra h0
        have hzero : (suffixArray W)[q]'hq_saW = 0 := by omega
        have hinv := getElem_inverseSuffixArray_suffixArray W hq_saW
        simp only [hzero] at hinv
        exact hqp₀ hinv.symm
      simp only [hpos, ↓reduceDIte]
      exact getElem_cons_of_pos c W hpos _
  · have hsa_r : (suffixArray (c :: W))[r]'hq_saCW = 0 := by
      simp only [hins, List.getElem_insertIdx_self]
    simp only [hsa_r, lt_irrefl, ↓reduceDIte, List.getElem_insertIdx_self]
  · have hq1_W : q - 1 < W.length := by
      have hq_len : q < W.length + 1 := by simpa [length_bwt] using hq₁
      omega
    have hq1_saW : q - 1 < (suffixArray W).length := by rwa [hsaW.length_eq]
    have hsa_q : (suffixArray (c :: W))[q]'hq_saCW = (suffixArray W)[q - 1]'hq1_saW + 1 := by
      simp only [hins, List.getElem_insertIdx_of_gt hrq, List.getElem_map]
    simp only [hsa_q, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel,
      List.getElem_insertIdx_of_gt hrq]
    by_cases hqp₀ : q - 1 = p₀
    · have hzero : (suffixArray W)[p₀]'(by rwa [← hqp₀]) = 0 :=
        getElem_suffixArray_inverseSuffixArray W hW.length_pos
      simp only [hqp₀, hzero, List.getElem_cons_zero, List.getElem_set_self]
    · rw [List.getElem_set_of_ne (Ne.symm hqp₀), getElem_bwt W (by rw [length_bwt]; exact hq1_W)]
      have hpos : 0 < (suffixArray W)[q - 1]'hq1_saW := by
        by_contra h0
        have hzero : (suffixArray W)[q - 1]'hq1_saW = 0 := by omega
        have hinv := getElem_inverseSuffixArray_suffixArray W hq1_saW
        simp only [hzero] at hinv
        exact hqp₀ hinv.symm
      simp only [hpos, ↓reduceDIte]
      exact getElem_cons_of_pos c W hpos _

end ConsInsertion

/-! ## Global-array Steps 1--4 and end-to-end correctness (`main.tex:295-313`) -/

section GlobalSteps

variable {α : Type*} [LinearOrder α]

/-- **Step 1 (`main.tex:298-299`)**: locate the global position `p` of the end marker `⊥` in
`A[s + 1, n - 1]`. -/
@[expose] def findEndMarker (A : List (WithBot α)) (s : ℕ) : ℕ :=
  s + 1 + (A.drop (s + 1)).idxOf ⊥

/-- When `A.drop (s + 1) = bwt (T.drop (s + 1))` for a suffix with a unique end marker,
`findEndMarker A s` locates the sentinel at `s + 1 + ISA(T_{s+1})[0]`. -/
theorem findEndMarker_of_drop_bwt {T A : List (WithBot α)} {s : ℕ}
    (hW : HasUniqueEndMarker (T.drop (s + 1)))
    (hsuf : A.drop (s + 1) = bwt (T.drop (s + 1))) :
    findEndMarker A s =
      s + 1 + (inverseSuffixArray (T.drop (s + 1)))[0]'(by
        rw [length_inverseSuffixArray]; exact hW.length_pos) := by
  rw [findEndMarker, hsuf, idxOf_bot_bwt hW]

/-- **Step 2 (`main.tex:302-305`)**: compute the local rank `r` of `T_s` among `T_s, …, T_{n-1}`
from `c = A[s]` and the partial BWT in `A[s + 1, n - 1]` with end marker at global index `p`. -/
@[expose] def localRank (A : List (WithBot α)) (s p : ℕ) : ℕ :=
  let c := A[s]?.getD ⊥
  (A.drop (s + 1)).countP (· < c) + ((A.drop (s + 1)).take (p - s)).count c

/-- **Step 4 imperative left shift (`main.tex:310-312`, `main.tex:577-581`)**: shift `A[i + 1]` into
`A[i]` for `i = s, s + 1, …, rGlob - 1`, then write `⊥` at `A[rGlob]`. -/
@[expose] def shiftLeftLoop (A : List (WithBot α)) (i rGlob : ℕ) : List (WithBot α) :=
  if h : i < rGlob then
    shiftLeftLoop (A.set i (A[i + 1]?.getD ⊥)) (i + 1) rGlob
  else
    A.set rGlob ⊥
termination_by rGlob - i

omit [LinearOrder α] in
/-- Recursive step of `shiftLeftLoop` when `i < rGlob`. -/
theorem shiftLeftLoop_of_lt (A : List (WithBot α)) {i rGlob : ℕ} (h : i < rGlob) :
    shiftLeftLoop A i rGlob = shiftLeftLoop (A.set i (A[i + 1]?.getD ⊥)) (i + 1) rGlob := by
  conv_lhs => rw [shiftLeftLoop]
  simp [h]

omit [LinearOrder α] in
/-- Base case of `shiftLeftLoop` when `rGlob ≤ i`: write `⊥` at index `rGlob`. -/
theorem shiftLeftLoop_of_ge (A : List (WithBot α)) {i rGlob : ℕ} (h : rGlob ≤ i) :
    shiftLeftLoop A i rGlob = A.set rGlob ⊥ := by
  conv_lhs => rw [shiftLeftLoop]
  simp [not_lt.mpr h]

/-- Algebraic description of Step 4: keep `A[0, s - 1]` and insert `⊥` at local index `rGlob - s`
into `A[s + 1, n - 1]`. -/
@[expose] def shiftLeftInsertBot (A : List (WithBot α)) (s rGlob : ℕ) : List (WithBot α) :=
  A.take s ++ (A.drop (s + 1)).insertIdx (rGlob - s) ⊥

omit [LinearOrder α] in
@[simp] theorem length_shiftLeftLoop (A : List (WithBot α)) (i rGlob : ℕ) :
    (shiftLeftLoop A i rGlob).length = A.length := by
  unfold shiftLeftLoop
  split_ifs
  · rw [length_shiftLeftLoop, List.length_set]
  · rw [List.length_set]
termination_by rGlob - i

omit [LinearOrder α] in
private theorem getElem_shiftLeftLoop (A : List (WithBot α)) (i rGlob : ℕ)
    (hr : rGlob < A.length) (hir : i ≤ rGlob) {k : ℕ} (hk : k < A.length) :
    (shiftLeftLoop A i rGlob)[k]'(by rw [length_shiftLeftLoop]; exact hk) =
      if k < i then A[k]
      else if hkr : k < rGlob then A[k + 1]'(by omega)
      else if k = rGlob then ⊥
      else A[k] := by
  by_cases hlt : i < rGlob
  · have hstep : shiftLeftLoop A i rGlob =
        shiftLeftLoop (A.set i (A[i + 1]?.getD ⊥)) (i + 1) rGlob := by
      rw [shiftLeftLoop]
      simp only [hlt, ↓reduceDIte]
    simp only [hstep]
    rw [getElem_shiftLeftLoop (A.set i (A[i + 1]?.getD ⊥)) (i + 1) rGlob
      (by simpa using hr) (by omega) (by simpa using hk)]
    by_cases hki : k < i
    · have hk1 : k < i + 1 := by omega
      simp only [hk1, hki, ↓reduceIte, List.getElem_set_of_ne (by omega : i ≠ k)]
    · by_cases hkeq : k = i
      · subst hkeq
        have hk1 : k < k + 1 := Nat.lt_succ_self k
        simp only [hk1, lt_irrefl, hlt, ↓reduceIte, ↓reduceDIte, List.getElem_set_self,
          List.getElem?_eq_getElem (by omega : k + 1 < A.length), Option.getD_some]
      · have hnot1 : ¬ (k < i + 1) := by omega
        simp only [hnot1, hki, ↓reduceIte]
        split_ifs with hkr hkr_eq
        · rw [List.getElem_set_of_ne (by omega)]
        · rfl
        · rw [List.getElem_set_of_ne (by omega)]
  · have hieq : i = rGlob := by omega
    subst hieq
    have hstep : shiftLeftLoop A i i = A.set i ⊥ := by
      rw [shiftLeftLoop]
      simp only [lt_irrefl, ↓reduceDIte]
    simp only [hstep]
    by_cases hki : k < i
    · simp only [hki, ↓reduceIte, List.getElem_set_of_ne (by omega : i ≠ k)]
    · by_cases hkeq : k = i
      · subst hkeq
        simp only [lt_irrefl, ↓reduceIte, ↓reduceDIte, List.getElem_set_self]
      · simp only [hki, hkeq, ↓reduceIte, ↓reduceDIte, List.getElem_set_of_ne (by omega : i ≠ k)]
termination_by rGlob - i

omit [LinearOrder α] in
/-- The imperative Step 4 shift loop equals `shiftLeftInsertBot`. -/
theorem shiftLeftLoop_eq_shiftLeftInsertBot (A : List (WithBot α)) {s rGlob : ℕ}
    (hsr : s ≤ rGlob) (hr : rGlob < A.length) :
    shiftLeftLoop A s rGlob = shiftLeftInsertBot A s rGlob := by
  have hle_drop : rGlob - s ≤ (A.drop (s + 1)).length := by
    simp only [List.length_drop]; omega
  have hlen : (shiftLeftLoop A s rGlob).length = (shiftLeftInsertBot A s rGlob).length := by
    rw [length_shiftLeftLoop, shiftLeftInsertBot, List.length_append,
      List.length_take_of_le (by omega), List.length_insertIdx_of_le_length hle_drop,
      List.length_drop]
    omega
  refine List.ext_getElem hlen fun k hk₁ hk₂ ↦ ?_
  have hkA : k < A.length := by simpa [length_shiftLeftLoop] using hk₁
  rw [getElem_shiftLeftLoop A s rGlob hr hsr hkA]
  simp only [shiftLeftInsertBot]
  by_cases hks : k < s
  · have hkt : k < (A.take s).length := by rw [List.length_take_of_le (by omega)]; exact hks
    simp only [hks, ↓reduceIte, List.getElem_append_left hkt, List.getElem_take]
  · have hts : (A.take s).length = s := List.length_take_of_le (by omega)
    rw [List.getElem_append_right (by omega)]
    simp only [hks, ↓reduceIte, hts]
    rcases lt_trichotomy k rGlob with hkr | rfl | hrk
    · simp only [hkr, ↓reduceDIte, List.getElem_insertIdx_of_lt (by omega : k - s < rGlob - s),
        List.getElem_drop]
      congr 1
      omega
    · simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, List.getElem_insertIdx_self]
    · have hnkr : ¬ (k < rGlob) := not_lt.mpr (le_of_lt hrk)
      have hne : k ≠ rGlob := ne_of_gt hrk
      simp only [hnkr, hne, ↓reduceDIte, ↓reduceIte,
        List.getElem_insertIdx_of_gt (by omega : rGlob - s < k - s), List.getElem_drop]
      congr 1
      omega

/-- One full iteration (Steps 1--4) of Crochemore et al.'s in-place BWT algorithm at index `s`
(`main.tex:297-313`), returning `(A', r)` where `A'` is the updated array and `r` is the local rank
of `T_s` among `T_s, …, T_{n-1}`. -/
@[expose] def bwtStep (A : List (WithBot α)) (s : ℕ) : List (WithBot α) × ℕ :=
  let p := findEndMarker A s
  let c := A[s]?.getD ⊥
  let r := localRank A s p
  let A₁ := A.set p c
  (shiftLeftLoop A₁ s (s + r), r)

/-- First projection of `bwtStep A s` expressed via `findEndMarker A s` and `(bwtStep A s).2`. -/
theorem bwtStep_fst_eq_shiftLeftLoop (A : List (WithBot α)) (s : ℕ) :
    (bwtStep A s).1 =
      shiftLeftLoop (A.set (findEndMarker A s) (A[s]?.getD ⊥)) s (s + (bwtStep A s).2) :=
  rfl

/-- **Inductive invariant for Steps 1--4 (`main.tex:289-313`)**: if `A` holds `T[0, s]` followed by
`BWT(T_{s+1})`, then `bwtStep A s` computes the exact local rank `r = ISA(T_s)[0]` and updates `A`
to hold `T[0, s - 1]` followed by `BWT(T_s)`. -/
theorem bwtStep_correct {T A : List (WithBot α)} (hT : HasUniqueEndMarker T) {s : ℕ}
    (hs : s + 1 < T.length) (hlen : A.length = T.length)
    (hpref : A.take (s + 1) = T.take (s + 1)) (hsuf : A.drop (s + 1) = bwt (T.drop (s + 1))) :
    (bwtStep A s).1.length = T.length ∧
      (bwtStep A s).2 = (inverseSuffixArray (T.drop s))[0]'(by simp; omega) ∧
      (bwtStep A s).1.take s = T.take s ∧
      (bwtStep A s).1.drop s = bwt (T.drop s) := by
  have hW : HasUniqueEndMarker (T.drop (s + 1)) := hT.drop hs
  have hTs : T.drop s = T[s]'(by omega) :: T.drop (s + 1) := List.drop_eq_getElem_cons (by omega)
  have hc_ne : T[s]'(by omega) ≠ ⊥ := hT.ne_bot_of_lt s (by omega)
  have hAs : A[s]?.getD ⊥ = T[s]'(by omega) := by
    have h1 := congrArg (fun l ↦ l[s]?) hpref
    rw [List.getElem?_take_of_lt (Nat.lt_succ_self s),
      List.getElem?_take_of_lt (Nat.lt_succ_self s),
      List.getElem?_eq_getElem (by omega : s < A.length),
      List.getElem?_eq_getElem (by omega : s < T.length)] at h1
    rw [List.getElem?_eq_getElem (by omega : s < A.length), Option.getD_some]
    exact Option.some.inj h1
  set p₀ := (inverseSuffixArray (T.drop (s + 1)))[0]'(by simp; omega)
  have hp₀_lt : p₀ < (T.drop (s + 1)).length :=
    getElem_inverseSuffixArray_lt (T.drop (s + 1)) (by simp; omega)
  have hp : findEndMarker A s = s + 1 + p₀ := by
    rw [findEndMarker, hsuf, idxOf_bot_bwt hW]
  have hr : localRank A s (findEndMarker A s) =
      (inverseSuffixArray (T.drop s))[0]'(by simp; omega) := by
    rw [localRank, hAs, hsuf, hp]
    have hsub : s + 1 + p₀ - s = p₀ + 1 := by omega
    rw [hsub]
    simp only [hTs]
    exact (rank_zero_cons_eq_bwt_count hW hc_ne).symm
  set r := (inverseSuffixArray (T.drop s))[0]'(by simp; omega)
  have hr_lt : r < (T.drop s).length :=
    getElem_inverseSuffixArray_lt (T.drop s) (by simp; omega)
  have hsr_lt : s + r < A.length := by
    simp only [List.length_drop] at hr_lt
    omega
  have hA₁ : (A.set (findEndMarker A s) (A[s]?.getD ⊥)).drop (s + 1) =
      (bwt (T.drop (s + 1))).set p₀ (T[s]'(by omega)) := by
    rw [List.drop_set, hp, hAs, hsuf]
    have hsub : s + 1 + p₀ - (s + 1) = p₀ := by omega
    simp only [show ¬ (s + 1 + p₀ < s + 1) by omega, ↓reduceIte, hsub]
  have hA₁_take : (A.set (findEndMarker A s) (A[s]?.getD ⊥)).take s = T.take s := by
    have hlt : s ≤ findEndMarker A s := by omega
    rw [List.take_set_of_le hlt]
    have h2 := congrArg (List.take s) hpref
    simpa only [List.take_take, Nat.min_eq_left (Nat.le_succ s)] using h2
  have hstep_eq : (bwtStep A s).1 =
      T.take s ++ ((bwt (T.drop (s + 1))).set p₀ (T[s]'(by omega))).insertIdx r ⊥ := by
    simp only [bwtStep, hr]
    rw [shiftLeftLoop_eq_shiftLeftInsertBot _ (Nat.le_add_right s r) (by simpa using hsr_lt),
      shiftLeftInsertBot, hA₁_take, hA₁, Nat.add_sub_cancel_left]
  have hbwt_s : bwt (T.drop s) =
      ((bwt (T.drop (s + 1))).set p₀ (T[s]'(by omega))).insertIdx r ⊥ := by
    simp only [r, hTs]
    exact bwt_cons_eq_insertIdx_set hW (T[s]'(by omega))
  refine ⟨?_, hr, ?_, ?_⟩
  · simp only [bwtStep, length_shiftLeftLoop, List.length_set, hlen]
  · rw [hstep_eq, List.take_append_of_le_length (by rw [List.length_take_of_le (by omega)]),
      List.take_take, Nat.min_self]
  · rw [hstep_eq, List.drop_append_of_le_length (by rw [List.length_take_of_le (by omega)]),
      List.drop_eq_nil_of_le (by rw [List.length_take_of_le (by omega)]), List.nil_append, ← hbwt_s]

/-- Descending loop running Steps 1--4 for `s = k, k - 1, …, 0` (`main.tex:295`). -/
@[expose] def inPlaceBwtLoop (A : List (WithBot α)) : ℕ → List (WithBot α)
  | 0 => (bwtStep A 0).1
  | k + 1 => inPlaceBwtLoop (bwtStep A (k + 1)).1 k

/-- Full in-place BWT construction of Crochemore et al. (`main.tex:295-313`), running iterations
`s = n - 2, n - 3, …, 0`. -/
@[expose] def inPlaceBwt (T : List (WithBot α)) : List (WithBot α) :=
  if T.length ≤ 1 then T else inPlaceBwtLoop T (T.length - 2)

private theorem inPlaceBwtLoop_correct {T : List (WithBot α)} (hT : HasUniqueEndMarker T) :
    ∀ k (A : List (WithBot α)), k + 1 < T.length → A.length = T.length →
      A.take (k + 1) = T.take (k + 1) → A.drop (k + 1) = bwt (T.drop (k + 1)) →
      inPlaceBwtLoop A k = bwt T
  | 0, A, hk, hlen, hpref, hsuf => by
    have ⟨_, _, _, hdrop⟩ := bwtStep_correct hT hk hlen hpref hsuf
    simpa only [inPlaceBwtLoop, List.drop_zero] using hdrop
  | k + 1, A, hk, hlen, hpref, hsuf => by
    have ⟨hlen', _, hpref', hsuf'⟩ := bwtStep_correct hT hk hlen hpref hsuf
    exact inPlaceBwtLoop_correct hT k (bwtStep A (k + 1)).1 (by omega) hlen' hpref' hsuf'

/-- **Correctness of the in-place BWT algorithm (`sec:inplace-bwt`, `main.tex:276-313`)**: for any
sentineled string `T ∈ Σ$` over an arbitrary linearly ordered alphabet `α`, `inPlaceBwt T = bwt T`.
-/
theorem inPlaceBwt_eq_bwt {T : List (WithBot α)} (hT : IsSentineled T) :
    inPlaceBwt T = bwt T := by
  have h2 := hT.two_le_length
  rw [inPlaceBwt]
  simp only [show ¬ (T.length ≤ 1) by omega, ↓reduceIte]
  refine inPlaceBwtLoop_correct hT.toHasUniqueEndMarker (T.length - 2) T (by omega) rfl rfl ?_
  have hidx : T.length - 2 + 1 = T.length - 1 := by omega
  rw [hidx, hT.toHasUniqueEndMarker.drop_singleton, bwt_singleton_bot]

/-- **Bridge to `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast`**: for any sentineled string
`T ∈ Σ$`, `inPlaceBwt T` equals `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast T`. -/
theorem inPlaceBwt_eq_bwtLast {T : List (WithBot α)} (hT : IsSentineled T) :
    inPlaceBwt T = bwtLast T := by
  rw [inPlaceBwt_eq_bwt hT, bwt_eq_bwtLast hT.toHasUniqueEndMarker]

/-! ## Formalization Note 2: literal unshifted `r` in Step 4 (`main.tex:311`) -/

/-- Literal transcription of Step 4 in `main.tex:311` using the local rank `r` directly as the
global target index `T[r]` instead of `s + r`. -/
@[expose] def bwtStepLiteralUnshifted (A : List (WithBot α)) (s : ℕ) : List (WithBot α) :=
  let p := findEndMarker A s
  let c := A[s]?.getD ⊥
  let r := localRank A s p
  let A₁ := A.set p c
  shiftLeftLoop A₁ s r

/-- **Counterexample to literal unshifted `r` in Step 4 (`main.tex:311`) on `T = BANANA$`**:
at `s = 1`, before the step `A = T[0, 1] ++ BWT(NANA$) = [B, A, A, N, N, A, $]`, the local rank of
`T_1 = ANANA$` is `r = 3`, and the global target index is `s + r = 4`. Shifting `A[2, 3]` and
writing `$` at unshifted `A[3]` yields `AN$NAA` in `A[1, 6]`, whereas `BWT(ANANA$) = ANN$AA`. -/
theorem counterexample_step4_unshifted_banana :
    let T : List (WithBot ℕ) := withSentinel [1, 0, 2, 0, 2, 0]
    let A : List (WithBot ℕ) := T.take 2 ++ bwt (T.drop 2)
    IsSentineled T ∧
      A.take 2 = T.take 2 ∧
      A.drop 2 = bwt (T.drop 2) ∧
      (bwtStep A 1).2 = 3 ∧
      (bwtStep A 1).1.drop 1 = bwt (T.drop 1) ∧
      (bwtStepLiteralUnshifted A 1).drop 1 ≠ bwt (T.drop 1) := by
  intro T A
  have hT : IsSentineled T := isSentineled_withSentinel (by decide)
  have hsa2 : suffixArray (T.drop 2) = [4, 3, 1, 2, 0] := by
    symm
    rw [← Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_iff_eq_suffixArray]
    decide
  have hbwt2 : bwt (T.drop 2) =
      [WithBot.some 0, WithBot.some 2, WithBot.some 2, WithBot.some 0, ⊥] := by
    rw [bwt_eq_of_suffixArray hsa2]
    rfl
  have hA : A = [WithBot.some 1, WithBot.some 0, WithBot.some 0, WithBot.some 2,
      WithBot.some 2, WithBot.some 0, ⊥] := by
    change T.take 2 ++ bwt (T.drop 2) = _
    rw [hbwt2]
    rfl
  have htake : A.take 2 = T.take 2 := by
    rw [hA]
    rfl
  have hdrop : A.drop 2 = bwt (T.drop 2) := by
    rw [hA, hbwt2]
    rfl
  have hstep := bwtStep_correct hT.toHasUniqueEndMarker (s := 1) (by decide)
    (by rw [hA]; rfl) htake hdrop
  have hsa1 : suffixArray (T.drop 1) = [5, 4, 2, 0, 3, 1] := by
    symm
    rw [← Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_iff_eq_suffixArray]
    decide
  have hbwt1 : bwt (T.drop 1) =
      [WithBot.some 0, WithBot.some 2, WithBot.some 2, ⊥, WithBot.some 0, WithBot.some 0] := by
    rw [bwt_eq_of_suffixArray hsa1]
    rfl
  have hr3 : (bwtStep A 1).2 = 3 := by
    rw [hstep.2.1]
    rw [getElem_inverseSuffixArray, hsa1]
    rfl
  have hbad : (bwtStepLiteralUnshifted A 1).drop 1 ≠ bwt (T.drop 1) := by
    rw [hA, hbwt1, bwtStepLiteralUnshifted]
    rw [shiftLeftLoop_eq_shiftLeftInsertBot _ (by decide) (by decide)]
    decide
  exact ⟨hT, htake, hdrop, hr3, hstep.2.2.2, hbad⟩

end GlobalSteps

end Papers.arxiv_2512_20869
