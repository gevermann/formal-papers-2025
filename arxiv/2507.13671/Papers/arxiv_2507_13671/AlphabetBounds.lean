module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Itzhaki, "Combinatorics of
   Palindromes", arXiv:2507.13671, https://arxiv.org/abs/2507.13671. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2507_13671.Basic
public import Papers.arxiv_2507_13671.MinimalReconstruction
public import Papers.arxiv_2507_13671.RestrictionGraph
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tight Alphabet Size Bounds and Exact-`k` Reconstruction

This module formalizes the second half of Section 5 (`sec:alph`, `main.tex:906-944, 1010-1025`) of
Michael Itzhaki, *Combinatorics of Palindromes* (`arXiv:2507.13671`):

* Example `ap:ex:alph` (`main.tex:925-943`): tight palindromic Zimin words `P_k` and minimal-length
  strings `S_k = σ_{k-1} P_{k-2} σ_k` requiring at least `k` symbols (including `S_5` of length 9).
* Corollary `cor:alph-size` (`main.tex:908-919`): exact minimum string length `α(1) = 1`,
  `α(k) = 2^{k-2} + 1` (`k ≥ 2`) whose Manacher array cannot be realized over fewer than `k`
  distinct symbols.
* Theorem `lem:open` (`main.tex:1011-1024`, Open Problem (3) of I et al., SPIRE 2010): exact
  characterization and constructive recovery of a reconstruction using exactly `k` symbols.

## Main definitions

* `Papers.arxiv_2507_13671.ziminTightWord`, `Papers.arxiv_2507_13671.tightAlphabetString`:
  tight words `P_k` and `S_k = σ_{k-1} P_{k-2} σ_k` (`ap:ex:alph`).
* `Papers.arxiv_2507_13671.alphaBound`: the function `α(1) = 1`, `α(k) = 2^{k-2} + 1` for
  `k ≥ 2` (`cor:alph-size`).

## Main results

* `Papers.arxiv_2507_13671.ziminTightWord_isPalindromicZimin` and
  `Papers.arxiv_2507_13671.example_tight_alphabet_five`: Example `ap:ex:alph`.
* `Papers.arxiv_2507_13671.alphabet_size_min_length`: Corollary `cor:alph-size`.
* `Papers.arxiv_2507_13671.open_problem_three_reconstruction`: Theorem `lem:open`.
-/

public section

namespace Papers.arxiv_2507_13671

/-! ### Example `ap:ex:alph` and Corollary `cor:alph-size` (`main.tex:908-943`) -/

/-- The minimal word `P_r` matching the palindromic Zimin pattern `Z^P_r` (`ap:ex:alph`,
`main.tex:928-931`), over `ℕ` (`0` = `1`, `1` = `2`, …):
`P_0 = []`, `P_{r + 1} = P_r ++ [r] ++ P_r`. -/
def ziminTightWord : ℕ → List ℕ
  | 0 => []
  | r + 1 => ziminTightWord r ++ [r] ++ ziminTightWord r

@[simp]
theorem length_ziminTightWord (r : ℕ) : (ziminTightWord r).length = 2 ^ r - 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [ziminTightWord, List.length_append, List.length_singleton, ih]
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    omega

theorem palindrome_ziminTightWord (r : ℕ) : (ziminTightWord r).Palindrome := by
  induction r with
  | zero => exact List.Palindrome.nil
  | succ r ih =>
    simp only [ziminTightWord]
    rw [List.Palindrome.iff_reverse_eq] at ih ⊢
    simp only [List.reverse_append, List.reverse_singleton, ih, List.append_assoc]

/-- Center-palindrome list `[[k - 1], …, [0]]` witnessing `IsPalindromicZimin k (ziminTightWord k)`.
-/
private def ziminTightCenters : ℕ → List (List ℕ)
  | 0 => []
  | k + 1 => [k] :: ziminTightCenters k

/-- For every `r ≥ 1`, `ziminTightWord r` matches `Z^P_r` (`ap:ex:alph`, `main.tex:926-931`). -/
theorem ziminTightWord_isPalindromicZimin {r : ℕ} (hr : 1 ≤ r) :
    IsPalindromicZimin r (ziminTightWord r) := by
  have hspec : ∀ k (hk : 1 ≤ k),
      (ziminTightCenters k).length = k ∧
      (ziminTightCenters k).Nodup ∧
      (∀ p ∈ ziminTightCenters k, p.Palindrome ∧ p ≠ [] ∧ ∃ j < k, p = [j]) ∧
      ziminEval (ziminTightCenters k) = ziminTightWord k := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _
      cases k with
      | zero =>
        refine ⟨rfl, List.nodup_singleton _, fun p hp => ?_, ziminEval_singleton _⟩
        simp only [ziminTightCenters, List.mem_singleton] at hp
        rw [hp]
        exact ⟨List.Palindrome.singleton 0, List.cons_ne_nil _ _, ⟨0, by omega, rfl⟩⟩
      | succ k' =>
        obtain ⟨hlen, hnd, hmem, heval⟩ := ih (by omega)
        have hne : ziminTightCenters (k' + 1) ≠ [] := by
          intro h; rw [h, List.length_nil] at hlen; omega
        have hnot_mem : [k' + 1] ∉ ziminTightCenters (k' + 1) := by
          intro h
          obtain ⟨_, _, j, hj, hjeq⟩ := hmem _ h
          have : k' + 1 = j := List.head_eq_of_cons_eq hjeq
          omega
        have hstep_def : ziminTightCenters (k' + 2) = [k' + 1] :: ziminTightCenters (k' + 1) := rfl
        rw [hstep_def]
        refine ⟨by simp only [List.length_cons, hlen],
          List.nodup_cons.mpr ⟨hnot_mem, hnd⟩,
          fun p hp => ?_, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hm'
          · exact ⟨List.Palindrome.singleton _, List.cons_ne_nil _ _, ⟨k' + 1, by omega, rfl⟩⟩
          · obtain ⟨hp1, hp2, j, hj, hjeq⟩ := hmem p hm'
            exact ⟨hp1, hp2, ⟨j, by omega, hjeq⟩⟩
        · cases hc : ziminTightCenters (k' + 1) with
          | nil => exact (hne hc).elim
          | cons q qs =>
            rw [ziminEval_cons_cons, ← hc, heval]
            rfl
  obtain ⟨hlen, hnd, hmem, heval⟩ := hspec r hr
  exact isPalindromicZimin_iff.mpr
    ⟨ziminTightCenters r, hlen, hnd, fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.1⟩, heval.symm⟩

private theorem ziminTightWord_suffix_for_lt {r j : ℕ} (hj : j < r) :
    ([j] ++ ziminTightWord j) <:+ ziminTightWord r := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | hjeq
    · exact (ih hlt).trans (List.suffix_append (ziminTightWord r ++ [r]) (ziminTightWord r))
    · rw [hjeq]
      simp only [ziminTightWord, List.append_assoc]
      exact List.suffix_append (ziminTightWord r) ([r] ++ ziminTightWord r)

/-- The tight string `S_k` of length `α(k)` (`ap:ex:alph`, `main.tex:933-942`):
`S_0 = []`, `S_1 = [0]`, and `S_k = [k - 2] ++ P_{k - 2} ++ [k - 1]` for `k ≥ 2`. -/
def tightAlphabetString : ℕ → List ℕ
  | 0 => []
  | 1 => [0]
  | k + 2 => [k] ++ ziminTightWord k ++ [k + 1]

/-- **Corollary `cor:alph-size` bound function** (`main.tex:908-918`):
`α(1) = 1`, and `α(k) = 2^{k - 2} + 1` for `k ≥ 2`. -/
def alphaBound (k : ℕ) : ℕ :=
  if k ≤ 1 then 1 else 2 ^ (k - 2) + 1

theorem length_tightAlphabetString {k : ℕ} (hk : 1 ≤ k) :
    (tightAlphabetString k).length = alphaBound k := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero => rfl
    | succ r =>
      simp only [tightAlphabetString, alphaBound, List.length_append, List.length_singleton,
        length_ziminTightWord]
      have hnot : ¬ (r + 1 + 1 ≤ 1) := by omega
      have hsub : r + 1 + 1 - 2 = r := by omega
      have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
      simp only [hnot, ↓reduceIte, hsub]
      omega

/-- Every reconstruction of `manacherArray (tightAlphabetString k)` over any alphabet `β` requires
at least `k` distinct symbols (`ap:ex:alph`, `cor:alph-size`). -/
theorem tightAlphabetString_min_alphabet {k : ℕ} (hk : 1 ≤ k)
    {β : Type*} [DecidableEq β] (T : List β) (hT : SameManacher (tightAlphabetString k) T) :
    k ≤ T.toFinset.card := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      have hlen : T.length = 1 := hT.length_eq.symm
      have hne : T.toFinset.Nonempty :=
        ⟨T[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
      exact Finset.one_le_card.mpr hne
    | succ r =>
      set S := tightAlphabetString (r + 2)
      set m := 2 ^ r
      have hS_len : S.length = m + 1 := by
        have h := length_tightAlphabetString (k := r + 2) (by omega)
        simp only [alphaBound, show ¬ (r + 2 ≤ 1) by omega, ↓reduceIte, Nat.add_sub_cancel] at h
        exact h
      have hT_len : T.length = m + 1 := hT.length_eq.symm.trans hS_len
      have hpos_m : 1 ≤ m := Nat.one_le_pow r 2 (by omega)
      have hmid_eq : S.extract 1 m = ziminTightWord r := by
        have hlen_z : (ziminTightWord r).length = m - 1 := length_ziminTightWord r
        simp only [S, tightAlphabetString, List.cons_append, List.nil_append,
          List.extract_eq_take_drop, List.drop_one, List.tail_cons]
        rw [List.take_append_of_le_length (l₁ := ziminTightWord r) (by omega)]
        exact List.take_of_length_le (by omega)
      let idx : Fin (r + 2) → ℕ := fun j =>
        if j.1 < r then m - 1 - (2 ^ j.1 - 1)
        else if j.1 = r then 0
        else m
      have hidx_le : ∀ j : Fin (r + 2), idx j ≤ m := fun j => by
        simp only [idx]; split_ifs <;> omega
      have hidx_lt : ∀ j : Fin (r + 2), idx j < S.length := fun j => by
        have := hidx_le j; omega
      have hidx_spec : ∀ j : Fin (r + 2),
          S[idx j]'(hidx_lt j) = j.1 ∧ (S.extract (idx j + 1) m).Palindrome := by
        intro j
        by_cases hjr : j.1 < r
        · simp only [idx, hjr, ↓reduceIte]
          have hsuf := ziminTightWord_suffix_for_lt hjr
          obtain ⟨u, hu⟩ := hsuf
          have hulen : u.length + (1 + (2 ^ j.1 - 1)) = m - 1 := by
            have := congrArg List.length hu
            simp only [List.length_append, List.length_singleton, length_ziminTightWord] at this
            exact this
          have hpos_j : 1 ≤ 2 ^ j.1 := Nat.one_le_pow j.1 2 (by omega)
          have h1 : S = [r] ++ (u ++ [j.1] ++ ziminTightWord j.1) ++ [r + 1] := by
            simp only [S, tightAlphabetString, ← hu, List.append_assoc]
          have hidx_eq : m - 1 - (2 ^ j.1 - 1) = 1 + u.length := by omega
          constructor
          · have hget : S[1 + u.length]'(by omega) = j.1 := by
              have hlen1 : ([r] ++ u).length = 1 + u.length := by
                simp only [List.length_append, List.length_singleton]
              have hS_eq : S = ([r] ++ u) ++ ([j.1] ++ (ziminTightWord j.1 ++ [r + 1])) := by
                rw [h1]; simp only [List.append_assoc]
              have he : S[1 + u.length]'(by omega) =
                  (([r] ++ u) ++ ([j.1] ++ (ziminTightWord j.1 ++ [r + 1])))[1 + u.length]'(by
                    rw [← hS_eq]; omega) := by simp only [hS_eq]
              rw [he, List.getElem_append_right (by omega)]
              have hsub0 : 1 + u.length - ([r] ++ u).length = 0 := by omega
              have hcon0 : ([j.1] ++ (ziminTightWord j.1 ++ [r + 1]))[1 + u.length -
                  ([r] ++ u).length]'(by simp only [hlen1, Nat.sub_self, List.length_append,
                    List.length_singleton]; omega) =
                  ([j.1] ++ (ziminTightWord j.1 ++ [r + 1]))[0]'(by
                    simp only [List.length_append, List.length_singleton]; omega) := by congr 1
              exact hcon0
            have hcon : S[m - 1 - (2 ^ j.1 - 1)]'(by omega) = S[1 + u.length]'(by omega) := by
              congr 1
            exact hcon.trans hget
          · have hext : S.extract (m - 1 - (2 ^ j.1 - 1) + 1) m = ziminTightWord j.1 := by
              have hS_eq : S = ([r] ++ u ++ [j.1]) ++ ziminTightWord j.1 ++ [r + 1] := by
                rw [h1]; simp only [List.append_assoc]
              have hlen_p : ([r] ++ u ++ [j.1]).length = m - 1 - (2 ^ j.1 - 1) + 1 := by
                simp only [List.length_append, List.length_singleton]; omega
              rw [hS_eq, List.extract_eq_take_drop, List.append_assoc,
                List.drop_left' hlen_p,
                List.take_append_of_le_length (l₁ := ziminTightWord j.1)
                  (by rw [length_ziminTightWord]; omega)]
              exact List.take_of_length_le (by rw [length_ziminTightWord]; omega)
            rw [hext]
            exact palindrome_ziminTightWord j.1
        · by_cases hjeq : j.1 = r
          · simp only [idx, hjr, ↓reduceIte]
            simp only [hjeq, ↓reduceIte]
            refine ⟨?_, ?_⟩
            · simp only [S, tightAlphabetString, List.cons_append, List.getElem_cons_zero]
            · rw [hmid_eq]
              exact palindrome_ziminTightWord r
          · have hj_last : j.1 = r + 1 := by omega
            simp only [idx, hjr, ↓reduceIte]
            simp only [hjeq, ↓reduceIte]
            refine ⟨?_, ?_⟩
            · have hlen_p : ([r] ++ ziminTightWord r).length = m := by
                simp only [List.length_append, List.length_singleton, length_ziminTightWord]
                omega
              simp only [S, tightAlphabetString]
              rw [List.getElem_append_right (by omega)]
              simp only [hlen_p, Nat.sub_self, List.getElem_cons_zero, hj_last]
            · have hnil : S.extract (m + 1) m = [] := by
                simp only [List.extract_eq_take_drop, show m - (m + 1) = 0 by omega,
                  List.take_zero]
              rw [hnil]; exact List.Palindrome.nil
      let f : Fin (r + 2) → T.toFinset := fun j =>
        ⟨T[idx j]'(by rw [hT_len]; have := hidx_le j; omega),
          List.mem_toFinset.mpr (List.getElem_mem _)⟩
      have hinj : Function.Injective f := by
        intro j₁ j₂ heq
        have hTeq : T[idx j₁]'(by rw [hT_len]; have := hidx_le j₁; omega) =
            T[idx j₂]'(by rw [hT_len]; have := hidx_le j₂; omega) := congrArg Subtype.val heq
        by_contra hne
        have hidx_ne : idx j₁ ≠ idx j₂ := by
          intro hi_eq
          apply hne
          apply Fin.ext
          have hSe : S[idx j₁]'(hidx_lt j₁) = S[idx j₂]'(hidx_lt j₂) := by congr 1
          rw [(hidx_spec j₁).1, (hidx_spec j₂).1] at hSe
          exact hSe
        have hpalST := (sameManacher_iff_palindrome_extract.mp hT).2
        have hTpal : ∀ j : Fin (r + 2), (T.extract (idx j + 1) m).Palindrome := by
          intro j
          by_cases hlt_m : idx j < m
          · exact (hpalST (idx j + 1) m (by omega) (by omega)).mp (hidx_spec j).2
          · have hnil : T.extract (idx j + 1) m = [] := by
              simp only [List.extract_eq_take_drop, show m - (idx j + 1) = 0 by omega,
                List.take_zero]
            rw [hnil]; exact List.Palindrome.nil
        rcases Nat.lt_or_gt_of_ne hidx_ne with h12 | h21
        · have hnag := nagashita_palindrome_eq hT.symm (n := m) h12 (hidx_le j₂)
            (by rw [hT_len]; omega) (hTpal j₁) (hTpal j₂) hTeq
          have hSeq' := hnag.2.2
          rw [(hidx_spec j₁).1, (hidx_spec j₂).1] at hSeq'
          exact hne (Fin.ext hSeq')
        · have hnag := nagashita_palindrome_eq hT.symm (n := m) h21 (hidx_le j₁)
            (by rw [hT_len]; omega) (hTpal j₂) (hTpal j₁) hTeq.symm
          have hSeq' := hnag.2.2
          rw [(hidx_spec j₂).1, (hidx_spec j₁).1] at hSeq'
          exact hne (Fin.ext hSeq'.symm)
      have hcard := Fintype.card_le_of_injective f hinj
      simpa only [Fintype.card_fin, Fintype.card_coe] using hcard

/-- **Example `ap:ex:alph`** (`main.tex:938-942`):
`S_5 = [3, 0, 1, 0, 2, 0, 1, 0, 4]` (representing `412131215`) has length `9 = 2^{5 - 2} + 1` and
every reconstruction of its Manacher array requires at least `5` distinct symbols. -/
theorem example_tight_alphabet_five :
    tightAlphabetString 5 = [3, 0, 1, 0, 2, 0, 1, 0, 4] ∧
    (tightAlphabetString 5).length = 9 ∧
    ∀ {β : Type*} [DecidableEq β] (T : List β),
      SameManacher (tightAlphabetString 5) T → 5 ≤ T.toFinset.card :=
  ⟨rfl, rfl, fun T hT => tightAlphabetString_min_alphabet (by omega) T hT⟩

/-- **Corollary `cor:alph-size` (Alphabet Size)** (`main.tex:908-919`):
For every `k ≥ 1`, `α(k) = alphaBound k` (equal to `1` for `k = 1` and `2^{k - 2} + 1` for `k ≥ 2`)
is the exact minimal string length whose Manacher array (of length `2 α(k) - 1`) cannot be realized
by any string over fewer than `k` distinct symbols:
1. There exists a string `w : List ℕ` of length `alphaBound k` whose every reconstruction `T`
   (over any alphabet `β`) uses at least `k` distinct symbols.
2. Every string `w : List α` of length `< alphaBound k` admits a reconstruction `T : List ℕ`
   using strictly fewer than `k` distinct symbols. -/
theorem alphabet_size_min_length {k : ℕ} (hk : 1 ≤ k) :
    (∃ w : List ℕ, w.length = alphaBound k ∧
      ∀ {β : Type*} [DecidableEq β] (T : List β), SameManacher w T → k ≤ T.toFinset.card) ∧
    (∀ {α : Type*} [DecidableEq α] (w : List α), w.length < alphaBound k →
      ∃ T : List ℕ, SameManacher w T ∧ T.toFinset.card < k) := by
  refine ⟨⟨tightAlphabetString k, length_tightAlphabetString hk,
      fun T hT => tightAlphabetString_min_alphabet hk T hT⟩, fun {α} _ w hw => ?_⟩
  refine ⟨lexMinReconstruction w, lexMinReconstruction_sameManacher w, ?_⟩
  set S := lexMinReconstruction w
  have hS_len : S.length = w.length := length_lexMinReconstruction w
  by_contra hge
  have hk_le : k ≤ S.toFinset.card := by omega
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      simp only [alphaBound, le_refl, ↓reduceIte] at hw
      have hnil : S = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp only [hnil, List.toFinset_nil, Finset.card_empty] at hk_le
      omega
    | succ r =>
      have hα : alphaBound (r + 1 + 1) = 2 ^ r + 1 := by
        simp only [alphaBound, show ¬ (r + 1 + 1 ≤ 1) by omega, ↓reduceIte,
          show r + 1 + 1 - 2 = r by omega]
      rw [hα] at hw
      have hrg : S.toFinset = Finset.range S.toFinset.card :=
        lexMinReconstruction_toFinset_eq_range w
      have hc_mem : r + 1 ∈ S.toFinset := by rw [hrg, Finset.mem_range]; omega
      have hc_in : r + 1 ∈ S := List.mem_toFinset.mp hc_mem
      have hex_m : ∃ m ∈ List.range S.length, decide (S.getD m 0 = r + 1) = true := by
        rw [List.mem_iff_getElem] at hc_in
        obtain ⟨m, hm, hSm⟩ := hc_in
        exact ⟨m, List.mem_range.mpr hm, decide_eq_true (by
          rw [List.getD_eq_getElem S 0 hm]; exact hSm)⟩
      obtain ⟨m, hm_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex_m)
      have hm_lt : m < S.length := List.mem_range.mp (List.mem_of_find?_eq_some hm_find)
      have hSm : S[m]'hm_lt = r + 1 := by
        have hsome := List.find?_some (p := fun i => decide (S.getD i 0 = r + 1)) hm_find
        simp only [decide_eq_true_eq, List.getD_eq_getElem S 0 hm_lt] at hsome
        exact hsome
      have hfirst : ∀ i (hi : i < m), S[i]'(by omega) ≠ S[m]'hm_lt := by
        intro i hi
        rw [hSm]
        obtain ⟨_, idx_m, hidx_lt, hidx_eq, hprev⟩ := List.find?_eq_some_iff_getElem.mp hm_find
        simp only [List.getElem_range] at hidx_eq
        have hfalse := hprev i (by omega)
        simp only [List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not,
          List.getD_eq_getElem S 0 (by omega : i < S.length)] at hfalse
        exact hfalse
      cases r with
      | zero =>
        have hS0 : S[0]'(by omega) = 0 := lexMinReconstruction_getElem_zero (by omega)
        have hm_pos : 1 ≤ m := by
          by_contra hm0
          have : m = 0 := by omega
          subst this
          rw [hS0] at hSm; omega
        omega
      | succ r' =>
        have hpart1 :=
          (minimal_reconstruction_theorem.{_, 0} (lexMinReconstruction_isLexMin w)).1
        obtain ⟨a, ha1, ham, hzim⟩ := hpart1 m hm_lt (by rw [hSm]; omega) hfirst
        have hlen_z := hzim.length_ge
        have hext_len : (S.extract a m).length = m - a := by
          simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
        rw [hext_len, hSm, show r' + 1 + 1 - 1 = r' + 1 by omega] at hlen_z
        have hpos : 1 ≤ 2 ^ (r' + 1) := Nat.one_le_pow (r' + 1) 2 (by omega)
        omega

/-! ### Theorem `lem:open`: Exact-`k` Reconstruction (Open Problem (3) in I et al., SPIRE 2010) -/

/-- One recoloring step splitting a shared color class of a proper coloring `ψ : G.Coloring ℕ`:
if `(Finset.univ.image ψ).card < Fintype.card V`, increases the number of used colors by exactly
`1` while preserving properness (`main.tex:1022`). -/
private theorem coloring_step_inc {V : Type*} [Fintype V] {G : SimpleGraph V}
    (ψ : G.Coloring ℕ) (hlt : (Finset.univ.image ψ).card < Fintype.card V) :
    ∃ ψ' : G.Coloring ℕ, (Finset.univ.image ψ').card = (Finset.univ.image ψ).card + 1 := by
  classical
  have hnot_inj : ¬ Function.Injective ψ := by
    intro hinj
    have hcard := Finset.card_image_of_injective Finset.univ hinj
    rw [Finset.card_univ] at hcard
    omega
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  obtain ⟨u, v, huv_eq, huv_ne⟩ := hnot_inj
  let fresh : ℕ := (Finset.univ.image ψ).sup id + 1
  have hfresh_not : fresh ∉ Finset.univ.image ψ := by
    intro hmem
    have hle : fresh ≤ (Finset.univ.image ψ).sup id := Finset.le_sup (f := id) hmem
    omega
  let f' : V → ℕ := Function.update ψ u fresh
  have hvalid : ∀ {x y : V}, G.Adj x y → f' x ≠ f' y := by
    intro x y hadj
    by_cases hxu : x = u
    · subst hxu
      have hyu : y ≠ x := hadj.ne.symm
      simp only [f', Function.update_self, Function.update_of_ne hyu]
      intro heq
      exact hfresh_not (heq ▸ Finset.mem_image_of_mem ψ (Finset.mem_univ y))
    · by_cases hyu : y = u
      · subst hyu
        simp only [f', Function.update_self, Function.update_of_ne hxu]
        intro heq
        exact hfresh_not (heq.symm ▸ Finset.mem_image_of_mem ψ (Finset.mem_univ x))
      · simp only [f', Function.update_of_ne hxu, Function.update_of_ne hyu]
        exact ψ.valid hadj
  let ψ' : G.Coloring ℕ := SimpleGraph.Coloring.mk f' hvalid
  have hψ'_apply : ∀ x : V, ψ' x = f' x := fun _ => rfl
  have himg : Finset.univ.image ψ' = insert fresh (Finset.univ.image ψ) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨x, rfl⟩
      rw [hψ'_apply]
      by_cases hxu : x = u
      · subst hxu; left; simp only [f', Function.update_self]
      · right; exact ⟨x, by simp only [f', Function.update_of_ne hxu]⟩
    · rintro (rfl | ⟨x, rfl⟩)
      · exact ⟨u, by rw [hψ'_apply]; simp only [f', Function.update_self]⟩
      · by_cases hxu : x = u
        · subst hxu
          exact ⟨v, by rw [hψ'_apply]; simp only [f', Function.update_of_ne huv_ne.symm, huv_eq]⟩
        · exact ⟨x, by rw [hψ'_apply]; simp only [f', Function.update_of_ne hxu]⟩
  refine ⟨ψ', ?_⟩
  rw [himg, Finset.card_insert_of_notMem hfresh_not]

private theorem open_problem_three_bounds {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : List α) (T : List β)
    (hT : IsFingerprintReconstruction w.length (palindromicFingerprint w) T) :
    (lexMinReconstruction w).toFinset.card ≤ T.toFinset.card ∧
      T.toFinset.card ≤
        Fintype.card (equalityGraph w.length (palindromicFingerprint w)).ConnectedComponent := by
  have hsame : SameManacher w T := isFingerprintReconstruction_iff_sameManacher.mp hT
  have hlo : (lexMinReconstruction w).toFinset.card ≤ T.toFinset.card :=
    (minimal_reconstruction_theorem (lexMinReconstruction_isLexMin w)).2.2 T hsame
  have hhi : T.toFinset.card ≤
      Fintype.card (equalityGraph w.length (palindromicFingerprint w)).ConnectedComponent := by
    let ψ := stringToColoring T hT
    have hTeq : coloringToString ψ = T := by
      apply List.ext_getElem (by rw [length_coloringToString]; exact hsame.length_eq)
      intro i hi1 hi2
      have hi' : i < w.length := by rwa [length_coloringToString] at hi1
      rw [getElem_coloringToString ψ hi', stringToColoring_apply]
    rw [← hTeq, toFinset_coloringToString ψ]
    exact Finset.card_image_le.trans (by rw [Finset.card_univ])
  exact ⟨hlo, hhi⟩

/-- **Theorem `lem:open` (Open problem (3) in I et al., SPIRE 2010)** (`main.tex:1011-1024`):
Given a valid palindromic fingerprint `F = palindromicFingerprint w` of length `n = w.length` and a
target alphabet size `k : ℕ`, a reconstruction `T : List ℕ` of `F` containing exactly `k` distinct
characters exists if and only if
`(lexMinReconstruction w).toFinset.card ≤ k ≤ Fintype.card (equalityGraph n F).ConnectedComponent`
(the minimum alphabet size of `F` and the number of vertices of the restriction graph `G(F)`).
Moreover, no reconstruction over any alphabet type `β` can have strictly fewer than
`(lexMinReconstruction w).toFinset.card` or strictly more than `|V(G(F))|` distinct characters. -/
theorem open_problem_three_reconstruction {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) :
    let F := palindromicFingerprint w
    let kMin := (lexMinReconstruction w).toFinset.card
    let kMax := Fintype.card (equalityGraph w.length F).ConnectedComponent
    ((∃ T : List ℕ, IsFingerprintReconstruction w.length F T ∧ T.toFinset.card = k) ↔
      kMin ≤ k ∧ k ≤ kMax) ∧
    (∀ {β : Type*} [DecidableEq β] (T : List β),
      IsFingerprintReconstruction w.length F T →
      kMin ≤ T.toFinset.card ∧ T.toFinset.card ≤ kMax) := by
  dsimp only
  set F := palindromicFingerprint w
  set kMin := (lexMinReconstruction w).toFinset.card
  set kMax := Fintype.card (equalityGraph w.length F).ConnectedComponent
  refine ⟨⟨fun ⟨T, hT, hcard⟩ => hcard ▸ open_problem_three_bounds w T hT,
    fun ⟨hlo, hhi⟩ => ?_⟩, fun T hT => open_problem_three_bounds w T hT⟩
  have hT0 : IsFingerprintReconstruction w.length F (lexMinReconstruction w) :=
    isFingerprintReconstruction_iff_sameManacher.mpr (lexMinReconstruction_sameManacher w)
  let ψ₀ := stringToColoring (lexMinReconstruction w) hT0
  have hcard0 : (Finset.univ.image ψ₀).card = kMin := by
    have hTeq : coloringToString ψ₀ = lexMinReconstruction w := by
      apply List.ext_getElem
        (by rw [length_coloringToString, length_lexMinReconstruction])
      intro i hi1 hi2
      have hi' : i < w.length := by rwa [length_coloringToString] at hi1
      rw [getElem_coloringToString ψ₀ hi', stringToColoring_apply]
    rw [← toFinset_coloringToString ψ₀, hTeq]
  have hstep : ∀ d, kMin + d ≤ kMax →
      ∃ ψ : (restrictionGraph w.length F).Coloring ℕ,
        (Finset.univ.image ψ).card = kMin + d := by
    intro d
    induction d with
    | zero => intro _; exact ⟨ψ₀, by simpa only [Nat.add_zero] using hcard0⟩
    | succ d ih =>
      intro hd
      obtain ⟨ψ, hψ⟩ := ih (by omega)
      obtain ⟨ψ', hψ'⟩ := coloring_step_inc ψ (by omega)
      exact ⟨ψ', by omega⟩
  obtain ⟨ψ, hψ⟩ := hstep (k - kMin) (by omega)
  refine ⟨coloringToString ψ, coloringToString_isReconstruction ψ, ?_⟩
  rw [toFinset_coloringToString ψ, hψ]
  omega

end Papers.arxiv_2507_13671
