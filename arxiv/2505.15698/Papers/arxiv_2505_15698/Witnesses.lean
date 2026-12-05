module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahsan Sanaullah, Degui Zhi, Shaojie Zhang,
   "An Efficient Data Structure and Algorithm for Long-Match Query in Run-Length Compressed
   BWT", arXiv:2505.15698, https://arxiv.org/abs/2505.15698. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15698.LongLEM
import Mathlib.Tactic.IntervalCases

/-!
# Concrete Non-Vacuity Witnesses and Formalization-Note Counterexamples

Provides kernel-checked, `native_decide`-free witnesses and Case-1 counterexamples for
`arXiv:2505.15698`:

* `joint_nonvacuity_witness`: simultaneous intended-domain witness on the multi-run compressed
  sentinel text `T = [1, 2, 3, 1, 2, 4, 0]` (`"abcabd$"`, `2 ≤ numRuns T < T.length`) and pattern
  `P = [1, 2, 3, 1, 2, 4]` with threshold `L = 2`, inhabiting `OptBWTRL`, `AugMatchingStats`,
  `RankSelectDS`, `queryLongLEMs`, and `queryLongLEMsWithoutMS`, while also exhibiting a strict
  long LEM `(0, 3, 2)` that is **not** a MEM (`IsLongLEM P T 2 0 3 2 ∧ ¬ IsMEM P T 0 3 2`,
  `main.tex:295`).
* `counterexample_empty_extension_fallback` (`main.tex:281-283`): on `T = [1, 2, 4, 2, 3, 0]`,
  `P = [1, 2, 3]`, `L = 2`, `f = 0`, `P[1..3)` occurs in `T` (nonempty interval) and `P[0..3)`
  does not occur in `T`, yet `P[0..2)` occurs with `MS[0].len = 2 = L`; the repaired
  `queryLongLEMs` outputs both `(0, 0, 2)` and `(1, 3, 2)`.
* `counterexample_run_bound_zero_occ_start` (`main.tex:279, 285`): on `T = [1, 2, 3, 0]`,
  `P = [1, 2, 3]`, `L = 2`, `f = 0`, the SA-interval `[r, r]` of `P[1..3)` has
  `bwtRunsInRange T r r = 1` while `occStartAt P T 2 1 = 0` and `occEndAt P T 2 2 = 0`,
  refuting both literal multiplicative claims `r_P ≤ C * occ_{start, f+1}` and
  `r_P ≤ C * occ_{end, f+L-1}` (repaired sharply by
  `runsInIntervalRange_le_two_mul_nonMatch_add_one`).
-/

public section

namespace Papers.arxiv_2505_15698

open Cslib.Algorithms.Lean.BurrowsWheeler
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary

section Witnesses

/-! ## Helper Lemmas for Concrete Texts -/

/-- If a sentinel-terminated `List ℕ` ends in `0`, then `sentinelChar T hT = 0`. -/
private theorem sentinelChar_eq_zero_of_last_zero {T : List ℕ} (hT : IsSentinelTerminated T)
    (hlast : T[T.length - 1]'(by have := hT.pos_length; omega) = 0) :
    sentinelChar T hT = 0 := by
  have h1 := (bwtLast_eq_sentinel_iff hT (isaVal_lt T hT.pos_length)).mpr
    (saVal_isaVal T hT.pos_length)
  have h2 := getElem_bwtLast_eq hT (isaVal_lt T hT.pos_length)
  simp only [saVal_isaVal T hT.pos_length, ↓reduceIte] at h2
  exact (h2.symm.trans h1).symm.trans hlast

/-- Any sentinel-terminated text of length at least `2` has at least `2` BWT runs. -/
private theorem two_le_numRuns_of_length_ge_two {α : Type*} [LinearOrder α] {T : List α}
    (hT : IsSentinelTerminated T) (hlen : 2 ≤ T.length) : 2 ≤ numRuns T := by
  have h0_lt : 0 < T.length := by omega
  have h1_lt : 1 < T.length := by omega
  let r0 := isaVal T 0
  let r1 := isaVal T 1
  have hr0 : r0 < T.length := isaVal_lt T h0_lt
  have hr1 : r1 < T.length := isaVal_lt T h1_lt
  have hbw0 : (bwtLast T)[r0]'(by rw [length_bwtLast]; exact hr0) = sentinelChar T hT :=
    (bwtLast_eq_sentinel_iff hT hr0).mpr (saVal_isaVal T h0_lt)
  have hbw1 : (bwtLast T)[r1]'(by rw [length_bwtLast]; exact hr1) ≠ sentinelChar T hT := by
    intro heq
    have hs1 : saVal T r1 = 0 := (bwtLast_eq_sentinel_iff hT hr1).mp heq
    rw [saVal_isaVal T h1_lt] at hs1
    omega
  -- Find an adjacent pair `(j - 1, j)` in `bwtLast T` where the symbol changes.
  have hex_change : ∃ j, ∃ hj0 : 0 < j, ∃ hj : j < T.length,
      (bwtLast T)[j - 1]'(by rw [length_bwtLast]; omega) ≠
        (bwtLast T)[j]'(by rw [length_bwtLast]; exact hj) := by
    by_contra hno
    push Not at hno
    have hall : ∀ j (hj : j < T.length),
        (bwtLast T)[j]'(by rw [length_bwtLast]; exact hj) =
          (bwtLast T)[0]'(by rw [length_bwtLast]; exact h0_lt) := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        have hstep := hno (j + 1) (Nat.succ_pos j) hj
        exact hstep.symm.trans (ih (by omega))
    exact hbw1 ((hall r1 hr1).trans ((hall r0 hr0).symm.trans hbw0))
  obtain ⟨j, hj0, hj_lt, hj_ne⟩ := hex_change
  have h0_mem : 0 ∈ runHeads (bwtLast T) := by
    rw [mem_runHeads_iff, length_bwtLast]
    exact ⟨h0_lt, Or.inl rfl⟩
  have hj_mem : j ∈ runHeads (bwtLast T) := by
    rw [mem_runHeads_iff, length_bwtLast]
    refine ⟨hj_lt, Or.inr ?_⟩
    rw [List.getElem?_eq_getElem (by rw [length_bwtLast]; omega),
      List.getElem?_eq_getElem (by rw [length_bwtLast]; exact hj_lt)]
    exact fun h => hj_ne (Option.some.inj h)
  have hnd : (runHeads (bwtLast T)).Nodup := nodup_runHeads (bwtLast T)
  have hsub : ({0, j} : Finset ℕ) ⊆ (runHeads (bwtLast T)).toFinset := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [List.mem_toFinset]
    rcases hx with rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair (by omega), List.toFinset_card_of_nodup hnd,
    ← numRuns_eq_length_runHeads] at hcard
  exact hcard

/-- If two distinct positions `s₁, s₂` satisfy `isaVal T s₁ + 1 = isaVal T s₂` and their BWT
characters coincide, then `numRuns T < T.length` (strict run-length compression). -/
private theorem numRuns_lt_length_of_adj_same_bwt {α : Type*} [LinearOrder α] {T : List α}
    {r : ℕ} (hr1 : r + 1 < T.length)
    (heq : (bwtLast T)[r]'(by rw [length_bwtLast]; omega) =
      (bwtLast T)[r + 1]'(by rw [length_bwtLast]; exact hr1)) :
    numRuns T < T.length := by
  have hnot_mem : r + 1 ∉ runHeads (bwtLast T) := by
    rw [mem_runHeads_iff, length_bwtLast]
    rintro ⟨_, h0 | hne⟩
    · omega
    · rw [Nat.add_sub_cancel, List.getElem?_eq_getElem (by rw [length_bwtLast]; omega),
        List.getElem?_eq_getElem (by rw [length_bwtLast]; exact hr1)] at hne
      exact hne (congrArg some heq)
  have hsub : (runHeads (bwtLast T)).toFinset ⊂ Finset.range T.length := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨r + 1, Finset.mem_range.mpr hr1, fun h => hnot_mem (List.mem_toFinset.mp h)⟩
    · intro x hx
      have hx' := (mem_runHeads_iff (bwtLast T)).mp (List.mem_toFinset.mp hx)
      rw [length_bwtLast] at hx'
      exact Finset.mem_range.mpr hx'.1
  have hcard := Finset.card_lt_card hsub
  rw [List.toFinset_card_of_nodup (nodup_runHeads (bwtLast T)),
    ← numRuns_eq_length_runHeads, Finset.card_range] at hcard
  exact hcard

/-! ## Intended-Domain Joint Non-Vacuity Witness -/

/-- **Intended-domain joint non-vacuity witness**: on the multi-run sentinel text
`T = [1, 2, 3, 1, 2, 4, 0]` (`"abcabd$"`, `2 ≤ numRuns T < T.length`), pattern
`P = [1, 2, 3, 1, 2, 4]`, and threshold `L = 2`:
* `OptBWTRL`, `AugMatchingStats`, and `RankSelectDS` are all inhabited simultaneously;
* `queryLongLEMs` and `queryLongLEMsWithoutMS` output all `L`-long LEMs without duplicates,
  satisfying `Dynamic.spec` validity and exact `3 * occ` dictionary operations with `2 ≤ occ`;
* `(0, 0, 6)` is a long MEM (hence a long LEM), while `(0, 3, 2)` is a **strict long LEM that is
  not a MEM** (`main.tex:295`). -/
theorem joint_nonvacuity_witness :
    let T : List ℕ := [1, 2, 3, 1, 2, 4, 0]
    let P : List ℕ := [1, 2, 3, 1, 2, 4]
    ∃ (hT : IsSentinelTerminated T) (idx : OptBWTRL T hT) (ms : AugMatchingStats idx P)
      (rs : RankSelectDS idx.lFirst),
      2 ≤ numRuns T ∧ numRuns T < T.length ∧
      idx.wordSpace ≤ 40 * numRuns T ∧
      2 ≤ longLEMCount P T 2 ∧
      (IsMEM P T 0 0 6 ∧ IsLongLEM P T 2 0 0 6) ∧
      (IsLongLEM P T 2 0 3 2 ∧ ¬ IsMEM P T 0 3 2) ∧
      (queryLongLEMs idx P ms 2).matchesOut.Nodup ∧
      (0, 0, 6) ∈ (queryLongLEMs idx P ms 2).matchesOut ∧
      (0, 3, 2) ∈ (queryLongLEMs idx P ms 2).matchesOut ∧
      (queryLongLEMs idx P ms 2).ops.length = 3 * longLEMCount P T 2 ∧
      (Dynamic.spec (P.length + T.length) (P.length + 1) (longLEMCount P T 2)).ValidHistory
        (Dictionary.empty (P.length + T.length)) (queryLongLEMs idx P ms 2).ops ∧
      (∀ i i' k, (i, i', k) ∈ (queryLongLEMsWithoutMS idx rs P 2).matchesOut ↔
        IsLongLEM P T 2 i i' k) := by
  let T : List ℕ := [1, 2, 3, 1, 2, 4, 0]
  let P : List ℕ := [1, 2, 3, 1, 2, 4]
  have hT : IsSentinelTerminated T :=
    { pos_length := by decide
      sentinel_lt := fun i hi => by
        have hi6 : i < 6 := hi
        interval_cases i <;> simp [T] }
  have hsent : sentinelChar T hT = 0 := sentinelChar_eq_zero_of_last_zero hT rfl
  have hP : ∀ c ∈ P, c ≠ sentinelChar T hT := by
    intro c hc
    rw [hsent]
    have hmem : c ∈ ([1, 2, 3, 1, 2, 4] : List ℕ) := hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  let idx := buildOptBWTRL T hT
  let ms := AugMatchingStats.ofMatchingStats idx (MatchingStats.ofText P hT.pos_length)
  let rs := RankSelectDS.ofArray idx.lFirst
  have hruns_ge : 2 ≤ numRuns T := two_le_numRuns_of_length_ge_two hT (by decide)
  -- Show `isaVal T 1 + 1 = isaVal T 4` and `bwtLast` agrees there (`= 1`), so `numRuns T < 7`.
  have hruns_lt : numRuns T < T.length := by
    let r1 := isaVal T 1
    let r4 := isaVal T 4
    have hr1 : r1 < T.length := isaVal_lt T (by decide)
    have hr4 : r4 < T.length := isaVal_lt T (by decide)
    have hs1 : saVal T r1 = 1 := saVal_isaVal T (by decide)
    have hs4 : saVal T r4 = 4 := saVal_isaVal T (by decide)
    have hlt_14 : r1 < r4 := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
      · have : saVal T r4 = saVal T r1 := congrArg (saVal T) heq
        omega
      · have hlex := drop_saVal_lt_drop_saVal T hlt hr1
        rw [hs1, hs4] at hlex
        exact absurd hlex (by decide : ¬ (T.drop 4 < T.drop 1))
    have hadj : r1 + 1 = r4 := by
      by_contra hne
      have hmid_lt : r1 + 1 < r4 := by omega
      have hmid_len : r1 + 1 < T.length := by omega
      have h1 := drop_saVal_lt_drop_saVal T (Nat.lt_succ_self r1) hmid_len
      have h2 := drop_saVal_lt_drop_saVal T hmid_lt hr4
      rw [hs1] at h1; rw [hs4] at h2
      have hsm : saVal T (r1 + 1) < 7 := saVal_lt T hmid_len
      generalize saVal T (r1 + 1) = s at h1 h2 hsm
      interval_cases s
      · exact absurd h1 (by decide : ¬ (T.drop 1 < T.drop 0))
      · exact absurd h1 (by decide : ¬ (T.drop 1 < T.drop 1))
      · exact absurd h2 (by decide : ¬ (T.drop 2 < T.drop 4))
      · exact absurd h1 (by decide : ¬ (T.drop 1 < T.drop 3))
      · exact absurd h2 (by decide : ¬ (T.drop 4 < T.drop 4))
      · exact absurd h2 (by decide : ¬ (T.drop 5 < T.drop 4))
      · exact absurd h1 (by decide : ¬ (T.drop 1 < T.drop 6))
    have hbw_eq : (bwtLast T)[r1]'(by rw [length_bwtLast]; exact hr1) =
        (bwtLast T)[r1 + 1]'(by rw [length_bwtLast]; omega) := by
      have hb1 := getElem_bwtLast_eq hT hr1
      have hb4 := getElem_bwtLast_eq hT hr4
      have h1' : (bwtLast T)[r1]'(by rw [length_bwtLast]; exact hr1) = 1 := by
        simp only [hs1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hb1
        exact hb1.trans (by decide : T[0] = 1)
      have h4' : (bwtLast T)[r4]'(by rw [length_bwtLast]; exact hr4) = 1 := by
        simp only [hs4, show (4 : ℕ) ≠ 0 by decide, ↓reduceIte] at hb4
        exact hb4.trans (by decide : T[3] = 1)
      simpa only [hadj] using h1'.trans h4'.symm
    exact numRuns_lt_length_of_adj_same_bwt (by omega) hbw_eq
  -- Concrete long MEM `(0, 0, 6)` and strict non-MEM long LEM `(0, 3, 2)`.
  have hmem006 : IsMEM P T 0 0 6 := by
    rw [isMEM_iff, isExactMatch_iff]
    exact ⟨⟨by decide, by decide, by decide, by decide⟩, Or.inl rfl, Or.inl (by decide)⟩
  have hlem006 : IsLongLEM P T 2 0 0 6 := hmem006.isLongLEM (by decide)
  have hlem032 : IsLongLEM P T 2 0 3 2 := by
    rw [isLongLEM_iff, isLEM_iff, isExactMatch_iff]
    exact ⟨⟨⟨by decide, by decide, by decide, by decide⟩, Or.inl rfl,
      Or.inr (Or.inr (by decide : P[2]? ≠ T[5]?))⟩, by decide⟩
  have hnotmem032 : ¬ IsMEM P T 0 3 2 := by
    rw [isMEM_iff]
    rintro ⟨_, _, h0 | hno⟩
    · exact absurd h0 (by decide)
    · refine hno 0 ?_
      rw [isExactMatch_iff]
      exact ⟨by decide, by decide, by decide, by decide⟩
  have hocc_ge : 2 ≤ longLEMCount P T 2 := by
    rw [longLEMCount_eq]
    have hsub : ({(0, 0, 6), (0, 3, 2)} : Finset (ℕ × ℕ × ℕ)) ⊆ longLEMSet P T 2 := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rw [mem_longLEMSet_iff] <;> assumption
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (by decide)] at hcard
    exact hcard
  have hcorr := queryLongLEMs_correct idx hP ms (by decide : 0 < 2)
  have hcomp := queryLongLEMs_complexity idx hP ms (by decide : 0 < 2)
  have hnoMS := queryLongLEMsWithoutMS_correct idx rs hP (by decide : 0 < 2)
  exact ⟨hT, idx, ms, rs, hruns_ge, hruns_lt, idx.wordSpace_le, hocc_ge,
    ⟨hmem006, hlem006⟩, ⟨hlem032, hnotmem032⟩, hcorr.1,
    (hcorr.2.1 0 0 6).mpr hlem006, (hcorr.2.1 0 3 2).mpr hlem032,
    hcomp.2.2.2.2.2.2.2.1, hcomp.2.2.1, hnoMS.2.1⟩

/-! ## Case-1 Counterexample 1: Empty Extension Branch (`main.tex:281-283`) -/

/-- **Counterexample to the unguarded nonempty-previous-interval assumption (`main.tex:281-283`)**:
on `T = [1, 2, 4, 2, 3, 0]` (`"abxbc$"`), `P = [1, 2, 3]` (`"abc"`), `L = 2`, `f = 0`:
1. `P[1..3) = [2, 3]` occurs in `T` (so the balanced `sa_lcp`-interval of `P[f+1..f+L]` is
   nonempty);
2. `P[0..3) = [1, 2, 3]` does **not** occur in `T` (so extension yields the empty interval);
3. yet `P[0..2) = [1, 2]` occurs in `T` with `maxSuffixLcp P T 0 = 2 = L`, and both `(0, 0, 2)` and
   `(1, 3, 2)` are `2`-long LEMs;
4. invoking the `MS[f].len = L` fallback whenever `P[f..f+L]` is empty (our repaired
   `queryLongLEMs`) outputs both `(0, 0, 2)` and `(1, 3, 2)`. -/
theorem counterexample_empty_extension_fallback :
    let T : List ℕ := [1, 2, 4, 2, 3, 0]
    let P : List ℕ := [1, 2, 3]
    ∃ (hT : IsSentinelTerminated T) (idx : OptBWTRL T hT) (ms : AugMatchingStats idx P),
      (∃ r < T.length, (P.drop 1).take 2 <+: T.drop (saVal T r)) ∧
      (∀ r < T.length, ¬ ((P.drop 0).take 3 <+: T.drop (saVal T r))) ∧
      (∃ r < T.length, (P.drop 0).take 2 <+: T.drop (saVal T r)) ∧
      maxSuffixLcp P T 0 = 2 ∧
      IsLongLEM P T 2 0 0 2 ∧
      IsLongLEM P T 2 1 3 2 ∧
      (0, 0, 2) ∈ (queryLongLEMs idx P ms 2).matchesOut ∧
      (1, 3, 2) ∈ (queryLongLEMs idx P ms 2).matchesOut := by
  let T : List ℕ := [1, 2, 4, 2, 3, 0]
  let P : List ℕ := [1, 2, 3]
  have hT : IsSentinelTerminated T :=
    { pos_length := by decide
      sentinel_lt := fun i hi => by
        have hi5 : i < 5 := hi
        interval_cases i <;> simp [T] }
  have hsent : sentinelChar T hT = 0 := sentinelChar_eq_zero_of_last_zero hT rfl
  have hP : ∀ c ∈ P, c ≠ sentinelChar T hT := by
    intro c hc
    rw [hsent]
    have hmem : c ∈ ([1, 2, 3] : List ℕ) := hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> decide
  let idx := buildOptBWTRL T hT
  let ms := AugMatchingStats.ofMatchingStats idx (MatchingStats.ofText P hT.pos_length)
  have hocc1 : ∃ r < T.length, (P.drop 1).take 2 <+: T.drop (saVal T r) := by
    refine ⟨isaVal T 3, isaVal_lt T (by decide), ?_⟩
    rw [saVal_isaVal T (by decide)]
    exact ⟨[0], by decide⟩
  have hno3 : ∀ r < T.length, ¬ ((P.drop 0).take 3 <+: T.drop (saVal T r)) := by
    intro r hr hpref
    have hs : saVal T r < 6 := saVal_lt T hr
    generalize saVal T r = s at hpref hs
    interval_cases s <;> exact absurd hpref (by decide)
  have hocc0 : ∃ r < T.length, (P.drop 0).take 2 <+: T.drop (saVal T r) := by
    refine ⟨isaVal T 0, isaVal_lt T (by decide), ?_⟩
    rw [saVal_isaVal T (by decide)]
    exact ⟨[4, 2, 3, 0], by decide⟩
  have hms0 : maxSuffixLcp P T 0 = 2 := by
    apply le_antisymm
    · obtain ⟨j, hj, hlcp⟩ := exists_lcpLen_eq_maxSuffixLcp P hT.pos_length 0
      rw [← hlcp]
      by_contra hgt
      have hge3 := List.le_lcpLen_iff.mp (by omega : 3 ≤ List.lcpLen (T.drop j) (P.drop 0))
      have hj6 : j < 6 := hj
      interval_cases j <;> exact absurd hge3 (by decide)
    · have hle := lcpLen_le_maxSuffixLcp P T 0 (j := 0) (by decide)
      have hge2 : 2 ≤ List.lcpLen (P.drop 0) (T.drop 0) :=
        List.le_lcpLen_iff.mpr ⟨by decide, by decide, by decide⟩
      omega
  have hlem002 : IsLongLEM P T 2 0 0 2 := by
    rw [isLongLEM_iff, isLEM_iff, isExactMatch_iff]
    exact ⟨⟨⟨by decide, by decide, by decide, by decide⟩, Or.inl rfl,
      Or.inr (Or.inr (by decide : P[2]? ≠ T[2]?))⟩, by decide⟩
  have hlem132 : IsLongLEM P T 2 1 3 2 := by
    rw [isLongLEM_iff, isLEM_iff, isExactMatch_iff]
    exact ⟨⟨⟨by decide, by decide, by decide, by decide⟩,
      Or.inr (Or.inr (by decide : P[0]? ≠ T[2]?)), Or.inl (by decide)⟩, by decide⟩
  have hcorr := queryLongLEMs_correct idx hP ms (by decide : 0 < 2)
  exact ⟨hT, idx, ms, hocc1, hno3, hocc0, hms0, hlem002, hlem132,
    (hcorr.2.1 0 0 2).mpr hlem002, (hcorr.2.1 1 3 2).mpr hlem132⟩

/-! ## Case-1 Counterexample 2: Missing Additive `+ 1` in Run Bound (`main.tex:279, 285`) -/

/-- **Counterexample to the literal multiplicative run bounds (`main.tex:279, 285`)**:
on `T = [1, 2, 3, 0]` (`"abc$"`), `P = [1, 2, 3]` (`"abc"`), `L = 2`, `f = 0`, the SA-interval
`[r, r]` of `P[1..3) = [2, 3]` satisfies:
* `bwtRunsInRange T r r = 1` (strictly positive);
* `nonMatchCount T r r P[0] = 0`, `occStartAt P T 2 1 = 0`, and `occEndAt P T 2 2 = 0`;
* hence `∀ C, ¬ (bwtRunsInRange T r r ≤ C * occStartAt P T 2 1)` and
  `∀ C, ¬ (bwtRunsInRange T r r ≤ C * occEndAt P T 2 2)`.
The sharp repaired bound `runsInIntervalRange ≤ 2 * nonMatchCount + 1`
(`runsInIntervalRange_le_two_mul_nonMatch_add_one`) holds (`1 ≤ 2 * 0 + 1`) and still sums to
`O(m + occ)` across all `m` pattern positions. -/
theorem counterexample_run_bound_zero_occ_start :
    let T : List ℕ := [1, 2, 3, 0]
    let P : List ℕ := [1, 2, 3]
    IsSentinelTerminated T ∧
      ∃ r < T.length,
        (∀ t < T.length, ((P.drop 1).take 2 <+: T.drop (saVal T t) ↔ r ≤ t ∧ t ≤ r)) ∧
        bwtRunsInRange T r r = 1 ∧
        nonMatchCount T r r 1 = 0 ∧
        occStartAt P T 2 1 = 0 ∧
        occEndAt P T 2 2 = 0 ∧
        (∀ C : ℕ, ¬ (bwtRunsInRange T r r ≤ C * occStartAt P T 2 1)) ∧
        (∀ C : ℕ, ¬ (bwtRunsInRange T r r ≤ C * occEndAt P T 2 2)) := by
  let T : List ℕ := [1, 2, 3, 0]
  let P : List ℕ := [1, 2, 3]
  have hT : IsSentinelTerminated T :=
    { pos_length := by decide
      sentinel_lt := fun i hi => by
        have hi3 : i < 3 := hi
        interval_cases i <;> simp [T] }
  have hsent : sentinelChar T hT = 0 := sentinelChar_eq_zero_of_last_zero hT rfl
  have hP : ∀ c ∈ P, c ≠ sentinelChar T hT := by
    intro c hc
    rw [hsent]
    have hmem : c ∈ ([1, 2, 3] : List ℕ) := hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> decide
  let r := isaVal T 1
  have hr : r < T.length := isaVal_lt T (by decide)
  have hsr : saVal T r = 1 := saVal_isaVal T (by decide)
  have hsa : ∀ t < T.length, ((P.drop 1).take 2 <+: T.drop (saVal T t) ↔ r ≤ t ∧ t ≤ r) := by
    intro t ht
    constructor
    · intro hpref
      have hst : saVal T t < 4 := saVal_lt T ht
      have hseq : saVal T t = 1 := by
        generalize h : saVal T t = s at hpref hst
        interval_cases s
        · exact absurd hpref (by decide)
        · rfl
        · exact absurd hpref (by decide)
        · exact absurd hpref (by decide)
      have htr : t = r := saVal_inj T ht hr (hseq.trans hsr.symm)
      omega
    · rintro ⟨h1, h2⟩
      have htr : t = r := by omega
      subst htr
      rw [hsr]
      exact ⟨[0], by decide⟩
  have hruns : bwtRunsInRange T r r = 1 := by
    rw [bwtRunsInRange_eq]
    have hemp : Finset.Icc (r + 1) r = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.filter_empty, Finset.card_empty]
  have hnm : nonMatchCount T r r 1 = 0 := by
    rw [nonMatchCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht
    rw [Finset.mem_Icc] at ht
    have htr : t = r := by omega
    subst htr
    simp only [hr, ↓reduceDIte, not_not]
    have hbw := getElem_bwtLast_eq hT hr
    simp only [hsr, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hbw
    exact hbw.trans (by decide : T[0] = 1)
  have hstart : occStartAt P T 2 1 = 0 := by
    have h := occStartAt_succ_eq_nonMatchCount hT hP (L := 2) (f := 0) (b := r) (e := r)
      (by decide) (by decide) le_rfl hr hsa
    exact h.trans hnm
  have hend : occEndAt P T 2 2 = 0 := by
    rw [occEndAt_eq_card_lcp_eq P T (L := 2) (f := 0) (by decide) (by decide),
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht heq
    rw [Finset.mem_range] at ht
    have hst : saVal T t < 4 := saVal_lt T ht
    generalize saVal T t = s at heq hst
    interval_cases s
    · have hge3 : 3 ≤ List.lcpLen (P.drop 0) (T.drop 0) :=
        List.le_lcpLen_iff.mpr ⟨by decide, by decide, by decide⟩
      omega
    · have hge2 := List.le_lcpLen_iff.mp (le_of_eq heq.symm)
      exact absurd hge2 (by decide)
    · have hge2 := List.le_lcpLen_iff.mp (le_of_eq heq.symm)
      exact absurd hge2 (by decide)
    · have hge2 := List.le_lcpLen_iff.mp (le_of_eq heq.symm)
      exact absurd hge2 (by decide)
  exact ⟨hT, r, hr, hsa, hruns, hnm, hstart, hend,
    fun C hC => by rw [hruns, hstart, Nat.mul_zero] at hC; omega,
    fun C hC => by rw [hruns, hend, Nat.mul_zero] at hC; omega⟩

end Witnesses

end Papers.arxiv_2505_15698
