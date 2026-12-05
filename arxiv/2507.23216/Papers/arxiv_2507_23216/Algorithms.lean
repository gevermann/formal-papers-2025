module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayank Deora, Pinakpani Pal, "Efficient
   algorithm for linear diophantine equations in two variables", arXiv:2507.23216,
   https://arxiv.org/abs/2507.23216. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_23216.Defs

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Correctness, Recurrences, and Call-Count Analysis of DEA-R, DEA-OPTD, and DEA-OPTDI

This module proves all algorithmic correctness, recurrence, equivalence, and call-count theorems
from Section 3 of Mayank Deora and Pinakpani Pal, *"Efficient algorithm for linear diophantine
equations in two variables"* (`arXiv:2507.23216`):

* Section 3.1 (`DEA-R`): solvability characterization (`deaR_isSome_iff_gcd_dvd`), correctness
  (`deaR_solves`), unsolvability and terminal gcd (`euclidTerminal_natAbs`,
  `deaR_none_not_solvable`), and early-stopping at the first special index (`deaR_early_stop`).
* Section 3.2 (`DEA-OPTD`): Equation sequence `Eq_seq1` (`deaRVal_at_stop`, `deaRVal_step_eq`),
  back-substitution identity `f(a_{i-1}, a_i) = 1 - Q_i q_{i-1}` (`deaRVal_pred_stop`),
  **Lemma 1** (`lem1`, eq. `eq3`, `deaR_second_order_recurrence`), the piecewise recurrence
  (`receq1`, `deaR_piecewise_recurrence`), soundness of `deaOptd` (`deaOptd_correct`), and exact
  equivalence with `deaR` (`deaOptd_snd_eq_deaR`, `deaOptd_eq_pair_deaR`).
* Section 3.3 (`DEA-OPTDI`): exact functional equivalence `deaOptdi = deaOptd`
  (`deaOptdi_eq_deaOptd`), correctness (`deaOptdi_correct`), and quotient-array specification
  (`deaOptdiForward_quotients`).
* Section 3.4: identical recursion counts for `DEA-R` and `DEA-OPTD`
  (`deaOptdCalls_eq_deaRCalls`), upper bound by the Euclidean algorithm
  (`deaRCalls_le_euclidCalls`, strict when solvable `deaRCalls_lt_euclidCalls_of_gcd_dvd`), and
  logarithmic recursion depth bound (`euclidCalls_log_bound`).

## Main results

* `Papers.arxiv_2507_23216.deaR_isSome_iff_gcd_dvd`, `Papers.arxiv_2507_23216.deaR_solves`
* `Papers.arxiv_2507_23216.deaR_early_stop`
* `Papers.arxiv_2507_23216.deaRVal_pred_stop`
* `Papers.arxiv_2507_23216.deaR_second_order_recurrence` (Lemma 1, `main.tex:179-196`)
* `Papers.arxiv_2507_23216.deaR_piecewise_recurrence` (Equation `receq1`, `main.tex:198-207`)
* `Papers.arxiv_2507_23216.deaOptd_correct`, `Papers.arxiv_2507_23216.deaOptd_snd_eq_deaR`
* `Papers.arxiv_2507_23216.deaOptdi_eq_deaOptd`, `Papers.arxiv_2507_23216.deaOptdi_correct`
* `Papers.arxiv_2507_23216.deaOptdCalls_eq_deaRCalls`,
  `Papers.arxiv_2507_23216.deaRCalls_le_euclidCalls`,
  `Papers.arxiv_2507_23216.euclidCalls_log_bound`
-/

public section

namespace Papers.arxiv_2507_23216

/-! ### Euclidean terminal gcd -/

/-- The magnitude of the terminal Euclidean value equals `gcd(a, b)`. -/
theorem euclidTerminal_natAbs (a b : ℤ) : (euclidTerminal a b).natAbs = Int.gcd a b := by
  induction hb_n : b.natAbs using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases hb : b = 0
    · subst hb
      simp
    · rw [euclidTerminal_of_ne_zero hb, gcd_fmod]
      exact ih (a.fmod b).natAbs (hb_n ▸ natAbs_fmod_lt a hb) b (a.fmod b) rfl

/-- When `b > 0`, the terminal Euclidean value equals `gcd(a, b)` with positive sign (matching the
`b = 0` diagnostic message in Algorithms 1–3, `main.tex:138, 226, 268`). -/
theorem euclidTerminal_eq_gcd_of_pos {a b : ℤ} (hb : 0 < b) :
    euclidTerminal a b = (Int.gcd a b : ℤ) := by
  induction hb_n : b.natAbs using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    have hb0 : b ≠ 0 := ne_of_gt hb
    rw [euclidTerminal_of_ne_zero hb0, gcd_fmod]
    have hnn : 0 ≤ a.fmod b := Int.fmod_nonneg_of_pos a hb
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0, euclidTerminal_zero, Int.gcd_zero_right]
      omega
    · exact ih (a.fmod b).natAbs (hb_n ▸ natAbs_fmod_lt a hb0) hpos rfl

/-- Divisibility by `euclidTerminal a b` is equivalent to divisibility by `gcd(a, b)`. -/
theorem euclidTerminal_dvd_iff (a b c : ℤ) :
    euclidTerminal a b ∣ c ↔ (Int.gcd a b : ℤ) ∣ c := by
  rw [← euclidTerminal_natAbs a b, Int.natAbs_dvd]

/-! ### Section 3.1: DEA-R solvability, correctness, and early stopping -/

private theorem gcd_eq_natAbs_of_fmod_eq_zero {a b : ℤ} (h : a.fmod b = 0) :
    Int.gcd a b = b.natAbs := by
  rw [gcd_fmod, h, Int.gcd_zero_right]

/-- For `b ≠ 0`, `deaR a b c` returns a solution if and only if `gcd(a, b) ∣ c`. -/
theorem deaR_isSome_iff_gcd_dvd {a b c : ℤ} (hb : b ≠ 0) :
    (deaR a b c).isSome ↔ (Int.gcd a b : ℤ) ∣ c := by
  induction hb_n : b.natAbs using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases hmod : (c - a).fmod b = 0
    · rw [deaR_of_fmod_eq_zero hb hmod]
      simp only [Option.isSome_some, true_iff]
      have hbdvd : b ∣ (c - a) := (fmod_eq_zero_iff_dvd (c - a) b).mp hmod
      have hg_a : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left a b
      have hg_b : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right a b
      have hg_sub : (Int.gcd a b : ℤ) ∣ (c - a) := dvd_trans hg_b hbdvd
      have hsum : (Int.gcd a b : ℤ) ∣ (c - a) + a := Int.dvd_add hg_sub hg_a
      simpa using hsum
    · rw [deaR_of_fmod_ne_zero hb hmod]
      by_cases hr : a.fmod b = 0
      · rw [hr, deaR_zero]
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hdvd
        have hgcd : Int.gcd a b = b.natAbs := gcd_eq_natAbs_of_fmod_eq_zero hr
        rw [hgcd, Int.natAbs_dvd] at hdvd
        have hba : b ∣ a := (fmod_eq_zero_iff_dvd a b).mp hr
        exact hmod ((fmod_eq_zero_iff_dvd (c - a) b).mpr (Int.dvd_sub hdvd hba))
      · have hih := ih (a.fmod b).natAbs (hb_n ▸ natAbs_fmod_lt a hb) (a := b) hr rfl
        rw [gcd_fmod, ← hih]
        cases deaR b (a.fmod b) c <;> simp

/-- For `b ≠ 0`, `deaR a b c` returns `none` if and only if `gcd(a, b) ∤ c`. -/
theorem deaR_none_iff {a b c : ℤ} (hb : b ≠ 0) :
    deaR a b c = none ↔ ¬ (Int.gcd a b : ℤ) ∣ c := by
  rw [← deaR_isSome_iff_gcd_dvd hb]
  cases deaR a b c <;> simp

/-- When `deaR a b c = none` (with `b ≠ 0`), `a * x + b * y = c` has no integer solution and the
terminal Euclidean gcd does not divide `c` (Algorithm 1, lines 2–4, `main.tex:137-139`). -/
theorem deaR_none_not_solvable {a b c : ℤ} (hb : b ≠ 0) (hnone : deaR a b c = none) :
    (¬ ∃ x y : ℤ, IsDiophantineSol a b c x y) ∧ ¬ euclidTerminal a b ∣ c := by
  have hndvd : ¬ (Int.gcd a b : ℤ) ∣ c := (deaR_none_iff hb).mp hnone
  refine ⟨?_, ?_⟩
  · rwa [bezout_solvable_iff]
  · rwa [euclidTerminal_dvd_iff]

/-- Whenever `deaR a b c = some y`, `a` divides `c - b * y`. -/
theorem deaR_dvd_sub_mul {a b c y : ℤ} (hy : deaR a b c = some y) : a ∣ (c - b * y) := by
  induction hb_n : b.natAbs using Nat.strong_induction_on generalizing a b y with
  | ind n ih =>
    by_cases hb : b = 0
    · subst hb
      simp at hy
    · by_cases hmod : (c - a).fmod b = 0
      · rw [deaR_of_fmod_eq_zero hb hmod] at hy
        injection hy with hy'
        subst hy'
        have hbdvd : b ∣ (c - a) := (fmod_eq_zero_iff_dvd (c - a) b).mp hmod
        have hmul : b * (c - a).fdiv b = c - a := mul_fdiv_of_dvd hbdvd
        refine ⟨1, ?_⟩
        linarith
      · rw [deaR_of_fmod_ne_zero hb hmod] at hy
        cases hrec : deaR b (a.fmod b) c with
        | none => simp [hrec] at hy
        | some y' =>
          rw [hrec] at hy
          injection hy with hy'
          subst hy'
          have hbdvd' : b ∣ (c - a.fmod b * y') :=
            ih (a.fmod b).natAbs (hb_n ▸ natAbs_fmod_lt a hb) hrec rfl
          have hdiv := Int.mul_fdiv_add_fmod a b
          have hbdvd : b ∣ (c - y' * a) := by
            have heq : c - y' * a = (c - a.fmod b * y') - b * (a.fdiv b * y') := by
              linear_combination y' * hdiv
            rw [heq]
            exact Int.dvd_sub hbdvd' (dvd_mul_right b _)
          have hmul : b * (c - y' * a).fdiv b = c - y' * a := mul_fdiv_of_dvd hbdvd
          refine ⟨y', ?_⟩
          linarith

/-- Soundness of `DEA-R` (Section 3.1, `main.tex:125, 128-155`): whenever `deaR a b c = some y`,
setting `x = (c - b * y) / a` yields an integer solution to `a * x + b * y = c`. -/
theorem deaR_solves {a b c y : ℤ} (hy : deaR a b c = some y) :
    IsDiophantineSol a b c ((c - b * y).fdiv a) y := by
  rw [isDiophantineSol_iff]
  have hdvd : a ∣ (c - b * y) := deaR_dvd_sub_mul hy
  have hmul : a * (c - b * y).fdiv a = c - b * y := mul_fdiv_of_dvd hdvd
  linarith

/-- Whenever `b ≠ 0` and `gcd(a, b) ∣ c`, there exists a unique first special index `i` such that
`IsFirstSpecialIndex a b c i` (Section 3.1, `main.tex:125`). -/
theorem exists_firstSpecialIndex_of_gcd_dvd {a b c : ℤ} (hb : b ≠ 0)
    (hdvd : (Int.gcd a b : ℤ) ∣ c) : ∃ i : ℕ, IsFirstSpecialIndex a b c i := by
  induction hb_n : b.natAbs using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases h0 : InSpecialSet a b 0 c
    · refine ⟨0, (isFirstSpecialIndex_iff a b c 0).mpr ⟨?_, h0, fun j hj => by omega⟩⟩
      simpa using hb
    · have hmod : (c - a).fmod b ≠ 0 := by
        intro hm
        exact h0 ((inSpecialSet_zero_iff_fmod_eq_zero a b c).mpr hm)
      have hr : a.fmod b ≠ 0 := by
        intro hr0
        have hgcd : Int.gcd a b = b.natAbs := gcd_eq_natAbs_of_fmod_eq_zero hr0
        rw [hgcd, Int.natAbs_dvd] at hdvd
        have hba : b ∣ a := (fmod_eq_zero_iff_dvd a b).mp hr0
        exact hmod ((fmod_eq_zero_iff_dvd (c - a) b).mpr (Int.dvd_sub hdvd hba))
      have hdvd' : (Int.gcd b (a.fmod b) : ℤ) ∣ c := by
        rwa [← gcd_fmod]
      obtain ⟨i', hi'⟩ := ih (a.fmod b).natAbs (hb_n ▸ natAbs_fmod_lt a hb) hr hdvd' rfl
      exact ⟨i' + 1, (isFirstSpecialIndex_succ_iff hb i').mpr ⟨h0, hi'⟩⟩

/-- Converse: if `IsFirstSpecialIndex a b c i`, then `b ≠ 0` and `gcd(a, b) ∣ c`. -/
theorem gcd_dvd_of_firstSpecialIndex {a b c : ℤ} {i : ℕ} (hi : IsFirstSpecialIndex a b c i) :
    b ≠ 0 ∧ (Int.gcd a b : ℤ) ∣ c := by
  have hb : b ≠ 0 := by simpa using euclidSeq_ne_zero_of_le hi.ne_zero (Nat.zero_le i)
  refine ⟨hb, ?_⟩
  rw [← gcd_euclidSeq hi.ne_zero]
  have hdvd : euclidSeq a b (i + 1) ∣ (c - euclidSeq a b i) :=
    (inSpecialSet_iff_dvd a b i c).mp hi.mem
  have hsum : (Int.gcd (euclidSeq a b i) (euclidSeq a b (i + 1)) : ℤ) ∣
      (c - euclidSeq a b i) + euclidSeq a b i :=
    Int.dvd_add (dvd_trans (Int.gcd_dvd_right _ _) hdvd) (Int.gcd_dvd_left _ _)
  simpa using hsum

/-- Early-stopping characterization of `DEA-R` (Section 3.1, `main.tex:125`): if `i` is the first
special index (`c ∈ c_{i+1}` and `c ∉ c_{j+1}` for `j < i`), then `DEA-R` executes exactly `i + 1`
recursive calls and returns `(c - a_{i+1}) / a_{i+2}` on the `(i + 1)`-th call. -/
theorem deaR_early_stop {a b c : ℤ} {i : ℕ} (hi : IsFirstSpecialIndex a b c i) :
    deaRCalls a b c = i + 1 ∧
      deaR (euclidSeq a b i) (euclidSeq a b (i + 1)) c =
        some ((c - euclidSeq a b i).fdiv (euclidSeq a b (i + 1))) := by
  refine ⟨?_, ?_⟩
  · induction i generalizing a b with
    | zero =>
      have hb : b ≠ 0 := by simpa using hi.ne_zero
      have hmod : (c - a).fmod b = 0 := (inSpecialSet_zero_iff_fmod_eq_zero a b c).mp hi.mem
      exact deaRCalls_of_fmod_eq_zero hb hmod
    | succ i ih =>
      have hb : b ≠ 0 := by simpa using euclidSeq_ne_zero_of_le hi.ne_zero (Nat.zero_le _)
      obtain ⟨h0, hi'⟩ := (isFirstSpecialIndex_succ_iff hb i).mp hi
      have hmod : (c - a).fmod b ≠ 0 := by
        intro hm
        exact h0 ((inSpecialSet_zero_iff_fmod_eq_zero a b c).mpr hm)
      rw [deaRCalls_of_fmod_ne_zero hb hmod, ih hi']
      omega
  · have hmod : (c - euclidSeq a b i).fmod (euclidSeq a b (i + 1)) = 0 :=
      (inSpecialSet_iff_fmod_eq_zero a b i c).mp hi.mem
    exact deaR_of_fmod_eq_zero hi.ne_zero hmod

/-! ### Section 3.2: Equation sequence, Lemma 1, piecewise recurrence, and DEA-OPTD -/

/-- At every call index `j ≤ i` up to the first special index `i`, `deaR` succeeds and returns
`some (deaRVal a b c j)`. -/
theorem deaR_euclidSeq_eq_some {a b c : ℤ} {i j : ℕ} (hi : IsFirstSpecialIndex a b c i)
    (hj : j ≤ i) :
    deaR (euclidSeq a b j) (euclidSeq a b (j + 1)) c = some (deaRVal a b c j) := by
  have hjne : euclidSeq a b (j + 1) ≠ 0 := euclidSeq_ne_zero_of_le hi.ne_zero hj
  have hdvd : (Int.gcd (euclidSeq a b j) (euclidSeq a b (j + 1)) : ℤ) ∣ c := by
    rw [gcd_euclidSeq hjne]
    exact (gcd_dvd_of_firstSpecialIndex hi).2
  have hsome : (deaR (euclidSeq a b j) (euclidSeq a b (j + 1)) c).isSome :=
    (deaR_isSome_iff_gcd_dvd hjne).mpr hdvd
  cases h : deaR (euclidSeq a b j) (euclidSeq a b (j + 1)) c with
  | none => simp [h] at hsome
  | some v => rw [deaRVal_eq_of_eq_some h]

/-- Base equation of `Eq_seq1` (`main.tex:167-168`): at the stopping index `i`,
`f(a_i, a_{i+1}) = (c - a_i) / a_{i+1}`. -/
theorem deaRVal_at_stop {a b c : ℤ} {i : ℕ} (hi : IsFirstSpecialIndex a b c i) :
    deaRVal a b c i = (c - euclidSeq a b i).fdiv (euclidSeq a b (i + 1)) := by
  have h1 := deaR_euclidSeq_eq_some hi (le_refl i)
  have h2 := (deaR_early_stop hi).2
  rw [h1] at h2
  injection h2

/-- Exact divisibility at the stopping index `i`: `c = a_i + f(a_i, a_{i+1}) * a_{i+1}`. -/
theorem deaRVal_at_stop_mul {a b c : ℤ} {i : ℕ} (hi : IsFirstSpecialIndex a b c i) :
    c = euclidSeq a b i + deaRVal a b c i * euclidSeq a b (i + 1) := by
  rw [deaRVal_at_stop hi]
  have hdvd : euclidSeq a b (i + 1) ∣ (c - euclidSeq a b i) :=
    (inSpecialSet_iff_dvd a b i c).mp hi.mem
  have hmul := mul_fdiv_of_dvd hdvd
  linarith

/-- Recursive equation of `Eq_seq1` (`main.tex:162-166`): for `j < i`,
`f(a_j, a_{j+1}) = (c - f(a_{j+1}, a_{j+2}) * a_j) / a_{j+1}`. -/
theorem deaRVal_step_eq {a b c : ℤ} {i j : ℕ} (hi : IsFirstSpecialIndex a b c i) (hj : j < i) :
    deaRVal a b c j =
      (c - deaRVal a b c (j + 1) * euclidSeq a b j).fdiv (euclidSeq a b (j + 1)) := by
  have hjne : euclidSeq a b (j + 1) ≠ 0 := euclidSeq_ne_zero_of_le hi.ne_zero (le_of_lt hj)
  have hnotmem : ¬ InSpecialSet a b j c := hi.not_mem_lt hj
  have hmod : (c - euclidSeq a b j).fmod (euclidSeq a b (j + 1)) ≠ 0 := by
    intro hm
    exact hnotmem ((inSpecialSet_iff_fmod_eq_zero a b j c).mpr hm)
  have hstep := deaR_of_fmod_ne_zero hjne hmod
  rw [← euclidSeq_add_two_of_ne_zero hjne] at hstep
  have hcur := deaR_euclidSeq_eq_some hi (le_of_lt hj)
  have hnext := deaR_euclidSeq_eq_some hi (Nat.succ_le_of_lt hj)
  rw [hcur, hnext] at hstep
  injection hstep

/-- Exact multiplication form of `Eq_seq1` (`main.tex:162-166`): for `j < i`,
`a_{j+1} * f(a_j, a_{j+1}) = c - f(a_{j+1}, a_{j+2}) * a_j`. -/
theorem deaRVal_step_mul {a b c : ℤ} {i j : ℕ} (hi : IsFirstSpecialIndex a b c i) (hj : j < i) :
    euclidSeq a b (j + 1) * deaRVal a b c j =
      c - deaRVal a b c (j + 1) * euclidSeq a b j := by
  have hjne : euclidSeq a b (j + 1) ≠ 0 := euclidSeq_ne_zero_of_le hi.ne_zero (le_of_lt hj)
  have hnext := deaR_euclidSeq_eq_some hi (Nat.succ_le_of_lt hj)
  have hdvd' : euclidSeq a b (j + 1) ∣
      (c - euclidSeq a b (j + 2) * deaRVal a b c (j + 1)) :=
    deaR_dvd_sub_mul hnext
  have hdiv := euclidSeq_division hjne
  have hdvd : euclidSeq a b (j + 1) ∣ (c - deaRVal a b c (j + 1) * euclidSeq a b j) := by
    have heq :
        c - deaRVal a b c (j + 1) * euclidSeq a b j =
          (c - euclidSeq a b (j + 2) * deaRVal a b c (j + 1)) -
            euclidSeq a b (j + 1) * (euclidQuot a b j * deaRVal a b c (j + 1)) := by
      linear_combination -deaRVal a b c (j + 1) * hdiv
    rw [heq]
    exact Int.dvd_sub hdvd' (dvd_mul_right _ _)
  rw [deaRVal_step_eq hi hj]
  exact mul_fdiv_of_dvd hdvd

/-- Back-substitution identity (Section 3.2, `main.tex:173-177`): when the first special index is
`i + 1`, `f(a_i, a_{i+1}) = 1 - Q * q_i` where `Q = f(a_{i+1}, a_{i+2})`. -/
theorem deaRVal_pred_stop {a b c : ℤ} {i : ℕ} (hi : IsFirstSpecialIndex a b c (i + 1)) :
    deaRVal a b c i = 1 - deaRVal a b c (i + 1) * euclidQuot a b i := by
  have hine : euclidSeq a b (i + 1) ≠ 0 := euclidSeq_ne_zero_of_le hi.ne_zero (Nat.le_succ i)
  have hstep := deaRVal_step_mul hi (Nat.lt_succ_self i)
  have hstop := deaRVal_at_stop_mul hi
  have hdiv := euclidSeq_division hine
  have hmul :
      euclidSeq a b (i + 1) * deaRVal a b c i =
        euclidSeq a b (i + 1) * (1 - deaRVal a b c (i + 1) * euclidQuot a b i) := by
    linear_combination hstep + hstop - deaRVal a b c (i + 1) * hdiv
  exact Int.eq_of_mul_eq_mul_left hine hmul

/-- **Lemma 1** (`\label{lem1}`, eq. `\label{eq3}`, `main.tex:179-196`): under the standing
assumption of Section 3.2 that `i` is the first special index (`IsFirstSpecialIndex a b c i`),
for every `j` with `j + 1 < i` (i.e. `j < i - 1`), the second-order recurrence
`f(a_j, a_{j+1}) = f(a_{j+2}, a_{j+3}) - f(a_{j+1}, a_{j+2}) * q_j` holds. -/
theorem deaR_second_order_recurrence {a b c : ℤ} {i j : ℕ} (hi : IsFirstSpecialIndex a b c i)
    (hj : j + 1 < i) :
    deaRVal a b c j =
      deaRVal a b c (j + 2) - deaRVal a b c (j + 1) * euclidQuot a b j := by
  have hjle : j ≤ i := by omega
  have hjne : euclidSeq a b (j + 1) ≠ 0 := euclidSeq_ne_zero_of_le hi.ne_zero hjle
  have hstep1 := deaRVal_step_mul hi (by omega : j < i)
  have hstep2 := deaRVal_step_mul hi hj
  have hdiv := euclidSeq_division hjne
  have hmul :
      euclidSeq a b (j + 1) * deaRVal a b c j =
        euclidSeq a b (j + 1) *
          (deaRVal a b c (j + 2) - deaRVal a b c (j + 1) * euclidQuot a b j) := by
    linear_combination hstep1 - hstep2 - deaRVal a b c (j + 1) * hdiv
  exact Int.eq_of_mul_eq_mul_left hjne hmul

/-- Piecewise recurrence (Equation `\label{receq1}`, `main.tex:198-207`): combines Lemma 1,
back-substitution, and the stopping value for every `n ≤ i`. -/
theorem deaR_piecewise_recurrence {a b c : ℤ} {i n : ℕ} (hi : IsFirstSpecialIndex a b c i)
    (hn : n ≤ i) :
    deaRVal a b c n =
      if n + 1 < i then
        deaRVal a b c (n + 2) - euclidQuot a b n * deaRVal a b c (n + 1)
      else if n + 1 = i then
        1 - deaRVal a b c i * euclidQuot a b n
      else
        (c - euclidSeq a b i).fdiv (euclidSeq a b (i + 1)) := by
  split_ifs with hlt heq
  · rw [deaR_second_order_recurrence hi hlt]
    ring
  · subst heq
    exact deaRVal_pred_stop hi
  · have hni : n = i := by omega
    subst hni
    exact deaRVal_at_stop hi

/-- Soundness of `DEA-OPTD` (Algorithm 2, `main.tex:217`): whenever `deaOptd a b c = some (x, y)`,
`(x, y)` solves `a * x + b * y = c`. -/
theorem deaOptd_correct {a b c x y : ℤ} (h : deaOptd a b c = some (x, y)) :
    IsDiophantineSol a b c x y := by
  induction hb_n : b.natAbs using Nat.strong_induction_on generalizing a b x y with
  | ind n ih =>
    by_cases hb : b = 0
    · subst hb
      simp at h
    · by_cases hmod : (c - a).fmod b = 0
      · rw [deaOptd_of_fmod_eq_zero hb hmod] at h
        injection h with hp
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        rw [isDiophantineSol_iff]
        have hbdvd : b ∣ (c - a) := (fmod_eq_zero_iff_dvd (c - a) b).mp hmod
        have hmul := mul_fdiv_of_dvd hbdvd
        linarith
      · rw [deaOptd_of_fmod_ne_zero hb hmod] at h
        cases hrec : deaOptd b (a.fmod b) c with
        | none => simp [hrec] at h
        | some p =>
          rcases p with ⟨f₁, f₂⟩
          rw [hrec] at h
          injection h with hp
          rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          have hsol : b * f₁ + a.fmod b * f₂ = c :=
            (isDiophantineSol_iff _ _ _ _ _).mp
              (ih (a.fmod b).natAbs (hb_n ▸ natAbs_fmod_lt a hb) hrec rfl)
          have hdiv := Int.mul_fdiv_add_fmod a b
          rw [isDiophantineSol_iff]
          linear_combination hsol - f₂ * hdiv

/-- Exact agreement between `DEA-OPTD` and `DEA-R`: for all integers `a, b, c`, the second
coordinate returned by `deaOptd` equals the output of `deaR` (and both succeed on the exact same
inputs). -/
theorem deaOptd_snd_eq_deaR (a b c : ℤ) : (deaOptd a b c).map Prod.snd = deaR a b c := by
  induction hb_n : b.natAbs using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases hb : b = 0
    · subst hb
      simp
    · by_cases hmod : (c - a).fmod b = 0
      · rw [deaOptd_of_fmod_eq_zero hb hmod, deaR_of_fmod_eq_zero hb hmod]
        rfl
      · rw [deaOptd_of_fmod_ne_zero hb hmod, deaR_of_fmod_ne_zero hb hmod]
        have hih := ih (a.fmod b).natAbs (hb_n ▸ natAbs_fmod_lt a hb) b (a.fmod b) rfl
        cases hopt : deaOptd b (a.fmod b) c with
        | none =>
          rw [hopt] at hih
          simp [← hih]
        | some p =>
          rcases p with ⟨f₁, f₂⟩
          rw [hopt] at hih
          simp only [Option.map_some] at hih
          rw [← hih]
          simp only [Option.map_some, Option.some.injEq]
          have hsol : b * f₁ + a.fmod b * f₂ = c :=
            (isDiophantineSol_iff _ _ _ _ _).mp (deaOptd_correct hopt)
          have hdiv := Int.mul_fdiv_add_fmod a b
          have hmul : b * (f₁ - f₂ * a.fdiv b) = c - f₂ * a := by
            linear_combination hsol - f₂ * hdiv
          have hdvd : b ∣ (c - f₂ * a) := ⟨f₁ - f₂ * a.fdiv b, hmul.symm⟩
          have hmul' := mul_fdiv_of_dvd hdvd
          exact Int.eq_of_mul_eq_mul_left hb (hmul.trans hmul'.symm)

/-- For `b ≠ 0`, `deaOptd a b c` returns a solution if and only if `gcd(a, b) ∣ c`. -/
theorem deaOptd_isSome_iff_gcd_dvd {a b c : ℤ} (hb : b ≠ 0) :
    (deaOptd a b c).isSome ↔ (Int.gcd a b : ℤ) ∣ c := by
  have hmap : (deaOptd a b c).isSome = ((deaOptd a b c).map Prod.snd).isSome := by
    cases deaOptd a b c <;> rfl
  rw [hmap, deaOptd_snd_eq_deaR]
  exact deaR_isSome_iff_gcd_dvd hb

/-- Exact pair characterization of `DEA-OPTD` (Section 3.2, `main.tex:211`): when `b ≠ 0`,
`gcd(a, b) ∣ c`, and `c ∉ c_1` (so at least one recursive call occurs), `DEA-OPTD` returns
`some (f(a_2, a_3), f(a_1, a_2))`. -/
theorem deaOptd_eq_pair_deaR {a b c : ℤ} (hb : b ≠ 0) (hdvd : (Int.gcd a b : ℤ) ∣ c)
    (h0 : ¬ InSpecialSet a b 0 c) :
    deaOptd a b c = some (deaRVal a b c 1, deaRVal a b c 0) := by
  have hmod : (c - a).fmod b ≠ 0 := by
    intro hm
    exact h0 ((inSpecialSet_zero_iff_fmod_eq_zero a b c).mpr hm)
  obtain ⟨i, hi⟩ := exists_firstSpecialIndex_of_gcd_dvd hb hdvd
  have hi_pos : 1 ≤ i := by
    by_contra hlt
    have hi0 : i = 0 := by omega
    subst hi0
    exact h0 hi.mem
  have hcur : deaR a b c = some (deaRVal a b c 0) := by
    simpa using deaR_euclidSeq_eq_some hi (Nat.zero_le i)
  have hnext : deaR b (a.fmod b) c = some (deaRVal a b c 1) := by
    have h1 := deaR_euclidSeq_eq_some hi hi_pos
    simpa [euclidSeq_two_of_ne_zero hb] using h1
  have hopt_some : (deaOptd a b c).isSome := (deaOptd_isSome_iff_gcd_dvd hb).mpr hdvd
  cases hopt : deaOptd a b c with
  | none => simp [hopt] at hopt_some
  | some p =>
    rcases p with ⟨x, y⟩
    have hy : y = deaRVal a b c 0 := by
      have hsnd := deaOptd_snd_eq_deaR a b c
      rw [hopt, hcur] at hsnd
      simpa using hsnd
    rw [deaOptd_of_fmod_ne_zero hb hmod] at hopt
    cases hrec : deaOptd b (a.fmod b) c with
    | none => simp [hrec] at hopt
    | some q =>
      rcases q with ⟨f₁, f₂⟩
      rw [hrec] at hopt
      injection hopt with hp
      rcases Prod.mk.inj hp with ⟨rfl, _⟩
      have hf₂ : f₂ = deaRVal a b c 1 := by
        have hsnd' := deaOptd_snd_eq_deaR b (a.fmod b) c
        rw [hrec, hnext] at hsnd'
        simpa using hsnd'
      rw [hf₂, hy]

/-! ### Section 3.3: DEA-OPTDI equivalence, correctness, and quotient array -/

private theorem deaOptdiBackward_push (arr : Array ℤ) (q : ℤ) (k : ℕ) (hk : k ≤ arr.size)
    (f₁ f₂ : ℤ) :
    deaOptdiBackward (arr.push q) k f₁ f₂ = deaOptdiBackward arr k f₁ f₂ := by
  induction k generalizing f₁ f₂ with
  | zero => simp
  | succ k ih =>
    simp only [deaOptdiBackward_succ]
    have hlt : k < arr.size := by omega
    have hget : (arr.push q)[k]? = arr[k]? := by
      rw [Array.getElem?_push_lt hlt, Array.getElem?_eq_getElem hlt]
    rw [hget]
    exact ih (by omega) _ _

private theorem deaOptdi_aux (a b c : ℤ) (acc : Array ℤ) :
    (match deaOptdiForward a b c acc with
     | none => none
     | some (a', b', arr) =>
       some (deaOptdiBackward arr arr.size 1 ((c - a').fdiv b'))) =
    (match deaOptd a b c with
     | none => none
     | some (f₁, f₂) => some (deaOptdiBackward acc acc.size f₁ f₂)) := by
  induction hb_n : b.natAbs using Nat.strong_induction_on generalizing a b acc with
  | ind n ih =>
    by_cases hb : b = 0
    · subst hb
      simp
    · by_cases hmod : (c - a).fmod b = 0
      · rw [deaOptdiForward_of_fmod_eq_zero hb hmod acc, deaOptd_of_fmod_eq_zero hb hmod]
      · rw [deaOptdiForward_of_fmod_ne_zero hb hmod acc, deaOptd_of_fmod_ne_zero hb hmod]
        have hih := ih (a.fmod b).natAbs (hb_n ▸ natAbs_fmod_lt a hb) b (a.fmod b)
          (acc.push (a.fdiv b)) rfl
        rw [hih]
        cases deaOptd b (a.fmod b) c with
        | none => rfl
        | some p =>
          rcases p with ⟨f₁, f₂⟩
          simp only [Array.size_push, deaOptdiBackward_succ]
          have hlast : (acc.push (a.fdiv b))[acc.size]? = some (a.fdiv b) := by
            simp
          rw [hlast]
          simp only [Option.getD_some]
          rw [deaOptdiBackward_push acc (a.fdiv b) acc.size (le_refl _)]

/-- Exact equivalence of the iterative `DEA-OPTDI` (Algorithm 3) and recursive `DEA-OPTD`
(Algorithm 2) algorithms (Section 3.3, `main.tex:247-289`). -/
theorem deaOptdi_eq_deaOptd (a b c : ℤ) : deaOptdi a b c = deaOptd a b c := by
  have h := deaOptdi_aux a b c #[]
  cases hfwd : deaOptdiForward a b c #[] with
  | none =>
    rw [deaOptdi_eq_none_of_forward_none hfwd]
    rw [hfwd] at h
    cases hopt : deaOptd a b c with
    | none => rfl
    | some p =>
      rw [hopt] at h
      simp at h
  | some t =>
    rcases t with ⟨a', b', arr⟩
    rw [deaOptdi_eq_some_of_forward_some hfwd]
    rw [hfwd] at h
    cases hopt : deaOptd a b c with
    | none =>
      rw [hopt] at h
      simp at h
    | some p =>
      rcases p with ⟨f₁, f₂⟩
      rw [hopt] at h
      simpa using h

/-- Soundness of `DEA-OPTDI` (Algorithm 3, `main.tex:248-289`): whenever
`deaOptdi a b c = some (x, y)`, `(x, y)` solves `a * x + b * y = c`. -/
theorem deaOptdi_correct {a b c x y : ℤ} (h : deaOptdi a b c = some (x, y)) :
    IsDiophantineSol a b c x y := by
  rw [deaOptdi_eq_deaOptd] at h
  exact deaOptd_correct h

/-- For `b ≠ 0`, `deaOptdi a b c` returns a solution if and only if `gcd(a, b) ∣ c`. -/
theorem deaOptdi_isSome_iff_gcd_dvd {a b c : ℤ} (hb : b ≠ 0) :
    (deaOptdi a b c).isSome ↔ (Int.gcd a b : ℤ) ∣ c := by
  rw [deaOptdi_eq_deaOptd]
  exact deaOptd_isSome_iff_gcd_dvd hb

private theorem deaOptdiForward_quotients_aux {a b c : ℤ} {i : ℕ}
    (hi : IsFirstSpecialIndex a b c i) (acc : Array ℤ) :
    ∃ arr : Array ℤ,
      deaOptdiForward a b c acc = some (euclidSeq a b i, euclidSeq a b (i + 1), arr) ∧
      arr.size = acc.size + i ∧
      (∀ m < acc.size, arr[m]? = acc[m]?) ∧
      (∀ m < i, arr[acc.size + m]? = some (euclidQuot a b m)) := by
  induction i generalizing a b acc with
  | zero =>
    have hb : b ≠ 0 := by simpa using hi.ne_zero
    have hmod : (c - a).fmod b = 0 := (inSpecialSet_zero_iff_fmod_eq_zero a b c).mp hi.mem
    refine ⟨acc, ?_, by simp, fun m _ => rfl, fun m hm => by omega⟩
    simpa using deaOptdiForward_of_fmod_eq_zero hb hmod acc
  | succ i ih =>
    have hb : b ≠ 0 := by simpa using euclidSeq_ne_zero_of_le hi.ne_zero (Nat.zero_le _)
    obtain ⟨h0, hi'⟩ := (isFirstSpecialIndex_succ_iff hb i).mp hi
    have hmod : (c - a).fmod b ≠ 0 := by
      intro hm
      exact h0 ((inSpecialSet_zero_iff_fmod_eq_zero a b c).mpr hm)
    obtain ⟨arr, hfwd, hsize, hpre, hquot⟩ := ih hi' (acc.push (a.fdiv b))
    refine ⟨arr, ?_, ?_, ?_, ?_⟩
    · rw [deaOptdiForward_of_fmod_ne_zero hb hmod acc, hfwd]
      simp [euclidSeq_succ_eq hb]
    · simp only [Array.size_push] at hsize
      omega
    · intro m hm
      have hm' : m < (acc.push (a.fdiv b)).size := by simp; omega
      rw [hpre m hm', Array.getElem?_push_lt hm, Array.getElem?_eq_getElem hm]
    · intro m hm
      match m with
      | 0 =>
        have hlt : acc.size < (acc.push (a.fdiv b)).size := by simp
        rw [Nat.add_zero, hpre acc.size hlt, euclidQuot_zero]
        simp
      | m' + 1 =>
        have hidx : acc.size + (m' + 1) = (acc.push (a.fdiv b)).size + m' := by
          simp; omega
        rw [hidx, hquot m' (by omega), euclidQuot_succ_eq hb]

/-- Specification of the forward loop `floorArray` in `DEA-OPTDI` (Section 3.3,
`main.tex:247, 261`): when `i` is the first special index, `deaOptdiForward a b c #[]` stops at
`(a_i, a_{i+1})` with an array of length `i` storing the exact Euclidean floor quotients
`q_0, …, q_{i-1}`. -/
theorem deaOptdiForward_quotients {a b c : ℤ} {i : ℕ} (hi : IsFirstSpecialIndex a b c i) :
    ∃ arr : Array ℤ,
      deaOptdiForward a b c #[] = some (euclidSeq a b i, euclidSeq a b (i + 1), arr) ∧
      arr.size = i ∧
      ∀ m < i, arr[m]? = some (euclidQuot a b m) := by
  obtain ⟨arr, hfwd, hsize, _, hquot⟩ := deaOptdiForward_quotients_aux hi #[]
  refine ⟨arr, hfwd, by simpa using hsize, fun m hm => by simpa using hquot m hm⟩

/-! ### Section 3.4: Recursive call counts and logarithmic depth bound -/

/-- `DEA-OPTD` and `DEA-R` incur the exact same number of recursive calls on every input
(Section 3.4, `main.tex:294`). -/
theorem deaOptdCalls_eq_deaRCalls (a b c : ℤ) : deaOptdCalls a b c = deaRCalls a b c := by
  induction hb_n : b.natAbs using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases hb : b = 0
    · subst hb
      simp
    · by_cases hmod : (c - a).fmod b = 0
      · rw [deaOptdCalls_of_fmod_eq_zero hb hmod, deaRCalls_of_fmod_eq_zero hb hmod]
      · rw [deaOptdCalls_of_fmod_ne_zero hb hmod, deaRCalls_of_fmod_ne_zero hb hmod,
          ih (a.fmod b).natAbs (hb_n ▸ natAbs_fmod_lt a hb) b (a.fmod b) rfl]

/-- `DEA-R` always incurs at most as many recursive calls as the Euclidean / Extended Euclidean
algorithm (Abstract `main.tex:78`, Section 1 `main.tex:97`, Conclusion `main.tex:384`). -/
theorem deaRCalls_le_euclidCalls (a b c : ℤ) : deaRCalls a b c ≤ euclidCalls a b := by
  induction hb_n : b.natAbs using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases hb : b = 0
    · subst hb
      simp
    · rw [euclidCalls_of_ne_zero hb]
      by_cases hmod : (c - a).fmod b = 0
      · rw [deaRCalls_of_fmod_eq_zero hb hmod]
        omega
      · rw [deaRCalls_of_fmod_ne_zero hb hmod]
        have hih := ih (a.fmod b).natAbs (hb_n ▸ natAbs_fmod_lt a hb) b (a.fmod b) rfl
        omega

/-- `DEA-OPTD` always incurs at most as many recursive calls as the Euclidean / Extended Euclidean
algorithm. -/
theorem deaOptdCalls_le_euclidCalls (a b c : ℤ) : deaOptdCalls a b c ≤ euclidCalls a b := by
  rw [deaOptdCalls_eq_deaRCalls]
  exact deaRCalls_le_euclidCalls a b c

/-- On every solvable input (`b ≠ 0`, `gcd(a, b) ∣ c`), `DEA-R` and `DEA-OPTD` incur strictly
fewer recursive calls than the Euclidean algorithm terminating at `b = 0`. -/
theorem deaRCalls_lt_euclidCalls_of_gcd_dvd {a b c : ℤ} (hb : b ≠ 0)
    (hdvd : (Int.gcd a b : ℤ) ∣ c) : deaRCalls a b c < euclidCalls a b := by
  induction hb_n : b.natAbs using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    rw [euclidCalls_of_ne_zero hb]
    by_cases hmod : (c - a).fmod b = 0
    · rw [deaRCalls_of_fmod_eq_zero hb hmod]
      have hpos : 1 ≤ euclidCalls b (a.fmod b) := by
        by_cases hr : a.fmod b = 0
        · rw [hr, euclidCalls_zero]
        · rw [euclidCalls_of_ne_zero hr]; omega
      omega
    · rw [deaRCalls_of_fmod_ne_zero hb hmod]
      have hr : a.fmod b ≠ 0 := by
        intro hr0
        have hgcd : Int.gcd a b = b.natAbs := gcd_eq_natAbs_of_fmod_eq_zero hr0
        rw [hgcd, Int.natAbs_dvd] at hdvd
        have hba : b ∣ a := (fmod_eq_zero_iff_dvd a b).mp hr0
        exact hmod ((fmod_eq_zero_iff_dvd (c - a) b).mpr (Int.dvd_sub hdvd hba))
      have hdvd' : (Int.gcd b (a.fmod b) : ℤ) ∣ c := by rwa [← gcd_fmod]
      have hih := ih (a.fmod b).natAbs (hb_n ▸ natAbs_fmod_lt a hb) hr hdvd' rfl
      omega

/-- On every unsolvable input (`b ≠ 0`, `gcd(a, b) ∤ c`), `DEA-R` runs until `b = 0` and incurs
the exact same number of recursive calls as the Euclidean algorithm (Section 3.4,
`main.tex:299`). -/
theorem deaRCalls_eq_euclidCalls_of_not_gcd_dvd {a b c : ℤ} (hb : b ≠ 0)
    (hndvd : ¬ (Int.gcd a b : ℤ) ∣ c) : deaRCalls a b c = euclidCalls a b := by
  induction hb_n : b.natAbs using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    have hmod : (c - a).fmod b ≠ 0 := by
      intro hm
      have hbdvd : b ∣ (c - a) := (fmod_eq_zero_iff_dvd (c - a) b).mp hm
      have hsum : (Int.gcd a b : ℤ) ∣ (c - a) + a :=
        Int.dvd_add (dvd_trans (Int.gcd_dvd_right a b) hbdvd) (Int.gcd_dvd_left a b)
      exact hndvd (by simpa using hsum)
    rw [deaRCalls_of_fmod_ne_zero hb hmod, euclidCalls_of_ne_zero hb]
    by_cases hr : a.fmod b = 0
    · rw [hr, deaRCalls_zero, euclidCalls_zero]
    · have hndvd' : ¬ (Int.gcd b (a.fmod b) : ℤ) ∣ c := by rwa [← gcd_fmod]
      rw [ih (a.fmod b).natAbs (hb_n ▸ natAbs_fmod_lt a hb) hr hndvd' rfl]

private theorem two_mul_fmod_lt {a b : ℤ} (hb : 0 < b) (hab : b < a) : 2 * (a.fmod b) < a := by
  have hlt : a.fmod b < b := Int.fmod_lt_of_pos a hb
  by_cases h2 : 2 * b ≤ a
  · omega
  · have hdiv := Int.mul_fdiv_add_fmod a b
    have hnn : 0 ≤ a.fmod b := Int.fmod_nonneg_of_pos a hb
    have hq1 : a.fdiv b = 1 := by nlinarith
    have hmod_eq : a.fmod b = a - b := by nlinarith
    omega

/-- Logarithmic upper bound on the number of Euclidean recursive calls for `a > b > 0`
(Section 1, `main.tex:90`): `euclidCalls a b ≤ 2 * Nat.log2 a.natAbs + 3`. -/
theorem euclidCalls_log_bound {a b : ℤ} (hb : 0 < b) (hab : b < a) :
    euclidCalls a b ≤ 2 * Nat.log2 a.natAbs + 3 := by
  induction ha_n : a.natAbs using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    have hb0 : b ≠ 0 := ne_of_gt hb
    rw [euclidCalls_of_ne_zero hb0]
    have hr_nn : 0 ≤ a.fmod b := Int.fmod_nonneg_of_pos a hb
    have hr_lt_b : a.fmod b < b := Int.fmod_lt_of_pos a hb
    rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
    · rw [← hr0, euclidCalls_zero]
      omega
    · have hr0' : a.fmod b ≠ 0 := ne_of_gt hr_pos
      rw [euclidCalls_of_ne_zero hr0']
      have hr2_nn : 0 ≤ b.fmod (a.fmod b) := Int.fmod_nonneg_of_pos b hr_pos
      have hr2_lt : b.fmod (a.fmod b) < a.fmod b := Int.fmod_lt_of_pos b hr_pos
      rcases eq_or_lt_of_le hr2_nn with hr20 | hr2_pos
      · rw [← hr20, euclidCalls_zero]
        omega
      · have hhalf : 2 * (a.fmod b) < a := two_mul_fmod_lt hb hab
        have hnat_lt : (a.fmod b).natAbs < n := by omega
        have hih := ih (a.fmod b).natAbs hnat_lt hr2_pos hr2_lt rfl
        have h2le : 2 ≤ a.natAbs := by omega
        have hdiv_le : (a.fmod b).natAbs ≤ a.natAbs / 2 := by omega
        have hlog_le : Nat.log2 (a.fmod b).natAbs ≤ Nat.log2 (a.natAbs / 2) := by
          rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
          exact Nat.log_mono_right hdiv_le
        have hlog_a : Nat.log2 a.natAbs = Nat.log2 (a.natAbs / 2) + 1 := by
          rw [Nat.log2_def, ite_eq_left h2le]
        rw [ha_n] at hlog_a hdiv_le hlog_le
        omega

/-- Logarithmic upper bound on the number of recursive calls of `DEA-OPTD` (and `DEA-R`) for
`a > b > 0`. -/
theorem deaOptdCalls_log_bound {a b c : ℤ} (hb : 0 < b) (hab : b < a) :
    deaOptdCalls a b c ≤ 2 * Nat.log2 a.natAbs + 3 :=
  le_trans (deaOptdCalls_le_euclidCalls a b c) (euclidCalls_log_bound hb hab)

end Papers.arxiv_2507_23216
