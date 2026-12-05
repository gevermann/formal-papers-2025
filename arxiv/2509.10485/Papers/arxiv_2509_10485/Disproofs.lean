module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Alexander Bilokon, "Simultaneous
   Novelty from First-Appearance Times in the Calkin-Wilf Enumeration", arXiv:2509.10485 (v1),
   https://arxiv.org/abs/2509.10485v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10485.SmallValues

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Formal Disproofs and Standing-Hypothesis Non-Vacuity for `arXiv:2509.10485v1`

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
counterexamples and refutations of the false key claims in `main.tex`
(`arXiv:2509.10485v1`), retaining every standing and local hypothesis:

- **Standing-hypothesis non-vacuity**: `standing_hypotheses_nonvacuous` proves on explicit
  intended-domain witnesses (`a = 5`, `n = 6`, `i = 0`, `w = [false, false, false, true, false]`)
  that all standing assumptions on `denomFirstRow`, `denomFirstStart`, `firstApp`, `FPlus`,
  `FMinus`, `mirrorWindow`, and the non-abelian free monoid `SL_2(ℤ)` are jointly inhabited.
- **`lem:coherence(i)` (`main.tex:119`)**: both `FPlus` and `FMinus` fail monotonicity on valid
  interior indices (`FPlus 6 1 = 6 < 21 = FPlus 6 0`; `FMinus 7 1 = -17 < -2 = FMinus 7 0`).
- **`lem:coherence(ii)` (`main.tex:120`)**: neither `FPlus (i + 1) - FPlus i` nor
  `FMinus (i + 1) - FMinus i` admits an `n`-independent upper bound (even in absolute value),
  as Fibonacci depths produce steps `≥ 2 ^ (k - 1)` for all `k ≥ 2`.
- **`lem:coherence(iii)` (`main.tex:121`)**: all four endpoint inequalities fail on valid `n ≥ 2`
  (`FPlus 2 0 = 1 > 0`, `FPlus 6 0 = 21 > 0`, `FMinus 2 0 = -1 < 0`, `FMinus 3 1 = -1 < 0`,
  `FMinus 8 0 = 2 > 0`, and `FPlus 39 37 < 0`).
- **`thm:pairing` (`main.tex:71-79`, `eq:pair`)**: pairing fails at `n = 2` and for every
  `n ∈ {2, ..., 19}`; the claimed equivalence with `levelLocks (n - i) ∧ levelLocks (n + i)`
  also fails both pointwise (`(4, 2)` and `(13, 1)`) and universally for every `n ≥ 3, i ≥ 1`.
- **`sec:monoid` & `eq:pi-def` (`main.tex:92-95, 136-137`)**: the `SL_2(ℤ)` word restatement fails
  both via the faithful Calkin--Wilf word valuation `Rat.calkinWilfVal` and under the literal
  `(2, 1)`-entry maps `firstAppMat21`, `firstAppMat21Rev` (`n = 2` pairing and `n = 6`
  monotonicity).

## Main declarations

- `Papers.arxiv_2509_10485.standing_hypotheses_nonvacuous`
- `Papers.arxiv_2509_10485.not_lem_coherence_i_FPlus`, `not_lem_coherence_i_FMinus`
- `Papers.arxiv_2509_10485.not_lem_coherence_ii_FPlus`, `not_lem_coherence_ii_FMinus`
- `Papers.arxiv_2509_10485.not_lem_coherence_iii_FPlus_zero`,
  `not_lem_coherence_iii_FPlus_end`, `not_lem_coherence_iii_FMinus_zero`,
  `not_lem_coherence_iii_FMinus_end`
- `Papers.arxiv_2509_10485.not_thm_pairing`, `thm_pairing_false_for_le_19`,
  `not_pair_and_locks_of_pos`, `not_pairing_iff_locking_pointwise`
- `Papers.arxiv_2509_10485.not_sec_monoid_pairing`, `not_thm_pairing_mat21`,
  `not_thm_pairing_mat21Rev`, `not_lem_coherence_i_mat21`, `not_lem_coherence_i_mat21Rev`

## Source correspondence

* `main.tex` (`arXiv:2509.10485v1`):
  - `lem:coherence(i)` (`main.tex:119`): `not_lem_coherence_i_FPlus`, `not_lem_coherence_i_FMinus`.
  - `lem:coherence(ii)` (`main.tex:120`): `not_lem_coherence_ii_FPlus`,
    `not_lem_coherence_ii_FMinus`, `not_lem_coherence_ii_FPlus_abs`,
    `not_lem_coherence_ii_FMinus_abs`.
  - `lem:coherence(iii)` (`main.tex:121`): `not_lem_coherence_iii_FPlus_zero`,
    `not_lem_coherence_iii_FPlus_end`, `not_lem_coherence_iii_FMinus_zero`,
    `not_lem_coherence_iii_FMinus_end`.
  - `thm:pairing` & `eq:pair` (`main.tex:71-79`): `not_thm_pairing`, `thm_pairing_false_for_le_19`,
    `not_pair_and_locks_of_pos`, `not_pairing_iff_locking_pointwise`.
  - `sec:monoid` & `eq:pi-def` (`main.tex:92-95, 136-137`): `not_sec_monoid_pairing`,
    `not_thm_pairing_mat21`, `not_thm_pairing_mat21Rev`, `not_lem_coherence_i_mat21`,
    `not_lem_coherence_i_mat21Rev`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2509_10485/README.md` (`## Refuted Key
Results`). Section 5 (`Proof of thm:pairing`, `main.tex:131-134`) is omitted because it depends
strictly on the refuted `lem:coherence` and aims to prove the refuted `thm:pairing`.
-/

public section

namespace Papers.arxiv_2509_10485

open PaperLib

/-! ### Non-Vacuity Witness for All Standing Hypotheses -/

/-- Joint non-vacuity of all standing hypotheses on concrete intended-domain objects:
level `a = 5`, mirror window center `n = 6` with interior step `0 + 1 ≤ 6 - 2`, Calkin--Wilf
stream index `firstApp 5 = 9`, non-trivial window `mirrorWindow 6`, and the non-abelian free
monoid `SL_2(ℤ)` (`cwMatrixL * cwMatrixR ≠ cwMatrixR * cwMatrixL`) with injective word map. -/
theorem standing_hypotheses_nonvacuous :
    (2 ≤ 5 ∧ (denomFirstRow 5).length = 4 ∧
      (denomFirstPrefix 5).length = denomFirstStart 5 ∧ denomFirstStart 5 = 6) ∧
    ((Rat.calkinWilfEnum (firstApp 5)).1.den = 5 ∧ firstApp 5 = 9 ∧ Odd (firstApp 5)) ∧
    (3 ≤ 6 ∧ 0 + 1 ≤ 6 - 2 ∧ ((denomFirstStart 6 : ℤ) : ℤ) ∈ mirrorWindow 6 ∧
      FPlus 6 0 = 21 ∧ FMinus 7 0 = -2) ∧
    (Function.Injective (Matrix.SpecialLinearGroup.cwWordHom ℤ) ∧
      cwMatrixL * cwMatrixR ≠ cwMatrixR * cwMatrixL ∧
      (cwWordSL2 [false, false, false, true, false] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 7) := by
  refine ⟨⟨by omega, by simp, (denomFirstStart_eq_length_denomFirstPrefix (by omega)).symm,
    by rw [denomFirstStart_def]⟩, ?_, ?_, ?_⟩
  · refine ⟨firstApp_den_eq (by omega), firstApp_5, odd_firstApp (by omega)⟩
  · refine ⟨by omega, by omega, ?_, ?_, ?_⟩
    · rw [mem_mirrorWindow_iff]
      norm_num [denomFirstStart_def]
    · rw [FPlus_def, Nat.add_zero, firstApp_6, denomFirstStart_def]
      norm_num
    · rw [FMinus_def, Nat.sub_zero, firstApp_7, denomFirstStart_def]
      norm_num
  · refine ⟨Matrix.SpecialLinearGroup.cwWordHom_injective ℤ, ?_, ?_⟩
    · intro h
      have h00 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℤ ↦
        (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.isValue, cwMatrixL_00, cwMatrixL_01, cwMatrixL_10,
        cwMatrixR_00, cwMatrixR_01, cwMatrixR_10] at h00
      omega
    · rw [show ([false, false, false, true, false] : List Bool) =
        [false] ++ [false] ++ [false] ++ [true] ++ [false] from rfl]
      simp only [cwWordSL2_append, Matrix.SpecialLinearGroup.coe_mul,
        cwWordSL2_singleton_false, cwWordSL2_singleton_true]
      simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Refutation of `lem:coherence(i)`: Monotonicity (`main.tex:119`) -/

/-- Exact counterexample to `lem:coherence(i)` for `FPlus` at `n = 6, i = 0`:
`FPlus 6 1 = 6 < 21 = FPlus 6 0` (`firstApp 6 = 31 > 17 = firstApp 7`). -/
theorem lem_coherence_i_FPlus_counterexample :
    0 + 1 ≤ 6 - 2 ∧ FPlus 6 0 = 21 ∧ FPlus 6 1 = 6 ∧ FPlus 6 1 < FPlus 6 0 := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [FPlus_def, Nat.add_zero, firstApp_6, denomFirstStart_def]; norm_num
  · rw [FPlus_def, show 6 + 1 = 7 by omega, firstApp_7, denomFirstStart_def]; norm_num
  · rw [FPlus_def, FPlus_def, Nat.add_zero, show 6 + 1 = 7 by omega, firstApp_6, firstApp_7,
      denomFirstStart_def]
    norm_num

/-- Refutation of `lem:coherence(i)` (`main.tex:119`) for `FPlus`. -/
theorem not_lem_coherence_i_FPlus :
    ¬ (∀ n : ℕ, 2 ≤ n → ∀ i : ℕ, i + 1 ≤ n - 2 → FPlus n i ≤ FPlus n (i + 1)) := by
  intro h
  have hle := h 6 (by omega) 0 (by omega)
  simp only [Nat.zero_add] at hle
  have hlt := lem_coherence_i_FPlus_counterexample.2.2.2
  omega

/-- Exact counterexample to `lem:coherence(i)` for `FMinus` at `n = 7, i = 0`:
`FMinus 7 1 = -17 < -2 = FMinus 7 0` (`firstApp 6 = 31 > 17 = firstApp 7`). -/
theorem lem_coherence_i_FMinus_counterexample :
    0 + 1 ≤ 7 - 2 ∧ FMinus 7 0 = -2 ∧ FMinus 7 1 = -17 ∧ FMinus 7 1 < FMinus 7 0 := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [FMinus_def, Nat.sub_zero, firstApp_7, denomFirstStart_def]; norm_num
  · rw [FMinus_def, show 7 - 1 = 6 by omega, firstApp_6, denomFirstStart_def]; norm_num
  · rw [FMinus_def, FMinus_def, Nat.sub_zero, show 7 - 1 = 6 by omega, firstApp_6, firstApp_7,
      denomFirstStart_def]
    norm_num

/-- Refutation of `lem:coherence(i)` (`main.tex:119`) for `FMinus`. -/
theorem not_lem_coherence_i_FMinus :
    ¬ (∀ n : ℕ, 2 ≤ n → ∀ i : ℕ, i + 1 ≤ n - 2 → FMinus n i ≤ FMinus n (i + 1)) := by
  intro h
  have hle := h 7 (by omega) 0 (by omega)
  simp only [Nat.zero_add] at hle
  have hlt := lem_coherence_i_FMinus_counterexample.2.2.2
  omega

/-! ### Refutation of `lem:coherence(ii)`: Bounded Step (`main.tex:120`) -/

private lemma nat_lt_two_pow_add_two (m : ℕ) : m < 2 ^ (m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ']
    have h1 : 1 ≤ 2 ^ (m + 2) := Nat.one_le_two_pow
    omega

/-- Refutation of `lem:coherence(ii)` (`main.tex:120`) for `FPlus`: no absolute constant bounds
`FPlus n (i + 1) - FPlus n i` from above independently of `n`. -/
theorem not_lem_coherence_ii_FPlus :
    ¬ (∃ C : ℤ, ∀ n : ℕ, 2 ≤ n → ∀ i : ℕ, i + 1 ≤ n - 2 →
      FPlus n (i + 1) - FPlus n i ≤ C) := by
  rintro ⟨C, hC⟩
  set k := C.natAbs + 3
  have hk : 2 ≤ k := by omega
  obtain ⟨hf3, hstep⟩ := FPlus_fib_step_ge hk
  have hbound := hC (Nat.fib (k + 2)) (by omega) 0 (by omega)
  have hpow : (C.natAbs : ℤ) < (2 ^ (k - 1) : ℤ) := by
    exact_mod_cast (show C.natAbs < 2 ^ (k - 1) by
      rw [show k - 1 = C.natAbs + 2 by omega]
      exact nat_lt_two_pow_add_two C.natAbs)
  have hC_le : C ≤ (C.natAbs : ℤ) := Int.le_natAbs
  linarith

/-- Refutation of `lem:coherence(ii)` (`main.tex:120`) for `|FPlus n (i + 1) - FPlus n i|`. -/
theorem not_lem_coherence_ii_FPlus_abs :
    ¬ (∃ C : ℤ, ∀ n : ℕ, 2 ≤ n → ∀ i : ℕ, i + 1 ≤ n - 2 →
      |FPlus n (i + 1) - FPlus n i| ≤ C) := by
  rintro ⟨C, hC⟩
  exact not_lem_coherence_ii_FPlus ⟨C, fun n hn i hi ↦ (le_abs_self _).trans (hC n hn i hi)⟩

/-- Refutation of `lem:coherence(ii)` (`main.tex:120`) for `FMinus`: no absolute constant bounds
`FMinus n (i + 1) - FMinus n i` from above independently of `n`. -/
theorem not_lem_coherence_ii_FMinus :
    ¬ (∃ C : ℤ, ∀ n : ℕ, 2 ≤ n → ∀ i : ℕ, i + 1 ≤ n - 2 →
      FMinus n (i + 1) - FMinus n i ≤ C) := by
  rintro ⟨C, hC⟩
  set k := C.natAbs + 3
  have hk : 2 ≤ k := by omega
  obtain ⟨hf3, hstep⟩ := FMinus_fib_step_ge hk
  have hbound := hC (Nat.fib (k + 2) + 1) (by omega) 0 (by omega)
  have hpow : (C.natAbs : ℤ) < (2 ^ (k - 1) : ℤ) := by
    exact_mod_cast (show C.natAbs < 2 ^ (k - 1) by
      rw [show k - 1 = C.natAbs + 2 by omega]
      exact nat_lt_two_pow_add_two C.natAbs)
  have hC_le : C ≤ (C.natAbs : ℤ) := Int.le_natAbs
  linarith

/-- Refutation of `lem:coherence(ii)` (`main.tex:120`) for `|FMinus n (i + 1) - FMinus n i|`. -/
theorem not_lem_coherence_ii_FMinus_abs :
    ¬ (∃ C : ℤ, ∀ n : ℕ, 2 ≤ n → ∀ i : ℕ, i + 1 ≤ n - 2 →
      |FMinus n (i + 1) - FMinus n i| ≤ C) := by
  rintro ⟨C, hC⟩
  exact not_lem_coherence_ii_FMinus ⟨C, fun n hn i hi ↦ (le_abs_self _).trans (hC n hn i hi)⟩

/-! ### Refutation of `lem:coherence(iii)`: Two-Sided Hits (`main.tex:121`) -/

/-- Exact counterexample to `FPlus n 0 ≤ 0` (`n = 2` gives `FPlus 2 0 = 1`; `n = 6` gives
`FPlus 6 0 = 21`). -/
theorem lem_coherence_iii_FPlus_zero_counterexamples :
    FPlus 2 0 = 1 ∧ 0 < FPlus 2 0 ∧ FPlus 6 0 = 21 ∧ 0 < FPlus 6 0 := by
  rw [FPlus_def, FPlus_def, Nat.add_zero, Nat.add_zero, firstApp_2, firstApp_6,
    denomFirstStart_def, denomFirstStart_def]
  norm_num

/-- Refutation of `lem:coherence(iii)` (`main.tex:121`): `FPlus n 0 ≤ 0` fails. -/
theorem not_lem_coherence_iii_FPlus_zero : ¬ (∀ n : ℕ, 2 ≤ n → FPlus n 0 ≤ 0) := by
  intro h
  have h2 := h 2 (by omega)
  have hgt := lem_coherence_iii_FPlus_zero_counterexamples.2.1
  omega

/-- Exact counterexample to `0 ≤ FPlus n (n - 2)` at `n = 39`: `FPlus 39 37 < 0`. -/
theorem lem_coherence_iii_FPlus_end_counterexample : FPlus 39 (39 - 2) < 0 := by
  have hfa := firstApp_76_le
  rw [FPlus_def, show 39 + (39 - 2) = 76 by omega, denomFirstStart_def]
  norm_num at *
  omega

/-- Refutation of `lem:coherence(iii)` (`main.tex:121`): `0 ≤ FPlus n (n - 2)` fails. -/
theorem not_lem_coherence_iii_FPlus_end : ¬ (∀ n : ℕ, 2 ≤ n → 0 ≤ FPlus n (n - 2)) := by
  intro h
  have h39 := h 39 (by omega)
  have hlt := lem_coherence_iii_FPlus_end_counterexample
  omega

/-- Exact counterexample to `FMinus n 0 ≤ 0` at `n = 8`: `FMinus 8 0 = 2 > 0`. -/
theorem lem_coherence_iii_FMinus_zero_counterexample : FMinus 8 0 = 2 ∧ 0 < FMinus 8 0 := by
  rw [FMinus_def, Nat.sub_zero, firstApp_8, denomFirstStart_def]
  norm_num

/-- Refutation of `lem:coherence(iii)` (`main.tex:121`): `FMinus n 0 ≤ 0` fails. -/
theorem not_lem_coherence_iii_FMinus_zero : ¬ (∀ n : ℕ, 2 ≤ n → FMinus n 0 ≤ 0) := by
  intro h
  have h8 := h 8 (by omega)
  have hgt := lem_coherence_iii_FMinus_zero_counterexample.2
  omega

/-- Exact counterexamples to `0 ≤ FMinus n (n - 2)` at `n = 2` and `n = 3`:
`FMinus 2 0 = -1 < 0` and `FMinus 3 1 = -1 < 0`. -/
theorem lem_coherence_iii_FMinus_end_counterexamples :
    FMinus 2 (2 - 2) = -1 ∧ FMinus 2 (2 - 2) < 0 ∧
      FMinus 3 (3 - 2) = -1 ∧ FMinus 3 (3 - 2) < 0 := by
  simp only [FMinus_def, show 2 - (2 - 2) = 2 by omega, firstApp_2, denomFirstStart_def]
  norm_num

/-- Refutation of `lem:coherence(iii)` (`main.tex:121`): `0 ≤ FMinus n (n - 2)` fails. -/
theorem not_lem_coherence_iii_FMinus_end : ¬ (∀ n : ℕ, 2 ≤ n → 0 ≤ FMinus n (n - 2)) := by
  intro h
  have h3 := h 3 (by omega)
  have hlt := lem_coherence_iii_FMinus_end_counterexamples.2.2.2
  omega

/-! ### Refutation of `thm:pairing` and Locking Equivalence (`main.tex:71-79`, `eq:pair`) -/

/-- Direct refutation of `thm:pairing` (`main.tex:71-79`) at `n = 2`: `i ≤ 0` forces `i = 0`,
but `firstApp 2 = 1 ≠ 0 = denomFirstStart 2`. -/
theorem not_thm_pairing_at_2 :
    ¬ (∃ i : ℕ, i ≤ 2 - 2 ∧
      firstApp (2 + i) = denomFirstStart 2 + i ∧
      firstApp (2 - i) = denomFirstStart 2 - i) := by
  rintro ⟨i, hi, hplus, _⟩
  have hi0 : i = 0 := by omega
  subst hi0
  rw [Nat.add_zero, firstApp_2, denomFirstStart_of_le_two (by omega)] at hplus
  omega

/-- Global refutation of `thm:pairing` (`main.tex:71-79`, `eq:pair`). -/
theorem not_thm_pairing :
    ¬ (∀ n : ℕ, 2 ≤ n → ∃ i : ℕ, i ≤ n - 2 ∧
      firstApp (n + i) = denomFirstStart n + i ∧
      firstApp (n - i) = denomFirstStart n - i) := by
  intro h
  exact not_thm_pairing_at_2 (h 2 (by omega))

private def firstAppSmallTable : ℕ → ℕ
  | 2 => 1
  | 3 => 3
  | 4 => 7
  | 5 => 9
  | 6 => 31
  | 7 => 17
  | 8 => 19
  | 9 => 33
  | 10 => 37
  | 11 => 35
  | 12 => 43
  | 13 => 41
  | 14 => 67
  | 15 => 71
  | 16 => 91
  | 17 => 75
  | 18 => 73
  | 19 => 81
  | _ => 0

private lemma firstApp_eq_firstAppSmallTable {d : ℕ} (hd1 : 2 ≤ d) (hd2 : d ≤ 19) :
    firstApp d = firstAppSmallTable d := by
  interval_cases d <;>
    simp [firstAppSmallTable, firstApp_2, firstApp_3, firstApp_4, firstApp_5, firstApp_6,
      firstApp_7, firstApp_8, firstApp_9, firstApp_10, firstApp_11, firstApp_12, firstApp_13,
      firstApp_14, firstApp_15, firstApp_16, firstApp_17, firstApp_18, firstApp_19]

private def checkRow (n : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 =>
    decide (firstAppSmallTable (n - i) ≠ (n - 2) * (n - 1) / 2 - i) && checkRow n i

private lemma checkRow_spec {n k i : ℕ} (hi : i < k) (h : checkRow n k = true) :
    firstAppSmallTable (n - i) ≠ (n - 2) * (n - 1) / 2 - i := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hlt : i < k
    · exact ih hlt h.2
    · have : i = k := by omega
      subst this
      exact h.1

private lemma checkRow_range_all :
    ∀ n : ℕ, 2 ≤ n → n ≤ 19 → n ≠ 4 → n ≠ 6 → checkRow n (n - 1) = true := by
  intro n hn2 hn19 hn4 hn6
  interval_cases n <;> first | contradiction | decide

/-- Refutation of `thm:pairing` across every `n ∈ {2, ..., 19}`: no `i ∈ {0, ..., n - 2}`
satisfies both equations of `eq:pair`. -/
theorem thm_pairing_false_for_le_19 :
    ∀ n : ℕ, 2 ≤ n → n ≤ 19 →
      ¬ (∃ i : ℕ, i ≤ n - 2 ∧
        firstApp (n + i) = denomFirstStart n + i ∧
        firstApp (n - i) = denomFirstStart n - i) := by
  intro n hn2 hn19 ⟨i, hi, hplus, hminus⟩
  have hsub1 : 2 ≤ n - i := by omega
  have hsub2 : n - i ≤ 19 := by omega
  rw [firstApp_eq_firstAppSmallTable hsub1 hsub2, denomFirstStart_def] at hminus
  by_cases hn4 : n = 4
  · subst hn4
    have hi_le : i ≤ 2 := by omega
    interval_cases i
    · simp [firstAppSmallTable] at hminus
    · simp [firstAppSmallTable] at hminus
    · simp [denomFirstStart_def, firstApp_6] at hplus
  · by_cases hn6 : n = 6
    · subst hn6
      have hi_le : i ≤ 4 := by omega
      interval_cases i
      · simp [firstAppSmallTable] at hminus
      · simp [denomFirstStart_def, firstApp_7] at hplus
      · simp [firstAppSmallTable] at hminus
      · simp [firstAppSmallTable] at hminus
      · simp [firstAppSmallTable] at hminus
    · exact checkRow_spec (by omega) (checkRow_range_all n hn2 hn19 hn4 hn6) hminus

/-- Algebraic obstruction to the locking equivalence (`main.tex:78`): for every `n ≥ 3` and
`i ≥ 1`, `firstApp (n + i) = denomFirstStart n + i` implies `¬ levelLocks (n + i)`. -/
theorem not_pair_and_locks_of_pos {n i : ℕ} (hn : 3 ≤ n) (hi : 1 ≤ i)
    (hplus : firstApp (n + i) = denomFirstStart n + i) : ¬ levelLocks (n + i) := by
  rw [levelLocks_iff]
  rintro ⟨_, hlock⟩
  have hlt := denomFirstStart_shift_add hn hi
  omega

/-- Pointwise counterexamples to the locking equivalence (`main.tex:78`):
at `(n, i) = (4, 2)` the minus-pairing equation holds while `¬ levelLocks 2`;
at `(n, i) = (13, 1)` the plus-pairing equation holds while `¬ levelLocks 14`. -/
theorem not_pairing_iff_locking_pointwise :
    (2 ≤ 4 - 2 ∧ firstApp (4 - 2) = denomFirstStart 4 - 2 ∧ ¬ levelLocks (4 - 2)) ∧
      (1 ≤ 13 - 2 ∧ firstApp (13 + 1) = denomFirstStart 13 + 1 ∧ ¬ levelLocks (13 + 1)) := by
  refine ⟨⟨by omega, ?_, ?_⟩, ⟨by omega, ?_, ?_⟩⟩
  · rw [show 4 - 2 = 2 by omega, firstApp_2, denomFirstStart_def]
  · rw [show 4 - 2 = 2 by omega]
    exact not_levelLocks_of_mod_four (by omega) (Or.inr rfl)
  · rw [show 13 + 1 = 14 by omega, firstApp_14, denomFirstStart_def]
  · exact not_pair_and_locks_of_pos (by omega) (by omega)
      (by rw [show 13 + 1 = 14 by omega, firstApp_14, denomFirstStart_def])

/-! ### Refutation of `sec:monoid` Restatement and Literal Matrix `(2, 1)` Variants -/

/-- Refutation of `sec:monoid` (`main.tex:136-137`) under the faithful Calkin--Wilf free-monoid
encoding (`Rat.calkinWilfVal w = Rat.calkinWilfEnum (Nat.lengthLexRank w)`): there is no witness
word `w` realizing pairing around `n = 2`. -/
theorem not_sec_monoid_pairing :
    ¬ (∀ n : ℕ, 2 ≤ n → ∃ i : ℕ, i ≤ n - 2 ∧
      (∃ wPlus : List Bool,
        (Rat.calkinWilfVal wPlus).1.den = n + i ∧
        (∀ u : List Bool, (Rat.calkinWilfVal u).1.den = n + i →
          Nat.lengthLexRank wPlus ≤ Nat.lengthLexRank u) ∧
        Nat.lengthLexRank wPlus = denomFirstStart n + i) ∧
      (∃ wMinus : List Bool,
        (Rat.calkinWilfVal wMinus).1.den = n - i ∧
        (∀ u : List Bool, (Rat.calkinWilfVal u).1.den = n - i →
          Nat.lengthLexRank wMinus ≤ Nat.lengthLexRank u) ∧
        Nat.lengthLexRank wMinus = denomFirstStart n - i)) := by
  intro h
  obtain ⟨i, hi, ⟨wPlus, hpDen, hpMin, hpRank⟩, ⟨wMinus, hmDen, hmMin, hmRank⟩⟩ := h 2 (by omega)
  have hpEq : firstApp (2 + i) = Nat.lengthLexRank wPlus := by
    apply le_antisymm
    · exact firstApp_le (by rw [← Rat.calkinWilfVal_eq_calkinWilfEnum]; exact hpDen)
    · have hspec : (Rat.calkinWilfVal (Nat.ofLengthLexRank (firstApp (2 + i)))).1.den = 2 + i := by
        rw [Rat.calkinWilfVal_eq_calkinWilfEnum, Nat.lengthLexRank_ofLengthLexRank]
        exact firstApp_den_eq (by omega)
      simpa using hpMin _ hspec
  have hmEq : firstApp (2 - i) = Nat.lengthLexRank wMinus := by
    apply le_antisymm
    · exact firstApp_le (by rw [← Rat.calkinWilfVal_eq_calkinWilfEnum]; exact hmDen)
    · have hspec : (Rat.calkinWilfVal (Nat.ofLengthLexRank (firstApp (2 - i)))).1.den = 2 - i := by
        rw [Rat.calkinWilfVal_eq_calkinWilfEnum, Nat.lengthLexRank_ofLengthLexRank]
        exact firstApp_den_eq (by omega)
      simpa using hmMin _ hspec
  exact not_thm_pairing_at_2 ⟨i, hi, hpEq.trans hpRank, hmEq.trans hmRank⟩

/-- Refutation of `thm:pairing` under the literal `(w)_{21}` definition `firstAppMat21`
(`main.tex:92-95`, `eq:pi-def`): fails at `n = 2` since `firstAppMat21 2 = 3 ≠ 0`. -/
theorem not_thm_pairing_mat21 :
    ¬ (∀ n : ℕ, 2 ≤ n → ∃ i : ℕ, i ≤ n - 2 ∧
      firstAppMat21 (n + i) = denomFirstStart n + i ∧
      firstAppMat21 (n - i) = denomFirstStart n - i) := by
  intro h
  obtain ⟨i, hi, hplus, _⟩ := h 2 (by omega)
  have hi0 : i = 0 := by omega
  subst hi0
  rw [Nat.add_zero, firstAppMat21_2, denomFirstStart_of_le_two (by omega)] at hplus
  omega

/-- Refutation of `thm:pairing` under the reversed literal `(w)_{21}` definition
`firstAppMat21Rev` (`main.tex:92-95`, `eq:pi-def`): fails at `n = 2` since
`firstAppMat21Rev 2 = 3 ≠ 0`. -/
theorem not_thm_pairing_mat21Rev :
    ¬ (∀ n : ℕ, 2 ≤ n → ∃ i : ℕ, i ≤ n - 2 ∧
      firstAppMat21Rev (n + i) = denomFirstStart n + i ∧
      firstAppMat21Rev (n - i) = denomFirstStart n - i) := by
  intro h
  obtain ⟨i, hi, hplus, _⟩ := h 2 (by omega)
  have hi0 : i = 0 := by omega
  subst hi0
  rw [Nat.add_zero, firstAppMat21Rev_2, denomFirstStart_of_le_two (by omega)] at hplus
  omega

/-- Refutation of `lem:coherence(i)` monotonicity under `firstAppMat21`:
at `n = 6, i = 0`, `firstAppMat21 6 = 63 > 33 ≥ firstAppMat21 7`. -/
theorem not_lem_coherence_i_mat21 :
    ¬ (∀ n : ℕ, 2 ≤ n → ∀ i : ℕ, i + 1 ≤ n - 2 →
      ((firstAppMat21 (n + i) : ℤ) - ((denomFirstStart n : ℤ) + (i : ℤ))) ≤
        ((firstAppMat21 (n + (i + 1)) : ℤ) - ((denomFirstStart n : ℤ) + ((i + 1 : ℕ) : ℤ)))) := by
  intro h
  have hle := h 6 (by omega) 0 (by omega)
  simp only [Nat.add_zero, Nat.zero_add, show 6 + 1 = 7 by omega] at hle
  have h6 := firstAppMat21_6
  have h7 := firstAppMat21_7_le
  omega

/-- Refutation of `lem:coherence(i)` monotonicity under `firstAppMat21Rev`:
at `n = 6, i = 0`, `firstAppMat21Rev 6 = 63 > 33 ≥ firstAppMat21Rev 7`. -/
theorem not_lem_coherence_i_mat21Rev :
    ¬ (∀ n : ℕ, 2 ≤ n → ∀ i : ℕ, i + 1 ≤ n - 2 →
      ((firstAppMat21Rev (n + i) : ℤ) - ((denomFirstStart n : ℤ) + (i : ℤ))) ≤
        ((firstAppMat21Rev (n + (i + 1)) : ℤ) -
          ((denomFirstStart n : ℤ) + ((i + 1 : ℕ) : ℤ)))) := by
  intro h
  have hle := h 6 (by omega) 0 (by omega)
  simp only [Nat.add_zero, Nat.zero_add, show 6 + 1 = 7 by omega] at hle
  have h6 := firstAppMat21Rev_6
  have h7 := firstAppMat21Rev_7_le
  omega

end Papers.arxiv_2509_10485
