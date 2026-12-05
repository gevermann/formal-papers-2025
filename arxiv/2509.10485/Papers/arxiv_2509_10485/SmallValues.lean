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

public import Papers.arxiv_2509_10485.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact First-Appearance Values, Fibonacci Step Bounds, and Matrix Entry Analysis

This module computes exact values and sharp bounds needed to evaluate and test the claims of
`arXiv:2509.10485v1` (`main.tex`):

- Exact values `firstApp d` for `d = 2, ..., 19`, plus `firstApp 76 ≤ 595`,
  `(Rat.calkinWilfEnum (firstApp 5) : ℚ) = 3 / 5`, and `Nat.fusc 127 = 7`.
- Unbounded Fibonacci-step growth for both `FPlus` and `FMinus`: for every `k ≥ 2`, letting
  `f = Nat.fib (k + 2)`, we prove `FPlus f 1 - FPlus f 0 ≥ (2 ^ (k - 1) : ℤ)` and
  `FMinus (f + 1) 1 - FMinus (f + 1) 0 ≥ (2 ^ (k - 1) : ℤ)`.
- Verification of Section 2 (`main.tex:92-95`, `eq:pi-def`) matrix discrepancies: `cwWordSL2 []`
  and `cwWordSL2 [true]` have `(2, 1)`-entry `0`, `[false]` and `[false, true]` both give
  `(1, 1)`-to-`(2, 1)` ratio `1 / 1`, the true Calkin--Wilf fraction comes from summing columns via
  `cwWordSL2Rev`, and even the literal `(2, 1)`-entry maps satisfy `firstAppMat21 2 = 3`,
  `firstAppMat21Rev 2 = 3`, `firstAppMat21 6 = 63`, `firstAppMat21Rev 6 = 63`,
  `firstAppMat21 7 ≤ 33`, and `firstAppMat21Rev 7 ≤ 33`.

## Main declarations

- `Papers.arxiv_2509_10485.firstApp_2` through `firstApp_19`, `firstApp_76_le`,
  `calkinWilfEnum_firstApp_5`, `fusc_127_eq_seven`.
- `Papers.arxiv_2509_10485.FPlus_fib_step_ge`, `FMinus_fib_step_ge`.
- `Papers.arxiv_2509_10485.cwWordSL2_nil_10`, `cwWordSL2_true_10`,
  `cwWordSL2_one_one_collision`, `cwWordSL2Rev_calkinWilfEnum`, `firstAppMat21_2`,
  `firstAppMat21Rev_2`, `firstAppMat21_6`, `firstAppMat21Rev_6`, `firstAppMat21_7_le`,
  `firstAppMat21Rev_7_le`.

## Source correspondence

* `main.tex` (`arXiv:2509.10485v1`):
  - `main.tex:69` (remark on `1/a`): `calkinWilfEnum_firstApp_5`.
  - `eq:pi-def` (`main.tex:92-95`): `cwWordSL2_nil_10`, `cwWordSL2_true_10`,
    `cwWordSL2_one_one_collision`, `cwWordSL2Rev_calkinWilfEnum`, `firstAppMat21_2`,
    `firstAppMat21Rev_2`, `firstAppMat21_6`, `firstAppMat21Rev_6`, `firstAppMat21_7_le`,
    `firstAppMat21Rev_7_le`.
  - `lem:coherence(ii)` (`main.tex:120`): `FPlus_fib_step_ge`, `FMinus_fib_step_ge`.

## Formalization Notes

See `README.md#formalization-notes` for full documentation.
-/

public section

namespace Papers.arxiv_2509_10485

open PaperLib

/-! ### Structural Evaluation of `Nat.fusc` and Exact `firstApp` Values -/

private def fuscPairFuel : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 1)
  | fuel + 1, n =>
    if n = 0 then (0, 1)
    else
      let p := fuscPairFuel fuel (n / 2)
      if n % 2 = 0 then (p.1, p.1 + p.2) else (p.1 + p.2, p.2)

private lemma fuscPairFuel_eq {fuel n : ℕ} (hn : n < 2 ^ fuel) :
    fuscPairFuel fuel n = (Nat.fusc n, Nat.fusc (n + 1)) := by
  induction fuel generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0
    simp [fuscPairFuel]
  | succ fuel ih =>
    by_cases h0 : n = 0
    · subst h0
      simp [fuscPairFuel]
    · have hhalf : n / 2 < 2 ^ fuel := by rw [pow_succ'] at hn; omega
      have hrec := ih hhalf
      rw [fuscPairFuel]
      simp only [h0, ↓reduceIte, hrec]
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 2 * m / 2 = m := by omega
        have hmod : 2 * m % 2 = 0 := by omega
        simp only [hm, hmod, ↓reduceIte, Nat.fusc_two_mul, Nat.fusc_two_mul_add_one]
      · have hm : (2 * m + 1) / 2 = m := by omega
        have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
        have hsucc : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        simp only [hm, hmod, ↓reduceIte, hsucc, Nat.fusc_two_mul_add_one, Nat.fusc_two_mul]

private lemma fusc_eq_fuscPairFuel {fuel n : ℕ} (hn : n < 2 ^ fuel) :
    Nat.fusc n = (fuscPairFuel fuel n).1 := by
  rw [fuscPairFuel_eq hn]

private lemma firstApp_eq_of_fin {d m : ℕ} (hd : 1 ≤ d) (hm : m ≤ 100)
    (hval : (fuscPairFuel 7 (m + 2)).1 = d)
    (hmin : ∀ k : Fin m, (fuscPairFuel 7 (k.1 + 2)).1 ≠ d) : firstApp d = m := by
  rw [firstApp_eq_iff hd]
  refine ⟨?_, ?_⟩
  · rw [fusc_eq_fuscPairFuel (fuel := 7) (by omega), hval]
  · intro k hk
    rw [fusc_eq_fuscPairFuel (fuel := 7) (by omega)]
    exact hmin ⟨k, hk⟩

/-- Exact value `firstApp 2 = 1`. -/
@[simp, grind =]
theorem firstApp_2 : firstApp 2 = 1 :=
  firstApp_eq_of_fin (by omega) (by omega) (by decide) (by decide)

/-- Exact value `firstApp 3 = 3`. -/
@[simp, grind =]
theorem firstApp_3 : firstApp 3 = 3 :=
  firstApp_eq_of_fin (by omega) (by omega) (by decide) (by decide)

/-- Exact value `firstApp 4 = 7`. -/
@[simp, grind =]
theorem firstApp_4 : firstApp 4 = 7 :=
  firstApp_eq_of_fin (by omega) (by omega) (by decide) (by decide)

/-- Exact value `firstApp 5 = 9`. -/
@[simp, grind =]
theorem firstApp_5 : firstApp 5 = 9 :=
  firstApp_eq_of_fin (by omega) (by omega) (by decide) (by decide)

/-- Exact value `firstApp 6 = 31`. -/
@[simp, grind =]
theorem firstApp_6 : firstApp 6 = 31 :=
  firstApp_eq_of_fin (by omega) (by omega) (by decide) (by decide)

/-- Exact value `firstApp 7 = 17`. -/
@[simp, grind =]
theorem firstApp_7 : firstApp 7 = 17 :=
  firstApp_eq_of_fin (by omega) (by omega) (by decide) (by decide)

/-- Exact value `firstApp 8 = 19`. -/
@[simp, grind =]
theorem firstApp_8 : firstApp 8 = 19 :=
  firstApp_eq_of_fin (by omega) (by omega) (by decide) (by decide)

/-- Exact value `firstApp 9 = 33`. -/
@[simp, grind =]
theorem firstApp_9 : firstApp 9 = 33 :=
  firstApp_eq_of_fin (by omega) (by omega) (by decide) (by decide)

/-- Exact value `firstApp 10 = 37`. -/
@[simp, grind =]
theorem firstApp_10 : firstApp 10 = 37 :=
  firstApp_eq_of_fin (by omega) (by omega) (by decide) (by decide)

/-- Exact value `firstApp 11 = 35`. -/
@[simp, grind =]
theorem firstApp_11 : firstApp 11 = 35 :=
  firstApp_eq_of_fin (by omega) (by omega) (by decide) (by decide)

/-- Exact value `firstApp 12 = 43`. -/
@[simp, grind =]
theorem firstApp_12 : firstApp 12 = 43 :=
  firstApp_eq_of_fin (by omega) (by omega) (by decide) (by decide)

/-- Exact value `firstApp 13 = 41`. -/
@[simp, grind =]
theorem firstApp_13 : firstApp 13 = 41 :=
  firstApp_eq_of_fin (by omega) (by omega) (by decide) (by decide)

/-- Exact value `firstApp 14 = 67`. -/
@[simp, grind =]
theorem firstApp_14 : firstApp 14 = 67 :=
  firstApp_eq_of_fin (by omega) (by omega) (by decide) (by decide)

/-- Exact value `firstApp 15 = 71`. -/
@[simp, grind =]
theorem firstApp_15 : firstApp 15 = 71 :=
  firstApp_eq_of_fin (by omega) (by omega) (by decide) (by decide)

/-- Exact value `firstApp 16 = 91`. -/
@[simp, grind =]
theorem firstApp_16 : firstApp 16 = 91 :=
  firstApp_eq_of_fin (by omega) (by omega) (by decide) (by decide)

/-- Exact value `firstApp 17 = 75`. -/
@[simp, grind =]
theorem firstApp_17 : firstApp 17 = 75 :=
  firstApp_eq_of_fin (by omega) (by omega) (by decide) (by decide)

/-- Exact value `firstApp 18 = 73`. -/
@[simp, grind =]
theorem firstApp_18 : firstApp 18 = 73 :=
  firstApp_eq_of_fin (by omega) (by omega) (by decide) (by decide)

/-- Exact value `firstApp 19 = 81`. -/
@[simp, grind =]
theorem firstApp_19 : firstApp 19 = 81 :=
  firstApp_eq_of_fin (by omega) (by omega) (by decide) (by decide)

/-- Witness `Nat.fusc 597 = 76`, yielding `firstApp 76 ≤ 595`. -/
theorem firstApp_76_le : firstApp 76 ≤ 595 := by
  apply firstApp_le_of_fusc
  rw [fusc_eq_fuscPairFuel (fuel := 10) (by omega)]
  decide

/-- The first appearance of denominator `5` occurs at `3 / 5`, not `1 / 5` (`main.tex:69`). -/
theorem calkinWilfEnum_firstApp_5 :
    (Rat.calkinWilfEnum (firstApp 5) : ℚ) = 3 / 5 := by
  rw [firstApp_5, Rat.coe_calkinWilfEnum,
    fusc_eq_fuscPairFuel (fuel := 4) (by omega),
    fusc_eq_fuscPairFuel (fuel := 4) (by omega)]
  norm_num [show (fuscPairFuel 4 10).1 = 3 by decide,
    show (fuscPairFuel 4 11).1 = 5 by decide]

/-- Index `125 = i_0(18) - 11` has denominator `Nat.fusc 127 = 7`, which is not first appearance
since `firstApp 7 = 17`. -/
theorem fusc_127_eq_seven : Nat.fusc 127 = 7 := by
  rw [fusc_eq_fuscPairFuel (fuel := 7) (by omega)]
  decide

/-! ### Unbounded Fibonacci Steps for `FPlus` and `FMinus` (`lem:coherence(ii)`) -/

/-- For every `k ≥ 2`, setting `f = Nat.fib (k + 2)`, both `0` and `1` lie in `{0, ..., f - 2}`
and the forward step `FPlus f 1 - FPlus f 0` is at least `2 ^ (k - 1)`. -/
theorem FPlus_fib_step_ge {k : ℕ} (hk : 2 ≤ k) :
    3 ≤ Nat.fib (k + 2) ∧
      (2 ^ (k - 1) : ℤ) ≤ FPlus (Nat.fib (k + 2)) 1 - FPlus (Nat.fib (k + 2)) 0 := by
  have hfib3 : 3 ≤ Nat.fib (k + 2) := by
    have h4 : Nat.fib 4 = 3 := by decide
    exact h4 ▸ Nat.fib_mono (by omega)
  refine ⟨hfib3, ?_⟩
  obtain ⟨m, hmle, hden⟩ := Rat.exists_calkinWilfEnum_den_eq_fib_lt hk
  have hfa_le : firstApp (Nat.fib (k + 2)) ≤ 3 * 2 ^ (k - 1) - 2 :=
    (firstApp_le hden).trans hmle
  have hfa_ge : 2 ^ (k + 1) - 1 ≤ firstApp (Nat.fib (k + 2) + 1) :=
    two_pow_sub_one_le_firstApp_of_fib_lt (Nat.lt_succ_self _)
  have hpow1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hpow2 : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [show j + 1 + 1 = j + 2 by omega, show j + 1 - 1 = j by omega, pow_add]
    ring
  simp only [FPlus_def, Nat.add_zero, Nat.cast_one, Nat.cast_zero]
  zify [show 1 ≤ 2 ^ (k + 1) by omega, show 2 ≤ 3 * 2 ^ (k - 1) by omega] at hfa_le hfa_ge
  have hpow2z : (2 : ℤ) ^ (k + 1) = 4 * (2 : ℤ) ^ (k - 1) := by
    exact_mod_cast hpow2
  linarith

/-- For every `k ≥ 2`, setting `f = Nat.fib (k + 2)`, both `0` and `1` lie in
`{0, ..., (f + 1) - 2}` and `FMinus (f + 1) 1 - FMinus (f + 1) 0 ≥ 2 ^ (k - 1)`. -/
theorem FMinus_fib_step_ge {k : ℕ} (hk : 2 ≤ k) :
    3 ≤ Nat.fib (k + 2) ∧
      (2 ^ (k - 1) : ℤ) ≤ FMinus (Nat.fib (k + 2) + 1) 1 - FMinus (Nat.fib (k + 2) + 1) 0 := by
  have hplus := FPlus_fib_step_ge hk
  refine ⟨hplus.1, ?_⟩
  have hstep := hplus.2
  simp only [FPlus_def, FMinus_def, Nat.add_zero, Nat.sub_zero, Nat.cast_one, Nat.cast_zero,
    show Nat.fib (k + 2) + 1 - 1 = Nat.fib (k + 2) by omega] at hstep ⊢
  linarith

/-! ### Section 2 Matrix Discrepancies and Literal `(2, 1)`-Entry Values (`eq:pi-def`) -/

/-- For the identity word `[]`, the `(2, 1)`-entry of `cwWordSL2 []` is `0` (`1 / 0`). -/
theorem cwWordSL2_nil_10 :
    (cwWordSL2 [] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
  simp

/-- For the right generator `[true]`, the `(2, 1)`-entry of `cwWordSL2 [true]` is `0` (`1 / 0`). -/
theorem cwWordSL2_true_10 :
    (cwWordSL2 [true] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
  simp

/-- Two distinct words `[false]` (`L`) and `[false, true]` (`LR`) produce identical first columns
`(1, 1)^T`, so `w ↦ (w)_{11} / (w)_{21}` is not injective on `{L, R}^*` (`main.tex:92`). -/
theorem cwWordSL2_one_one_collision :
    [false] ≠ [false, true] ∧
      (cwWordSL2 [false] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 ∧
      (cwWordSL2 [false] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 ∧
      (cwWordSL2 [false, true] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 ∧
      (cwWordSL2 [false, true] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
  refine ⟨by decide, by simp, by simp, ?_, ?_⟩
  · rw [show ([false, true] : List Bool) = [false] ++ [true] from rfl, cwWordSL2_append,
      Matrix.SpecialLinearGroup.coe_mul, cwWordSL2_singleton_false, cwWordSL2_singleton_true]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [show ([false, true] : List Bool) = [false] ++ [true] from rfl, cwWordSL2_append,
      Matrix.SpecialLinearGroup.coe_mul, cwWordSL2_singleton_false, cwWordSL2_singleton_true]
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The actual Calkin--Wilf numerator and denominator at rank `lengthLexRank w` come from the
column sums `M *ᵥ ![1, 1]` of `cwWordSL2Rev w` (`main.tex:92`). -/
theorem cwWordSL2Rev_calkinWilfEnum (w : List Bool) :
    ((cwWordSL2Rev w : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
        (cwWordSL2Rev w : Matrix (Fin 2) (Fin 2) ℤ) 0 1 =
      ((Rat.calkinWilfEnum (Nat.lengthLexRank w)).1.num)) ∧
    ((cwWordSL2Rev w : Matrix (Fin 2) (Fin 2) ℤ) 1 0 +
        (cwWordSL2Rev w : Matrix (Fin 2) (Fin 2) ℤ) 1 1 =
      ((Rat.calkinWilfEnum (Nat.lengthLexRank w)).1.den : ℤ)) := by
  have hmul := Matrix.SpecialLinearGroup.mulVec_one_one_cwWordHom_reverse ℤ w
  rw [← cwWordSL2Rev_def] at hmul
  have h0 := congrFun hmul 0
  have h1 := congrFun hmul 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one] at h0 h1
  rw [Rat.num_calkinWilfEnum, Rat.den_calkinWilfEnum]
  exact ⟨h0, by exact_mod_cast h1⟩

private lemma cwWordSL2Rev_10_eq_zero_or_fusc (w : List Bool) :
    (cwWordSL2Rev w : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 ∨
      ∃ v : List Bool, v.length < w.length ∧
        (cwWordSL2Rev w : Matrix (Fin 2) (Fin 2) ℤ) 1 0 =
          (Nat.fusc (Nat.lengthLexRank v + 2) : ℤ) := by
  induction w with
  | nil => simp
  | cons b v ih =>
    rw [show b :: v = [b] ++ v from rfl, cwWordSL2Rev_append,
      Matrix.SpecialLinearGroup.coe_mul]
    cases b
    · right
      refine ⟨v, by simp, ?_⟩
      rw [cwWordSL2Rev_singleton_false]
      have hcw := (cwWordSL2Rev_calkinWilfEnum v).2
      rw [Rat.den_calkinWilfEnum] at hcw
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, cwMatrixL_00, cwMatrixL_10,
        mul_one]
      exact hcw
    · rcases ih with h0 | ⟨u, hu_len, hu_eq⟩
      · left
        rw [cwWordSL2Rev_singleton_true]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, cwMatrixR_00, cwMatrixR_10,
          mul_one, mul_zero, add_zero]
        exact h0
      · right
        refine ⟨u, by simp; omega, ?_⟩
        rw [cwWordSL2Rev_singleton_true]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, cwMatrixR_00, cwMatrixR_10,
          mul_one, mul_zero, add_zero]
        exact hu_eq

private lemma cwWordSL2_10_eq_zero_or_fusc (w : List Bool) :
    (cwWordSL2 w : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 ∨
      ∃ v : List Bool, v.length < w.length ∧
        (cwWordSL2 w : Matrix (Fin 2) (Fin 2) ℤ) 1 0 =
          (Nat.fusc (Nat.lengthLexRank v + 2) : ℤ) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton v b ih =>
    rw [cwWordSL2_append, Matrix.SpecialLinearGroup.coe_mul]
    cases b
    · right
      refine ⟨v.reverse, by simp, ?_⟩
      rw [cwWordSL2_singleton_false]
      have hrev : cwWordSL2 v = cwWordSL2Rev v.reverse := by
        simp [cwWordSL2_def, cwWordSL2Rev_def]
      rw [hrev]
      have hcw := (cwWordSL2Rev_calkinWilfEnum v.reverse).2
      rw [Rat.den_calkinWilfEnum] at hcw
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, cwMatrixL_00, cwMatrixL_10,
        mul_one]
      exact hcw
    · rcases ih with h0 | ⟨u, hu_len, hu_eq⟩
      · left
        rw [cwWordSL2_singleton_true]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, cwMatrixR_00, cwMatrixR_10,
          mul_one, mul_zero, add_zero]
        exact h0
      · right
        refine ⟨u, by simp; omega, ?_⟩
        rw [cwWordSL2_singleton_true]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, cwMatrixR_00, cwMatrixR_10,
          mul_one, mul_zero, add_zero]
        exact hu_eq

private lemma lengthLexRank_lt_three_cases {w : List Bool} (h : Nat.lengthLexRank w < 3) :
    w = [] ∨ w = [false] ∨ w = [true] := by
  have hlen : w.length ≤ 1 := by
    have hge := Nat.lengthLexRank_ge_two_pow_sub_one w
    by_contra h2
    have hp : 2 ^ 2 ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rcases w with _ | ⟨b, _ | ⟨c, _⟩⟩
  · exact Or.inl rfl
  · cases b
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · simp at hlen

/-- Exact value `firstAppMat21 2 = 3`. -/
theorem firstAppMat21_2 : firstAppMat21 2 = 3 := by
  have hle : firstAppMat21 2 ≤ 3 := by
    have hr : Nat.lengthLexRank [false, false] = 3 := by
      rw [show ([false, false] : List Bool) = ([] ++ [false]) ++ [false] from rfl,
        Nat.lengthLexRank_append_false, Nat.lengthLexRank_append_false, Nat.lengthLexRank_nil]
    have hm := (cwWordSL2_replicate_false 2).2.2.1
    rw [List.replicate_succ, List.replicate_one] at hm
    exact hr ▸ firstAppMat21_le hm
  have hge : 3 ≤ firstAppMat21 2 := by
    obtain ⟨w, hrank, hw⟩ := firstAppMat21_spec 2
    by_contra hlt
    rw [← hrank] at hlt
    rcases lengthLexRank_lt_three_cases (Nat.lt_of_not_ge hlt) with rfl | rfl | rfl <;>
      simp at hw
  omega

/-- Exact value `firstAppMat21Rev 2 = 3`. -/
theorem firstAppMat21Rev_2 : firstAppMat21Rev 2 = 3 := by
  have hle : firstAppMat21Rev 2 ≤ 3 := by
    have hr : Nat.lengthLexRank [false, false] = 3 := by
      rw [show ([false, false] : List Bool) = ([] ++ [false]) ++ [false] from rfl,
        Nat.lengthLexRank_append_false, Nat.lengthLexRank_append_false, Nat.lengthLexRank_nil]
    have hrep := cwWordSL2Rev_replicate_false 2
    have hm := (cwWordSL2_replicate_false 2).2.2.1
    rw [← hrep, List.replicate_succ, List.replicate_one] at hm
    exact hr ▸ firstAppMat21Rev_le hm
  have hge : 3 ≤ firstAppMat21Rev 2 := by
    obtain ⟨w, hrank, hw⟩ := firstAppMat21Rev_spec 2
    by_contra hlt
    rw [← hrank] at hlt
    rcases lengthLexRank_lt_three_cases (Nat.lt_of_not_ge hlt) with rfl | rfl | rfl <;>
      simp at hw
  omega

/-- Exact value `firstAppMat21 6 = 63`. -/
theorem firstAppMat21_6 : firstAppMat21 6 = 63 := by
  have hle : firstAppMat21 6 ≤ 63 := by
    have hr : Nat.lengthLexRank (List.replicate 6 false) = 63 := by
      have h := Nat.lengthLexRank_eq_two_pow_sub_one_add 6 0 (by decide)
      rw [sternBinaryWord_zero_right] at h
      simpa using h
    exact hr ▸ firstAppMat21_le (cwWordSL2_replicate_false 6).2.2.1
  have hge : 63 ≤ firstAppMat21 6 := by
    obtain ⟨w, hrank, hw⟩ := firstAppMat21_spec 6
    by_contra hlt
    rw [← hrank] at hlt
    have hwlen : w.length ≤ 5 := by
      have hlb := Nat.lengthLexRank_ge_two_pow_sub_one w
      by_contra h6
      have hp : 2 ^ 6 ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rcases cwWordSL2_10_eq_zero_or_fusc w with h0 | ⟨v, hvlen, hveq⟩
    · omega
    · have hvrank : Nat.lengthLexRank v < 31 := by
        have hub := Nat.lengthLexRank_lt_two_pow_succ_sub_one v
        have hp : 2 ^ (v.length + 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hf : Nat.fusc (Nat.lengthLexRank v + 2) = 6 := by omega
      have hfa := firstApp_le_of_fusc hf
      rw [firstApp_6] at hfa
      omega
  omega

/-- Exact value `firstAppMat21Rev 6 = 63`. -/
theorem firstAppMat21Rev_6 : firstAppMat21Rev 6 = 63 := by
  have hle : firstAppMat21Rev 6 ≤ 63 := by
    have hr : Nat.lengthLexRank (List.replicate 6 false) = 63 := by
      have h := Nat.lengthLexRank_eq_two_pow_sub_one_add 6 0 (by decide)
      rw [sternBinaryWord_zero_right] at h
      simpa using h
    have hm := (cwWordSL2_replicate_false 6).2.2.1
    rw [← cwWordSL2Rev_replicate_false] at hm
    exact hr ▸ firstAppMat21Rev_le hm
  have hge : 63 ≤ firstAppMat21Rev 6 := by
    obtain ⟨w, hrank, hw⟩ := firstAppMat21Rev_spec 6
    by_contra hlt
    rw [← hrank] at hlt
    have hwlen : w.length ≤ 5 := by
      have hlb := Nat.lengthLexRank_ge_two_pow_sub_one w
      by_contra h6
      have hp : 2 ^ 6 ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rcases cwWordSL2Rev_10_eq_zero_or_fusc w with h0 | ⟨v, hvlen, hveq⟩
    · omega
    · have hvrank : Nat.lengthLexRank v < 31 := by
        have hub := Nat.lengthLexRank_lt_two_pow_succ_sub_one v
        have hp : 2 ^ (v.length + 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hf : Nat.fusc (Nat.lengthLexRank v + 2) = 6 := by omega
      have hfa := firstApp_le_of_fusc hf
      rw [firstApp_6] at hfa
      omega
  omega

private lemma cwWordSL2_witness_seven :
    (cwWordSL2 [false, false, false, true, false] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 7 := by
  rw [show ([false, false, false, true, false] : List Bool) =
    [false] ++ [false] ++ [false] ++ [true] ++ [false] from rfl]
  simp only [cwWordSL2_append, Matrix.SpecialLinearGroup.coe_mul,
    cwWordSL2_singleton_false, cwWordSL2_singleton_true]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma cwWordSL2Rev_witness_seven :
    (cwWordSL2Rev [false, false, false, true, false] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 7 := by
  rw [show ([false, false, false, true, false] : List Bool) =
    [false] ++ [false] ++ [false] ++ [true] ++ [false] from rfl]
  simp only [cwWordSL2Rev_append, Matrix.SpecialLinearGroup.coe_mul,
    cwWordSL2Rev_singleton_false, cwWordSL2Rev_singleton_true]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Upper bound `firstAppMat21 7 ≤ 33`. -/
theorem firstAppMat21_7_le : firstAppMat21 7 ≤ 33 := by
  have hr : Nat.lengthLexRank [false, false, false, true, false] = 33 := by
    rw [show ([false, false, false, true, false] : List Bool) =
      (((([] ++ [false]) ++ [false]) ++ [false]) ++ [true]) ++ [false] from rfl,
      Nat.lengthLexRank_append_false, Nat.lengthLexRank_append_true,
      Nat.lengthLexRank_append_false, Nat.lengthLexRank_append_false,
      Nat.lengthLexRank_append_false, Nat.lengthLexRank_nil]
  exact hr ▸ firstAppMat21_le cwWordSL2_witness_seven

/-- Upper bound `firstAppMat21Rev 7 ≤ 33`. -/
theorem firstAppMat21Rev_7_le : firstAppMat21Rev 7 ≤ 33 := by
  have hr : Nat.lengthLexRank [false, false, false, true, false] = 33 := by
    rw [show ([false, false, false, true, false] : List Bool) =
      (((([] ++ [false]) ++ [false]) ++ [false]) ++ [true]) ++ [false] from rfl,
      Nat.lengthLexRank_append_false, Nat.lengthLexRank_append_true,
      Nat.lengthLexRank_append_false, Nat.lengthLexRank_append_false,
      Nat.lengthLexRank_append_false, Nat.lengthLexRank_nil]
  exact hr ▸ firstAppMat21Rev_le cwWordSL2Rev_witness_seven

end Papers.arxiv_2509_10485
