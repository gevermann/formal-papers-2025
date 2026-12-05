module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pablo Serra, "On the Number of Words of Length $N$ over a Three-Letter Alphabet",
arXiv:2512.22362 (v3), https://arxiv.org/abs/2512.22362v3. Original paper copyright (c) 2026
Pablo Serra, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2512_22362.DecoupledRecurrences

import Mathlib.Tactic.IntervalCases

/-!
# Closed-Form Formulas and Section 2.3 Induction Proofs

This module formalizes the `3 ∣ N` case of the main Theorem (`\label{ect}`,
`\label{ecAt}`–`\label{ecDt}`, lines 143–156, and line 191) and the Section 2.3 inductive
verification (lines 387–536 of `SERRA-three_letters_alphabet.tex`) of Pablo Serra's paper *On the
Number of Words of Length $N$ over a Three-Letter Alphabet* (`arXiv:2512.22362v3`).

## Main declarations

* `Papers.arxiv_2512_22362.countA_closedForm`, `Papers.arxiv_2512_22362.countB_closedForm`,
  `Papers.arxiv_2512_22362.countC_closedForm`, `Papers.arxiv_2512_22362.countD_closedForm`:
  closed-form formulas of the main Theorem (`\label{ecAt}`–`\label{ecDt}`) for all `n ≥ 1`.
* `Papers.arxiv_2512_22362.countA_add_countB_add_countC_add_countD_closedForm`:
  verification of $C_A(n) + C_B(n) + C_C(n) + C_D(n) = 3^{3n}$ from the closed forms (line 191).
* `Papers.arxiv_2512_22362.countA_four_eq_closedForm`,
  `Papers.arxiv_2512_22362.countB_four_eq_closedForm`,
  `Papers.arxiv_2512_22362.countC_four_eq_closedForm`,
  `Papers.arxiv_2512_22362.countD_two_eq_closedForm`: Section 2.3 induction checks at
  `n = 4` (`C_{000}`, `C_{111}`, `C_{222}`) and `k = 2` (`C_{210}`).
* `Papers.arxiv_2512_22362.countA_closedForm_by_induction`,
  `Papers.arxiv_2512_22362.countB_closedForm_by_induction`,
  `Papers.arxiv_2512_22362.countC_closedForm_by_induction`,
  `Papers.arxiv_2512_22362.countD_closedForm_by_induction`: Section 2.3 inductive derivations
  (lines 387–536) directly from the decoupled recurrences.

## Source correspondence

* Section 1, Theorem (`\label{ect}`, `\label{ecAt}`–`\label{ecDt}`, lines 143–156, and line 191):
  `Papers.arxiv_2512_22362.countA_closedForm`–`countD_closedForm`,
  `Papers.arxiv_2512_22362.countA_add_countB_add_countC_add_countD_closedForm`.
* Section 2.3 (`SERRA-three_letters_alphabet.tex`, lines 387–536):
  `Papers.arxiv_2512_22362.countA_four_eq_closedForm`–`countD_two_eq_closedForm`,
  `Papers.arxiv_2512_22362.countA_closedForm_by_induction`–`countD_closedForm_by_induction`.
-/

namespace Papers.arxiv_2512_22362

public section

/-! ### Helper identities for half-integer powers of `3` -/

private lemma three_rpow_half_shift (n : ℕ) :
    (3 : ℝ) ^ ((3 * (n : ℝ) - 2) / 2 + 1) = (3 * Real.sqrt 3) ^ n := by
  have h3pos : (0 : ℝ) < 3 := by norm_num
  have h1 : 3 * Real.sqrt 3 = (3 : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add h3pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul h3pos.le]
  congr 1
  ring

private lemma three_cpow_mul_three (n : ℕ) :
    (3 : ℂ) * (3 : ℂ) ^ (((3 * (n : ℝ) - 2) / 2 : ℝ) : ℂ) =
      ((3 * Real.sqrt 3 : ℂ)) ^ n := by
  have h3pos : (0 : ℝ) < 3 := by norm_num
  have h1 := three_rpow_half_shift n
  rw [Real.rpow_add h3pos, Real.rpow_one] at h1
  have hc : (((3 : ℝ) ^ ((3 * (n : ℝ) - 2) / 2) * 3 : ℝ) : ℂ) =
      (((3 * Real.sqrt 3 : ℝ) ^ n : ℝ) : ℂ) :=
    congrArg Complex.ofReal h1
  rw [Complex.ofReal_mul, Complex.ofReal_cpow h3pos.le, Complex.ofReal_ofNat,
    Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat] at hc
  linear_combination hc

private lemma rootX₂_pow_eq (n : ℕ) :
    rootX₂ ^ n = 3 * (3 : ℂ) ^ (((3 * (n : ℝ) - 2) / 2 : ℝ) : ℂ) * Complex.I ^ n := by
  rw [rootX₂_def, mul_pow, three_cpow_mul_three]

private lemma rootX₃_pow_eq (n : ℕ) :
    rootX₃ ^ n =
      3 * (3 : ℂ) ^ (((3 * (n : ℝ) - 2) / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ n * Complex.I ^ n := by
  rw [rootX₃_def, show -(3 * (Real.sqrt 3 : ℂ) * Complex.I) =
      (3 * (Real.sqrt 3 : ℂ)) * ((-1 : ℂ) * Complex.I) by ring,
    mul_pow, mul_pow, three_cpow_mul_three]
  ring

private lemma rootX₁_pow_div_nine {n : ℕ} (hn : 1 ≤ n) :
    (1 / 9 : ℂ) * rootX₁ ^ n = (3 : ℂ) ^ (3 * n - 2 : ℕ) := by
  rw [rootX₁_def]
  have hsplit : 3 * n = (3 * n - 2) + 2 := by omega
  calc (1 / 9 : ℂ) * (27 : ℂ) ^ n
      = (1 / 9 : ℂ) * ((3 : ℂ) ^ 3) ^ n := by norm_num
    _ = (1 / 9 : ℂ) * (3 : ℂ) ^ (3 * n) := by rw [← pow_mul]
    _ = (1 / 9 : ℂ) * (3 : ℂ) ^ ((3 * n - 2) + 2) := by rw [← hsplit]
    _ = (1 / 9 : ℂ) * ((3 : ℂ) ^ (3 * n - 2) * (3 : ℂ) ^ 2) := by rw [pow_add]
    _ = (3 : ℂ) ^ (3 * n - 2) := by ring

/-! ### Main Theorem: Closed forms -/

/-- Closed-form expression for `C_A(n)`, valid for all `n ≥ 1`:
`C_A(n) = 3^{3n-2} + (1 + (-1)^n) i^n 3^{(3n-2)/2}`. -/
theorem countA_closedForm {n : ℕ} (hn : 1 ≤ n) :
    (countA n : ℂ) =
      (3 : ℂ) ^ (3 * n - 2 : ℕ) +
        (1 + (-1 : ℂ) ^ n) * Complex.I ^ n *
          (3 : ℂ) ^ (((3 * (n : ℝ) - 2) / 2 : ℝ) : ℂ) := by
  rw [countA_binet hn, rootX₁_pow_div_nine hn, rootX₂_pow_eq, rootX₃_pow_eq]
  ring

/-- Closed-form expression for `C_B(n)`, valid for all `n ≥ 1`:
`C_B(n) = 3^{3n-2} - ((1 + (-1)^n) + i √3 (1 - (-1)^n)) (i^n / 2) 3^{(3n-2)/2}`. -/
theorem countB_closedForm {n : ℕ} (hn : 1 ≤ n) :
    (countB n : ℂ) =
      (3 : ℂ) ^ (3 * n - 2 : ℕ) -
        ((1 + (-1 : ℂ) ^ n) + Complex.I * (Real.sqrt 3 : ℂ) * (1 - (-1 : ℂ) ^ n)) *
          (Complex.I ^ n / 2) * (3 : ℂ) ^ (((3 * (n : ℝ) - 2) / 2 : ℝ) : ℂ) := by
  rw [countB_binet hn, rootX₁_pow_div_nine hn, rootX₂_pow_eq, rootX₃_pow_eq]
  ring

/-- Closed-form expression for `C_C(n)`, valid for all `n ≥ 1`:
`C_C(n) = 3^{3n-2} - ((1 + (-1)^n) - i √3 (1 - (-1)^n)) (i^n / 2) 3^{(3n-2)/2}`. -/
theorem countC_closedForm {n : ℕ} (hn : 1 ≤ n) :
    (countC n : ℂ) =
      (3 : ℂ) ^ (3 * n - 2 : ℕ) -
        ((1 + (-1 : ℂ) ^ n) - Complex.I * (Real.sqrt 3 : ℂ) * (1 - (-1 : ℂ) ^ n)) *
          (Complex.I ^ n / 2) * (3 : ℂ) ^ (((3 * (n : ℝ) - 2) / 2 : ℝ) : ℂ) := by
  rw [countC_binet hn, rootX₁_pow_div_nine hn, rootX₂_pow_eq, rootX₃_pow_eq]
  ring

/-- Closed-form expression for `C_D(n)`, valid for all `n ≥ 1`:
`C_D(n) = 2 * 3^{3n-1}` in `ℕ`. -/
theorem countD_closedForm {n : ℕ} (hn : 1 ≤ n) :
    countD n = 2 * 3 ^ (3 * n - 1) := by
  have hc := countD_binet hn
  rw [rootX₁_def] at hc
  have hsplit : 3 * n = (3 * n - 1) + 1 := by omega
  have hcomplex : (countD n : ℂ) = ((2 * 3 ^ (3 * n - 1) : ℕ) : ℂ) := by
    rw [hc]
    push_cast
    calc (2 / 3 : ℂ) * (27 : ℂ) ^ n
        = (2 / 3 : ℂ) * ((3 : ℂ) ^ 3) ^ n := by norm_num
      _ = (2 / 3 : ℂ) * (3 : ℂ) ^ (3 * n) := by rw [← pow_mul]
      _ = (2 / 3 : ℂ) * (3 : ℂ) ^ ((3 * n - 1) + 1) := by rw [← hsplit]
      _ = (2 / 3 : ℂ) * ((3 : ℂ) ^ (3 * n - 1) * 3) := by rw [pow_add, pow_one]
      _ = 2 * (3 : ℂ) ^ (3 * n - 1) := by ring
  exact Nat.cast_injective hcomplex

/-- Direct verification of `C_A(n) + C_B(n) + C_C(n) + C_D(n) = 3^{3n}` (Section 1, line 191)
from the closed forms `\label{ecAt}`–`\label{ecDt}` for `n ≥ 1`. -/
theorem countA_add_countB_add_countC_add_countD_closedForm {n : ℕ} (hn : 1 ≤ n) :
    (countA n : ℂ) + countB n + countC n + countD n = (3 : ℂ) ^ (3 * n : ℕ) := by
  rw [countA_closedForm hn, countB_closedForm hn, countC_closedForm hn, countD_closedForm hn]
  have h1 : 3 * n = (3 * n - 2) + 2 := by omega
  have hpow1 : (3 : ℂ) ^ (3 * n : ℕ) = 9 * (3 : ℂ) ^ (3 * n - 2 : ℕ) := by
    rw [h1, pow_add]; norm_num; ring
  have hpow2 : (3 : ℂ) ^ (3 * n - 1 : ℕ) = 3 * (3 : ℂ) ^ (3 * n - 2 : ℕ) := by
    have h12 : 3 * n - 1 = (3 * n - 2) + 1 := by omega
    rw [h12, pow_add, pow_one]; ring
  push_cast
  rw [hpow2, hpow1]
  ring

/-! ### Section 2.3: Base checks (`n = 4`, `k = 2`) and inductive proof of `\label{ect}` -/

private noncomputable def rhsA (n : ℕ) : ℂ :=
  (3 : ℂ) ^ (3 * n - 2 : ℕ) +
    (1 + (-1 : ℂ) ^ n) * Complex.I ^ n * (3 : ℂ) ^ (((3 * (n : ℝ) - 2) / 2 : ℝ) : ℂ)

private noncomputable def rhsB (n : ℕ) : ℂ :=
  (3 : ℂ) ^ (3 * n - 2 : ℕ) -
    ((1 + (-1 : ℂ) ^ n) + Complex.I * (Real.sqrt 3 : ℂ) * (1 - (-1 : ℂ) ^ n)) *
      (Complex.I ^ n / 2) * (3 : ℂ) ^ (((3 * (n : ℝ) - 2) / 2 : ℝ) : ℂ)

private noncomputable def rhsC (n : ℕ) : ℂ :=
  (3 : ℂ) ^ (3 * n - 2 : ℕ) -
    ((1 + (-1 : ℂ) ^ n) - Complex.I * (Real.sqrt 3 : ℂ) * (1 - (-1 : ℂ) ^ n)) *
      (Complex.I ^ n / 2) * (3 : ℂ) ^ (((3 * (n : ℝ) - 2) / 2 : ℝ) : ℂ)

private lemma root_order3_step (c₀ c₁ c₂ : ℂ) (n : ℕ) :
    (c₀ * rootX₁ ^ (n + 3) + c₁ * rootX₂ ^ (n + 3) + c₂ * rootX₃ ^ (n + 3)) =
      27 * ((c₀ * rootX₁ ^ (n + 2) + c₁ * rootX₂ ^ (n + 2) + c₂ * rootX₃ ^ (n + 2)) -
        (c₀ * rootX₁ ^ (n + 1) + c₁ * rootX₂ ^ (n + 1) + c₂ * rootX₃ ^ (n + 1)) +
        27 * (c₀ * rootX₁ ^ n + c₁ * rootX₂ ^ n + c₂ * rootX₃ ^ n)) := by
  have hx1 : rootX₁ ^ 3 = 27 * (rootX₁ ^ 2 - rootX₁ + 27) := by
    rw [rootX₁_def]; norm_num
  have hx2 : rootX₂ ^ 3 = 27 * (rootX₂ ^ 2 - rootX₂ + 27) := by
    rw [pow_succ', rootX₂_sq]; ring
  have hx3 : rootX₃ ^ 3 = 27 * (rootX₃ ^ 2 - rootX₃ + 27) := by
    rw [pow_succ', rootX₃_sq]; ring
  have hp1 : rootX₁ ^ (n + 3) = rootX₁ ^ n * rootX₁ ^ 3 := by rw [pow_add]
  have hp2 : rootX₂ ^ (n + 3) = rootX₂ ^ n * rootX₂ ^ 3 := by rw [pow_add]
  have hp3 : rootX₃ ^ (n + 3) = rootX₃ ^ n * rootX₃ ^ 3 := by rw [pow_add]
  rw [hp1, hp2, hp3, hx1, hx2, hx3]
  ring

private lemma rhsA_eq_binet {n : ℕ} (hn : 1 ≤ n) :
    rhsA n = (1 / 9 : ℂ) * rootX₁ ^ n + (1 / 3 : ℂ) * rootX₂ ^ n +
      (1 / 3 : ℂ) * rootX₃ ^ n := by
  rw [rhsA, rootX₁_pow_div_nine hn, rootX₂_pow_eq, rootX₃_pow_eq]
  ring

private lemma rhsB_eq_binet {n : ℕ} (hn : 1 ≤ n) :
    rhsB n = (1 / 9 : ℂ) * rootX₁ ^ n -
      ((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 6) * rootX₂ ^ n -
      ((1 - Complex.I * (Real.sqrt 3 : ℂ)) / 6) * rootX₃ ^ n := by
  rw [rhsB, rootX₁_pow_div_nine hn, rootX₂_pow_eq, rootX₃_pow_eq]
  ring

private lemma rhsC_eq_binet {n : ℕ} (hn : 1 ≤ n) :
    rhsC n = (1 / 9 : ℂ) * rootX₁ ^ n -
      ((1 - Complex.I * (Real.sqrt 3 : ℂ)) / 6) * rootX₂ ^ n -
      ((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 6) * rootX₃ ^ n := by
  rw [rhsC, rootX₁_pow_div_nine hn, rootX₂_pow_eq, rootX₃_pow_eq]
  ring

private lemma three_cpow_four_eq :
    (3 : ℂ) ^ (((3 * (4 : ℝ) - 2) / 2 : ℝ) : ℂ) = (3 : ℂ) ^ (5 : ℕ) := by
  rw [show ((3 * (4 : ℝ) - 2) / 2 : ℝ) = (5 : ℕ) by norm_num]
  exact Complex.cpow_natCast 3 5

private lemma rootX₂_cube : rootX₂ ^ 3 = -81 * (Real.sqrt 3 : ℂ) * Complex.I := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, rootX₂_sq, rootX₂_def]; ring

private lemma rootX₃_cube : rootX₃ ^ 3 = 81 * (Real.sqrt 3 : ℂ) * Complex.I := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, rootX₃_sq, rootX₃_def]; ring

private lemma sqrt3_sq_complex : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Section 2.3 induction check at `n = 4` (lines 397–405): `C_A(4) = 59535` matches the
closed form `\label{ecAt}`. -/
theorem countA_four_eq_closedForm :
    (countA 4 : ℂ) =
      (3 : ℂ) ^ (3 * 4 - 2 : ℕ) +
        (1 + (-1 : ℂ) ^ 4) * Complex.I ^ 4 *
          (3 : ℂ) ^ (((3 * (4 : ℝ) - 2) / 2 : ℝ) : ℂ) := by
  rw [countA_four, three_cpow_four_eq]; norm_num

/-- Section 2.3 induction check at `n = 4` (lines 431–440): `C_B(4) = 58806` matches the
closed form `\label{ecBt}`. -/
theorem countB_four_eq_closedForm :
    (countB 4 : ℂ) =
      (3 : ℂ) ^ (3 * 4 - 2 : ℕ) -
        ((1 + (-1 : ℂ) ^ 4) + Complex.I * (Real.sqrt 3 : ℂ) * (1 - (-1 : ℂ) ^ 4)) *
          (Complex.I ^ 4 / 2) * (3 : ℂ) ^ (((3 * (4 : ℝ) - 2) / 2 : ℝ) : ℂ) := by
  rw [countB_four, three_cpow_four_eq]; norm_num

/-- Section 2.3 induction check at `n = 4` (lines 475–485): `C_C(4) = 58806` matches the
closed form `\label{ecCt}`. -/
theorem countC_four_eq_closedForm :
    (countC 4 : ℂ) =
      (3 : ℂ) ^ (3 * 4 - 2 : ℕ) -
        ((1 + (-1 : ℂ) ^ 4) - Complex.I * (Real.sqrt 3 : ℂ) * (1 - (-1 : ℂ) ^ 4)) *
          (Complex.I ^ 4 / 2) * (3 : ℂ) ^ (((3 * (4 : ℝ) - 2) / 2 : ℝ) : ℂ) := by
  rw [countC_four, three_cpow_four_eq]; norm_num

/-- Section 2.3 induction check at `k = 2` (lines 520–524): `C_D(2) = 486 = 2 * 3^5`. -/
theorem countD_two_eq_closedForm : countD 2 = 2 * 3 ^ (3 * 2 - 1) := by
  rw [countD_two]
  norm_num

private lemma binet_closedForm_by_induction {u : ℕ → ℕ} {rhs : ℕ → ℂ} {c₀ c₁ c₂ : ℂ}
    (hbase : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → (u m : ℂ) = rhs m)
    (hrec : ∀ k : ℕ, 1 ≤ k →
      (u (k + 3) : ℤ) = 27 * ((u (k + 2) : ℤ) - u (k + 1) + 27 * u k))
    (hrhs : ∀ m : ℕ, 1 ≤ m →
      rhs m = c₀ * rootX₁ ^ m + c₁ * rootX₂ ^ m + c₂ * rootX₃ ^ m) :
    ∀ n : ℕ, 1 ≤ n → (u n : ℂ) = rhs n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hle4 : n ≤ 4
    · exact hbase n hn hle4
    · have hk : 1 ≤ n - 3 := by omega
      have hstep_u : (u n : ℂ) =
          27 * ((u (n - 1) : ℂ) - u (n - 2) + 27 * u (n - 3)) := by
        have hr := hrec (n - 3) hk
        rw [show n - 3 + 3 = n by omega, show n - 3 + 2 = n - 1 by omega,
          show n - 3 + 1 = n - 2 by omega] at hr
        exact_mod_cast hr
      rw [hstep_u, ih (n - 1) (by omega) (by omega), ih (n - 2) (by omega) (by omega),
        ih (n - 3) (by omega) (by omega), hrhs n hn,
        hrhs (n - 1) (by omega), hrhs (n - 2) (by omega), hrhs (n - 3) (by omega)]
      have hstep := root_order3_step c₀ c₁ c₂ (n - 3)
      rw [show n - 3 + 3 = n by omega, show n - 3 + 2 = n - 1 by omega,
        show n - 3 + 1 = n - 2 by omega] at hstep
      exact hstep.symm

/-- Section 2.3 inductive proof (`\label{errsa}`, lines 391–423) of `\label{ecAt}` directly
from `countA_recurrence` and the initial evaluations `n = 1, 2, 3, 4`. -/
theorem countA_closedForm_by_induction :
    ∀ n : ℕ, 1 ≤ n →
      (countA n : ℂ) =
        (3 : ℂ) ^ (3 * n - 2 : ℕ) +
          (1 + (-1 : ℂ) ^ n) * Complex.I ^ n *
            (3 : ℂ) ^ (((3 * (n : ℝ) - 2) / 2 : ℝ) : ℂ) := by
  refine binet_closedForm_by_induction (rhs := rhsA)
    (c₀ := 1 / 9) (c₁ := 1 / 3) (c₂ := 1 / 3) ?_ (fun _ hk ↦ countA_recurrence hk)
    (fun _ hm ↦ rhsA_eq_binet hm)
  intro m hm1 hm4
  interval_cases m
  · rw [rhsA_eq_binet (by omega), countA_one, rootX₁_def, rootX₂_def, rootX₃_def]; push_cast; ring
  · rw [rhsA_eq_binet (by omega), countA_two, rootX₁_def, rootX₂_sq, rootX₃_sq]; norm_num
  · rw [rhsA_eq_binet (by omega), countA_three, rootX₁_def, rootX₂_cube, rootX₃_cube]
    push_cast; ring
  · exact countA_four_eq_closedForm

/-- Section 2.3 inductive proof (`\label{errsb}`, lines 425–467) of `\label{ecBt}` directly
from `countB_recurrence` and the initial evaluations `n = 1, 2, 3, 4`. -/
theorem countB_closedForm_by_induction :
    ∀ n : ℕ, 1 ≤ n →
      (countB n : ℂ) =
        (3 : ℂ) ^ (3 * n - 2 : ℕ) -
          ((1 + (-1 : ℂ) ^ n) + Complex.I * (Real.sqrt 3 : ℂ) * (1 - (-1 : ℂ) ^ n)) *
            (Complex.I ^ n / 2) * (3 : ℂ) ^ (((3 * (n : ℝ) - 2) / 2 : ℝ) : ℂ) := by
  refine binet_closedForm_by_induction (rhs := rhsB) (c₀ := 1 / 9)
    (c₁ := -((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 6))
    (c₂ := -((1 - Complex.I * (Real.sqrt 3 : ℂ)) / 6))
    ?_ (fun _ hk ↦ countB_recurrence hk) (fun _ hm ↦ by rw [rhsB_eq_binet hm]; ring)
  intro m hm1 hm4
  interval_cases m
  · rw [rhsB_eq_binet (by omega), countB_one, rootX₁_def, rootX₂_def, rootX₃_def]
    push_cast; ring_nf; rw [Complex.I_sq, sqrt3_sq_complex]; ring
  · rw [rhsB_eq_binet (by omega), countB_two, rootX₁_def, rootX₂_sq, rootX₃_sq]; push_cast; ring
  · rw [rhsB_eq_binet (by omega), countB_three, rootX₁_def, rootX₂_cube, rootX₃_cube]
    push_cast; ring_nf; rw [Complex.I_sq, sqrt3_sq_complex]; ring
  · exact countB_four_eq_closedForm

/-- Section 2.3 inductive proof (`\label{err222}`, lines 469–512) of `\label{ecCt}` directly
from `countC_recurrence` and the initial evaluations `n = 1, 2, 3, 4`. -/
theorem countC_closedForm_by_induction :
    ∀ n : ℕ, 1 ≤ n →
      (countC n : ℂ) =
        (3 : ℂ) ^ (3 * n - 2 : ℕ) -
          ((1 + (-1 : ℂ) ^ n) - Complex.I * (Real.sqrt 3 : ℂ) * (1 - (-1 : ℂ) ^ n)) *
            (Complex.I ^ n / 2) * (3 : ℂ) ^ (((3 * (n : ℝ) - 2) / 2 : ℝ) : ℂ) := by
  refine binet_closedForm_by_induction (rhs := rhsC) (c₀ := 1 / 9)
    (c₁ := -((1 - Complex.I * (Real.sqrt 3 : ℂ)) / 6))
    (c₂ := -((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 6))
    ?_ (fun _ hk ↦ countC_recurrence hk) (fun _ hm ↦ by rw [rhsC_eq_binet hm]; ring)
  intro m hm1 hm4
  interval_cases m
  · rw [rhsC_eq_binet (by omega), countC_one, rootX₁_def, rootX₂_def, rootX₃_def]
    push_cast; ring_nf; rw [Complex.I_sq, sqrt3_sq_complex]; ring
  · rw [rhsC_eq_binet (by omega), countC_two, rootX₁_def, rootX₂_sq, rootX₃_sq]; push_cast; ring
  · rw [rhsC_eq_binet (by omega), countC_three, rootX₁_def, rootX₂_cube, rootX₃_cube]
    push_cast; ring_nf; rw [Complex.I_sq, sqrt3_sq_complex]; ring
  · exact countC_four_eq_closedForm

/-- Section 2.3 inductive proof (`\label{erpdf2}`, lines 514–535) of `\label{ecDt}` directly
from `countD_recurrence`. -/
theorem countD_closedForm_by_induction :
    ∀ n : ℕ, 1 ≤ n → countD n = 2 * 3 ^ (3 * n - 1) := by
  intro n hn
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  induction m with
  | zero => exact countD_one
  | succ k ih =>
    have hrec := countD_recurrence k
    rw [show k + 1 + 1 = k + 2 by omega, hrec, ih (by omega)]
    rw [show 3 * (k + 2) - 1 = (3 * (k + 1) - 1) + 3 by omega, pow_add]
    ring

end

end Papers.arxiv_2512_22362
