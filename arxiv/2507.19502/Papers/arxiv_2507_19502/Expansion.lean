module

/- Source paper attribution (adapted work):
   Authors: Wilson J. Chen and Vincent Nguyen.
   Title: A Series Involving a Product of Four Consecutive Harmonic Numbers.
   Source: arXiv:2507.19502 (https://arxiv.org/abs/2507.19502, 2025-07-10).
   Copyright © 2025 Wilson J. Chen and Vincent Nguyen (retained by the authors under CC BY 4.0).
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ ; legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided as-is without warranties
   (Section 5 of CC BY 4.0).
   Modification notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement notice: Neither the authors nor arXiv endorse this adaptation. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Algebraic Expansions and Subseries Decomposition for Consecutive Harmonic Products

This module formalizes the elementary algebraic partial-fraction expansions and termwise subseries
decompositions used to evaluate series involving products of three and four consecutive harmonic
numbers:
* defines `fourConsecHarmonicTerm` and proves its 40-term expansion into terms of the form
  $H_{k+m}^\ell / (k + m)^n$ for $k \ge 1$ (`fourConsecHarmonicTerm_eq`) and at $k + 1$
  (`fourConsecHarmonicTerm_succ_eq`);
* defines the thirteen subseries summand sequences `subseriesTerm1` through `subseriesTerm13`,
  proves their telescoping identities (`subseriesTerm4_eq`, `subseriesTerm5_eq`,
  `subseriesTerm6_eq`, `subseriesTerm7_eq`, `subseriesTerm13_eq`), and decomposes
  `fourConsecHarmonicTerm` as a rational linear combination of these thirteen summands
  (`fourConsecHarmonicTerm_eq_subseries`, `fourConsecHarmonicTerm_succ_eq_subseries`);
* defines `threeConsecHarmonicTerm` and proves its telescoping and Euler-sum decomposition for
  $k \ge 1$ (`threeConsecHarmonicTerm_eq`) and at $k + 1$ (`threeConsecHarmonicTerm_succ_eq`).

## Main declarations

- `Papers.arxiv_2507_19502.fourConsecHarmonicTerm`, `fourConsecHarmonicTerm_def`,
  `fourConsecHarmonicTerm_zero`: the consecutive four-factor harmonic product term
  $\frac{H_k H_{k+1} H_{k+2} H_{k+3}}{k(k+1)(k+2)(k+3)}$
- `fourConsecHarmonicTerm_eq`, `fourConsecHarmonicTerm_succ_eq`: 40-term partial-fraction expansion
  of `fourConsecHarmonicTerm`
- `subseriesTerm1` through `subseriesTerm13`, and `subseriesTerm1_def` through
  `subseriesTerm13_def`: the thirteen constituent subseries summand sequences
- `subseriesTerm4_eq`, `subseriesTerm5_eq`, `subseriesTerm6_eq`, `subseriesTerm7_eq`,
  `subseriesTerm13_eq`: telescoping difference identities for the telescoping subseries summands
- `fourConsecHarmonicTerm_eq_subseries`, `fourConsecHarmonicTerm_succ_eq_subseries`: decomposition
  of `fourConsecHarmonicTerm` into a linear combination of `subseriesTerm1` through
  `subseriesTerm13`
- `threeConsecHarmonicTerm`, `threeConsecHarmonicTerm_def`, `threeConsecHarmonicTerm_zero`,
  `threeConsecHarmonicTerm_eq`, `threeConsecHarmonicTerm_succ_eq`: the consecutive three-factor
  harmonic product term $\frac{H_k H_{k+1} H_{k+2}}{k(k+1)(k+2)}$ and its telescoping and Euler-sum
  decomposition

## Source correspondence

- `main.tex`, Equation:
  `threeConsecHarmonicTerm`, `threeConsecHarmonicTerm_eq`, `threeConsecHarmonicTerm_succ_eq`
- `main.tex`, Lemma:
  `fourConsecHarmonicTerm`, `fourConsecHarmonicTerm_eq`, `fourConsecHarmonicTerm_succ_eq`
- `main.tex`, Lemmas:
  `subseriesTerm1` through `subseriesTerm13`, `subseriesTerm4_eq`, `subseriesTerm5_eq`,
  `subseriesTerm6_eq`, `subseriesTerm7_eq`, `subseriesTerm13_eq`
- `main.tex`, Theorem:
  `fourConsecHarmonicTerm_eq_subseries`, `fourConsecHarmonicTerm_succ_eq_subseries`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_19502

private lemma harmonic_succ_real (k : ℕ) :
    (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / ((k : ℝ) + 1) := by
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one,
    one_div]

/-! ### Four-Factor Consecutive Harmonic Product Term and Expansion -/

/-- The $k$-th term $\frac{H_k H_{k+1} H_{k+2} H_{k+3}}{k(k+1)(k+2)(k+3)}$ of the consecutive
four-factor harmonic product series. At $k = 0$ the numerator vanishes and division by zero yields
`0`. -/
noncomputable def fourConsecHarmonicTerm (k : ℕ) : ℝ :=
  (harmonic k : ℝ) * (harmonic (k + 1) : ℝ) * (harmonic (k + 2) : ℝ) * (harmonic (k + 3) : ℝ) /
    ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3))

/-- Unfolding identity for `fourConsecHarmonicTerm`. -/
theorem fourConsecHarmonicTerm_def (k : ℕ) :
    fourConsecHarmonicTerm k =
      (harmonic k : ℝ) * (harmonic (k + 1) : ℝ) * (harmonic (k + 2) : ℝ) *
        (harmonic (k + 3) : ℝ) /
        ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) := rfl

/-- At $k = 0$, `fourConsecHarmonicTerm 0 = 0`. -/
@[simp, grind =]
theorem fourConsecHarmonicTerm_zero : fourConsecHarmonicTerm 0 = 0 := by
  simp [fourConsecHarmonicTerm_def]

private lemma fourConsec_poly_eq (h t : ℝ) (ht0 : t ≠ 0) (ht1 : t + 1 ≠ 0)
    (ht2 : t + 2 ≠ 0) (ht3 : t + 3 ≠ 0) :
    let h1 := h + 1 / (t + 1)
    let h2 := h1 + 1 / (t + 2)
    let h3 := h2 + 1 / (t + 3)
    h * h1 * h2 * h3 / (t * (t + 1) * (t + 2) * (t + 3)) =
      11 / (24 * (t + 1) ^ 2) - 131 / (72 * (t + 2) ^ 2) + 11 / (12 * (t + 3) ^ 2) -
        5 / (9 * (t + 1) ^ 3) + 109 / (72 * (t + 2) ^ 3) - 41 / (36 * (t + 3) ^ 3) +
        1 / (6 * (t + 1) ^ 4) - 5 / (12 * (t + 2) ^ 4) + 11 / (36 * (t + 3) ^ 4) +
        11 * h / (24 * t) - 41 * h1 / (18 * (t + 1)) + 197 * h2 / (72 * (t + 2)) -
        11 * h3 / (12 * (t + 3)) + 73 * h ^ 2 / (72 * t) - 11 * h1 ^ 2 / (3 * (t + 1)) +
        97 * h2 ^ 2 / (24 * (t + 2)) - 25 * h3 ^ 2 / (18 * (t + 3)) +
        13 * h ^ 3 / (18 * t) - 13 * h1 ^ 3 / (6 * (t + 1)) + 13 * h2 ^ 3 / (6 * (t + 2)) -
        13 * h3 ^ 3 / (18 * (t + 3)) + h ^ 4 / (6 * t) - h1 ^ 4 / (2 * (t + 1)) +
        h2 ^ 4 / (2 * (t + 2)) - h3 ^ 4 / (6 * (t + 3)) + 9 * h1 / (4 * (t + 1) ^ 2) -
        29 * h2 / (6 * (t + 2) ^ 2) + 91 * h3 / (36 * (t + 3) ^ 2) -
        2 * h1 / (3 * (t + 1) ^ 3) + 13 * h2 / (6 * (t + 2) ^ 3) -
        4 * h3 / (3 * (t + 3) ^ 3) + h3 / (6 * (t + 3) ^ 4) +
        9 * h1 ^ 2 / (4 * (t + 1) ^ 2) - 15 * h2 ^ 2 / (4 * (t + 2) ^ 2) +
        7 * h3 ^ 2 / (4 * (t + 3) ^ 2) + h2 ^ 2 / (2 * (t + 2) ^ 3) -
        h3 ^ 2 / (2 * (t + 3) ^ 3) + h1 ^ 3 / (2 * (t + 1) ^ 2) -
        h2 ^ 3 / (t + 2) ^ 2 + h3 ^ 3 / (2 * (t + 3) ^ 2) := by
  intro h1 h2 h3
  have hh1 : h1 = (h * (t + 1) + 1) / (t + 1) := by dsimp only [h1]; field_simp
  have hh2 : h2 = (h * (t + 1) * (t + 2) + (2 * t + 3)) / ((t + 1) * (t + 2)) := by
    rw [show h2 = h1 + 1 / (t + 2) from rfl, hh1]; field_simp; ring
  have hh3 :
      h3 = (h * (t + 1) * (t + 2) * (t + 3) + (3 * t ^ 2 + 12 * t + 11)) /
        ((t + 1) * (t + 2) * (t + 3)) := by
    rw [show h3 = h2 + 1 / (t + 3) from rfl, hh2]; field_simp; ring
  rw [hh1, hh2, hh3]
  field_simp
  ring

/-- For every integer $k \ge 1$, `fourConsecHarmonicTerm k` expands into the 40-term rational
linear combination of terms $H_{k+m}^\ell / (k + m)^n$ ($m \in \{0, 1, 2, 3\}$). -/
theorem fourConsecHarmonicTerm_eq {k : ℕ} (hk : 1 ≤ k) :
    fourConsecHarmonicTerm k =
      11 / (24 * ((k : ℝ) + 1) ^ 2) - 131 / (72 * ((k : ℝ) + 2) ^ 2) +
        11 / (12 * ((k : ℝ) + 3) ^ 2) - 5 / (9 * ((k : ℝ) + 1) ^ 3) +
        109 / (72 * ((k : ℝ) + 2) ^ 3) - 41 / (36 * ((k : ℝ) + 3) ^ 3) +
        1 / (6 * ((k : ℝ) + 1) ^ 4) - 5 / (12 * ((k : ℝ) + 2) ^ 4) +
        11 / (36 * ((k : ℝ) + 3) ^ 4) + 11 * (harmonic k : ℝ) / (24 * (k : ℝ)) -
        41 * (harmonic (k + 1) : ℝ) / (18 * ((k : ℝ) + 1)) +
        197 * (harmonic (k + 2) : ℝ) / (72 * ((k : ℝ) + 2)) -
        11 * (harmonic (k + 3) : ℝ) / (12 * ((k : ℝ) + 3)) +
        73 * (harmonic k : ℝ) ^ 2 / (72 * (k : ℝ)) -
        11 * (harmonic (k + 1) : ℝ) ^ 2 / (3 * ((k : ℝ) + 1)) +
        97 * (harmonic (k + 2) : ℝ) ^ 2 / (24 * ((k : ℝ) + 2)) -
        25 * (harmonic (k + 3) : ℝ) ^ 2 / (18 * ((k : ℝ) + 3)) +
        13 * (harmonic k : ℝ) ^ 3 / (18 * (k : ℝ)) -
        13 * (harmonic (k + 1) : ℝ) ^ 3 / (6 * ((k : ℝ) + 1)) +
        13 * (harmonic (k + 2) : ℝ) ^ 3 / (6 * ((k : ℝ) + 2)) -
        13 * (harmonic (k + 3) : ℝ) ^ 3 / (18 * ((k : ℝ) + 3)) +
        (harmonic k : ℝ) ^ 4 / (6 * (k : ℝ)) -
        (harmonic (k + 1) : ℝ) ^ 4 / (2 * ((k : ℝ) + 1)) +
        (harmonic (k + 2) : ℝ) ^ 4 / (2 * ((k : ℝ) + 2)) -
        (harmonic (k + 3) : ℝ) ^ 4 / (6 * ((k : ℝ) + 3)) +
        9 * (harmonic (k + 1) : ℝ) / (4 * ((k : ℝ) + 1) ^ 2) -
        29 * (harmonic (k + 2) : ℝ) / (6 * ((k : ℝ) + 2) ^ 2) +
        91 * (harmonic (k + 3) : ℝ) / (36 * ((k : ℝ) + 3) ^ 2) -
        2 * (harmonic (k + 1) : ℝ) / (3 * ((k : ℝ) + 1) ^ 3) +
        13 * (harmonic (k + 2) : ℝ) / (6 * ((k : ℝ) + 2) ^ 3) -
        4 * (harmonic (k + 3) : ℝ) / (3 * ((k : ℝ) + 3) ^ 3) +
        (harmonic (k + 3) : ℝ) / (6 * ((k : ℝ) + 3) ^ 4) +
        9 * (harmonic (k + 1) : ℝ) ^ 2 / (4 * ((k : ℝ) + 1) ^ 2) -
        15 * (harmonic (k + 2) : ℝ) ^ 2 / (4 * ((k : ℝ) + 2) ^ 2) +
        7 * (harmonic (k + 3) : ℝ) ^ 2 / (4 * ((k : ℝ) + 3) ^ 2) +
        (harmonic (k + 2) : ℝ) ^ 2 / (2 * ((k : ℝ) + 2) ^ 3) -
        (harmonic (k + 3) : ℝ) ^ 2 / (2 * ((k : ℝ) + 3) ^ 3) +
        (harmonic (k + 1) : ℝ) ^ 3 / (2 * ((k : ℝ) + 1) ^ 2) -
        (harmonic (k + 2) : ℝ) ^ 3 / ((k : ℝ) + 2) ^ 2 +
        (harmonic (k + 3) : ℝ) ^ 3 / (2 * ((k : ℝ) + 3) ^ 2) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one)
  have hk2 : (k : ℝ) + 2 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_two)
  have hk3 : (k : ℝ) + 3 ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (by norm_num))
  have hh1 : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / ((k : ℝ) + 1) :=
    harmonic_succ_real k
  have hh2 : (harmonic (k + 2) : ℝ) = (harmonic (k + 1) : ℝ) + 1 / ((k : ℝ) + 2) := by
    rw [show k + 2 = (k + 1) + 1 from rfl, harmonic_succ_real (k + 1)]
    simp only [Nat.cast_add, Nat.cast_one, add_assoc]
    norm_num
  have hh3 : (harmonic (k + 3) : ℝ) = (harmonic (k + 2) : ℝ) + 1 / ((k : ℝ) + 3) := by
    rw [show k + 3 = (k + 2) + 1 from rfl, harmonic_succ_real (k + 2)]
    simp only [Nat.cast_add, Nat.cast_ofNat, add_assoc]
    norm_num
  rw [fourConsecHarmonicTerm_def, hh3, hh2, hh1]
  exact fourConsec_poly_eq (harmonic k : ℝ) (k : ℝ) hk0 hk1 hk2 hk3

/-- Shifted version of `fourConsecHarmonicTerm_eq` valid for every $k \in \mathbb{N}$ at
$k + 1$. -/
theorem fourConsecHarmonicTerm_succ_eq (k : ℕ) :
    fourConsecHarmonicTerm (k + 1) =
      11 / (24 * ((k : ℝ) + 2) ^ 2) - 131 / (72 * ((k : ℝ) + 3) ^ 2) +
        11 / (12 * ((k : ℝ) + 4) ^ 2) - 5 / (9 * ((k : ℝ) + 2) ^ 3) +
        109 / (72 * ((k : ℝ) + 3) ^ 3) - 41 / (36 * ((k : ℝ) + 4) ^ 3) +
        1 / (6 * ((k : ℝ) + 2) ^ 4) - 5 / (12 * ((k : ℝ) + 3) ^ 4) +
        11 / (36 * ((k : ℝ) + 4) ^ 4) + 11 * (harmonic (k + 1) : ℝ) / (24 * ((k : ℝ) + 1)) -
        41 * (harmonic (k + 2) : ℝ) / (18 * ((k : ℝ) + 2)) +
        197 * (harmonic (k + 3) : ℝ) / (72 * ((k : ℝ) + 3)) -
        11 * (harmonic (k + 4) : ℝ) / (12 * ((k : ℝ) + 4)) +
        73 * (harmonic (k + 1) : ℝ) ^ 2 / (72 * ((k : ℝ) + 1)) -
        11 * (harmonic (k + 2) : ℝ) ^ 2 / (3 * ((k : ℝ) + 2)) +
        97 * (harmonic (k + 3) : ℝ) ^ 2 / (24 * ((k : ℝ) + 3)) -
        25 * (harmonic (k + 4) : ℝ) ^ 2 / (18 * ((k : ℝ) + 4)) +
        13 * (harmonic (k + 1) : ℝ) ^ 3 / (18 * ((k : ℝ) + 1)) -
        13 * (harmonic (k + 2) : ℝ) ^ 3 / (6 * ((k : ℝ) + 2)) +
        13 * (harmonic (k + 3) : ℝ) ^ 3 / (6 * ((k : ℝ) + 3)) -
        13 * (harmonic (k + 4) : ℝ) ^ 3 / (18 * ((k : ℝ) + 4)) +
        (harmonic (k + 1) : ℝ) ^ 4 / (6 * ((k : ℝ) + 1)) -
        (harmonic (k + 2) : ℝ) ^ 4 / (2 * ((k : ℝ) + 2)) +
        (harmonic (k + 3) : ℝ) ^ 4 / (2 * ((k : ℝ) + 3)) -
        (harmonic (k + 4) : ℝ) ^ 4 / (6 * ((k : ℝ) + 4)) +
        9 * (harmonic (k + 2) : ℝ) / (4 * ((k : ℝ) + 2) ^ 2) -
        29 * (harmonic (k + 3) : ℝ) / (6 * ((k : ℝ) + 3) ^ 2) +
        91 * (harmonic (k + 4) : ℝ) / (36 * ((k : ℝ) + 4) ^ 2) -
        2 * (harmonic (k + 2) : ℝ) / (3 * ((k : ℝ) + 2) ^ 3) +
        13 * (harmonic (k + 3) : ℝ) / (6 * ((k : ℝ) + 3) ^ 3) -
        4 * (harmonic (k + 4) : ℝ) / (3 * ((k : ℝ) + 4) ^ 3) +
        (harmonic (k + 4) : ℝ) / (6 * ((k : ℝ) + 4) ^ 4) +
        9 * (harmonic (k + 2) : ℝ) ^ 2 / (4 * ((k : ℝ) + 2) ^ 2) -
        15 * (harmonic (k + 3) : ℝ) ^ 2 / (4 * ((k : ℝ) + 3) ^ 2) +
        7 * (harmonic (k + 4) : ℝ) ^ 2 / (4 * ((k : ℝ) + 4) ^ 2) +
        (harmonic (k + 3) : ℝ) ^ 2 / (2 * ((k : ℝ) + 3) ^ 3) -
        (harmonic (k + 4) : ℝ) ^ 2 / (2 * ((k : ℝ) + 4) ^ 3) +
        (harmonic (k + 2) : ℝ) ^ 3 / (2 * ((k : ℝ) + 2) ^ 2) -
        (harmonic (k + 3) : ℝ) ^ 3 / ((k : ℝ) + 3) ^ 2 +
        (harmonic (k + 4) : ℝ) ^ 3 / (2 * ((k : ℝ) + 4) ^ 2) := by
  simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_assoc,
    show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num,
    show (1 : ℝ) + 3 = 4 by norm_num, show k + 1 + 1 = k + 2 from rfl,
    show k + 1 + 2 = k + 3 from rfl, show k + 1 + 3 = k + 4 from rfl] using
    fourConsecHarmonicTerm_eq (Nat.succ_pos k)

/-! ### The Thirteen Subseries Summands and Telescoping Identities -/

/-- The $k$-th summand $\frac{11}{2(k+1)^2} - \frac{131}{6(k+2)^2} + \frac{11}{(k+3)^2}$ of the
first auxiliary subseries. -/
noncomputable def subseriesTerm1 (k : ℕ) : ℝ :=
  11 / (2 * ((k : ℝ) + 1) ^ 2) - 131 / (6 * ((k : ℝ) + 2) ^ 2) + 11 / ((k : ℝ) + 3) ^ 2

/-- Unfolding identity for `subseriesTerm1`. -/
theorem subseriesTerm1_def (k : ℕ) :
    subseriesTerm1 k =
      11 / (2 * ((k : ℝ) + 1) ^ 2) - 131 / (6 * ((k : ℝ) + 2) ^ 2) + 11 / ((k : ℝ) + 3) ^ 2 := rfl

/-- The $k$-th summand $-\frac{5}{(k+1)^3} + \frac{109}{8(k+2)^3} - \frac{41}{4(k+3)^3}$ of the
second auxiliary subseries. -/
noncomputable def subseriesTerm2 (k : ℕ) : ℝ :=
  -5 / ((k : ℝ) + 1) ^ 3 + 109 / (8 * ((k : ℝ) + 2) ^ 3) - 41 / (4 * ((k : ℝ) + 3) ^ 3)

/-- Unfolding identity for `subseriesTerm2`. -/
theorem subseriesTerm2_def (k : ℕ) :
    subseriesTerm2 k =
      -5 / ((k : ℝ) + 1) ^ 3 + 109 / (8 * ((k : ℝ) + 2) ^ 3) -
        41 / (4 * ((k : ℝ) + 3) ^ 3) := rfl

/-- The $k$-th summand $\frac{1}{(k+1)^4} - \frac{5}{2(k+2)^4} + \frac{11}{6(k+3)^4}$ of the
third auxiliary subseries. -/
noncomputable def subseriesTerm3 (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1) ^ 4 - 5 / (2 * ((k : ℝ) + 2) ^ 4) + 11 / (6 * ((k : ℝ) + 3) ^ 4)

/-- Unfolding identity for `subseriesTerm3`. -/
theorem subseriesTerm3_def (k : ℕ) :
    subseriesTerm3 k =
      1 / ((k : ℝ) + 1) ^ 4 - 5 / (2 * ((k : ℝ) + 2) ^ 4) + 11 / (6 * ((k : ℝ) + 3) ^ 4) := rfl

/-- The $k$-th summand
$\frac{11 H_k}{4 k} - \frac{41 H_{k+1}}{3(k+1)} + \frac{197 H_{k+2}}{12(k+2)} -
\frac{11 H_{k+3}}{2(k+3)}$ of the fourth auxiliary subseries. -/
noncomputable def subseriesTerm4 (k : ℕ) : ℝ :=
  11 * (harmonic k : ℝ) / (4 * (k : ℝ)) -
    41 * (harmonic (k + 1) : ℝ) / (3 * ((k : ℝ) + 1)) +
    197 * (harmonic (k + 2) : ℝ) / (12 * ((k : ℝ) + 2)) -
    11 * (harmonic (k + 3) : ℝ) / (2 * ((k : ℝ) + 3))

/-- Unfolding identity for `subseriesTerm4`. -/
theorem subseriesTerm4_def (k : ℕ) :
    subseriesTerm4 k =
      11 * (harmonic k : ℝ) / (4 * (k : ℝ)) -
        41 * (harmonic (k + 1) : ℝ) / (3 * ((k : ℝ) + 1)) +
        197 * (harmonic (k + 2) : ℝ) / (12 * ((k : ℝ) + 2)) -
        11 * (harmonic (k + 3) : ℝ) / (2 * ((k : ℝ) + 3)) := rfl

/-- The $k$-th summand
$\frac{73 H_k^2}{24 k} - \frac{11 H_{k+1}^2}{k+1} + \frac{97 H_{k+2}^2}{8(k+2)} -
\frac{25 H_{k+3}^2}{6(k+3)}$ of the fifth auxiliary subseries. -/
noncomputable def subseriesTerm5 (k : ℕ) : ℝ :=
  73 * (harmonic k : ℝ) ^ 2 / (24 * (k : ℝ)) -
    11 * (harmonic (k + 1) : ℝ) ^ 2 / ((k : ℝ) + 1) +
    97 * (harmonic (k + 2) : ℝ) ^ 2 / (8 * ((k : ℝ) + 2)) -
    25 * (harmonic (k + 3) : ℝ) ^ 2 / (6 * ((k : ℝ) + 3))

/-- Unfolding identity for `subseriesTerm5`. -/
theorem subseriesTerm5_def (k : ℕ) :
    subseriesTerm5 k =
      73 * (harmonic k : ℝ) ^ 2 / (24 * (k : ℝ)) -
        11 * (harmonic (k + 1) : ℝ) ^ 2 / ((k : ℝ) + 1) +
        97 * (harmonic (k + 2) : ℝ) ^ 2 / (8 * ((k : ℝ) + 2)) -
        25 * (harmonic (k + 3) : ℝ) ^ 2 / (6 * ((k : ℝ) + 3)) := rfl

/-- The $k$-th summand
$\frac{H_k^3}{3 k} - \frac{H_{k+1}^3}{k+1} + \frac{H_{k+2}^3}{k+2} - \frac{H_{k+3}^3}{3(k+3)}$
of the sixth auxiliary subseries. -/
noncomputable def subseriesTerm6 (k : ℕ) : ℝ :=
  (harmonic k : ℝ) ^ 3 / (3 * (k : ℝ)) - (harmonic (k + 1) : ℝ) ^ 3 / ((k : ℝ) + 1) +
    (harmonic (k + 2) : ℝ) ^ 3 / ((k : ℝ) + 2) -
    (harmonic (k + 3) : ℝ) ^ 3 / (3 * ((k : ℝ) + 3))

/-- Unfolding identity for `subseriesTerm6`. -/
theorem subseriesTerm6_def (k : ℕ) :
    subseriesTerm6 k =
      (harmonic k : ℝ) ^ 3 / (3 * (k : ℝ)) - (harmonic (k + 1) : ℝ) ^ 3 / ((k : ℝ) + 1) +
        (harmonic (k + 2) : ℝ) ^ 3 / ((k : ℝ) + 2) -
        (harmonic (k + 3) : ℝ) ^ 3 / (3 * ((k : ℝ) + 3)) := rfl

/-- The $k$-th summand
$\frac{H_k^4}{3 k} - \frac{H_{k+1}^4}{k+1} + \frac{H_{k+2}^4}{k+2} - \frac{H_{k+3}^4}{3(k+3)}$
of the seventh auxiliary subseries. -/
noncomputable def subseriesTerm7 (k : ℕ) : ℝ :=
  (harmonic k : ℝ) ^ 4 / (3 * (k : ℝ)) - (harmonic (k + 1) : ℝ) ^ 4 / ((k : ℝ) + 1) +
    (harmonic (k + 2) : ℝ) ^ 4 / ((k : ℝ) + 2) -
    (harmonic (k + 3) : ℝ) ^ 4 / (3 * ((k : ℝ) + 3))

/-- Unfolding identity for `subseriesTerm7`. -/
theorem subseriesTerm7_def (k : ℕ) :
    subseriesTerm7 k =
      (harmonic k : ℝ) ^ 4 / (3 * (k : ℝ)) - (harmonic (k + 1) : ℝ) ^ 4 / ((k : ℝ) + 1) +
        (harmonic (k + 2) : ℝ) ^ 4 / ((k : ℝ) + 2) -
        (harmonic (k + 3) : ℝ) ^ 4 / (3 * ((k : ℝ) + 3)) := rfl

/-- The $k$-th summand
$\frac{9 H_{k+1}}{2(k+1)^2} - \frac{29 H_{k+2}}{3(k+2)^2} + \frac{91 H_{k+3}}{18(k+3)^2}$ of the
eighth auxiliary subseries. -/
noncomputable def subseriesTerm8 (k : ℕ) : ℝ :=
  9 * (harmonic (k + 1) : ℝ) / (2 * ((k : ℝ) + 1) ^ 2) -
    29 * (harmonic (k + 2) : ℝ) / (3 * ((k : ℝ) + 2) ^ 2) +
    91 * (harmonic (k + 3) : ℝ) / (18 * ((k : ℝ) + 3) ^ 2)

/-- Unfolding identity for `subseriesTerm8`. -/
theorem subseriesTerm8_def (k : ℕ) :
    subseriesTerm8 k =
      9 * (harmonic (k + 1) : ℝ) / (2 * ((k : ℝ) + 1) ^ 2) -
        29 * (harmonic (k + 2) : ℝ) / (3 * ((k : ℝ) + 2) ^ 2) +
        91 * (harmonic (k + 3) : ℝ) / (18 * ((k : ℝ) + 3) ^ 2) := rfl

/-- The $k$-th summand
$-\frac{2 H_{k+1}}{(k+1)^3} + \frac{13 H_{k+2}}{2(k+2)^3} - \frac{4 H_{k+3}}{(k+3)^3}$ of the
ninth auxiliary subseries. -/
noncomputable def subseriesTerm9 (k : ℕ) : ℝ :=
  -2 * (harmonic (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 3 +
    13 * (harmonic (k + 2) : ℝ) / (2 * ((k : ℝ) + 2) ^ 3) -
    4 * (harmonic (k + 3) : ℝ) / ((k : ℝ) + 3) ^ 3

/-- Unfolding identity for `subseriesTerm9`. -/
theorem subseriesTerm9_def (k : ℕ) :
    subseriesTerm9 k =
      -2 * (harmonic (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 3 +
        13 * (harmonic (k + 2) : ℝ) / (2 * ((k : ℝ) + 2) ^ 3) -
        4 * (harmonic (k + 3) : ℝ) / ((k : ℝ) + 3) ^ 3 := rfl

/-- The $k$-th summand $\frac{H_{k+3}}{(k+3)^4}$ of the tenth auxiliary subseries. -/
noncomputable def subseriesTerm10 (k : ℕ) : ℝ :=
  (harmonic (k + 3) : ℝ) / ((k : ℝ) + 3) ^ 4

/-- Unfolding identity for `subseriesTerm10`. -/
theorem subseriesTerm10_def (k : ℕ) :
    subseriesTerm10 k = (harmonic (k + 3) : ℝ) / ((k : ℝ) + 3) ^ 4 := rfl

/-- The $k$-th summand
$\frac{9 H_{k+1}^2}{(k+1)^2} - \frac{15 H_{k+2}^2}{(k+2)^2} + \frac{7 H_{k+3}^2}{(k+3)^2}$ of
the eleventh auxiliary subseries. -/
noncomputable def subseriesTerm11 (k : ℕ) : ℝ :=
  9 * (harmonic (k + 1) : ℝ) ^ 2 / ((k : ℝ) + 1) ^ 2 -
    15 * (harmonic (k + 2) : ℝ) ^ 2 / ((k : ℝ) + 2) ^ 2 +
    7 * (harmonic (k + 3) : ℝ) ^ 2 / ((k : ℝ) + 3) ^ 2

/-- Unfolding identity for `subseriesTerm11`. -/
theorem subseriesTerm11_def (k : ℕ) :
    subseriesTerm11 k =
      9 * (harmonic (k + 1) : ℝ) ^ 2 / ((k : ℝ) + 1) ^ 2 -
        15 * (harmonic (k + 2) : ℝ) ^ 2 / ((k : ℝ) + 2) ^ 2 +
        7 * (harmonic (k + 3) : ℝ) ^ 2 / ((k : ℝ) + 3) ^ 2 := rfl

/-- The $k$-th summand $\frac{H_{k+2}^2}{(k+2)^3} - \frac{H_{k+3}^2}{(k+3)^3}$ of the twelfth
auxiliary subseries. -/
noncomputable def subseriesTerm12 (k : ℕ) : ℝ :=
  (harmonic (k + 2) : ℝ) ^ 2 / ((k : ℝ) + 2) ^ 3 -
    (harmonic (k + 3) : ℝ) ^ 2 / ((k : ℝ) + 3) ^ 3

/-- Unfolding identity for `subseriesTerm12`. -/
theorem subseriesTerm12_def (k : ℕ) :
    subseriesTerm12 k =
      (harmonic (k + 2) : ℝ) ^ 2 / ((k : ℝ) + 2) ^ 3 -
        (harmonic (k + 3) : ℝ) ^ 2 / ((k : ℝ) + 3) ^ 3 := rfl

/-- The $k$-th summand
$\frac{H_{k+1}^3}{2(k+1)^2} - \frac{H_{k+2}^3}{(k+2)^2} + \frac{H_{k+3}^3}{2(k+3)^2}$ of the
thirteenth auxiliary subseries. -/
noncomputable def subseriesTerm13 (k : ℕ) : ℝ :=
  (harmonic (k + 1) : ℝ) ^ 3 / (2 * ((k : ℝ) + 1) ^ 2) -
    (harmonic (k + 2) : ℝ) ^ 3 / ((k : ℝ) + 2) ^ 2 +
    (harmonic (k + 3) : ℝ) ^ 3 / (2 * ((k : ℝ) + 3) ^ 2)

/-- Unfolding identity for `subseriesTerm13`. -/
theorem subseriesTerm13_def (k : ℕ) :
    subseriesTerm13 k =
      (harmonic (k + 1) : ℝ) ^ 3 / (2 * ((k : ℝ) + 1) ^ 2) -
        (harmonic (k + 2) : ℝ) ^ 3 / ((k : ℝ) + 2) ^ 2 +
        (harmonic (k + 3) : ℝ) ^ 3 / (2 * ((k : ℝ) + 3) ^ 2) := rfl

/-- Telescoping difference rewriting for `subseriesTerm4`, valid for all $k \in \mathbb{N}$. -/
theorem subseriesTerm4_eq (k : ℕ) :
    subseriesTerm4 k =
      11 / 4 * ((harmonic k : ℝ) / (k : ℝ) - (harmonic (k + 1) : ℝ) / ((k : ℝ) + 1)) -
        131 / 12 *
          ((harmonic (k + 1) : ℝ) / ((k : ℝ) + 1) - (harmonic (k + 2) : ℝ) / ((k : ℝ) + 2)) +
        11 / 2 *
          ((harmonic (k + 2) : ℝ) / ((k : ℝ) + 2) - (harmonic (k + 3) : ℝ) / ((k : ℝ) + 3)) := by
  rw [subseriesTerm4_def]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Telescoping difference rewriting for `subseriesTerm5`, valid for all $k \in \mathbb{N}$. -/
theorem subseriesTerm5_eq (k : ℕ) :
    subseriesTerm5 k =
      73 / 24 *
          ((harmonic k : ℝ) ^ 2 / (k : ℝ) - (harmonic (k + 1) : ℝ) ^ 2 / ((k : ℝ) + 1)) -
        191 / 24 *
          ((harmonic (k + 1) : ℝ) ^ 2 / ((k : ℝ) + 1) -
            (harmonic (k + 2) : ℝ) ^ 2 / ((k : ℝ) + 2)) +
        25 / 6 *
          ((harmonic (k + 2) : ℝ) ^ 2 / ((k : ℝ) + 2) -
            (harmonic (k + 3) : ℝ) ^ 2 / ((k : ℝ) + 3)) := by
  rw [subseriesTerm5_def]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Telescoping difference rewriting for `subseriesTerm6`, valid for all $k \in \mathbb{N}$. -/
theorem subseriesTerm6_eq (k : ℕ) :
    subseriesTerm6 k =
      1 / 3 * ((harmonic k : ℝ) ^ 3 / (k : ℝ) - (harmonic (k + 3) : ℝ) ^ 3 / ((k : ℝ) + 3)) -
        ((harmonic (k + 1) : ℝ) ^ 3 / ((k : ℝ) + 1) -
          (harmonic (k + 2) : ℝ) ^ 3 / ((k : ℝ) + 2)) := by
  rw [subseriesTerm6_def]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Telescoping difference rewriting for `subseriesTerm7`, valid for all $k \in \mathbb{N}$. -/
theorem subseriesTerm7_eq (k : ℕ) :
    subseriesTerm7 k =
      1 / 3 * ((harmonic k : ℝ) ^ 4 / (k : ℝ) - (harmonic (k + 3) : ℝ) ^ 4 / ((k : ℝ) + 3)) -
        ((harmonic (k + 1) : ℝ) ^ 4 / ((k : ℝ) + 1) -
          (harmonic (k + 2) : ℝ) ^ 4 / ((k : ℝ) + 2)) := by
  rw [subseriesTerm7_def]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Telescoping difference rewriting for `subseriesTerm13`, valid for all $k \in \mathbb{N}$. -/
theorem subseriesTerm13_eq (k : ℕ) :
    subseriesTerm13 k =
      1 / 2 *
          ((harmonic (k + 1) : ℝ) ^ 3 / ((k : ℝ) + 1) ^ 2 -
            (harmonic (k + 2) : ℝ) ^ 3 / ((k : ℝ) + 2) ^ 2) -
        1 / 2 *
          ((harmonic (k + 2) : ℝ) ^ 3 / ((k : ℝ) + 2) ^ 2 -
            (harmonic (k + 3) : ℝ) ^ 3 / ((k : ℝ) + 3) ^ 2) := by
  rw [subseriesTerm13_def]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-! ### Decomposition into the Thirteen Subseries -/

/-- For every integer $k \ge 1$, `fourConsecHarmonicTerm k` decomposes as the rational linear
combination of the thirteen subseries summands `subseriesTerm1 k` through `subseriesTerm13 k`. -/
theorem fourConsecHarmonicTerm_eq_subseries {k : ℕ} (hk : 1 ≤ k) :
    fourConsecHarmonicTerm k =
      1 / 12 * subseriesTerm1 k + 1 / 9 * subseriesTerm2 k + 1 / 6 * subseriesTerm3 k +
        1 / 6 * subseriesTerm4 k + 1 / 3 * subseriesTerm5 k + 13 / 6 * subseriesTerm6 k +
        1 / 2 * subseriesTerm7 k + 1 / 2 * subseriesTerm8 k + 1 / 3 * subseriesTerm9 k +
        1 / 6 * subseriesTerm10 k + 1 / 4 * subseriesTerm11 k + 1 / 2 * subseriesTerm12 k +
        subseriesTerm13 k := by
  rw [fourConsecHarmonicTerm_eq hk, subseriesTerm1_def, subseriesTerm2_def, subseriesTerm3_def,
    subseriesTerm4_def, subseriesTerm5_def, subseriesTerm6_def, subseriesTerm7_def,
    subseriesTerm8_def, subseriesTerm9_def, subseriesTerm10_def, subseriesTerm11_def,
    subseriesTerm12_def, subseriesTerm13_def]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Shifted version of `fourConsecHarmonicTerm_eq_subseries` valid for every $k \in \mathbb{N}$
at $k + 1$. -/
theorem fourConsecHarmonicTerm_succ_eq_subseries (k : ℕ) :
    fourConsecHarmonicTerm (k + 1) =
      1 / 12 * subseriesTerm1 (k + 1) + 1 / 9 * subseriesTerm2 (k + 1) +
        1 / 6 * subseriesTerm3 (k + 1) + 1 / 6 * subseriesTerm4 (k + 1) +
        1 / 3 * subseriesTerm5 (k + 1) + 13 / 6 * subseriesTerm6 (k + 1) +
        1 / 2 * subseriesTerm7 (k + 1) + 1 / 2 * subseriesTerm8 (k + 1) +
        1 / 3 * subseriesTerm9 (k + 1) + 1 / 6 * subseriesTerm10 (k + 1) +
        1 / 4 * subseriesTerm11 (k + 1) + 1 / 2 * subseriesTerm12 (k + 1) +
        subseriesTerm13 (k + 1) :=
  fourConsecHarmonicTerm_eq_subseries (Nat.succ_pos k)

/-! ### Three-Factor Consecutive Harmonic Product Term and Decomposition -/

/-- The $k$-th term $\frac{H_k H_{k+1} H_{k+2}}{k(k+1)(k+2)}$ of the consecutive three-factor
harmonic product series. Note that at $k = 0$ the numerator vanishes and division by zero yields
`0`. -/
noncomputable def threeConsecHarmonicTerm (k : ℕ) : ℝ :=
  (harmonic k : ℝ) * (harmonic (k + 1) : ℝ) * (harmonic (k + 2) : ℝ) /
    ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2))

/-- Unfolding identity for `threeConsecHarmonicTerm`. -/
theorem threeConsecHarmonicTerm_def (k : ℕ) :
    threeConsecHarmonicTerm k =
      (harmonic k : ℝ) * (harmonic (k + 1) : ℝ) * (harmonic (k + 2) : ℝ) /
        ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := rfl

/-- At $k = 0$, `threeConsecHarmonicTerm 0 = 0`. -/
@[simp, grind =]
theorem threeConsecHarmonicTerm_zero : threeConsecHarmonicTerm 0 = 0 := by
  simp [threeConsecHarmonicTerm_def]

private lemma threeConsec_poly_eq (h t : ℝ) (ht0 : t ≠ 0) (ht1 : t + 1 ≠ 0) (ht2 : t + 2 ≠ 0) :
    let h1 := h + 1 / (t + 1)
    let h2 := h1 + 1 / (t + 2)
    h * h1 * h2 / (t * (t + 1) * (t + 2)) =
      (3 / 4 * (1 / (t + 1) ^ 2 - 1 / (t + 2) ^ 2) - 1 / 2 * (1 / (t + 2) ^ 2)) +
        (-1 / 2 * (1 / (t + 1) ^ 3 - 1 / (t + 2) ^ 3) + 1 / 4 * (1 / (t + 2) ^ 3)) +
        (3 / 4 * (h / t - h1 / (t + 1)) - 5 / 4 * (h1 / (t + 1) - h2 / (t + 2))) +
        (5 / 4 * (h ^ 2 / t - h1 ^ 2 / (t + 1)) -
          5 / 4 * (h1 ^ 2 / (t + 1) - h2 ^ 2 / (t + 2))) +
        (1 / 2 * (h ^ 3 / t - h1 ^ 3 / (t + 1)) -
          1 / 2 * (h1 ^ 3 / (t + 1) - h2 ^ 3 / (t + 2))) +
        (2 * (h1 / (t + 1) ^ 2 - h2 / (t + 2) ^ 2) + 1 / 2 * (h1 / (t + 1) ^ 2)) +
        1 / 2 * (h2 / (t + 2) ^ 3) +
        (h1 ^ 2 / (t + 1) ^ 2 - h2 ^ 2 / (t + 2) ^ 2) := by
  intro h1 h2
  dsimp only [h1, h2]
  field_simp
  ring

/-- For every integer $k \ge 1$, `threeConsecHarmonicTerm k` decomposes into telescoping
differences and shifted Euler-sum terms. -/
theorem threeConsecHarmonicTerm_eq {k : ℕ} (hk : 1 ≤ k) :
    threeConsecHarmonicTerm k =
      (3 / 4 * (1 / ((k : ℝ) + 1) ^ 2 - 1 / ((k : ℝ) + 2) ^ 2) -
          1 / 2 * (1 / ((k : ℝ) + 2) ^ 2)) +
        (-1 / 2 * (1 / ((k : ℝ) + 1) ^ 3 - 1 / ((k : ℝ) + 2) ^ 3) +
          1 / 4 * (1 / ((k : ℝ) + 2) ^ 3)) +
        (3 / 4 * ((harmonic k : ℝ) / (k : ℝ) - (harmonic (k + 1) : ℝ) / ((k : ℝ) + 1)) -
          5 / 4 * ((harmonic (k + 1) : ℝ) / ((k : ℝ) + 1) -
            (harmonic (k + 2) : ℝ) / ((k : ℝ) + 2))) +
        (5 / 4 * ((harmonic k : ℝ) ^ 2 / (k : ℝ) -
            (harmonic (k + 1) : ℝ) ^ 2 / ((k : ℝ) + 1)) -
          5 / 4 * ((harmonic (k + 1) : ℝ) ^ 2 / ((k : ℝ) + 1) -
            (harmonic (k + 2) : ℝ) ^ 2 / ((k : ℝ) + 2))) +
        (1 / 2 * ((harmonic k : ℝ) ^ 3 / (k : ℝ) -
            (harmonic (k + 1) : ℝ) ^ 3 / ((k : ℝ) + 1)) -
          1 / 2 * ((harmonic (k + 1) : ℝ) ^ 3 / ((k : ℝ) + 1) -
            (harmonic (k + 2) : ℝ) ^ 3 / ((k : ℝ) + 2))) +
        (2 * ((harmonic (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2 -
            (harmonic (k + 2) : ℝ) / ((k : ℝ) + 2) ^ 2) +
          1 / 2 * ((harmonic (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2)) +
        1 / 2 * ((harmonic (k + 2) : ℝ) / ((k : ℝ) + 2) ^ 3) +
        ((harmonic (k + 1) : ℝ) ^ 2 / ((k : ℝ) + 1) ^ 2 -
          (harmonic (k + 2) : ℝ) ^ 2 / ((k : ℝ) + 2) ^ 2) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one)
  have hk2 : (k : ℝ) + 2 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_two)
  have hh1 : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / ((k : ℝ) + 1) :=
    harmonic_succ_real k
  have hh2 : (harmonic (k + 2) : ℝ) = (harmonic (k + 1) : ℝ) + 1 / ((k : ℝ) + 2) := by
    rw [show k + 2 = (k + 1) + 1 from rfl, harmonic_succ_real (k + 1), Nat.cast_add, Nat.cast_one,
      add_assoc]
    norm_num
  rw [threeConsecHarmonicTerm_def, hh2, hh1]
  exact threeConsec_poly_eq (harmonic k : ℝ) (k : ℝ) hk0 hk1 hk2

/-- Shifted version of `threeConsecHarmonicTerm_eq` valid for every $k \in \mathbb{N}$ at
$k + 1$. -/
theorem threeConsecHarmonicTerm_succ_eq (k : ℕ) :
    threeConsecHarmonicTerm (k + 1) =
      (3 / 4 * (1 / ((k : ℝ) + 2) ^ 2 - 1 / ((k : ℝ) + 3) ^ 2) -
          1 / 2 * (1 / ((k : ℝ) + 3) ^ 2)) +
        (-1 / 2 * (1 / ((k : ℝ) + 2) ^ 3 - 1 / ((k : ℝ) + 3) ^ 3) +
          1 / 4 * (1 / ((k : ℝ) + 3) ^ 3)) +
        (3 / 4 * ((harmonic (k + 1) : ℝ) / ((k : ℝ) + 1) -
            (harmonic (k + 2) : ℝ) / ((k : ℝ) + 2)) -
          5 / 4 * ((harmonic (k + 2) : ℝ) / ((k : ℝ) + 2) -
            (harmonic (k + 3) : ℝ) / ((k : ℝ) + 3))) +
        (5 / 4 * ((harmonic (k + 1) : ℝ) ^ 2 / ((k : ℝ) + 1) -
            (harmonic (k + 2) : ℝ) ^ 2 / ((k : ℝ) + 2)) -
          5 / 4 * ((harmonic (k + 2) : ℝ) ^ 2 / ((k : ℝ) + 2) -
            (harmonic (k + 3) : ℝ) ^ 2 / ((k : ℝ) + 3))) +
        (1 / 2 * ((harmonic (k + 1) : ℝ) ^ 3 / ((k : ℝ) + 1) -
            (harmonic (k + 2) : ℝ) ^ 3 / ((k : ℝ) + 2)) -
          1 / 2 * ((harmonic (k + 2) : ℝ) ^ 3 / ((k : ℝ) + 2) -
            (harmonic (k + 3) : ℝ) ^ 3 / ((k : ℝ) + 3))) +
        (2 * ((harmonic (k + 2) : ℝ) / ((k : ℝ) + 2) ^ 2 -
            (harmonic (k + 3) : ℝ) / ((k : ℝ) + 3) ^ 2) +
          1 / 2 * ((harmonic (k + 2) : ℝ) / ((k : ℝ) + 2) ^ 2)) +
        1 / 2 * ((harmonic (k + 3) : ℝ) / ((k : ℝ) + 3) ^ 3) +
        ((harmonic (k + 2) : ℝ) ^ 2 / ((k : ℝ) + 2) ^ 2 -
          (harmonic (k + 3) : ℝ) ^ 2 / ((k : ℝ) + 3) ^ 2) := by
  simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_assoc,
    show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num,
    show k + 1 + 1 = k + 2 from rfl, show k + 1 + 2 = k + 3 from rfl] using
    threeConsecHarmonicTerm_eq (Nat.succ_pos k)

end Papers.arxiv_2507_19502
