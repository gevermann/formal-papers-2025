module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, Natalya Ter-Saakov,
   Doron Zeilberger, "Cutting 4 by $n$ grids into two congruent pieces", arXiv:2510.16153 (v2),
   https://arxiv.org/abs/2510.16153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16153.TransferAutomatonV2
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generating Function, Linear Recurrence, and OEIS Terms (`arXiv:2510.16153v2`)

Formalization of the degree-$11$ linear recurrence and rational ordinary generating function of the
$15$-state transfer automaton walk count `fsm15WalkCount` and the $4 \times n$ congruent-cut count
`fsm15SubCount` in `PowerSeries ℚ`, together with exact verification of the first $30$ OEIS terms
(`decoupage.tex`, lines 213–238 and 562–583), proved under standard Lean axioms.

## Main declarations
- `fsm15SubCount`, `fsm15SubCount_def`, `fsm15SubCount_eq_of_ne`, `fsm15SubCount_four`,
  `fsm15SubCount_zero`: subtraction-adjusted $15$-state walk count matching
  `gridAutCongruentCutCount 4`.
- `gfDenominatorPoly`, `gfNumeratorPoly`, `fsm15NumeratorPoly`,
  `fsm15NumeratorPoly_sub_six_mul`: rational generating function polynomials of
  `arXiv:2510.16153v2`.
- `fsm15WalkCount_linear_recurrence`, `fsm15WalkCount_initial_values`: degree-$11$ homogeneous
  linear recurrence for $n \ge 12$ and initial values $n = 1, \dots, 11$.
- `gfDenominatorPoly_mul_fsm15WalkCountSeries`, `gfDenominatorPoly_mul_fsm15SubCountSeries`:
  rational ordinary generating function identities in `PowerSeries ℚ`.
- `oeisFirst30`, `fsm15SubCount_eq_oeisFirst30`: exact verification of $c_1, \dots, c_{30}$.

## Source correspondence
- `decoupage.tex` (`arXiv:2510.16153v2`): Introduction (Theorem,
  lines 213–230, and first $30$ OEIS terms, lines 232–238) and Section "Maple packages and
  asymptotics" (lines 562–583).
-/

public section

namespace Papers.arxiv_2510_16153

open scoped BigOperators Matrix PowerSeries

section MatrixPowers15

private def mat15Int : Matrix (Fin 15) (Fin 15) ℤ :=
  transferMatrix15Nat.map Nat.cast

private def mat15Pow2 : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of ![
  ![1, 3, 3, 4, 4, 8, 6, 0, 1, 4, 0, 0, 0, 0, 0],
  ![0, 2, 1, 2, 2, 4, 4, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 1, 2, 2, 1, 4, 2, 0, 1, 2, 0, 0, 0, 0, 0],
  ![0, 2, 2, 3, 2, 5, 4, 0, 1, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 3, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 4, 3, 3, 0, 2, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 3, 3, 3, 0, 1, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 2, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 2, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 2, 1, 0, 1, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 3, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 2],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2]]

private def mat15Pow3 : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of ![
  ![1, 8, 8, 11, 20, 33, 26, 0, 9, 12, 0, 0, 0, 0, 0],
  ![0, 4, 3, 5, 11, 15, 14, 0, 5, 3, 0, 0, 0, 0, 0],
  ![0, 3, 4, 5, 8, 14, 10, 0, 5, 5, 0, 0, 0, 0, 0],
  ![0, 5, 5, 7, 12, 19, 16, 0, 6, 5, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 11, 12, 10, 0, 5, 5, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 12, 11, 10, 0, 5, 5, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 10, 10, 9, 0, 4, 4, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 5, 5, 4, 1, 1, 3, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 5, 5, 4, 0, 2, 3, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 5, 5, 4, 0, 3, 2, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 3, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 7, 4, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 5, 3],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 7, 5],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 5, 4]]

private def mat15Pow4 : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of ![
  ![1, 20, 20, 28, 89, 119, 99, 0, 42, 41, 0, 0, 0, 0, 0],
  ![0, 9, 8, 12, 45, 55, 49, 0, 20, 17, 0, 0, 0, 0, 0],
  ![0, 8, 9, 12, 37, 49, 40, 0, 19, 17, 0, 0, 0, 0, 0],
  ![0, 12, 12, 17, 53, 69, 59, 0, 25, 22, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 38, 38, 33, 0, 17, 16, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 38, 38, 33, 0, 16, 17, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 33, 33, 29, 0, 14, 14, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 16, 17, 14, 1, 6, 8, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 16, 17, 14, 0, 7, 8, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 17, 16, 14, 0, 8, 7, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 8, 8, 4],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 15, 12, 5],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 12, 8],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 17, 12],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 12, 9]]

private def mat15Pow5 : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of ![
  ![1, 49, 49, 69, 350, 417, 356, 0, 161, 151, 0, 0, 0, 0, 0],
  ![0, 21, 20, 29, 169, 195, 170, 0, 75, 70, 0, 0, 0, 0, 0],
  ![0, 20, 21, 29, 145, 172, 146, 0, 68, 63, 0, 0, 0, 0, 0],
  ![0, 29, 29, 41, 206, 244, 210, 0, 94, 87, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 126, 125, 109, 0, 55, 54, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 125, 126, 109, 0, 54, 55, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 109, 109, 95, 0, 47, 47, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 54, 55, 47, 1, 23, 24, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 54, 55, 47, 0, 24, 24, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 55, 54, 47, 0, 24, 24, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 17, 20, 12],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 1, 32, 32, 17],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 29, 20],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 41, 29],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 29, 21]]

private def mat15Pow6 : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of ![
  ![1, 119, 119, 168, 1285, 1442, 1242, 0, 578, 551, 0, 0, 0, 0, 0],
  ![0, 50, 49, 70, 609, 674, 584, 0, 270, 259, 0, 0, 0, 0, 0],
  ![0, 49, 50, 70, 531, 596, 512, 0, 240, 229, 0, 0, 0, 0, 0],
  ![0, 70, 70, 99, 754, 846, 730, 0, 338, 322, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 415, 414, 360, 0, 180, 180, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 414, 415, 360, 0, 180, 180, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 360, 360, 313, 0, 156, 156, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 180, 180, 156, 1, 78, 78, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 180, 180, 156, 0, 79, 78, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 180, 180, 156, 0, 78, 79, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 38, 49, 32],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 1, 70, 81, 49],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 50, 70, 49],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 70, 99, 70],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 49, 70, 50]]

private lemma mat15Int_pow_two : mat15Int ^ 2 = mat15Pow2 := by
  rw [sq]; ext i j; fin_cases i <;> (revert j; decide)

private lemma mat15Int_pow_three : mat15Int ^ 3 = mat15Pow3 := by
  rw [pow_succ, mat15Int_pow_two]; ext i j; fin_cases i <;> (revert j; decide)

private lemma mat15Int_pow_four : mat15Int ^ 4 = mat15Pow4 := by
  rw [pow_succ, mat15Int_pow_three]; ext i j; fin_cases i <;> (revert j; decide)

private lemma mat15Int_pow_five : mat15Int ^ 5 = mat15Pow5 := by
  rw [pow_succ, mat15Int_pow_four]; ext i j; fin_cases i <;> (revert j; decide)

private lemma mat15Int_pow_six : mat15Int ^ 6 = mat15Pow6 := by
  rw [pow_succ, mat15Int_pow_five]; ext i j; fin_cases i <;> (revert j; decide)

end MatrixPowers15

section PolynomialsAndSubCount

/-- Subtraction-adjusted $15$-state walk count: agrees with `fsm15WalkCount n` for all $n \ne 4$,
and subtracts the $6$ excess $n = 4$ reflection ties at $n = 4$. -/
@[expose] def fsm15SubCount (n : ℕ) : ℕ :=
  if n = 4 then fsm15WalkCount 4 - 6 else fsm15WalkCount n

/-- Definitional unfolding of `fsm15SubCount`. -/
lemma fsm15SubCount_def :
    fsm15SubCount = fun n : ℕ ↦ if n = 4 then fsm15WalkCount 4 - 6 else fsm15WalkCount n := rfl

/-- Evaluation of `fsm15SubCount` away from $n = 4$. -/
@[simp, grind =] lemma fsm15SubCount_eq_of_ne {n : ℕ} (hn : n ≠ 4) :
    fsm15SubCount n = fsm15WalkCount n := ite_eq_right hn

/-- Evaluation of `fsm15SubCount` at $n = 4$. -/
@[simp, grind =] lemma fsm15SubCount_four :
    fsm15SubCount 4 = fsm15WalkCount 4 - 6 := rfl

/-- Base value `fsm15SubCount 0 = 0`. -/
lemma fsm15SubCount_zero : fsm15SubCount 0 = 0 := by simp

/-- Degree-$11$ denominator polynomial
$(x - 1)^2 (x + 1)(x^4 + 2x^2 - 1)(x^4 + 3x^2 - 1)$ of the `v2` ordinary generating function
(`decoupage.tex`, lines 219 and 566). -/
noncomputable def gfDenominatorPoly : Polynomial ℚ :=
  (Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) * (Polynomial.X ^ 4 + 2 * Polynomial.X ^ 2 - 1) *
    (Polynomial.X ^ 4 + 3 * Polynomial.X ^ 2 - 1)

/-- Definitional unfolding of `gfDenominatorPoly`. -/
lemma gfDenominatorPoly_def :
    gfDenominatorPoly =
      (Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) * (Polynomial.X ^ 4 + 2 * Polynomial.X ^ 2 - 1) *
        (Polynomial.X ^ 4 + 3 * Polynomial.X ^ 2 - 1) := by
  unfold gfDenominatorPoly; rfl

/-- Expanded form of `gfDenominatorPoly`. -/
theorem gfDenominatorPoly_expanded :
    gfDenominatorPoly =
      1 - Polynomial.X - 6 * Polynomial.X ^ 2 + 6 * Polynomial.X ^ 3 +
        9 * Polynomial.X ^ 4 - 9 * Polynomial.X ^ 5 + Polynomial.X ^ 6 -
        Polynomial.X ^ 7 - 4 * Polynomial.X ^ 8 + 4 * Polynomial.X ^ 9 -
        Polynomial.X ^ 10 + Polynomial.X ^ 11 := by
  rw [gfDenominatorPoly_def]; ring

/-- Degree-$15$ numerator polynomial of the `v2` ordinary generating function
(`decoupage.tex`, lines 221–225 and 570–573). -/
noncomputable def gfNumeratorPoly : Polynomial ℚ :=
  Polynomial.X * (1 + 2 * Polynomial.X - 4 * Polynomial.X ^ 2 - 11 * Polynomial.X ^ 3 +
    11 * Polynomial.X ^ 4 + 38 * Polynomial.X ^ 5 - 35 * Polynomial.X ^ 6 -
    50 * Polynomial.X ^ 7 + 50 * Polynomial.X ^ 8 - 5 * Polynomial.X ^ 9 +
    5 * Polynomial.X ^ 10 + 24 * Polynomial.X ^ 11 - 24 * Polynomial.X ^ 12 +
    6 * Polynomial.X ^ 13 - 6 * Polynomial.X ^ 14)

/-- Definitional unfolding of `gfNumeratorPoly`. -/
lemma gfNumeratorPoly_def :
    gfNumeratorPoly =
      Polynomial.X * (1 + 2 * Polynomial.X - 4 * Polynomial.X ^ 2 - 11 * Polynomial.X ^ 3 +
        11 * Polynomial.X ^ 4 + 38 * Polynomial.X ^ 5 - 35 * Polynomial.X ^ 6 -
        50 * Polynomial.X ^ 7 + 50 * Polynomial.X ^ 8 - 5 * Polynomial.X ^ 9 +
        5 * Polynomial.X ^ 10 + 24 * Polynomial.X ^ 11 - 24 * Polynomial.X ^ 12 +
        6 * Polynomial.X ^ 13 - 6 * Polynomial.X ^ 14) := by
  unfold gfNumeratorPoly; rfl

/-- Expanded form of `gfNumeratorPoly`. -/
theorem gfNumeratorPoly_expanded :
    gfNumeratorPoly =
      Polynomial.X + 2 * Polynomial.X ^ 2 - 4 * Polynomial.X ^ 3 - 11 * Polynomial.X ^ 4 +
        11 * Polynomial.X ^ 5 + 38 * Polynomial.X ^ 6 - 35 * Polynomial.X ^ 7 -
        50 * Polynomial.X ^ 8 + 50 * Polynomial.X ^ 9 - 5 * Polynomial.X ^ 10 +
        5 * Polynomial.X ^ 11 + 24 * Polynomial.X ^ 12 - 24 * Polynomial.X ^ 13 +
        6 * Polynomial.X ^ 14 - 6 * Polynomial.X ^ 15 := by
  rw [gfNumeratorPoly_def]; ring

/-- Degree-$11$ numerator polynomial for the unadjusted `15`-state walk count `fsm15WalkCount`. -/
noncomputable def fsm15NumeratorPoly : Polynomial ℚ :=
  Polynomial.X * (1 + 2 * Polynomial.X - 4 * Polynomial.X ^ 2 - 5 * Polynomial.X ^ 3 +
    5 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 + Polynomial.X ^ 6 +
    4 * Polynomial.X ^ 7 - 4 * Polynomial.X ^ 8 + Polynomial.X ^ 9 - Polynomial.X ^ 10)

/-- Definitional unfolding of `fsm15NumeratorPoly`. -/
lemma fsm15NumeratorPoly_def :
    fsm15NumeratorPoly =
      Polynomial.X * (1 + 2 * Polynomial.X - 4 * Polynomial.X ^ 2 - 5 * Polynomial.X ^ 3 +
        5 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 + Polynomial.X ^ 6 +
        4 * Polynomial.X ^ 7 - 4 * Polynomial.X ^ 8 + Polynomial.X ^ 9 - Polynomial.X ^ 10) := by
  unfold fsm15NumeratorPoly; rfl

/-- Expanded form of `fsm15NumeratorPoly`. -/
theorem fsm15NumeratorPoly_expanded :
    fsm15NumeratorPoly =
      Polynomial.X + 2 * Polynomial.X ^ 2 - 4 * Polynomial.X ^ 3 - 5 * Polynomial.X ^ 4 +
        5 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 6 + Polynomial.X ^ 7 +
        4 * Polynomial.X ^ 8 - 4 * Polynomial.X ^ 9 + Polynomial.X ^ 10 - Polynomial.X ^ 11 := by
  rw [fsm15NumeratorPoly_def]; ring

/-- Relation between the unadjusted `fsm15WalkCount` numerator polynomial and `gfNumeratorPoly`. -/
theorem fsm15NumeratorPoly_sub_six_mul :
    fsm15NumeratorPoly - 6 * Polynomial.X ^ 4 * gfDenominatorPoly = gfNumeratorPoly := by
  rw [fsm15NumeratorPoly_def, gfDenominatorPoly_def, gfNumeratorPoly_def]
  ring

end PolynomialsAndSubCount

section LinearRecurrence15

private def oddAcceptVec15 : Fin 15 → ℤ :=
  fun j ↦ if j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 then 1 else 0

private def evenAcceptVec15 : Fin 15 → ℤ :=
  fun j ↦ if j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
    j = 11 ∨ j = 12 ∨ j = 14 then 1 else 0

private lemma fsm15WalkCount_odd_cast (k : ℕ) :
    (fsm15WalkCount (2 * k + 1) : ℤ) =
      ∑ i ∈ ({0, 4, 7, 11} : Finset (Fin 15)),
        ∑ j : Fin 15, (mat15Int ^ k) i j * oddAcceptVec15 j := by
  rw [fsm15WalkCount_succ]
  have hnot_even : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot_even h)), show 2 * k / 2 = k by omega]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow :
      ((transferMatrix15Nat ^ k).map Nat.cast : Matrix (Fin 15) (Fin 15) ℤ) = mat15Int ^ k :=
    (RingHom.mapMatrix (Nat.castRingHom ℤ)).map_pow transferMatrix15Nat k
  rw [← hpow]
  simp only [Matrix.map_apply, oddAcceptVec15, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  congr 1

private lemma fsm15WalkCount_even_cast (k : ℕ) :
    (fsm15WalkCount (2 * k + 2) : ℤ) =
      ∑ i ∈ ({0, 4, 7, 11} : Finset (Fin 15)),
        ∑ j : Fin 15, (mat15Int ^ k) i j * evenAcceptVec15 j := by
  rw [fsm15WalkCount_succ]
  have heven : Even (2 * k + 2) := ⟨k + 1, by omega⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h heven)), show (2 * k + 1) / 2 = k by omega]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow :
      ((transferMatrix15Nat ^ k).map Nat.cast : Matrix (Fin 15) (Fin 15) ℤ) = mat15Int ^ k :=
    (RingHom.mapMatrix (Nat.castRingHom ℤ)).map_pow transferMatrix15Nat k
  rw [← hpow]
  simp only [Matrix.map_apply, evenAcceptVec15, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  congr 1

private lemma recurrence_kernel_even :
    (mat15Pow5.mulVec evenAcceptVec15 - mat15Pow5.mulVec oddAcceptVec15 -
      6 • mat15Pow4.mulVec evenAcceptVec15 + 6 • mat15Pow4.mulVec oddAcceptVec15 +
      9 • mat15Pow3.mulVec evenAcceptVec15 - 9 • mat15Pow3.mulVec oddAcceptVec15 +
      mat15Pow2.mulVec evenAcceptVec15 - mat15Pow2.mulVec oddAcceptVec15 -
      4 • mat15Int.mulVec evenAcceptVec15 + 4 • mat15Int.mulVec oddAcceptVec15 -
      evenAcceptVec15 + oddAcceptVec15) = 0 := by
  ext i; fin_cases i <;> decide

private lemma recurrence_kernel_odd :
    (mat15Pow6.mulVec oddAcceptVec15 - mat15Pow5.mulVec evenAcceptVec15 -
      6 • mat15Pow5.mulVec oddAcceptVec15 + 6 • mat15Pow4.mulVec evenAcceptVec15 +
      9 • mat15Pow4.mulVec oddAcceptVec15 - 9 • mat15Pow3.mulVec evenAcceptVec15 +
      mat15Pow3.mulVec oddAcceptVec15 - mat15Pow2.mulVec evenAcceptVec15 -
      4 • mat15Pow2.mulVec oddAcceptVec15 + 4 • mat15Int.mulVec evenAcceptVec15 -
      mat15Int.mulVec oddAcceptVec15 + evenAcceptVec15) = 0 := by
  ext i; fin_cases i <;> decide

/-- Degree-$11$ homogeneous linear recurrence satisfied by `fsm15WalkCount n` for all
$n \ge 12$. -/
theorem fsm15WalkCount_linear_recurrence (n : ℕ) (hn : 12 ≤ n) :
    (fsm15WalkCount n : ℤ) - fsm15WalkCount (n - 1) - 6 * fsm15WalkCount (n - 2) +
      6 * fsm15WalkCount (n - 3) + 9 * fsm15WalkCount (n - 4) -
      9 * fsm15WalkCount (n - 5) + fsm15WalkCount (n - 6) - fsm15WalkCount (n - 7) -
      4 * fsm15WalkCount (n - 8) + 4 * fsm15WalkCount (n - 9) -
      fsm15WalkCount (n - 10) + fsm15WalkCount (n - 11) = 0 := by
  have hmulVec : ∀ (i : Fin 15) (k r : ℕ) (v : Fin 15 → ℤ),
      ∑ j : Fin 15, (mat15Int ^ (k + r)) i j * v j =
        ∑ j : Fin 15, (mat15Int ^ k) i j * ((mat15Int ^ r).mulVec v j) := by
    intro i k r v; rw [pow_add]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rcases Nat.even_or_odd (n - 12) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hidx : n - 11 = 2 * k + 1 ∧ n - 10 = 2 * k + 2 ∧ n - 9 = 2 * (k + 1) + 1 ∧
        n - 8 = 2 * (k + 1) + 2 ∧ n - 7 = 2 * (k + 2) + 1 ∧ n - 6 = 2 * (k + 2) + 2 ∧
        n - 5 = 2 * (k + 3) + 1 ∧ n - 4 = 2 * (k + 3) + 2 ∧ n - 3 = 2 * (k + 4) + 1 ∧
        n - 2 = 2 * (k + 4) + 2 ∧ n - 1 = 2 * (k + 5) + 1 ∧ n = 2 * (k + 5) + 2 := by omega
    obtain ⟨h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0⟩ := hidx
    rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
    simp only [fsm15WalkCount_odd_cast, fsm15WalkCount_even_cast, hmulVec, pow_one,
      mat15Int_pow_two, mat15Int_pow_three, mat15Int_pow_four, mat15Int_pow_five,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hker := congrFun recurrence_kernel_even j
    simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at hker
    linear_combination (mat15Int ^ k) i j * hker
  · have hidx : n - 11 = 2 * k + 2 ∧ n - 10 = 2 * (k + 1) + 1 ∧ n - 9 = 2 * (k + 1) + 2 ∧
        n - 8 = 2 * (k + 2) + 1 ∧ n - 7 = 2 * (k + 2) + 2 ∧ n - 6 = 2 * (k + 3) + 1 ∧
        n - 5 = 2 * (k + 3) + 2 ∧ n - 4 = 2 * (k + 4) + 1 ∧ n - 3 = 2 * (k + 4) + 2 ∧
        n - 2 = 2 * (k + 5) + 1 ∧ n - 1 = 2 * (k + 5) + 2 ∧ n = 2 * (k + 6) + 1 := by omega
    obtain ⟨h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0⟩ := hidx
    rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
    simp only [fsm15WalkCount_odd_cast, fsm15WalkCount_even_cast, hmulVec, pow_one,
      mat15Int_pow_two, mat15Int_pow_three, mat15Int_pow_four, mat15Int_pow_five,
      mat15Int_pow_six, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hker := congrFun recurrence_kernel_odd j
    simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at hker
    linear_combination (mat15Int ^ k) i j * hker

end LinearRecurrence15

section GeneratingFunctionAndOEIS

/-- Initial values of `fsm15WalkCount n` for $1 \le n \le 11$. -/
theorem fsm15WalkCount_initial_values :
    fsm15WalkCount 1 = 1 ∧ fsm15WalkCount 2 = 3 ∧ fsm15WalkCount 3 = 5 ∧
    fsm15WalkCount 4 = 12 ∧ fsm15WalkCount 5 = 20 ∧ fsm15WalkCount 6 = 46 ∧
    fsm15WalkCount 7 = 76 ∧ fsm15WalkCount 8 = 171 ∧ fsm15WalkCount 9 = 277 ∧
    fsm15WalkCount 10 = 615 ∧ fsm15WalkCount 11 = 981 := by
  have h1 : (fsm15WalkCount 1 : ℤ) = 1 := by rw [fsm15WalkCount_odd_cast 0]; decide
  have h2 : (fsm15WalkCount 2 : ℤ) = 3 := by rw [fsm15WalkCount_even_cast 0]; decide
  have h3 : (fsm15WalkCount 3 : ℤ) = 5 := by rw [fsm15WalkCount_odd_cast 1, pow_one]; decide
  have h4 : (fsm15WalkCount 4 : ℤ) = 12 := by rw [fsm15WalkCount_even_cast 1, pow_one]; decide
  have h5 : (fsm15WalkCount 5 : ℤ) = 20 := by
    rw [fsm15WalkCount_odd_cast 2, mat15Int_pow_two]; decide
  have h6 : (fsm15WalkCount 6 : ℤ) = 46 := by
    rw [fsm15WalkCount_even_cast 2, mat15Int_pow_two]; decide
  have h7 : (fsm15WalkCount 7 : ℤ) = 76 := by
    rw [fsm15WalkCount_odd_cast 3, mat15Int_pow_three]; decide
  have h8 : (fsm15WalkCount 8 : ℤ) = 171 := by
    rw [fsm15WalkCount_even_cast 3, mat15Int_pow_three]; decide
  have h9 : (fsm15WalkCount 9 : ℤ) = 277 := by
    rw [fsm15WalkCount_odd_cast 4, mat15Int_pow_four]; decide
  have h10 : (fsm15WalkCount 10 : ℤ) = 615 := by
    rw [fsm15WalkCount_even_cast 4, mat15Int_pow_four]; decide
  have h11 : (fsm15WalkCount 11 : ℤ) = 981 := by
    rw [fsm15WalkCount_odd_cast 5, mat15Int_pow_five]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private noncomputable def gfDenomCoeff : Fin 12 → ℚ :=
  ![1, -1, -6, 6, 9, -9, 1, -1, -4, 4, -1, 1]

private lemma gfDenominatorPoly_coeff (d : ℕ) :
    gfDenominatorPoly.coeff d =
      if hd : d < 12 then gfDenomCoeff ⟨d, hd⟩ else 0 := by
  rw [gfDenominatorPoly_expanded]
  split_ifs with hd
  · interval_cases d <;>
      simp [gfDenomCoeff, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one,
      show d ≠ 0 by omega, show 1 ≠ d by omega, show d ≠ 2 by omega, show d ≠ 3 by omega,
      show d ≠ 4 by omega, show d ≠ 5 by omega, show d ≠ 6 by omega, show d ≠ 7 by omega,
      show d ≠ 8 by omega, show d ≠ 9 by omega, show d ≠ 10 by omega, show d ≠ 11 by omega]

/-- Rational ordinary generating function identity in `PowerSeries ℚ` for `fsm15WalkCount`. -/
theorem gfDenominatorPoly_mul_fsm15WalkCountSeries :
    (gfDenominatorPoly : PowerSeries ℚ) *
        PowerSeries.mk (fun n ↦ (fsm15WalkCount n : ℚ)) =
      (fsm15NumeratorPoly : PowerSeries ℚ) := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (PowerSeries.coeff i) (gfDenominatorPoly : PowerSeries ℚ) *
      (PowerSeries.coeff j) (PowerSeries.mk fun m ↦ (fsm15WalkCount m : ℚ)))]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk, gfDenominatorPoly_coeff]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := fsm15WalkCount_initial_values
  by_cases hn12 : 12 ≤ n
  · have hnum : fsm15NumeratorPoly.coeff n = 0 := by
      rw [fsm15NumeratorPoly_expanded]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X,
        show 1 ≠ n by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
        show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega,
        show n ≠ 9 by omega, show n ≠ 10 by omega, show n ≠ 11 by omega]
    rw [hnum, ← Finset.sum_range_add_sum_Ico _ (by omega : 12 ≤ n + 1)]
    have htail : ∑ d ∈ Finset.Ico 12 (n + 1),
        (if hd : d < 12 then gfDenomCoeff ⟨d, hd⟩ else 0) *
          (fsm15WalkCount (n - d) : ℚ) = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by
        split_ifs with hd'
        · simp only [Finset.mem_Ico] at hd; omega
        · simp
    rw [htail, add_zero]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.reduceLT, ↓reduceDIte, gfDenomCoeff]
    have hrec : ((fsm15WalkCount n : ℤ) - fsm15WalkCount (n - 1) -
        6 * fsm15WalkCount (n - 2) + 6 * fsm15WalkCount (n - 3) +
        9 * fsm15WalkCount (n - 4) - 9 * fsm15WalkCount (n - 5) +
        fsm15WalkCount (n - 6) - fsm15WalkCount (n - 7) -
        4 * fsm15WalkCount (n - 8) + 4 * fsm15WalkCount (n - 9) -
        fsm15WalkCount (n - 10) + fsm15WalkCount (n - 11) : ℚ) = 0 := by
      exact_mod_cast fsm15WalkCount_linear_recurrence n hn12
    simpa [Nat.sub_zero, sub_eq_add_neg] using hrec
  · rw [fsm15NumeratorPoly_expanded]
    interval_cases n <;>
      simp [Finset.sum_range_succ, Polynomial.coeff_X_pow, Polynomial.coeff_X, gfDenomCoeff,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11] <;>
      norm_num

/-- Rational ordinary generating function identity in `PowerSeries ℚ` for `fsm15SubCount`
(`decoupage.tex`, lines 218–225 and 566–573). -/
theorem gfDenominatorPoly_mul_fsm15SubCountSeries :
    (gfDenominatorPoly : PowerSeries ℚ) *
        PowerSeries.mk (fun n ↦ (fsm15SubCount n : ℚ)) =
      (gfNumeratorPoly : PowerSeries ℚ) := by
  have hseries : PowerSeries.mk (fun n ↦ (fsm15SubCount n : ℚ)) =
      PowerSeries.mk (fun n ↦ (fsm15WalkCount n : ℚ)) -
        ((6 * Polynomial.X ^ 4 : Polynomial ℚ) : PowerSeries ℚ) := by
    ext n
    simp only [map_sub, PowerSeries.coeff_mk, Polynomial.coeff_coe]
    rw [show (6 * Polynomial.X ^ 4 : Polynomial ℚ) = Polynomial.C 6 * Polynomial.X ^ 4 by
      simp only [map_ofNat], Polynomial.coeff_C_mul_X_pow]
    by_cases hn : n = 4
    · subst hn
      have h4 : fsm15WalkCount 4 = 12 := fsm15WalkCount_initial_values.2.2.2.1
      rw [fsm15SubCount_four, h4]
      norm_num
    · rw [fsm15SubCount_eq_of_ne hn, ite_eq_right hn, sub_zero]
  rw [hseries, mul_sub, gfDenominatorPoly_mul_fsm15WalkCountSeries,
    ← Polynomial.coe_mul, ← Polynomial.coe_sub, mul_comm gfDenominatorPoly,
    fsm15NumeratorPoly_sub_six_mul]

/-- First $30$ terms $c_1, \dots, c_{30}$ counting congruent cuts of $4 \times n$ grids
(`decoupage.tex`, lines 234–237). -/
@[expose] def oeisFirst30 : Fin 30 → ℕ :=
  ![1, 3, 5, 6, 20, 46, 76, 171, 277, 615, 981, 2158, 3404, 7440, 11644,
    25335, 39433, 85525, 132601, 286944, 443664, 958524, 1479124,
    3191905, 4918545, 10605207, 16325329, 35178876, 54113204, 116555530]

/-- Definitional unfolding of `oeisFirst30`. -/
lemma oeisFirst30_def : oeisFirst30 =
    ![1, 3, 5, 6, 20, 46, 76, 171, 277, 615, 981, 2158, 3404, 7440, 11644,
      25335, 39433, 85525, 132601, 286944, 443664, 958524, 1479124,
      3191905, 4918545, 10605207, 16325329, 35178876, 54113204, 116555530] := rfl

private lemma fsm15WalkCount_step_of_ge_twelve {n : ℕ} (hn : 12 ≤ n) :
    (fsm15WalkCount n : ℤ) =
      fsm15WalkCount (n - 1) + 6 * fsm15WalkCount (n - 2) - 6 * fsm15WalkCount (n - 3) -
      9 * fsm15WalkCount (n - 4) + 9 * fsm15WalkCount (n - 5) - fsm15WalkCount (n - 6) +
      fsm15WalkCount (n - 7) + 4 * fsm15WalkCount (n - 8) - 4 * fsm15WalkCount (n - 9) +
      fsm15WalkCount (n - 10) - fsm15WalkCount (n - 11) := by
  linarith [fsm15WalkCount_linear_recurrence n hn]

/-- Exact match of `fsm15SubCount (k + 1)` with the first $30$ OEIS terms for all
$k \in \{0, \dots, 29\}$. -/
theorem fsm15SubCount_eq_oeisFirst30 (k : Fin 30) :
    fsm15SubCount (k + 1) = oeisFirst30 k := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := fsm15WalkCount_initial_values
  have st : ∀ (m v : ℕ), 12 ≤ m →
      (fsm15WalkCount (m - 1) : ℤ) + 6 * fsm15WalkCount (m - 2) -
        6 * fsm15WalkCount (m - 3) - 9 * fsm15WalkCount (m - 4) +
        9 * fsm15WalkCount (m - 5) - fsm15WalkCount (m - 6) +
        fsm15WalkCount (m - 7) + 4 * fsm15WalkCount (m - 8) -
        4 * fsm15WalkCount (m - 9) + fsm15WalkCount (m - 10) -
        fsm15WalkCount (m - 11) = (v : ℤ) → fsm15WalkCount m = v := by
    intro m v hm hv; have h := fsm15WalkCount_step_of_ge_twelve hm; omega
  have c12 := st 12 2158 (by omega) (by norm_num [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11])
  have c13 := st 13 3404 (by omega) (by norm_num [c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12])
  have c14 := st 14 7440 (by omega) (by norm_num [c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13])
  have c15 := st 15 11644 (by omega) (by norm_num [c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14])
  have c16 := st 16 25335 (by omega) (by norm_num [c5, c6, c7, c8, c9, c10, c11, c12, c13, c14,
    c15])
  have c17 := st 17 39433 (by omega) (by norm_num [c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
    c16])
  have c18 := st 18 85525 (by omega) (by norm_num [c7, c8, c9, c10, c11, c12, c13, c14, c15, c16,
    c17])
  have c19 := st 19 132601 (by omega)
    (by norm_num [c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18])
  have c20 := st 20 286944 (by omega)
    (by norm_num [c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19])
  have c21 := st 21 443664 (by omega)
    (by norm_num [c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20])
  have c22 := st 22 958524 (by omega)
    (by norm_num [c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21])
  have c23 := st 23 1479124 (by omega)
    (by norm_num [c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22])
  have c24 := st 24 3191905 (by omega)
    (by norm_num [c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23])
  have c25 := st 25 4918545 (by omega)
    (by norm_num [c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24])
  have c26 := st 26 10605207 (by omega)
    (by norm_num [c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25])
  have c27 := st 27 16325329 (by omega)
    (by norm_num [c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26])
  have c28 := st 28 35178876 (by omega)
    (by norm_num [c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27])
  have c29 := st 29 54113204 (by omega)
    (by norm_num [c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28])
  have c30 := st 30 116555530 (by omega)
    (by norm_num [c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29])
  have c4sub : fsm15SubCount 4 = 6 := by rw [fsm15SubCount_four, c4]
  have ss : ∀ (i : ℕ) (hi : i < 30) (hne : i + 1 ≠ 4) (v : ℕ),
      fsm15WalkCount (i + 1) = v → oeisFirst30 ⟨i, hi⟩ = v →
      fsm15SubCount ((⟨i, hi⟩ : Fin 30) + 1) = oeisFirst30 ⟨i, hi⟩ := by
    intro i hi hne v h1 h2; change fsm15SubCount (i + 1) = oeisFirst30 ⟨i, hi⟩
    rw [fsm15SubCount_eq_of_ne hne, h1, h2]
  rcases k with ⟨k, hk⟩
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
             _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
             _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals first
    | exact ss 0 hk (by omega) 1 c1 rfl | exact ss 1 hk (by omega) 3 c2 rfl
    | exact ss 2 hk (by omega) 5 c3 rfl | exact c4sub
    | exact ss 4 hk (by omega) 20 c5 rfl | exact ss 5 hk (by omega) 46 c6 rfl
    | exact ss 6 hk (by omega) 76 c7 rfl | exact ss 7 hk (by omega) 171 c8 rfl
    | exact ss 8 hk (by omega) 277 c9 rfl | exact ss 9 hk (by omega) 615 c10 rfl
    | exact ss 10 hk (by omega) 981 c11 rfl | exact ss 11 hk (by omega) 2158 c12 rfl
    | exact ss 12 hk (by omega) 3404 c13 rfl | exact ss 13 hk (by omega) 7440 c14 rfl
    | exact ss 14 hk (by omega) 11644 c15 rfl | exact ss 15 hk (by omega) 25335 c16 rfl
    | exact ss 16 hk (by omega) 39433 c17 rfl | exact ss 17 hk (by omega) 85525 c18 rfl
    | exact ss 18 hk (by omega) 132601 c19 rfl | exact ss 19 hk (by omega) 286944 c20 rfl
    | exact ss 20 hk (by omega) 443664 c21 rfl | exact ss 21 hk (by omega) 958524 c22 rfl
    | exact ss 22 hk (by omega) 1479124 c23 rfl | exact ss 23 hk (by omega) 3191905 c24 rfl
    | exact ss 24 hk (by omega) 4918545 c25 rfl | exact ss 25 hk (by omega) 10605207 c26 rfl
    | exact ss 26 hk (by omega) 16325329 c27 rfl | exact ss 27 hk (by omega) 35178876 c28 rfl
    | exact ss 28 hk (by omega) 54113204 c29 rfl | exact ss 29 hk (by omega) 116555530 c30 rfl
    | omega

end GeneratingFunctionAndOEIS

end Papers.arxiv_2510_16153
