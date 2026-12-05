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
public import Mathlib.Algebra.Polynomial.FieldDivision

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Fifteen-State Transfer Matrix Denominator LCM

Formalizes the minimal degree-$9$ annihilating polynomial of the $15 \times 15$ transfer matrix
$M$ (`transferMatrix15`) and proves that $(x - 1)^3 (x^2 - x + 1)(x^2 + 3x - 1)(x^2 + 2x - 1)$
is the monic least common denominator of the entries of $(I - xM)^{-1}$ over $\mathbb{Q}[x]$
(`decoupage.tex`, `arXiv:2510.16153v2`, lines 556–560) under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2510_16153.transferDenominatorLCM15`,
  `Papers.arxiv_2510_16153.transferDenominatorLCM15_def`,
  `Papers.arxiv_2510_16153.transferDenominatorLCM15_monic`: degree-$9$ denominator LCM and
  its monicity.
- `Papers.arxiv_2510_16153.denomLcmCoeff15`,
  `Papers.arxiv_2510_16153.adjugateSlice15`,
  `Papers.arxiv_2510_16153.transferAdjugatePoly15`,
  `Papers.arxiv_2510_16153.one_sub_X_smul_transferMatrix15_mul_adjugate`: polynomial adjugate
  for $(I - xM)^{-1}$ and exact inverse identity.
- `Papers.arxiv_2510_16153.transferDenominatorLCM15_minimal`: divisibility minimality over
  $\mathbb{Q}[x]$.
-/

public section

namespace Papers.arxiv_2510_16153

open scoped BigOperators Matrix

section MatrixPowers

private def mat15Int : Matrix (Fin 15) (Fin 15) ℤ := transferMatrix15Nat.map Nat.cast

private lemma transferMatrix15_eq_map_mat15Int :
    transferMatrix15 = mat15Int.map Int.cast := by
  ext i j; simp [mat15Int, transferMatrix15_apply]

private def blockMat (A : Matrix (Fin 10) (Fin 10) ℤ) (B : Matrix (Fin 5) (Fin 5) ℤ) :
    Matrix (Fin 15) (Fin 15) ℤ :=
  Matrix.of fun i j ↦
    if hi : (i : ℕ) < 10 then if hj : (j : ℕ) < 10 then A ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if hj : 10 ≤ (j : ℕ) then B ⟨i - 10, by omega⟩ ⟨j - 10, by omega⟩ else 0

private lemma blockMat_one : (1 : Matrix (Fin 15) (Fin 15) ℤ) = blockMat 1 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; by_cases hi : (i : ℕ) < 10
    · simp [blockMat, hi]
    · simp [blockMat, hi, show 10 ≤ (i : ℕ) by omega]
  · have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    simp only [Matrix.one_apply_ne hij, blockMat, Matrix.of_apply]
    split_ifs with hi hj hj'
    · exact (Matrix.one_apply_ne (by simp [Fin.ext_iff, hne])).symm
    · rfl
    · exact (Matrix.one_apply_ne (by simp [Fin.ext_iff]; omega)).symm
    · rfl
private lemma blockMat_add (A₁ A₂ : Matrix (Fin 10) (Fin 10) ℤ)
    (B₁ B₂ : Matrix (Fin 5) (Fin 5) ℤ) :
    blockMat A₁ B₁ + blockMat A₂ B₂ = blockMat (A₁ + A₂) (B₁ + B₂) := by
  ext i j; simp only [Matrix.add_apply, blockMat, Matrix.of_apply]; split_ifs <;> simp
private lemma blockMat_sub (A₁ A₂ : Matrix (Fin 10) (Fin 10) ℤ)
    (B₁ B₂ : Matrix (Fin 5) (Fin 5) ℤ) :
    blockMat A₁ B₁ - blockMat A₂ B₂ = blockMat (A₁ - A₂) (B₁ - B₂) := by
  ext i j; simp only [Matrix.sub_apply, blockMat, Matrix.of_apply]; split_ifs <;> simp
private lemma blockMat_smul (c : ℤ) (A : Matrix (Fin 10) (Fin 10) ℤ)
    (B : Matrix (Fin 5) (Fin 5) ℤ) : c • blockMat A B = blockMat (c • A) (c • B) := by
  ext i j; simp only [Matrix.smul_apply, blockMat, Matrix.of_apply]; split_ifs <;> simp
private lemma blockMat_zero : blockMat 0 0 = 0 := by ext i j; simp [blockMat]

private lemma blockMat_mul (A₁ A₂ : Matrix (Fin 10) (Fin 10) ℤ)
    (B₁ B₂ : Matrix (Fin 5) (Fin 5) ℤ) :
    blockMat A₁ B₁ * blockMat A₂ B₂ = blockMat (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  have h1 : ∀ k : Fin 5, ¬ (10 + (k : ℕ) < 10) := fun k ↦ by omega
  have h2 : ∀ k : Fin 10, ¬ (10 ≤ (k : ℕ)) := fun k ↦ by omega
  have h3 : ∀ k : Fin 5, 10 ≤ 10 + (k : ℕ) := fun k ↦ by omega
  simp only [Matrix.mul_apply, Fin.sum_univ_add (a := 10) (b := 5), blockMat, Matrix.of_apply,
    Fin.val_castAdd, Fin.val_natAdd, Fin.is_lt, ↓reduceDIte]
  by_cases hi : (i : ℕ) < 10 <;> by_cases hj : (j : ℕ) < 10
  · simp only [hi, hj, ↓reduceDIte, h1, zero_mul, Finset.sum_const_zero, add_zero, Fin.eta]
  · have hj' : 10 ≤ (j : ℕ) := by omega
    simp only [hi, hj, hj', ↓reduceDIte, h1, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero]
  · have hj' : ¬ 10 ≤ (j : ℕ) := by omega
    simp only [hi, hj, hj', ↓reduceDIte, h1, h2, h3, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero]
  · have hj' : 10 ≤ (j : ℕ) := by omega
    simp only [hi, hj, hj', ↓reduceDIte, h1, h2, h3, mul_zero, Finset.sum_const_zero,
      zero_add, Nat.add_sub_cancel_left, Fin.eta]

private lemma blockMat_pow (A : Matrix (Fin 10) (Fin 10) ℤ) (B : Matrix (Fin 5) (Fin 5) ℤ) :
    ∀ k : ℕ, (blockMat A B) ^ k = blockMat (A ^ k) (B ^ k)
  | 0 => by simp [blockMat_one]
  | k + 1 => by rw [pow_succ, blockMat_pow A B k, blockMat_mul, ← pow_succ, ← pow_succ]

private def blockA1 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of ![
  ![1, 1, 1, 1, 1, 1, 1, 0, 0, 1], ![0, 1, 0, 1, 0, 1, 1, 0, 0, 0],
  ![0, 0, 1, 1, 0, 1, 0, 0, 0, 1], ![0, 1, 1, 1, 0, 1, 1, 0, 0, 0],
  ![0, 0, 0, 0, 1, 1, 1, 0, 0, 1], ![0, 0, 0, 0, 1, 1, 1, 0, 1, 0],
  ![0, 0, 0, 0, 1, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 1]]
private def blockB1 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![
  ![1, 0, 1, 0, 0], ![1, 1, 1, 0, 0], ![0, 0, 1, 1, 0], ![0, 0, 1, 1, 1], ![0, 0, 0, 1, 1]]
private def blockA2 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of ![
  ![1, 3, 3, 4, 4, 8, 6, 0, 1, 4], ![0, 2, 1, 2, 2, 4, 4, 0, 1, 0],
  ![0, 1, 2, 2, 1, 4, 2, 0, 1, 2], ![0, 2, 2, 3, 2, 5, 4, 0, 1, 1],
  ![0, 0, 0, 0, 3, 4, 3, 0, 1, 2], ![0, 0, 0, 0, 4, 3, 3, 0, 2, 1],
  ![0, 0, 0, 0, 3, 3, 3, 0, 1, 1], ![0, 0, 0, 0, 2, 1, 1, 1, 0, 1],
  ![0, 0, 0, 0, 2, 1, 1, 0, 1, 1], ![0, 0, 0, 0, 1, 2, 1, 0, 1, 1]]
private def blockB2 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![
  ![1, 0, 2, 1, 0], ![2, 1, 3, 1, 0], ![0, 0, 2, 2, 1], ![0, 0, 2, 3, 2], ![0, 0, 1, 2, 2]]
private def blockA3 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of ![
  ![1, 8, 8, 11, 20, 33, 26, 0, 9, 12], ![0, 4, 3, 5, 11, 15, 14, 0, 5, 3],
  ![0, 3, 4, 5, 8, 14, 10, 0, 5, 5], ![0, 5, 5, 7, 12, 19, 16, 0, 6, 5],
  ![0, 0, 0, 0, 11, 12, 10, 0, 5, 5], ![0, 0, 0, 0, 12, 11, 10, 0, 5, 5],
  ![0, 0, 0, 0, 10, 10, 9, 0, 4, 4], ![0, 0, 0, 0, 5, 5, 4, 1, 1, 3],
  ![0, 0, 0, 0, 5, 5, 4, 0, 2, 3], ![0, 0, 0, 0, 5, 5, 4, 0, 3, 2]]
private def blockB3 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![
  ![1, 0, 4, 3, 1], ![3, 1, 7, 4, 1], ![0, 0, 4, 5, 3], ![0, 0, 5, 7, 5], ![0, 0, 3, 5, 4]]
private def blockA4 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of ![
  ![1, 20, 20, 28, 89, 119, 99, 0, 42, 41], ![0, 9, 8, 12, 45, 55, 49, 0, 20, 17],
  ![0, 8, 9, 12, 37, 49, 40, 0, 19, 17], ![0, 12, 12, 17, 53, 69, 59, 0, 25, 22],
  ![0, 0, 0, 0, 38, 38, 33, 0, 17, 16], ![0, 0, 0, 0, 38, 38, 33, 0, 16, 17],
  ![0, 0, 0, 0, 33, 33, 29, 0, 14, 14], ![0, 0, 0, 0, 16, 17, 14, 1, 6, 8],
  ![0, 0, 0, 0, 16, 17, 14, 0, 7, 8], ![0, 0, 0, 0, 17, 16, 14, 0, 8, 7]]
private def blockB4 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![
  ![1, 0, 8, 8, 4], ![4, 1, 15, 12, 5], ![0, 0, 9, 12, 8], ![0, 0, 12, 17, 12],
  ![0, 0, 8, 12, 9]]
private def blockA5 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of ![
  ![1, 49, 49, 69, 350, 417, 356, 0, 161, 151], ![0, 21, 20, 29, 169, 195, 170, 0, 75, 70],
  ![0, 20, 21, 29, 145, 172, 146, 0, 68, 63], ![0, 29, 29, 41, 206, 244, 210, 0, 94, 87],
  ![0, 0, 0, 0, 126, 125, 109, 0, 55, 54], ![0, 0, 0, 0, 125, 126, 109, 0, 54, 55],
  ![0, 0, 0, 0, 109, 109, 95, 0, 47, 47], ![0, 0, 0, 0, 54, 55, 47, 1, 23, 24],
  ![0, 0, 0, 0, 54, 55, 47, 0, 24, 24], ![0, 0, 0, 0, 55, 54, 47, 0, 24, 24]]
private def blockB5 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![
  ![1, 0, 17, 20, 12], ![5, 1, 32, 32, 17], ![0, 0, 21, 29, 20], ![0, 0, 29, 41, 29],
  ![0, 0, 20, 29, 21]]
private def blockA6 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of ![
  ![1, 119, 119, 168, 1285, 1442, 1242, 0, 578, 551],
  ![0, 50, 49, 70, 609, 674, 584, 0, 270, 259], ![0, 49, 50, 70, 531, 596, 512, 0, 240, 229],
  ![0, 70, 70, 99, 754, 846, 730, 0, 338, 322], ![0, 0, 0, 0, 415, 414, 360, 0, 180, 180],
  ![0, 0, 0, 0, 414, 415, 360, 0, 180, 180], ![0, 0, 0, 0, 360, 360, 313, 0, 156, 156],
  ![0, 0, 0, 0, 180, 180, 156, 1, 78, 78], ![0, 0, 0, 0, 180, 180, 156, 0, 79, 78],
  ![0, 0, 0, 0, 180, 180, 156, 0, 78, 79]]
private def blockB6 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![
  ![1, 0, 38, 49, 32], ![6, 1, 70, 81, 49], ![0, 0, 50, 70, 49], ![0, 0, 70, 99, 70],
  ![0, 0, 49, 70, 50]]
private def blockA7 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of ![
  ![1, 288, 288, 407, 4548, 4927, 4257, 0, 2020, 1956],
  ![0, 120, 119, 169, 2137, 2295, 1987, 0, 944, 917],
  ![0, 119, 120, 169, 1879, 2037, 1758, 0, 836, 810],
  ![0, 169, 169, 239, 2668, 2891, 2499, 0, 1184, 1146],
  ![0, 0, 0, 0, 1369, 1369, 1189, 0, 594, 595], ![0, 0, 0, 0, 1369, 1369, 1189, 0, 595, 594],
  ![0, 0, 0, 0, 1189, 1189, 1033, 0, 516, 516], ![0, 0, 0, 0, 595, 594, 516, 1, 258, 258],
  ![0, 0, 0, 0, 595, 594, 516, 0, 259, 258], ![0, 0, 0, 0, 594, 595, 516, 0, 258, 259]]
private def blockB7 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![
  ![1, 0, 88, 119, 81], ![7, 1, 158, 200, 130], ![0, 0, 120, 169, 119],
  ![0, 0, 169, 239, 169], ![0, 0, 119, 169, 120]]
private def blockA8 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of ![
  ![1, 696, 696, 984, 15753, 16672, 14428, 0, 6947, 6793],
  ![0, 289, 288, 408, 7363, 7744, 6708, 0, 3239, 3173],
  ![0, 288, 289, 408, 6510, 6892, 5962, 0, 2873, 2809],
  ![0, 408, 408, 577, 9242, 9781, 8466, 0, 4075, 3983],
  ![0, 0, 0, 0, 4521, 4522, 3927, 0, 1963, 1964], ![0, 0, 0, 0, 4522, 4521, 3927, 0, 1964, 1963],
  ![0, 0, 0, 0, 3927, 3927, 3411, 0, 1705, 1705], ![0, 0, 0, 0, 1964, 1963, 1705, 1, 852, 853],
  ![0, 0, 0, 0, 1964, 1963, 1705, 0, 853, 853], ![0, 0, 0, 0, 1963, 1964, 1705, 0, 853, 853]]
private def blockB8 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![
  ![1, 0, 208, 288, 200], ![8, 1, 366, 488, 330], ![0, 0, 289, 408, 288],
  ![0, 0, 408, 577, 408], ![0, 0, 288, 408, 289]]
private def blockA9 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of ![
  ![1, 1681, 1681, 2377, 53801, 56023, 48534, 0, 23619, 23243],
  ![0, 697, 696, 985, 25054, 25973, 22512, 0, 10983, 10824],
  ![0, 696, 697, 985, 22237, 23158, 20060, 0, 9765, 9608],
  ![0, 985, 985, 1393, 31564, 32865, 28474, 0, 13856, 13633],
  ![0, 0, 0, 0, 14933, 14934, 12970, 0, 6485, 6485],
  ![0, 0, 0, 0, 14934, 14933, 12970, 0, 6485, 6485],
  ![0, 0, 0, 0, 12970, 12970, 11265, 0, 5632, 5632],
  ![0, 0, 0, 0, 6485, 6485, 5632, 1, 2815, 2817], ![0, 0, 0, 0, 6485, 6485, 5632, 0, 2816, 2817],
  ![0, 0, 0, 0, 6485, 6485, 5632, 0, 2817, 2816]]
private def blockB9 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![
  ![1, 0, 497, 696, 488], ![9, 1, 863, 1184, 818], ![0, 0, 697, 985, 696],
  ![0, 0, 985, 1393, 985], ![0, 0, 696, 985, 697]]
private def mat15Pow2 : Matrix (Fin 15) (Fin 15) ℤ := blockMat blockA2 blockB2
private def mat15Pow3 : Matrix (Fin 15) (Fin 15) ℤ := blockMat blockA3 blockB3
private def mat15Pow4 : Matrix (Fin 15) (Fin 15) ℤ := blockMat blockA4 blockB4
private def mat15Pow5 : Matrix (Fin 15) (Fin 15) ℤ := blockMat blockA5 blockB5
private def mat15Pow6 : Matrix (Fin 15) (Fin 15) ℤ := blockMat blockA6 blockB6
private def mat15Pow7 : Matrix (Fin 15) (Fin 15) ℤ := blockMat blockA7 blockB7
private def mat15Pow8 : Matrix (Fin 15) (Fin 15) ℤ := blockMat blockA8 blockB8
private def mat15Pow9 : Matrix (Fin 15) (Fin 15) ℤ := blockMat blockA9 blockB9

private lemma mat15Int_eq_block : mat15Int = blockMat blockA1 blockB1 := by
  ext i j; fin_cases i <;> (revert j; decide)
private lemma blockA1_pow_two : blockA1 ^ 2 = blockA2 := by
  rw [sq]; ext i j; fin_cases i <;> (revert j; decide)
private lemma blockA1_pow_three : blockA1 ^ 3 = blockA3 := by
  rw [pow_succ, blockA1_pow_two]; ext i j; fin_cases i <;> (revert j; decide)
private lemma blockA1_pow_four : blockA1 ^ 4 = blockA4 := by
  rw [pow_succ, blockA1_pow_three]; ext i j; fin_cases i <;> (revert j; decide)
private lemma blockA1_pow_five : blockA1 ^ 5 = blockA5 := by
  rw [pow_succ, blockA1_pow_four]; ext i j; fin_cases i <;> (revert j; decide)
private lemma blockA1_pow_six : blockA1 ^ 6 = blockA6 := by
  rw [pow_succ, blockA1_pow_five]; ext i j; fin_cases i <;> (revert j; decide)
private lemma blockA1_pow_seven : blockA1 ^ 7 = blockA7 := by
  rw [pow_succ, blockA1_pow_six]; ext i j; fin_cases i <;> (revert j; decide)
private lemma blockA1_pow_eight : blockA1 ^ 8 = blockA8 := by
  rw [pow_succ, blockA1_pow_seven]; ext i j; fin_cases i <;> (revert j; decide)
private lemma blockA1_pow_nine : blockA1 ^ 9 = blockA9 := by
  rw [pow_succ, blockA1_pow_eight]; ext i j; fin_cases i <;> (revert j; decide)
private lemma blockB1_pow_two : blockB1 ^ 2 = blockB2 := by
  rw [sq]; ext i j; fin_cases i <;> (revert j; decide)
private lemma blockB1_pow_three : blockB1 ^ 3 = blockB3 := by
  rw [pow_succ, blockB1_pow_two]; ext i j; fin_cases i <;> (revert j; decide)
private lemma blockB1_pow_four : blockB1 ^ 4 = blockB4 := by
  rw [pow_succ, blockB1_pow_three]; ext i j; fin_cases i <;> (revert j; decide)
private lemma blockB1_pow_five : blockB1 ^ 5 = blockB5 := by
  rw [pow_succ, blockB1_pow_four]; ext i j; fin_cases i <;> (revert j; decide)
private lemma blockB1_pow_six : blockB1 ^ 6 = blockB6 := by
  rw [pow_succ, blockB1_pow_five]; ext i j; fin_cases i <;> (revert j; decide)
private lemma blockB1_pow_seven : blockB1 ^ 7 = blockB7 := by
  rw [pow_succ, blockB1_pow_six]; ext i j; fin_cases i <;> (revert j; decide)
private lemma blockB1_pow_eight : blockB1 ^ 8 = blockB8 := by
  rw [pow_succ, blockB1_pow_seven]; ext i j; fin_cases i <;> (revert j; decide)
private lemma blockB1_pow_nine : blockB1 ^ 9 = blockB9 := by
  rw [pow_succ, blockB1_pow_eight]; ext i j; fin_cases i <;> (revert j; decide)
private lemma mat15Int_pow_two : mat15Int ^ 2 = mat15Pow2 := by
  rw [mat15Int_eq_block, blockMat_pow, blockA1_pow_two, blockB1_pow_two]; rfl
private lemma mat15Int_pow_three : mat15Int ^ 3 = mat15Pow3 := by
  rw [mat15Int_eq_block, blockMat_pow, blockA1_pow_three, blockB1_pow_three]; rfl
private lemma mat15Int_pow_four : mat15Int ^ 4 = mat15Pow4 := by
  rw [mat15Int_eq_block, blockMat_pow, blockA1_pow_four, blockB1_pow_four]; rfl
private lemma mat15Int_pow_five : mat15Int ^ 5 = mat15Pow5 := by
  rw [mat15Int_eq_block, blockMat_pow, blockA1_pow_five, blockB1_pow_five]; rfl
private lemma mat15Int_pow_six : mat15Int ^ 6 = mat15Pow6 := by
  rw [mat15Int_eq_block, blockMat_pow, blockA1_pow_six, blockB1_pow_six]; rfl
private lemma mat15Int_pow_seven : mat15Int ^ 7 = mat15Pow7 := by
  rw [mat15Int_eq_block, blockMat_pow, blockA1_pow_seven, blockB1_pow_seven]; rfl
private lemma mat15Int_pow_eight : mat15Int ^ 8 = mat15Pow8 := by
  rw [mat15Int_eq_block, blockMat_pow, blockA1_pow_eight, blockB1_pow_eight]; rfl
private lemma mat15Int_pow_nine : mat15Int ^ 9 = mat15Pow9 := by
  rw [mat15Int_eq_block, blockMat_pow, blockA1_pow_nine, blockB1_pow_nine]; rfl

private lemma blockA_annihilator :
    (1 : Matrix (Fin 10) (Fin 10) ℤ) + blockA1 - (9 : ℤ) • blockA2 + (7 : ℤ) • blockA3 +
      (18 : ℤ) • blockA4 - (48 : ℤ) • blockA5 + (53 : ℤ) • blockA6 - (31 : ℤ) • blockA7 +
      (9 : ℤ) • blockA8 - blockA9 = 0 := by
  ext i j; fin_cases i <;> (revert j; decide)

private lemma blockB_annihilator :
    (1 : Matrix (Fin 5) (Fin 5) ℤ) + blockB1 - (9 : ℤ) • blockB2 + (7 : ℤ) • blockB3 +
      (18 : ℤ) • blockB4 - (48 : ℤ) • blockB5 + (53 : ℤ) • blockB6 - (31 : ℤ) • blockB7 +
      (9 : ℤ) • blockB8 - blockB9 = 0 := by
  ext i j; fin_cases i <;> (revert j; decide)

private lemma mat15Int_annihilator :
    (1 : Matrix (Fin 15) (Fin 15) ℤ) + mat15Int - (9 : ℤ) • mat15Pow2 +
      (7 : ℤ) • mat15Pow3 + (18 : ℤ) • mat15Pow4 - (48 : ℤ) • mat15Pow5 +
      (53 : ℤ) • mat15Pow6 - (31 : ℤ) • mat15Pow7 + (9 : ℤ) • mat15Pow8 - mat15Pow9 = 0 := by
  rw [mat15Int_eq_block, mat15Pow2, mat15Pow3, mat15Pow4, mat15Pow5, mat15Pow6, mat15Pow7,
    mat15Pow8, mat15Pow9, blockMat_one]
  simp only [blockMat_smul, blockMat_add, blockMat_sub]
  rw [blockA_annihilator, blockB_annihilator, blockMat_zero]

private lemma transferMatrix15_annihilator :
    (1 : Matrix (Fin 15) (Fin 15) ℚ) + transferMatrix15 -
      (9 : ℚ) • transferMatrix15 ^ 2 + (7 : ℚ) • transferMatrix15 ^ 3 +
      (18 : ℚ) • transferMatrix15 ^ 4 - (48 : ℚ) • transferMatrix15 ^ 5 +
      (53 : ℚ) • transferMatrix15 ^ 6 - (31 : ℚ) • transferMatrix15 ^ 7 +
      (9 : ℚ) • transferMatrix15 ^ 8 - transferMatrix15 ^ 9 = 0 := by
  have hmap : ∀ k : ℕ, transferMatrix15 ^ k = (mat15Int ^ k).map Int.cast := fun k ↦ by
    rw [transferMatrix15_eq_map_mat15Int]
    exact ((RingHom.mapMatrix (Int.castRingHom ℚ)).map_pow mat15Int k).symm
  rw [hmap 2, hmap 3, hmap 4, hmap 5, hmap 6, hmap 7, hmap 8, hmap 9,
    mat15Int_pow_two, mat15Int_pow_three, mat15Int_pow_four, mat15Int_pow_five,
    mat15Int_pow_six, mat15Int_pow_seven, mat15Int_pow_eight, mat15Int_pow_nine,
    transferMatrix15_eq_map_mat15Int]
  ext i j
  have hij := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun mat15Int_annihilator i) j)
  have h1 : ((1 : Matrix (Fin 15) (Fin 15) ℤ) i j : ℚ) =
      (1 : Matrix (Fin 15) (Fin 15) ℚ) i j := by simp [Matrix.one_apply]
  simpa only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.zero_apply, smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, Int.cast_zero, h1] using hij

end MatrixPowers

section DenominatorLCM15

/-- Least common multiple of the denominators of the entries of $(I - xM)^{-1}$:
$(x - 1)^3 (x^2 - x + 1)(x^2 + 3x - 1)(x^2 + 2x - 1)$. -/
noncomputable def transferDenominatorLCM15 : Polynomial ℚ :=
  (Polynomial.X - 1) ^ 3 * (Polynomial.X ^ 2 - Polynomial.X + 1) *
    (Polynomial.X ^ 2 + 3 * Polynomial.X - 1) * (Polynomial.X ^ 2 + 2 * Polynomial.X - 1)

/-- Definitional unfolding of `transferDenominatorLCM15`. -/
lemma transferDenominatorLCM15_def :
    transferDenominatorLCM15 =
      (Polynomial.X - 1) ^ 3 * (Polynomial.X ^ 2 - Polynomial.X + 1) *
        (Polynomial.X ^ 2 + 3 * Polynomial.X - 1) *
        (Polynomial.X ^ 2 + 2 * Polynomial.X - 1) := by rfl

private lemma transferDenominatorLCM15_expanded :
    transferDenominatorLCM15 =
      -1 + 9 * Polynomial.X - 31 * Polynomial.X ^ 2 + 53 * Polynomial.X ^ 3 -
        48 * Polynomial.X ^ 4 + 18 * Polynomial.X ^ 5 + 7 * Polynomial.X ^ 6 -
        9 * Polynomial.X ^ 7 + Polynomial.X ^ 8 + Polynomial.X ^ 9 := by
  rw [transferDenominatorLCM15_def]; ring

private lemma monic_X_sq_add_linear15 (a b : ℚ) :
    (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b :
      Polynomial ℚ).Monic := by
  rw [add_assoc]
  refine Polynomial.monic_X_pow_add (lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_))
  · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le a) (by decide)
  · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)

/-- `transferDenominatorLCM15` is a monic polynomial. -/
theorem transferDenominatorLCM15_monic : transferDenominatorLCM15.Monic := by
  have hm1 : (Polynomial.X - 1 : Polynomial ℚ).Monic := Polynomial.monic_X_sub_C 1
  have hm2 : (Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial ℚ).Monic := by
    simpa [sub_eq_add_neg] using monic_X_sq_add_linear15 (-1) 1
  have hm3 : (Polynomial.X ^ 2 + 3 * Polynomial.X - 1 : Polynomial ℚ).Monic := by
    simpa [sub_eq_add_neg, Polynomial.C_ofNat] using monic_X_sq_add_linear15 3 (-1)
  have hm4 : (Polynomial.X ^ 2 + 2 * Polynomial.X - 1 : Polynomial ℚ).Monic := by
    simpa [sub_eq_add_neg, Polynomial.C_ofNat] using monic_X_sq_add_linear15 2 (-1)
  rw [transferDenominatorLCM15_def]
  exact (((hm1.pow 3).mul hm2).mul hm3).mul hm4

/-- Coefficients of `transferDenominatorLCM15` in ascending degree order. -/
def denomLcmCoeff15 : Fin 10 → ℚ := ![-1, 9, -31, 53, -48, 18, 7, -9, 1, 1]

/-- Definitional unfolding of `denomLcmCoeff15`. -/
lemma denomLcmCoeff15_def :
    denomLcmCoeff15 = ![-1, 9, -31, 53, -48, 18, 7, -9, 1, 1] := by rfl

/-- Degree-$n$ matrix slice of the polynomial adjugate $\mathrm{adj}(I - xM)$. -/
def adjugateSlice15 (n : Fin 9) : Matrix (Fin 15) (Fin 15) ℚ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin 10 ↦ (m : ℕ) ≤ (n : ℕ)),
    denomLcmCoeff15 m • transferMatrix15 ^ ((n : ℕ) - (m : ℕ))

/-- Definitional unfolding of `adjugateSlice15`. -/
lemma adjugateSlice15_def (n : Fin 9) :
    adjugateSlice15 n =
      ∑ m ∈ Finset.univ.filter (fun m : Fin 10 ↦ (m : ℕ) ≤ (n : ℕ)),
        denomLcmCoeff15 m • transferMatrix15 ^ ((n : ℕ) - (m : ℕ)) := by rfl

/-- Explicit polynomial adjugate matrix for $(I - xM)$ over $\mathbb{Q}[x]$ satisfying
$(I - xM) \cdot \mathrm{transferAdjugatePoly15} = \mathrm{transferDenominatorLCM15} \cdot I$. -/
noncomputable def transferAdjugatePoly15 : Matrix (Fin 15) (Fin 15) (Polynomial ℚ) :=
  ∑ n : Fin 9, (Polynomial.X : Polynomial ℚ) ^ (n : ℕ) • (adjugateSlice15 n).map Polynomial.C

/-- Definitional unfolding of `transferAdjugatePoly15`. -/
lemma transferAdjugatePoly15_def :
    transferAdjugatePoly15 =
      ∑ n : Fin 9,
        (Polynomial.X : Polynomial ℚ) ^ (n : ℕ) • (adjugateSlice15 n).map Polynomial.C := by rfl

private lemma adjugateSlice15_zero : adjugateSlice15 0 = -1 := by
  rw [adjugateSlice15_def]
  have h0 : ((0 : Fin 9) : ℕ) = 0 := rfl
  have hf : Finset.univ.filter (fun m : Fin 10 ↦ (m : ℕ) ≤ 0) = {0} := by
    ext m; fin_cases m <;> decide
  rw [h0, hf, Finset.sum_singleton, denomLcmCoeff15_def]; simp

private lemma transferMatrix15_mul_adjugateSlice15_succ (n : Fin 8) :
    adjugateSlice15 n.succ - transferMatrix15 * adjugateSlice15 n.castSucc =
      denomLcmCoeff15 n.succ.castSucc • (1 : Matrix (Fin 15) (Fin 15) ℚ) := by
  rw [adjugateSlice15_def, adjugateSlice15_def]; simp only [Fin.val_castSucc]
  have hcast : ∀ m ∈ Finset.univ.filter (fun m : Fin 10 ↦ (m : ℕ) ≤ (n : ℕ)),
      transferMatrix15 * (denomLcmCoeff15 m • transferMatrix15 ^ ((n : ℕ) - (m : ℕ))) =
        denomLcmCoeff15 m • transferMatrix15 ^ ((n.succ : ℕ) - (m : ℕ)) := fun m hm ↦ by
    have hle : (m : ℕ) ≤ (n : ℕ) := (Finset.mem_filter.mp hm).2
    rw [Matrix.mul_smul, ← pow_succ',
      show (n : ℕ) - (m : ℕ) + 1 = (n.succ : ℕ) - (m : ℕ) by simp; omega]
  rw [Matrix.mul_sum, Finset.sum_congr rfl hcast]
  have hsplit : Finset.univ.filter (fun m : Fin 10 ↦ (m : ℕ) ≤ (n.succ : ℕ)) =
      insert n.succ.castSucc (Finset.univ.filter (fun m : Fin 10 ↦ (m : ℕ) ≤ (n : ℕ))) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]; simp

private lemma neg_transferMatrix15_mul_adjugateSlice15_eight :
    -(transferMatrix15 * adjugateSlice15 8) =
      denomLcmCoeff15 9 • (1 : Matrix (Fin 15) (Fin 15) ℚ) := by
  rw [adjugateSlice15_def]
  have h8 : ((8 : Fin 9) : ℕ) = 8 := rfl
  simp only [h8]
  have hcast : ∀ m ∈ Finset.univ.filter (fun m : Fin 10 ↦ (m : ℕ) ≤ 8),
      transferMatrix15 * (denomLcmCoeff15 m • transferMatrix15 ^ (8 - (m : ℕ))) =
        denomLcmCoeff15 m • transferMatrix15 ^ (9 - (m : ℕ)) := fun m hm ↦ by
    have hle : (m : ℕ) ≤ 8 := (Finset.mem_filter.mp hm).2
    rw [Matrix.mul_smul, ← pow_succ', show 8 - (m : ℕ) + 1 = 9 - (m : ℕ) by omega]
  rw [Matrix.mul_sum, Finset.sum_congr rfl hcast, show
    Finset.univ.filter (fun m : Fin 10 ↦ (m : ℕ) ≤ 8) = Finset.univ.erase 9 by
      ext m; fin_cases m <;> decide]
  have hsum10 : ∑ m : Fin 10, denomLcmCoeff15 m • transferMatrix15 ^ (9 - (m : ℕ)) = 0 := by
    rw [denomLcmCoeff15_def, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_eight]
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using transferMatrix15_annihilator
  have h9 := Finset.add_sum_erase Finset.univ
    (fun m : Fin 10 ↦ denomLcmCoeff15 m • transferMatrix15 ^ (9 - (m : ℕ))) (Finset.mem_univ 9)
  rw [hsum10, show denomLcmCoeff15 9 • transferMatrix15 ^ (9 - ((9 : Fin 10) : ℕ)) =
    denomLcmCoeff15 9 • (1 : Matrix (Fin 15) (Fin 15) ℚ) by simp] at h9
  exact neg_eq_of_add_eq_zero_left h9

/-- Exact rational-function inverse identity for $(I - xM)$ over $\mathbb{Q}[x]$:
$(I - xM) \cdot \mathrm{transferAdjugatePoly15} = \mathrm{transferDenominatorLCM15} \cdot I$. -/
theorem one_sub_X_smul_transferMatrix15_mul_adjugate :
    ((1 : Matrix (Fin 15) (Fin 15) (Polynomial ℚ)) -
        (Polynomial.X : Polynomial ℚ) • transferMatrix15.map Polynomial.C) *
        transferAdjugatePoly15 =
      transferDenominatorLCM15 • (1 : Matrix (Fin 15) (Fin 15) (Polynomial ℚ)) := by
  let T : Matrix (Fin 15) (Fin 15) (Polynomial ℚ) := transferMatrix15.map Polynomial.C
  let A : Fin 9 → Matrix (Fin 15) (Fin 15) (Polynomial ℚ) :=
    fun n ↦ (adjugateSlice15 n).map Polynomial.C
  have hmap : ∀ M : Matrix (Fin 15) (Fin 15) ℚ,
      T * M.map Polynomial.C = (transferMatrix15 * M).map Polynomial.C := fun M ↦
    ((RingHom.mapMatrix Polynomial.C).map_mul transferMatrix15 M).symm
  rw [transferAdjugatePoly15_def]
  change ((1 : Matrix (Fin 15) (Fin 15) (Polynomial ℚ)) - (Polynomial.X : Polynomial ℚ) • T) *
    ∑ n : Fin 9, (Polynomial.X : Polynomial ℚ) ^ (n : ℕ) • A n = _
  rw [sub_mul, one_mul, Finset.mul_sum, show
    ∑ n : Fin 9, ((Polynomial.X : Polynomial ℚ) • T) *
      ((Polynomial.X : Polynomial ℚ) ^ (n : ℕ) • A n) =
      ∑ n : Fin 9, (Polynomial.X : Polynomial ℚ) ^ ((n : ℕ) + 1) • (T * A n) from
    Finset.sum_congr rfl fun n _ ↦ by rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ']]
  rw [Fin.sum_univ_succ (f := fun n : Fin 9 ↦ (Polynomial.X : Polynomial ℚ) ^ (n : ℕ) • A n),
    Fin.sum_univ_castSucc
      (f := fun n : Fin 9 ↦ (Polynomial.X : Polynomial ℚ) ^ ((n : ℕ) + 1) • (T * A n)),
    show ((Polynomial.X : Polynomial ℚ) ^ ((0 : Fin 9) : ℕ) • A 0 +
        ∑ i : Fin 8, (Polynomial.X : Polynomial ℚ) ^ (i.succ : ℕ) • A i.succ) -
      (∑ i : Fin 8, (Polynomial.X : Polynomial ℚ) ^ ((i.castSucc : ℕ) + 1) • (T * A i.castSucc) +
        (Polynomial.X : Polynomial ℚ) ^ ((Fin.last 8 : ℕ) + 1) • (T * A (Fin.last 8))) =
      (Polynomial.X : Polynomial ℚ) ^ ((0 : Fin 9) : ℕ) • A 0 +
        (∑ i : Fin 8, ((Polynomial.X : Polynomial ℚ) ^ (i.succ : ℕ) • A i.succ -
          (Polynomial.X : Polynomial ℚ) ^ ((i.castSucc : ℕ) + 1) • (T * A i.castSucc))) +
        (-((Polynomial.X : Polynomial ℚ) ^ (9 : ℕ) • (T * A 8))) by
      rw [Finset.sum_sub_distrib]; simp only [Fin.val_last]; abel]
  have hsmul : ∀ (c : ℚ) (k : ℕ),
      ((Polynomial.X : Polynomial ℚ) ^ k • (c • (1 : Matrix (Fin 15) (Fin 15) ℚ)).map
        Polynomial.C) =
      (c • (Polynomial.X : Polynomial ℚ) ^ k) • (1 : Matrix (Fin 15) (Fin 15) (Polynomial ℚ)) :=
    fun c k ↦ by
      ext i j; by_cases hij : i = j
      · subst hij
        simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, ↓reduceIte,
          smul_eq_mul, mul_one, Algebra.smul_def, ← Polynomial.C_eq_algebraMap,
          Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply_eq, Pi.algebraMap_apply]
        rw [show (algebraMap ℚ ℚ) c = c from rfl, mul_comm]
      · simp [hij]
  have h0 : (Polynomial.X : Polynomial ℚ) ^ ((0 : Fin 9) : ℕ) • A 0 =
      (denomLcmCoeff15 0 • (Polynomial.X : Polynomial ℚ) ^ (0 : ℕ)) •
        (1 : Matrix (Fin 15) (Fin 15) (Polynomial ℚ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, A, adjugateSlice15_zero, denomLcmCoeff15_def]
  have hmid : ∀ n : Fin 8,
      (Polynomial.X : Polynomial ℚ) ^ (n.succ : ℕ) • A n.succ -
        (Polynomial.X : Polynomial ℚ) ^ ((n.castSucc : ℕ) + 1) • (T * A n.castSucc) =
      (denomLcmCoeff15 n.succ.castSucc • (Polynomial.X : Polynomial ℚ) ^ (n.succ : ℕ)) •
        (1 : Matrix (Fin 15) (Fin 15) (Polynomial ℚ)) := fun n ↦ by
    rw [show (n.castSucc : ℕ) + 1 = (n.succ : ℕ) from rfl, ← smul_sub,
      show A n.succ - T * A n.castSucc =
        (denomLcmCoeff15 n.succ.castSucc • (1 : Matrix (Fin 15) (Fin 15) ℚ)).map Polynomial.C by
          dsimp [A]; rw [hmap, ← Matrix.map_sub Polynomial.C (fun _ _ ↦ map_sub _ _ _),
            transferMatrix15_mul_adjugateSlice15_succ]; rfl]
    exact hsmul _ _
  have hlast : -((Polynomial.X : Polynomial ℚ) ^ (9 : ℕ) • (T * A 8)) =
      (denomLcmCoeff15 9 • (Polynomial.X : Polynomial ℚ) ^ (9 : ℕ)) •
        (1 : Matrix (Fin 15) (Fin 15) (Polynomial ℚ)) := by
    rw [← smul_neg, show -(T * A 8) =
        (denomLcmCoeff15 9 • (1 : Matrix (Fin 15) (Fin 15) ℚ)).map Polynomial.C by
      dsimp [A]; rw [hmap, ← Matrix.map_neg Polynomial.C (fun _ ↦ map_neg _ _),
        neg_transferMatrix15_mul_adjugateSlice15_eight]]
    exact hsmul _ _
  rw [h0, Finset.sum_congr rfl fun n _ ↦ hmid n, hlast, ← Finset.sum_smul, ← add_smul, ← add_smul]
  congr 1
  have hpoly : transferDenominatorLCM15 =
      ∑ m : Fin 10, denomLcmCoeff15 m • (Polynomial.X : Polynomial ℚ) ^ (m : ℕ) := by
    rw [transferDenominatorLCM15_expanded, denomLcmCoeff15_def, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_eight]
    simp [Algebra.smul_def, Polynomial.C_ofNat]; ring
  rw [hpoly]
  conv_rhs => rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  rw [add_assoc]; rfl

private lemma transferAdjugatePoly15_comm :
    transferAdjugatePoly15 *
        ((1 : Matrix (Fin 15) (Fin 15) (Polynomial ℚ)) -
          (Polynomial.X : Polynomial ℚ) • transferMatrix15.map Polynomial.C) =
      transferDenominatorLCM15 • (1 : Matrix (Fin 15) (Fin 15) (Polynomial ℚ)) := by
  let T : Matrix (Fin 15) (Fin 15) (Polynomial ℚ) := transferMatrix15.map Polynomial.C
  have hcomm_pow : ∀ k : ℕ, Commute T ((transferMatrix15 ^ k).map Polynomial.C) := fun k ↦ by
    induction k with
    | zero =>
      rw [show ((transferMatrix15 ^ 0).map Polynomial.C) = 1 from
        Matrix.ext fun i j ↦ by simp [Matrix.one_apply]]
      exact Commute.one_right T
    | succ k ih =>
      rw [show ((transferMatrix15 ^ (k + 1)).map Polynomial.C) =
          ((transferMatrix15 ^ k).map Polynomial.C) * T by
        rw [pow_succ]; exact (RingHom.mapMatrix Polynomial.C).map_mul (transferMatrix15 ^ k) _]
      exact ih.mul_right (Commute.refl T)
  have hcomm : Commute T transferAdjugatePoly15 := by
    rw [transferAdjugatePoly15_def]
    refine Commute.sum_right _ _ _ fun n _ ↦ Commute.smul_right ?_ _
    rw [show (adjugateSlice15 n).map Polynomial.C =
        ∑ m ∈ Finset.univ.filter (fun m : Fin 10 ↦ (m : ℕ) ≤ (n : ℕ)),
          (denomLcmCoeff15 m • transferMatrix15 ^ ((n : ℕ) - (m : ℕ))).map Polynomial.C from
      Matrix.ext fun i j ↦ by simp [adjugateSlice15_def]]
    refine Commute.sum_right _ _ _ fun m _ ↦ ?_
    rw [show (denomLcmCoeff15 m • transferMatrix15 ^ ((n : ℕ) - (m : ℕ))).map Polynomial.C =
        Polynomial.C (denomLcmCoeff15 m) •
          ((transferMatrix15 ^ ((n : ℕ) - (m : ℕ))).map Polynomial.C) from
      Matrix.ext fun i j ↦ by simp]
    exact (hcomm_pow _).smul_right _
  rw [← ((Commute.one_left _).sub_left (hcomm.smul_left (Polynomial.X : Polynomial ℚ))).eq]
  exact one_sub_X_smul_transferMatrix15_mul_adjugate

private def blockANat : ℕ → Matrix (Fin 10) (Fin 10) ℤ
  | 0 => 1 | 1 => blockA1 | 2 => blockA2 | 3 => blockA3 | 4 => blockA4
  | 5 => blockA5 | 6 => blockA6 | 7 => blockA7 | 8 => blockA8 | _ => 0

private def blockBNat : ℕ → Matrix (Fin 5) (Fin 5) ℤ
  | 0 => 1 | 1 => blockB1 | 2 => blockB2 | 3 => blockB3 | 4 => blockB4
  | 5 => blockB5 | 6 => blockB6 | 7 => blockB7 | 8 => blockB8 | _ => 0

private lemma transferMatrix15_pow_eq_block (k : ℕ) (hk : k ≤ 8) :
    transferMatrix15 ^ k = (blockMat (blockANat k) (blockBNat k)).map Int.cast := by
  have hpow : transferMatrix15 ^ k = (mat15Int ^ k).map Int.cast := by
    rw [transferMatrix15_eq_map_mat15Int]
    exact ((RingHom.mapMatrix (Int.castRingHom ℚ)).map_pow mat15Int k).symm
  rw [hpow, mat15Int_eq_block, blockMat_pow]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · rfl
  · simp [blockANat, blockBNat]
  · rw [blockA1_pow_two, blockB1_pow_two]; rfl
  · rw [blockA1_pow_three, blockB1_pow_three]; rfl
  · rw [blockA1_pow_four, blockB1_pow_four]; rfl
  · rw [blockA1_pow_five, blockB1_pow_five]; rfl
  · rw [blockA1_pow_six, blockB1_pow_six]; rfl
  · rw [blockA1_pow_seven, blockB1_pow_seven]; rfl
  · rw [blockA1_pow_eight, blockB1_pow_eight]; rfl
  · omega

private def denomLcmCoeff15Int : Fin 10 → ℤ := ![-1, 9, -31, 53, -48, 18, 7, -9, 1, 1]

private def sliceBlockA (n : Fin 9) (i j : Fin 10) : ℤ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin 10 ↦ (m : ℕ) ≤ (n : ℕ)),
    denomLcmCoeff15Int m * blockANat ((n : ℕ) - (m : ℕ)) i j

private def sliceBlockB (n : Fin 9) (i j : Fin 5) : ℤ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin 10 ↦ (m : ℕ) ≤ (n : ℕ)),
    denomLcmCoeff15Int m * blockBNat ((n : ℕ) - (m : ℕ)) i j

private lemma denomLcmCoeff15_eq_int (m : Fin 10) :
    denomLcmCoeff15 m = (denomLcmCoeff15Int m : ℚ) := by
  fin_cases m <;> simp [denomLcmCoeff15_def, denomLcmCoeff15Int]

private lemma slice_eight_eight (n : Fin 9) :
    adjugateSlice15 n 8 8 = (![-1, 8, -23, 29, -15, 0, 3, -1, 0] : Fin 9 → ℚ) n := by
  have h : adjugateSlice15 n 8 8 = (sliceBlockA n 8 8 : ℚ) := by
    rw [adjugateSlice15_def, sliceBlockA]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle : (m : ℕ) ≤ (n : ℕ) := (Finset.mem_filter.mp hm).2
    rw [denomLcmCoeff15_eq_int, transferMatrix15_pow_eq_block ((n : ℕ) - (m : ℕ)) (by omega),
      Matrix.map_apply]
    simp [blockMat]
  have hd : sliceBlockA n 8 8 =
      (![-1, 8, -23, 29, -15, 0, 3, -1, 0] : Fin 9 → ℤ) n := by fin_cases n <;> decide
  rw [h, hd]; fin_cases n <;> simp

private lemma slice_eleven_fourteen (n : Fin 9) :
    adjugateSlice15 n 11 14 = (![0, 0, 0, -1, 4, -3, 2, 1, 0] : Fin 9 → ℚ) n := by
  have h : adjugateSlice15 n 11 14 = (sliceBlockB n 1 4 : ℚ) := by
    rw [adjugateSlice15_def, sliceBlockB]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle : (m : ℕ) ≤ (n : ℕ) := (Finset.mem_filter.mp hm).2
    rw [denomLcmCoeff15_eq_int, transferMatrix15_pow_eq_block ((n : ℕ) - (m : ℕ)) (by omega),
      Matrix.map_apply]
    simp [blockMat]
  have hd : sliceBlockB n 1 4 = (![0, 0, 0, -1, 4, -3, 2, 1, 0] : Fin 9 → ℤ) n := by
    fin_cases n <;> decide
  rw [h, hd]; fin_cases n <;> simp

private lemma transferAdjugatePoly15_eight_eight :
    transferAdjugatePoly15 8 8 =
      -1 + 8 * Polynomial.X - 23 * Polynomial.X ^ 2 + 29 * Polynomial.X ^ 3 -
        15 * Polynomial.X ^ 4 + 3 * Polynomial.X ^ 6 - Polynomial.X ^ 7 := by
  rw [transferAdjugatePoly15_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Fin.sum_univ_succ, Fin.sum_univ_zero, slice_eight_eight, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, map_neg, map_ofNat, map_zero, map_one]
  ring

private lemma transferAdjugatePoly15_eleven_fourteen :
    transferAdjugatePoly15 11 14 =
      -Polynomial.X ^ 3 + 4 * Polynomial.X ^ 4 - 3 * Polynomial.X ^ 5 +
        2 * Polynomial.X ^ 6 + Polynomial.X ^ 7 := by
  rw [transferAdjugatePoly15_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Fin.sum_univ_succ, Fin.sum_univ_zero, slice_eleven_fourteen, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, map_neg, map_ofNat, map_zero, map_one]
  ring

private lemma bezout_adjugate15_entries :
    ((-63 - 504 * Polynomial.X - 2583 * Polynomial.X ^ 2 - 475655 * Polynomial.X ^ 3 +
        330584 * Polynomial.X ^ 4 - 333674 * Polynomial.X ^ 5 -
        144516 * Polynomial.X ^ 6 : Polynomial ℚ) * transferAdjugatePoly15 8 8 +
      (464756 - 2231062 * Polynomial.X + 3532548 * Polynomial.X ^ 2 -
        2130857 * Polynomial.X ^ 3 + 120246 * Polynomial.X ^ 4 +
        388906 * Polynomial.X ^ 5 - 144516 * Polynomial.X ^ 6 : Polynomial ℚ) *
        transferAdjugatePoly15 11 14) = 63 := by
  rw [transferAdjugatePoly15_eight_eight, transferAdjugatePoly15_eleven_fourteen]; ring

/-- Minimality of `transferDenominatorLCM15`: every polynomial $P \in \mathbb{Q}[x]$ clearing all
denominators of $(I - xM)^{-1}$ is divisible by `transferDenominatorLCM15`. -/
theorem transferDenominatorLCM15_minimal {P : Polynomial ℚ}
    (A : Matrix (Fin 15) (Fin 15) (Polynomial ℚ))
    (hA : ((1 : Matrix (Fin 15) (Fin 15) (Polynomial ℚ)) -
        (Polynomial.X : Polynomial ℚ) • transferMatrix15.map Polynomial.C) * A =
      P • (1 : Matrix (Fin 15) (Fin 15) (Polynomial ℚ))) :
    transferDenominatorLCM15 ∣ P := by
  have hmul : transferDenominatorLCM15 • A = P • transferAdjugatePoly15 := by
    calc transferDenominatorLCM15 • A
        = (transferDenominatorLCM15 • (1 : Matrix (Fin 15) (Fin 15) (Polynomial ℚ))) * A := by
          rw [smul_mul_assoc, one_mul]
      _ = (transferAdjugatePoly15 *
            (1 - (Polynomial.X : Polynomial ℚ) • transferMatrix15.map Polynomial.C)) * A := by
          rw [transferAdjugatePoly15_comm]
      _ = transferAdjugatePoly15 * (P • 1) := by rw [Matrix.mul_assoc, hA]
      _ = P • transferAdjugatePoly15 := by rw [mul_smul_comm, mul_one]
  have h88 : transferDenominatorLCM15 * A 8 8 = P * transferAdjugatePoly15 8 8 := by
    simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hmul 8) 8
  have h1114 : transferDenominatorLCM15 * A 11 14 = P * transferAdjugatePoly15 11 14 := by
    simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hmul 11) 14
  let u : Polynomial ℚ := -63 - 504 * Polynomial.X - 2583 * Polynomial.X ^ 2 -
    475655 * Polynomial.X ^ 3 + 330584 * Polynomial.X ^ 4 - 333674 * Polynomial.X ^ 5 -
    144516 * Polynomial.X ^ 6
  let v : Polynomial ℚ := 464756 - 2231062 * Polynomial.X + 3532548 * Polynomial.X ^ 2 -
    2130857 * Polynomial.X ^ 3 + 120246 * Polynomial.X ^ 4 + 388906 * Polynomial.X ^ 5 -
    144516 * Polynomial.X ^ 6
  have hscaled : P * 63 = transferDenominatorLCM15 * (u * A 8 8 + v * A 11 14) := by
    calc P * 63
        = P * (u * transferAdjugatePoly15 8 8 + v * transferAdjugatePoly15 11 14) := by
          rw [bezout_adjugate15_entries]
      _ = u * (P * transferAdjugatePoly15 8 8) + v * (P * transferAdjugatePoly15 11 14) := by
          ring
      _ = u * (transferDenominatorLCM15 * A 8 8) +
            v * (transferDenominatorLCM15 * A 11 14) := by rw [h88, h1114]
      _ = transferDenominatorLCM15 * (u * A 8 8 + v * A 11 14) := by ring
  refine ⟨Polynomial.C (1 / 63 : ℚ) * (u * A 8 8 + v * A 11 14), ?_⟩
  have hc : (Polynomial.C (1 / 63 : ℚ) * 63 : Polynomial ℚ) = 1 := by
    rw [← Polynomial.C_ofNat, ← map_mul, show (1 / 63 : ℚ) * 63 = 1 by norm_num, map_one]
  calc P = P * (Polynomial.C (1 / 63 : ℚ) * 63) := by rw [hc, mul_one]
    _ = Polynomial.C (1 / 63 : ℚ) * (P * 63) := by ring
    _ = transferDenominatorLCM15 *
          (Polynomial.C (1 / 63 : ℚ) * (u * A 8 8 + v * A 11 14)) := by rw [hscaled]; ring

end DenominatorLCM15

end Papers.arxiv_2510_16153
